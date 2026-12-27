import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Conjecture 199 k = 7 missed pentagons: round 18 (1 -> 0 live seeds).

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

private def fTab_0 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x4531d095b064) (.L 0x10060bc674254b)) (.L 0x42415af84404)) (.N (.L 0x1c0b50c2f3212c) (.L 0x218ec6bc50))) (.N (.N (.L 0x10ae29d2a58c81) (.L 0x180c5060331d24)) (.N (.L 0x1c0c59c647190a) (.L 0x182930c8f42d81)))) (.N (.N (.N (.N (.L 0x1c0c49c6d3214b) (.L 0x1809185c63a16c)) (.L 0x1135d0315e4)) (.N (.L 0x180b485e431d03) (.L 0x608ae78e0d))) (.N (.N (.L 0x1006088684ad84) (.L 0x1c0f40c013296c)) (.N (.L 0x180b506043a123) (.L 0x23798e84a961))))) (.N (.N (.N (.N (.N (.L 0x2531d0952d81) (.L 0x180a3860332184)) (.L 0x1007088684a984)) (.N (.L 0x1c0c48c2f31d0a) (.L 0x100a191c63a12c))) (.N (.N (.L 0x236990952d81) (.L 0x180a492063a16c)) (.N (.L 0x10af298e860c81) (.L 0x182938c8f32161)))) (.N (.N (.N (.L 0x1fae5a92838c81) (.L 0x100b192063a12a)) (.N (.L 0x1810c742583) (.L 0x315cf82443))) (.N (.N (.L 0x3234c84a96c) (.L 0x90e26bdc5)) (.N (.L 0x1c28398647ad81) (.L 0x113869598f0)))))) (.N (.N (.N (.N (.N (.N (.L 0xa53a14b60c81) (.L 0x395ae189f0)) (.L 0x82415ae78090)) (.N (.L 0x180c585c431d23) (.L 0x21ca8135f0))) (.N (.N (.L 0x1fae6292830c81) (.L 0x395cf189b0)) (.N (.L 0x10af298eb60c81) (.L 0x1c0c4986f3a14b)))) (.N (.N (.N (.N (.L 0x180e304434ad84) (.L 0x1c0a40c2f31d2c)) (.L 0x21e05489ae)) (.N (.L 0x180a405e43a563) (.L 0x608ae78db0))) (.N (.N (.L 0x1003030af425d0) (.L 0x1faf6290730c81)) (.N (.L 0x916c1b909) (.L 0x180c305e33a14b))))) (.N (.N (.N (.N (.N (.L 0x10080048652d83) (.L 0x2021a120339f0)) (.L 0x90eb1bd09)) (.N (.L 0x23234c742961) (.L 0x180cc742564))) (.N (.N (.L 0x180c485e43a163) (.L 0x1e2b524e672183)) (.N (.L 0x1c0f398221ad84) (.L 0x90ea1bd09)))) (.N (.N (.N (.L 0x236990a5b1c1) (.L 0x12531d2c19201)) (.N (.L 0x23728a63a121) (.L 0x1c2a49c6482161))) (.N (.N (.L 0x231cf808ad) (.L 0x1135f0395c4)) (.N (.L 0x90c26b8af) (.L 0x180a306033a584)))))))
private def fTab_1 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1fab5250730c81) (.L 0x110d2a238c7)) (.L 0x21865135d0)) (.N (.L 0x180b505e43a583) (.L 0x180b506033a184))) (.N (.N (.L 0x182938da852dc1) (.L 0x180c585c331d2a)) (.N (.L 0x23238c852de1) (.L 0x180730de84a96c)))) (.N (.N (.N (.N (.L 0x180720449634ce) (.L 0x229cf115b0)) (.L 0x2323cc742541)) (.N (.L 0x180b485c431d03) (.L 0x182938c8f42961))) (.N (.N (.L 0x180c585e432123) (.L 0x1c0f398221a124)) (.N (.L 0x23718e852d81) (.L 0x1010010e5489af))))) (.N (.N (.N (.N (.N (.L 0x180730c8d4254b) (.L 0x180c385e332564)) (.L 0x21c6f289ae)) (.N (.L 0x180a4860432183) (.L 0x180a305e33a564))) (.N (.N (.L 0x395cf8244d) (.L 0x98e270d09)) (.N (.L 0x21865809af) (.L 0x10070b46642964)))) (.N (.N (.N (.L 0x1fae62d4930c81) (.L 0x1c0b48c2f3214c)) (.N (.L 0x180b505c43a183) (.L 0x1207240c11212b))) (.N (.N (.L 0x2021b600395cf) (.L 0x90e26be05)) (.N (.L 0x100f010c5489ae) (.L 0x1c0a498648216c)))))) (.N (.N (.N (.N (.N (.N (.L 0x453a12a5b064) (.L 0x180c385e33212a)) (.L 0x22a022b5cf)) (.N (.L 0x1c0c58c2e3212a) (.L 0x180b505e331d09))) (.N (.N (.L 0x1807304434256c) (.L 0x180c58dc63a12a)) (.N (.L 0x1faf5a92730c81) (.L 0x180b485c63a14c)))) (.N (.N (.N (.N (.L 0x1009004c768d0e) (.L 0x10030054e79530)) (.L 0x395e8135d0)) (.N (.L 0x100302ca84b9f0) (.L 0x100a0c0684ad84))) (.N (.N (.L 0x1c0b40c2f3254c) (.L 0x1faf62d4940c81)) (.N (.L 0x100b0bc863a143) (.L 0x21c70289af))))) (.N (.N (.N (.N (.N (.L 0x1c0c5a4646990a) (.L 0x1003028ae8212f)) (.L 0x2323cc742961)) (.N (.L 0x23234c742541) (.L 0x90ea58de8))) (.N (.N (.L 0x1003030ae425f0) (.L 0x23238c8531e1)) (.N (.L 0x395f0489ae) (.L 0x20dd013d25)))) (.N (.N (.N (.L 0x182938da85b1c1) (.L 0x1607340811254c)) (.N (.L 0x1c2c41c6e32961) (.L 0x100a0bc863a123))) (.N (.N (.L 0x180c485c63a14b) (.L 0x315ae80c4f)) (.N (.L 0x1004089ae818af) (.L 0x180b505c432583)))))))
private def fTab_2 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1c0940c0131d6c) (.L 0x18102044d7b0a7)) (.L 0x31603135cf)) (.N (.L 0x10090b8863a163) (.L 0x1004130a63b60f))) (.N (.N (.L 0x10ae298e858c81) (.L 0x90ec1c109)) (.N (.L 0x102c191c642961) (.L 0x100c0b46642964)))) (.N (.N (.N (.N (.L 0xa531d0950c81) (.L 0x180c386064254b)) (.L 0x1135d0395e4)) (.N (.L 0x589c3425f0) (.L 0x110c8f340a7))) (.N (.N (.L 0xa53212b60c81) (.L 0x1e0f4a06031d6c)) (.N (.L 0x110d09238c7) (.L 0x1004089af314f0))))) (.N (.N (.N (.N (.N (.L 0x10060886852d84) (.L 0x6671d095b061)) (.L 0x1c2b41c6479941)) (.N (.L 0x1c0c50c2f3a12b) (.L 0x22dc22b5f0))) (.N (.N (.L 0x395cf8204d) (.L 0x100b0b8663a144)) (.N (.L 0x1fcf62d4941c64) (.L 0x1c0a49c6f3216c)))) (.N (.N (.N (.L 0x1fae62d4730c81) (.L 0x10070b86642564)) (.N (.L 0x180b505c43a123) (.L 0x10100044e78d25))) (.N (.N (.L 0x315ae78c50) (.L 0x180c385a332164)) (.N (.L 0x1807304434b08f) (.L 0x23240c742541)))))) (.N (.N (.N (.N (.N (.N (.L 0x1c283986d52d81) (.L 0x395ae80c4f)) (.L 0x110d2a240c7)) (.N (.L 0x180c585c43a543) (.L 0x180b505e331d2c))) (.N (.N (.L 0x1c0e6242f21903) (.L 0x180cc84a964)) (.N (.L 0x1009004ec70d0f) (.L 0x90ca1bd09)))) (.N (.N (.N (.N (.L 0x1c0e4a001218e3) (.L 0x180c585a342544)) (.L 0x21e05409ae)) (.N (.L 0x180b405e431d23) (.L 0x180b5060331d24))) (.N (.N (.L 0x1c0b40c2f31d2a) (.L 0x1fcf6292839864)) (.N (.L 0x100b0c0863a143) (.L 0x102a192063ad81))))) (.N (.N (.N (.N (.N (.L 0x4531d0953064) (.L 0x18101802e7a0a9)) (.L 0x110d2b23cc7)) (.N (.L 0x1036a0a9005cf) (.L 0x178cc742564))) (.N (.N (.L 0xa531d0b60c81) (.L 0x1c0b49c8e3214c)) (.N (.L 0x237190952d81) (.L 0x2021b5e0395d0)))) (.N (.N (.N (.L 0x90e32b52e) (.L 0x1004089ae31607)) (.N (.L 0x23720a63a581) (.L 0x90cc1c109))) (.N (.N (.L 0x180b5060432123) (.L 0x180c385a33214b)) (.N (.L 0x916c1bd09) (.L 0x180c505e33a164)))))))
private def fTab_3 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1fac5a92830c81) (.L 0x180c585a331d24)) (.L 0x2198f135d0)) (.N (.L 0x1c0c58c2f31d09) (.L 0x180b385e332544))) (.N (.N (.L 0x1c0e398221a964) (.L 0x180c585c331d24)) (.N (.L 0x90c2695cf) (.L 0x1e0c524c379d0b)))) (.N (.N (.N (.N (.L 0x1c0e4a00122d83) (.L 0x100a0b8863a16c)) (.L 0x1004130ad818ee)) (.N (.L 0x100302caf425d0) (.L 0x21c6f289b0))) (.N (.N (.L 0x180c5060432563) (.L 0x1869399c863c61)) (.N (.L 0x100c0c0863a143) (.L 0x180a305e33a12c))))) (.N (.N (.N (.N (.N (.L 0x1c2c41c6d32961) (.L 0x1809400863ad83)) (.L 0x102b191e642981)) (.N (.L 0xadcf815a3) (.L 0x178ce84a964))) (.N (.N (.L 0x1809400263a96c) (.L 0x110d2a591c6)) (.N (.L 0x42495b07b804) (.L 0x182938c8f32981)))) (.N (.N (.N (.L 0x1fce62d4941864) (.L 0x10090048638e08)) (.N (.L 0x1c283986e52d81) (.L 0x1c0b51c648190c))) (.N (.N (.L 0x1003030b0425cf) (.L 0x1135f0315c4)) (.N (.L 0x102435cf010c7) (.L 0x23241053a981)))))) (.N (.N (.N (.N (.N (.N (.L 0x1c2c4986d42961) (.L 0x180c385e64254b)) (.L 0x180c385c33254b)) (.N (.L 0x180c585c431d03) (.L 0x180c385a33254b))) (.N (.N (.L 0x1809400243ad83) (.L 0x1809412063a96c)) (.N (.L 0x80e780872a44d) (.L 0x22dd0115af)))) (.N (.N (.N (.N (.L 0x1fae5250730c81) (.L 0x1003028a84b9f0)) (.L 0x90eb1c109)) (.N (.L 0x588684ba0f) (.L 0x509cf80d09))) (.N (.N (.L 0x1807304434a964) (.L 0x90eb1b909)) (.N (.L 0x102c191c63a161) (.L 0x1c2b41c6481981))))) (.N (.N (.N (.N (.N (.L 0x23698a74ad81) (.L 0x1809411e63a96c)) (.L 0x90e26ba05)) (.N (.L 0x395ae7c062) (.L 0x1e2b524e67a183))) (.N (.N (.L 0xa53a12a60c81) (.L 0x10af2990b60c81)) (.N (.L 0x1807304434296c) (.L 0x23798e84ad81)))) (.N (.N (.N (.L 0x1c0e398221a184) (.L 0x1c2a49c6481981)) (.N (.L 0x180940c8e3296c) (.L 0x1c0b48c2e31d0a))) (.N (.N (.L 0x180b485e43a183) (.L 0x180c305e33a164)) (.N (.L 0x2198f809ae) (.L 0x18102044d798a7)))))))
private def fTab_4 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1807304434ad84) (.L 0x100a192063a12c)) (.L 0x90c26b9e5)) (.N (.L 0x1c0940c013296c) (.L 0x218ec6be02))) (.N (.N (.L 0x180e304434296c) (.L 0x180730e084a96c)) (.N (.L 0x182c58c8e32141) (.L 0x1c2a49c6f42d81)))) (.N (.N (.N (.N (.L 0x90ec1b50e) (.L 0x6679d2a5b061)) (.L 0x1004130ad31dd0)) (.N (.L 0x100302cae8212f) (.L 0x21de58244d))) (.N (.N (.L 0x18094002432983) (.L 0x100f0048638909)) (.N (.L 0x1807308684ad84) (.L 0xe0c81c816992a))))) (.N (.N (.N (.N (.N (.L 0x236a0a63a581) (.L 0x588ae1b5f0)) (.L 0x1c6941ccf53061)) (.N (.L 0x1c0c48c2f3a14b) (.L 0x6671d0953061))) (.N (.N (.L 0x20dcf80925) (.L 0x3240c74256c)) (.N (.L 0x1faf62d4930c81) (.L 0x23798a74a981)))) (.N (.N (.N (.L 0x1c0e4a00121983) (.L 0x10070b86642544)) (.N (.L 0x1790c742583) (.L 0x90e381509))) (.N (.N (.L 0x90ca1c109) (.L 0x110d2b238c7)) (.N (.L 0x1e0941cc323d6c) (.L 0x23240c74a961)))))) (.N (.N (.N (.N (.N (.N (.L 0x1006088684a96c) (.L 0x180c585a331d0a)) (.L 0x1008004863a96c)) (.N (.L 0x180c585c43a123) (.L 0x100c0b4664254b))) (.N (.N (.L 0x1fce6292839864) (.L 0x2323cc742561)) (.N (.L 0x182938c8e32181) (.L 0x90cc1bd10)))) (.N (.N (.N (.N (.L 0x110c8d338a7) (.L 0x180730c904254b)) (.L 0x916381509)) (.N (.L 0x1009004863ad83) (.L 0x395cf489b0))) (.N (.N (.L 0x1c0940c063a96c) (.L 0x1faf6292830c81)) (.N (.L 0x23238c742541) (.L 0x100b0b8863a983))))) (.N (.N (.N (.N (.N (.L 0x23698a742581) (.L 0x588ae7c06d)) (.L 0x110d0923cc7)) (.N (.L 0x89cf1a5a5) (.L 0x180c505e33a124))) (.N (.N (.L 0xa531d2a58c81) (.L 0x182b50c8e32181)) (.N (.L 0x90ec1b909) (.L 0x237990952d81)))) (.N (.N (.N (.L 0x395e910dae) (.L 0x1004089ae314f0)) (.N (.L 0x90c71212e) (.L 0x1003005cf41530))) (.N (.N (.L 0x608684ba0f) (.L 0x180b305e33a14c)) (.N (.L 0x21ca9135cf) (.L 0x180c505e331d09)))))))
private def fTab_5 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1fac5a90730c81) (.L 0x180c585a63a12a)) (.L 0x315e3135d0)) (.N (.L 0x180c185e63a12a) (.L 0x180c385a64254b))) (.N (.N (.L 0x1c0e398221a16c) (.L 0x180a491e63a16c)) (.N (.L 0x21c65135cf) (.L 0x100c0b46642564)))) (.N (.N (.N (.N (.L 0x10040892531dae) (.L 0x180c585a332544)) (.L 0x23d222b5d0)) (.N (.L 0x180b485c43a183) (.L 0x1fb06292730c81))) (.N (.N (.L 0x180c585e432543) (.L 0x10af2990960c81)) (.N (.L 0x20df013925) (.L 0x180a305e33a16c))))) (.N (.N (.N (.N (.N (.L 0x1008004863a963) (.L 0x168cc742544)) (.L 0x1e0b524e47990c)) (.N (.L 0x180c585c432143) (.L 0x178ce84ad84))) (.N (.N (.L 0xb9f0415a3) (.L 0x1809400243ac6e)) (.N (.L 0x3960f70c4d) (.L 0x80f80024389a5)))) (.N (.N (.N (.L 0x1fce62d4939864) (.L 0x1c0b48c2f3a14c)) (.N (.L 0x229cf808ad) (.L 0x3b9e814069))) (.N (.N (.L 0x180c405e43a563) (.L 0x82495af8008e)) (.N (.L 0x90c71bd09) (.L 0x1004089af614f0)))))) (.N (.N (.N (.N (.N (.N (.L 0x4531d0952c64) (.L 0x180c385e33254b)) (.L 0x100b0bc663a124)) (.N (.L 0x1c0c58c2e3a12a) (.L 0x180b505e331d24))) (.N (.N (.L 0x18094002432d83) (.L 0x180c585c331d0a)) (.N (.L 0x1faf62d4938c81) (.L 0x2323ce84a961)))) (.N (.N (.N (.N (.L 0x1fac5a92730c81) (.L 0x10030054e79609)) (.L 0x100c0b8664a964)) (.N (.L 0x1790c74a983) (.L 0x2323cc742581))) (.N (.N (.L 0x1c0c48c2e3214b) (.L 0x1c0f61c2d19924)) (.N (.L 0x100a0c0863ad83) (.L 0x21e05409af))))) (.N (.N (.N (.N (.N (.L 0x1e0c5a4e36990a) (.L 0x180a485c431d83)) (.L 0x23d022b5d0)) (.N (.L 0x202415a0239f0) (.L 0x1c0b51c647990c))) (.N (.N (.L 0xb9f0495a3) (.L 0x21dc57a44d)) (.N (.L 0x23e08115ae) (.L 0x914c1bd09)))) (.N (.N (.N (.L 0x182938c8d52d81) (.L 0x10090048750e08)) (.N (.L 0x1809400243b06e) (.L 0x100a0bc8642583))) (.N (.N (.L 0x180b485e43a143) (.L 0x102495af011d0)) (.N (.L 0x20e226b9f0) (.L 0x229d0115af)))))))
private def fTab_6 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0xa531d0960c81) (.L 0x180c585a331d09)) (.L 0x218ef489ae)) (.N (.L 0x1c0b50c2f31d09) (.L 0x180b5060331d04))) (.N (.N (.L 0x1c0e6242f22163) (.L 0x180c38c8e4254b)) (.N (.L 0x180c38dc64296f) (.L 0x1c293986f42961)))) (.N (.N (.N (.N (.L 0x9ca84b46e) (.L 0x1710c742d83)) (.L 0x100a191e63a12c)) (.N (.L 0x1790c742983) (.L 0x80f8002270d25))) (.N (.N (.L 0x1fac5a50730c81) (.L 0x1c0f398221a564)) (.N (.L 0x110d2c238c7) (.L 0x1004089af31607))))) (.N (.N (.N (.N (.N (.L 0x180730c8d4296c) (.L 0x100c0b46742544)) (.L 0x21de5409ae)) (.N (.L 0x180c505e432563) (.L 0x1021b5f001cae))) (.N (.N (.L 0x89cf824ad) (.L 0x10070b4664254b)) (.N (.L 0x182938c8e431e1) (.L 0x395c910df0)))) (.N (.N (.N (.L 0x1fae62d4838c81) (.L 0x1809180263a96c)) (.N (.L 0x180b505c63a12c) (.L 0x1c0b48c2f3a150))) (.N (.N (.L 0x239e9115b0) (.L 0x239022b5f0)) (.N (.L 0x1c2c398647a961) (.L 0x21d82825af)))))) (.N (.N (.N (.N (.N (.N (.L 0x1807304434248d) (.L 0x10070bc6642584)) (.L 0x82495ae78090)) (.N (.L 0x1c0940c0131d4c) (.L 0x10070b46642564))) (.N (.N (.L 0x102c1b4c84a961) (.L 0x10090c0863a183)) (.N (.L 0x1c0f398221a184) (.L 0x90cc1bd09)))) (.N (.N (.N (.N (.L 0x10ae29d2b60c81) (.L 0x100b0b46742544)) (.L 0x9d8e80d09)) (.N (.L 0x100302cb0425cf) (.L 0x102b191e742581))) (.N (.N (.L 0x1807304484a96c) (.L 0x1faf62d4838c81)) (.N (.L 0x102c191c63a141) (.L 0x180a385e33212b))))) (.N (.N (.N (.N (.N (.L 0x90eb60da8) (.L 0x100a0bc863a16c)) (.L 0x180c385c332164)) (.N (.L 0x916c1b509) (.L 0x1809400243ac6f))) (.N (.N (.L 0x180c485e431d03) (.L 0x110d2b238cf)) (.N (.L 0x315cf80c4d) (.L 0x110d2c23cc7)))) (.N (.N (.N (.L 0x1c0e398221a56c) (.L 0x3240c53a54c)) (.N (.L 0x90c71b909) (.L 0x3240c84a96c))) (.N (.N (.L 0x180b5060432583) (.L 0x3238c74296c)) (.N (.L 0x90e26b8af) (.L 0x1c0b50c2e31d09)))))))
private def fTab_7 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x90c752d83) (.L 0x180c585a33a144)) (.L 0x180c585e331d09)) (.N (.L 0x231cf115b0) (.L 0x180b385e332584))) (.N (.N (.L 0x1fae6290730c81) (.L 0x180c585c33a144)) (.N (.L 0x21ca8135cf) (.L 0x2379ca64a981)))) (.N (.N (.N (.N (.L 0x10ae298e960c81) (.L 0x1003028af8212e)) (.L 0x1021b5d001caf)) (.N (.L 0x1710c742983) (.L 0x90e26c1e5))) (.N (.N (.L 0x180c485c43a163) (.L 0x1c0f398221a584)) (.N (.L 0x100c0bc863a143) (.L 0x180b492063a14c))))) (.N (.N (.N (.N (.N (.L 0x90c713509) (.L 0x588ae78db0)) (.L 0x170cc84a964)) (.N (.L 0x180940c8d31d4b) (.L 0x180ce84ad84))) (.N (.N (.L 0x180c485e432163) (.L 0x182a38c8e32181)) (.N (.L 0x181d2a70d04) (.L 0x1fb05a92838c81)))) (.N (.N (.N (.L 0x1807204484b4ce) (.L 0xe0c81c817192a)) (.N (.L 0x18094002431c6e) (.L 0x10070886951206))) (.N (.N (.L 0x1003030a84b9f0) (.L 0x1004130af31db0)) (.N (.L 0x90ec1bd09) (.L 0x182a48c9042d81)))))) (.N (.N (.N (.N (.N (.N (.L 0xa54254b60c81) (.L 0x100b0b4663a12a)) (.L 0x180c385c332124)) (.N (.L 0x1c0c58c2e31d09) (.L 0x608ae80daf))) (.N (.N (.L 0x18094002431d83) (.L 0x3240c74a96c)) (.N (.L 0x1faf5a92830c81) (.L 0x100b0b8863a14c)))) (.N (.N (.N (.L 0x1fae5a92730c81) (.L 0x110d2b240c7)) (.N (.L 0x1810c74ad83) (.L 0x182b50c903a121))) (.N (.N (.L 0x18073044342d84) (.L 0x180c385a332124)) (.N (.L 0x229f0115ae) (.L 0x111010daf01cae))))) (.N (.N (.N (.N (.N (.L 0x4531d0a5b064) (.L 0x180a411e63a56c)) (.L 0x82495ae8008f)) (.N (.L 0x100302cae7a130) (.L 0x98e278d30))) (.N (.N (.L 0x180c585e63a12a) (.L 0x10af29d2a58c81)) (.N (.L 0x231f0115ae) (.L 0x1007088684a96c)))) (.N (.N (.N (.L 0x10ae2990b60c81) (.L 0x914c1c109)) (.N (.L 0x1c2c5a46e32141) (.L 0x1c0b48c2e3a14c))) (.N (.N (.L 0x1808180263a96c) (.L 0x180c305e33a124)) (.N (.L 0x180cc742544) (.L 0x180c38c8d4254b)))))))
private def fTab_8 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x4531d2a5b064) (.L 0x180b505c431d83)) (.L 0x218a9135cf)) (.N (.L 0x1c0b50c2f3a12c) (.L 0x1004130a63b5f0))) (.N (.N (.L 0x1c0e4a00121963) (.L 0x1c0b50c2f31d2c)) (.N (.L 0x23718a74ad81) (.L 0x1007191a64254b)))) (.N (.N (.N (.N (.L 0x180c38da64296e) (.L 0x2323cc74a961)) (.L 0x395f0189ae)) (.N (.L 0x1008004863a983) (.L 0x80f800e57244d))) (.N (.N (.L 0x18094002431d43) (.L 0x1869399ca5b061)) (.N (.L 0x180b506043a583) (.L 0x101000487135e5))))) (.N (.N (.N (.N (.N (.L 0x1807304434b08d) (.L 0x180c585a332144)) (.L 0x98e278d09)) (.N (.L 0x1c0c58c2e31d2a) (.L 0x180c385a332544))) (.N (.N (.L 0x315ae7c062) (.L 0x3240c74296c)) (.N (.L 0x1c0f4a00121983) (.L 0x1c2c5246f32161)))) (.N (.N (.N (.L 0x1fce5a92839864) (.L 0x102b1920742581)) (.N (.L 0x1c0940c0131d4b) (.L 0x180b485e63a14c))) (.N (.N (.L 0x90c71c109) (.L 0x21c6e289af)) (.N (.L 0x1807304434248f) (.L 0x178cc84ad84)))))) (.N (.N (.N (.N (.N (.N (.L 0x18094002452d83) (.L 0x180c58da63a12a)) (.L 0x110d09240c7)) (.N (.L 0x180c585c432123) (.L 0x180b50de63a12c))) (.N (.N (.L 0x1fae6292838c81) (.L 0x180c506033a164)) (.N (.L 0x218ae4bc4d) (.L 0x395cf1c04d)))) (.N (.N (.N (.N (.L 0x100e004c710d09) (.L 0x1808185e63a56c)) (.L 0x98e280d09)) (.N (.L 0x180a405e43a583) (.L 0x102b23cc742981))) (.N (.N (.L 0x609e3425d0) (.L 0x1faf6292730c81)) (.N (.L 0x100b191c63a12a) (.L 0x180c305e33a54b))))) (.N (.N (.N (.N (.N (.L 0x1809400243b06d) (.L 0x30542603005cf)) (.L 0x667a12a5b061)) (.N (.L 0x23698e852d81) (.L 0x180c505e331d24))) (.N (.N (.L 0x18094002431d63) (.L 0x6531d2a5b861)) (.N (.L 0x102c1b8c84a961) (.L 0x180a38de64256c)))) (.N (.N (.N (.L 0x89e34b4ae) (.L 0x12091c100098ec)) (.N (.L 0x1c2c4986e42961) (.L 0x101001cae7a443))) (.N (.N (.L 0x1003030a84ba0f) (.L 0x180b305e33a12a)) (.N (.L 0x90c7135cf) (.L 0x100a0bc663a12b)))))))
private def fTab_9 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x18073044342584) (.L 0x102a238c742d81)) (.L 0x219e8135d0)) (.N (.L 0x180b505e43a123) (.L 0x1135f0615c4))) (.N (.N (.L 0x10ae2990958c81) (.L 0x110d2a23cc7)) (.N (.L 0x18531dcf2044d) (.L 0x90ca60de8)))) (.N (.N (.N (.N (.L 0x10ae298e860c81) (.L 0x323cc74256c)) (.L 0x6679d0953061)) (.N (.L 0x180b485c43a143) (.L 0x1fb06250730c81))) (.N (.N (.L 0x180c585e43a123) (.L 0x10af298e858c81)) (.N (.L 0x89f01a5c5) (.L 0x180a305e33a12b))))) (.N (.N (.N (.N (.N (.L 0x18094002432963) (.L 0x178cc84a964)) (.L 0x182a38c8f32181)) (.N (.L 0x1008004863ad83) (.L 0x180a305e33a584))) (.N (.N (.L 0x239f0408ad) (.L 0x1c2b41c8e32981)) (.N (.L 0x21cb0409ae) (.L 0x90e32bd30)))) (.N (.N (.N (.L 0x1fae62d4938c81) (.L 0x180c385c64254b)) (.N (.L 0x1710c742583) (.L 0x1003005cf41609))) (.N (.N (.L 0x180c405e432563) (.L 0x395c9135f0)) (.N (.L 0x110d24794c7) (.L 0x1c07310224a990)))))) (.N (.N (.N (.N (.N (.N (.L 0x18073044342964) (.L 0x180c585a33a12a)) (.L 0x241222b5cf)) (.N (.L 0x1c0a48c2f3216c) (.L 0x180b505e33a584))) (.N (.N (.L 0xa531d2b60c81) (.L 0x180a485e431d83)) (.N (.L 0x1faf5a92838c81) (.L 0x180b485c432183)))) (.N (.N (.N (.N (.L 0x182938daa5b1c1) (.L 0x18101802a73ca9)) (.L 0x100c0b86642544)) (.N (.L 0x588684b9f0) (.L 0x100b191e63a54c))) (.N (.N (.L 0x1c0c48c2e31d0a) (.L 0x1c0f61c2d19904)) (.N (.L 0x100b0bc863a183) (.L 0x21e05489af))))) (.N (.N (.N (.N (.N (.L 0xa53212a60c81) (.L 0x509c3425f0)) (.L 0x6679d0a5b061)) (.N (.L 0x23698e84a961) (.L 0x1c2b5248f32181))) (.N (.N (.L 0x609c3425f0) (.L 0x6531d2b73c61)) (.N (.L 0x2021b5c0395f0) (.L 0x89d01a5e5)))) (.N (.N (.N (.L 0x180938c8d3216c) (.L 0x23240c53a541)) (.N (.L 0x90c713909) (.L 0x180b505e432123))) (.N (.N (.L 0x180b485e432183) (.L 0x23a08115af)) (.N (.L 0x1004089ae81caf) (.L 0x323ce84a96c)))))))
private def fTab_10 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1c0940c013a96c) (.L 0x1807308684a964)) (.L 0x21990135cf)) (.N (.L 0x180b505e431d03) (.L 0x218ec6c1e2))) (.N (.N (.L 0x1c0e398434256c) (.L 0x229e22b5d0)) (.N (.L 0x1c0c49c6e3214b) (.L 0x182930c8f42961)))) (.N (.N (.N (.N (.L 0x23699c53a581) (.L 0x10070c0664254b)) (.L 0x110d4b23cc7)) (.N (.L 0x202495a0239f0) (.L 0x10070886963cd0))) (.N (.N (.L 0x1007088684ad84) (.L 0x1c0f61c2d19964)) (.N (.L 0x180940c8e31d4b) (.L 0x90e26bcb0))))) (.N (.N (.N (.N (.N (.L 0xa53214b60c81) (.L 0x180c385e332124)) (.L 0x180940c8f3296c)) (.N (.L 0x180b185c63a12a) (.L 0x1004130af818ed))) (.N (.N (.L 0x4021b4072b9f0) (.L 0x180c58c8e31d09)) (.N (.L 0x1009004871b90f) (.L 0x90ea1bd10)))) (.N (.N (.N (.L 0x1fae62d4830c81) (.L 0x100a0c0863a123)) (.N (.L 0x180b505c43a583) (.L 0xe0b8246179d0a))) (.N (.N (.L 0x239e8115b0) (.L 0x6671d0a5b061)) (.N (.L 0x1c29398647a961) (.L 0x1004089af61607)))))) (.N (.N (.N (.N (.N (.N (.L 0x18094002431c6d) (.L 0x180c585a332124)) (.L 0x315f0189ae)) (.N (.L 0x182c599c742543) (.L 0x180b505e33a124))) (.N (.N (.L 0x1c0e6242f21d03) (.L 0x100b0b8663a124)) (.N (.L 0x182938c8e52d81) (.L 0x180a30de74256c)))) (.N (.N (.N (.N (.L 0x10ae298e848c81) (.L 0x916c1c109)) (.L 0x180c38c8e3212b)) (.N (.L 0x180b405e43a543) (.L 0x180b506033a584))) (.N (.N (.L 0xa53212a58c81) (.L 0x1faf62d4730c81)) (.N (.L 0x100b0c0863a183) (.L 0x10090b8863a183))))) (.N (.N (.N (.N (.N (.L 0x10070886852d84) (.L 0x1003028ae425f0)) (.L 0x180b491e63a14c)) (.N (.L 0x180c485c431d63) (.L 0x1c2b41c8f32981))) (.N (.N (.L 0x18073044352d84) (.L 0x168cc84a964)) (.N (.L 0x102415ae011f0) (.L 0x323cc84a96c)))) (.N (.N (.N (.L 0x10ae298eb60c81) (.L 0x218ee8244d)) (.N (.L 0x180730c8e4296c) (.L 0x3240e84a96c))) (.N (.N (.L 0x180b5060432183) (.L 0x180b305e33a584)) (.N (.L 0x100b191e63a12a) (.L 0x182b519c742583)))))))
private def fTab_11 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x1fcc5a92839864) (.L 0x180c585a33a124)) (.L 0x39603135cf)) (.N (.L 0x1807304434a984) (.L 0x180c385a332144))) (.N (.N (.L 0x1fae6250730c81) (.L 0x180c585c33a124)) (.N (.L 0x182938c8e42d81) (.L 0x182c50c8f3a161)))) (.N (.N (.N (.N (.L 0x182938da642d81) (.L 0x180a48c8e31d6c)) (.L 0x21c65135d0)) (.N (.L 0x589e3425d0) (.L 0x100c0b46642544))) (.N (.N (.L 0x180c485c432163) (.L 0x1c0f398221a964)) (.N (.L 0x180c485e431d63) (.L 0x110d0b240c7))))) (.N (.N (.N (.N (.N (.L 0x1007088684a964) (.L 0x395ae78c50)) (.L 0x1c0b49c8f3214c)) (.N (.L 0x110d09234c7) (.L 0x180a385e332584))) (.N (.N (.L 0xa53a54b60c81) (.L 0x10090048652d83)) (.N (.L 0x10af2992b60c81) (.L 0x1fb05a50730c81)))) (.N (.N (.N (.L 0x1fce62d4941c64) (.L 0x101000487135c5)) (.N (.L 0x98e21a12e) (.L 0x16094406009d4b))) (.N (.N (.L 0x60a03425cf) (.L 0x395d0189af)) (.N (.L 0x102c1bcc84a961) (.L 0x23241053a541)))))) (.N (.N (.N (.N (.N (.N (.L 0x1009010c752d83) (.L 0x10070bc664254b)) (.L 0x100c0b8664254b)) (.N (.L 0x10090bc863a183) (.L 0x180c585e33a12a))) (.N (.N (.L 0x18073044342544) (.L 0x110d0a240c7)) (.N (.L 0x180938c8e3216c) (.L 0x100c0b4684a964)))) (.N (.N (.N (.L 0x1fae5a90730c81) (.L 0x180940c9031d4b)) (.N (.L 0x180a485e43a163) (.L 0x89cf1a0b0))) (.N (.N (.L 0x18073044342984) (.L 0x180c385a332564)) (.N (.L 0x23238c742561) (.L 0x1c2b41c6482981))))) (.N (.N (.N (.N (.N (.L 0x182c58c8d32141) (.L 0x110d0a23cc7)) (.L 0x395e9135d0)) (.N (.L 0x608ae7c06d) (.L 0x239e8808ad))) (.N (.N (.L 0x1807304434254c) (.L 0x1869399c85bc61)) (.N (.L 0x23e09115ae) (.L 0x102a191e84ad81)))) (.N (.N (.N (.L 0x182938c8d331c1) (.L 0x1010010e5489ae)) (.N (.L 0x182b38c8e32141) (.L 0x1c0b48c2e3214c))) (.N (.N (.L 0x182b519e742583) (.L 0x180c305e33a564)) (.N (.L 0x228456b9f0) (.L 0x229c22b5f0)))))))
private def fTab_12 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0xa53a12b60c81) (.L 0x100a0b8863a583)) (.L 0x90e26b9e5)) (.N (.L 0x180b505e431d23) (.L 0x608ae1b5f0))) (.N (.N (.L 0x182938da652d81) (.L 0x18102044d718a7)) (.N (.L 0x1e0c5a4e37190a) (.L 0x237a0a63a541)))) (.N (.N (.N (.N (.L 0x23234c852dc1) (.L 0x323cc74a96c)) (.L 0x218ec7404d)) (.N (.L 0x100302cae425f0) (.L 0x395c813c70))) (.N (.N (.L 0x1809400243a983) (.L 0x10af2990958c81)) (.N (.L 0x22df0115ae) (.L 0x1c0c3902d32550))))) (.N (.N (.N (.N (.N (.L 0x453212a5b064) (.L 0x1135f0595c4)) (.L 0x1135c62bce4)) (.N (.L 0x180a185e63a12b) (.L 0x239222b5f0))) (.N (.N (.L 0x89cf820ad) (.L 0x170cc742544)) (.N (.L 0x1fcf62d4939864) (.L 0x102a191e642d81)))) (.N (.N (.N (.L 0x1c0e4a00121d83) (.L 0x1006088684a984)) (.N (.L 0x180b505c431d23) (.L 0x10070886849206))) (.N (.N (.L 0x395cf80c4d) (.L 0x102b238c742981)) (.N (.L 0x218a8135cf) (.L 0x23240c742961)))))) (.N (.N (.N (.N (.N (.N (.L 0x98e21a12d) (.L 0x180a385e33256c)) (.L 0x241022b5cf)) (.N (.L 0x180c585c432543) (.L 0x180b505e331d0c))) (.N (.N (.L 0x182938c8d5b1c1) (.L 0x6679d095b061)) (.N (.L 0x1c0f4a00122d83) (.L 0x168cc923cec)))) (.N (.N (.N (.N (.L 0x182938da6431c1) (.L 0x180c38e064254b)) (.L 0x1e2b4a0e324141)) (.N (.L 0x1790c74ad83) (.L 0x102495b0011cf))) (.N (.N (.L 0x1809185c63a14b) (.L 0x1faf6292838c81)) (.N (.L 0x23718e84a961) (.L 0x100b0b8863a183))))) (.N (.N (.N (.N (.N (.L 0x180940c8d3296c) (.L 0x1003028ae7a130)) (.L 0x180940c8f31d4b)) (.N (.L 0x20dcf13525) (.L 0x180c505e33a564))) (.N (.N (.L 0x1809400243a963) (.L 0x102b191c642981)) (.N (.L 0x23238c84a961) (.L 0x395d0489af)))) (.N (.N (.N (.L 0x836a1c54802f) (.L 0x90e26b8b0)) (.N (.L 0x1807304434b08e) (.L 0x89cf1a4b0))) (.N (.N (.L 0x180b506063a12c) (.L 0x180c385a33212a)) (.N (.L 0x21d90135cf) (.L 0x180c505e331d2b)))))))
private def fTab_13 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0xa53254b60c81) (.L 0x180c585a331d04)) (.L 0x21d70135cf)) (.N (.L 0x1c0c58c2f31d2a) (.L 0x180b385e332184))) (.N (.N (.L 0x1fac5250730c81) (.L 0x180c585c331d04)) (.N (.L 0x80e78024389a5) (.L 0x182930c8f3a161)))) (.N (.N (.N (.N (.L 0x1c0e398221a12c) (.L 0x1003028af425d0)) (.L 0x22de22b5d0)) (.N (.L 0x100302caf8212e) (.L 0x2323cc84a961))) (.N (.N (.L 0x180c585e43a543) (.L 0x1e0f4a0600996c)) (.N (.L 0x103720a9005f0) (.L 0x180b485c442983))))) (.N (.N (.N (.N (.N (.L 0xa531d0a58c81) (.L 0x102a23cc742d81)) (.L 0x6531d2a5bc61)) (.N (.L 0x22dcf808ad) (.L 0x180c305e33a544))) (.N (.N (.L 0x1807304434254b) (.L 0x6531d095b861)) (.N (.L 0x42415ae7c004) (.L 0x182938de653201)))) (.N (.N (.N (.L 0x1fae62d4940c81) (.L 0x110d24814c7)) (.N (.L 0xa9cf815a3) (.L 0x3240c53a54b))) (.N (.N (.L 0x180c405e431d23) (.L 0x315ae189f0)) (.N (.L 0x180730c8f4254b) (.L 0x90ea60e08)))))) (.N (.N (.N (.N (.N (.N (.L 0x1006088684a964) (.L 0x180c385e332164)) (.L 0x180c585e331d24)) (.N (.L 0xa531d0a60c81) (.L 0x100c0bc663a12a))) (.N (.N (.L 0x1807304434a96c) (.L 0x180a485e43a183)) (.N (.L 0x182938c8e5b1e1) (.L 0x2379d0952d81)))) (.N (.N (.N (.N (.L 0x1fac5a92838c81) (.L 0x508684b9f0)) (.L 0x10050106f809ae)) (.N (.L 0x100302ca84ba0f) (.L 0x110d0952e06))) (.N (.N (.L 0x18073044342564) (.L 0x10070892c710cf)) (.N (.L 0x100c191c74254b) (.L 0x1c2b41c6481941))))) (.N (.N (.N (.N (.N (.L 0x1009004863a983) (.L 0x180a485c43a183)) (.L 0x9c4d740af)) (.N (.L 0x20dcf80909) (.L 0x182b50c8f32181))) (.N (.N (.L 0xa53a12a58c81) (.L 0x90e3715e9)) (.N (.L 0x180c586043a123) (.L 0x180c50de63a12b)))) (.N (.N (.N (.L 0x100e08868214c7) (.L 0x182a48c9032161)) (.N (.L 0x23718a742581) (.L 0x180b505e442583))) (.N (.N (.L 0x180c485c432143) (.L 0x1009004863a963)) (.N (.L 0x315f1189ae) (.L 0x323cc74254b)))))))
private def fTab_14 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x110d0952d84) (.L 0x180c585a331d2a)) (.L 0x218ec789ae)) (.N (.L 0x10080048752d83) (.L 0x180b5060332184))) (.N (.N (.L 0x1c0e4a00121d63) (.L 0x180c585c331d09)) (.N (.L 0x90ec1b90f) (.L 0x237a0a63a581)))) (.N (.N (.N (.N (.L 0x1009004ec68d0e) (.L 0x323cc74296c)) (.L 0x180c385c332544)) (.N (.L 0x1810c742983) (.L 0x185425f01802e))) (.N (.N (.L 0x180c585e431d23) (.L 0x10e94394b79c61)) (.N (.L 0x23238c742961) (.L 0x218ed8244f))))) (.N (.N (.N (.N (.N (.L 0x90c71b509) (.L 0x180c385e332544)) (.L 0x110d2a591e6)) (.N (.L 0x100c0bc863a563) (.L 0x180a305e33a124))) (.N (.N (.L 0x89cf80d25) (.L 0x180c385a33212b)) (.N (.L 0x21c65809ae) (.L 0x90ec6a12f)))) (.N (.N (.N (.L 0x1fce62d4839864) (.L 0x1c0b48c2f31d0a)) (.N (.L 0x180b505c431d03) (.L 0x1253a12b19201))) (.N (.N (.L 0x90ea1c109) (.L 0x9c4d7c0ae)) (.N (.L 0x1e0c49cc323d4b) (.L 0x218ea12130)))))) (.N (.N (.N (.N (.N (.N (.L 0x236a8a63a121) (.L 0x100c0b4663a12a)) (.L 0x1135cf31604)) (.N (.L 0x1c0a48c2f31d0c) (.L 0x180b505e332124))) (.N (.N (.L 0x90ec1b509) (.L 0x1810c742d83)) (.N (.L 0x1faf5250730c81) (.L 0x180c30de74254b)))) (.N (.N (.N (.N (.L 0x180e384434256c) (.L 0x1003028b0425cf)) (.L 0x1c2941c6482961)) (.N (.L 0x58a03425cf) (.L 0x10070b46642544))) (.N (.N (.L 0x1c0c48c2e31d0b) (.L 0x1fcf62d4839864)) (.N (.L 0x100c191c63a12a) (.L 0x180a385e33212c))))) (.N (.N (.N (.N (.N (.L 0x182b38c8d32141) (.L 0x180a48c8f31d6c)) (.L 0x180c385c332564)) (.N (.L 0x100b191a63a12a) (.L 0x6531d095bc61))) (.N (.N (.L 0x239f0488ad) (.L 0x180b491c64298f)) (.N (.L 0x395f0409ae) (.L 0x23798e852d81)))) (.N (.N (.N (.L 0x1c0e4a00131d6c) (.L 0x1c0c524648190b)) (.N (.L 0x180730c8e4254b) (.L 0x3240c74254b))) (.N (.N (.L 0xb1cf815a3) (.L 0x23a09115af)) (.N (.L 0x102435d0010c7) (.L 0x1c0b50c2e31d2c)))))))
private def fTab_15 : FTree := (.N (.N (.N (.N (.N (.N (.N (.L 0x10060886952d84) (.L 0x180c585a33a544)) (.L 0x180c585e331d2a)) (.N (.L 0x180c585c63a12a) (.L 0x21c65135f0))) (.N (.N (.L 0x1fae6292730c81) (.L 0x180c585c33a544)) (.N (.L 0x180938dc652d8f) (.L 0x182c30de742961)))) (.N (.N (.N (.N (.L 0x180938da652d8e) (.L 0x509e3425d0)) (.L 0x21c70289ae)) (.N (.L 0x180a405e431d23) (.L 0x395c8135f0))) (.N (.N (.L 0x180c485c431d03) (.L 0x1faf6250730c81)) (.N (.L 0x315cf8244d) (.L 0x100c0bc674254b))))) (.N (.N (.N (.N (.N (.L 0xa531d4b60c81) (.L 0x100610d0952d84)) (.L 0x100710d0952d84)) (.N (.L 0x110d2c234c7) (.L 0x180ce84a964))) (.N (.N (.L 0xa531d0958c81) (.L 0x1c0b524647190c)) (.N (.L 0x1faf5a90730c81) (.L 0x1fb062d2838c81)))) (.N (.N (.N (.L 0x232358e29d21) (.L 0x1c0c3902e32550)) (.N (.L 0x1807304434248e) (.L 0x182a38c9032181))) (.N (.N (.L 0x608684b9f0) (.L 0x218ec6c04f)) (.N (.L 0x30531de4089ae) (.L 0x102a1920642561)))))) (.N (.N (.N (.N (.N (.N (.L 0x90c71212d) (.L 0x100c0bc6742564)) (.L 0x21de5489ae)) (.N (.L 0x180c185c63a12a) (.L 0x110d4b238c7))) (.N (.N (.L 0x23234c84a961) (.L 0x1790c742d83)) (.N (.L 0x1fcf5a92839864) (.L 0x90ea60de8)))) (.N (.N (.N (.L 0x1fae5a92830c81) (.L 0x110d4b240c7)) (.N (.L 0x1810c74a983) (.L 0x315cf82043))) (.N (.N (.L 0x180b405e43a583) (.L 0x667212a5b061)) (.N (.L 0x1008010c752d83) (.L 0x1710e81c12b))))) (.N (.N (.N (.N (.N (.L 0x102c191a642961) (.L 0x1c0a48c2e31d0c)) (.L 0x315cf189b0)) (.N (.L 0x1807308684a96c) (.L 0x315ae78e02))) (.N (.N (.L 0xa531d2a60c81) (.L 0x1c0f398221a164)) (.N (.L 0x102495ae011f0) (.L 0x180c385a34254b)))) (.N (.N (.N (.L 0x182938da642dc1) (.L 0x21ca8135d0)) (.N (.L 0x90eb60dc8) (.L 0x90c71212f))) (.N (.N (.L 0x1c0c48c2e3a14b) (.L 0x1004130b031daf)) (.N (.L 0x20c4d73e11) (.L 0x180c305e33a12b)))))))
private def fTab : FTree := (.N (.N (.N (.N fTab_0 fTab_1) (.N fTab_2 fTab_3)) (.N (.N fTab_4 fTab_5) (.N fTab_6 fTab_7))) (.N (.N (.N fTab_8 fTab_9) (.N fTab_10 fTab_11)) (.N (.N fTab_12 fTab_13) (.N fTab_14 fTab_15))))

private def liveSeeds : ℕ → List (List ℕ)
  | 0 => [[1,1,4,4,5,5,5]]
  | _ => []

private abbrev Vr0 := verify fTab false (liveSeeds 0)
private def rw0 : Rows := seedRowsMissed [1,1,4,4,5,5,5]
private def sc0 : Cert := .A 13 [14,15,16,17,7,18,19,20,21,22,23] []
private theorem st0 : Vr0 11 (extend rw0 13 7176) 14 sc0 = true := by decide +kernel
private def sc1 : Cert := .A 13 [7,24,25,14,26,27,28,29,30,31,32,33,34] [.M 0x7d2a68c80]
private theorem st1 : Vr0 11 (extend rw0 13 3336) 14 sc1 = true := by decide +kernel
private def sc2 : Cert := .A 13 [7,35,14,36,37,31,38] [.M 0x7cae20c41]
private theorem st2 : Vr0 11 (extend rw0 13 7432) 14 sc2 = true := by decide +kernel
private def sc3 : Cert := .A 13 [7,35,14,39,40] [.M 0x7cae20c41]
private theorem st3 : Vr0 11 (extend rw0 13 7944) 14 sc3 = true := by decide +kernel
private def sc4 : Cert := .A 13 [14,1,41,7,42,43,44,45,46,47,48,32,49,50] [.M 0x7d0668c80]
private theorem st4 : Vr0 11 (extend rw0 13 3144) 14 sc4 = true := by decide +kernel
private def sc5 : Cert := .A 13 [14,1,7,48,37,46,51] [.M 0x7c466b880]
private theorem st5 : Vr0 11 (extend rw0 13 7240) 14 sc5 = true := by decide +kernel
private def sc6 : Cert := .A 13 [14,52,53,54,55,43,56,57,58,45,26,59,32,60,61] [.M 0x7dc418820,.M 0x7d2668c80,.M 0x7c466b880,.M 0x7d2668c80]
private theorem st6 : Vr0 11 (extend rw0 13 1352) 14 sc6 = true := by decide +kernel
private def sc7 : Cert := .A 13 [14,62,7,63,26,64,53] [.A 13 [14,62,65,66,67,68,69] [],.M 0xa418820,.M 0x7c466b880]
private theorem st7 : Vr0 11 (extend rw0 13 3400) 14 sc7 = true := by decide +kernel
private def sc8 : Cert := .A 13 [14,62,7,29] [.A 4 [0,70,71,11,72,73,74,75,76,77,78,79,80,47,81,82,83,3,84,85,86,87,88,89,8,10,90,12,91,13,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112] [.M 0x7dc418820,.M 0x7dc418820,.M 0x7dc418820,.M 0x7d2668c80,.M 0x7dc418820,.M 0x7dc418820,.M 0x7dc418820,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7c2d33c83,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7caf20c41,.M 0x7d2668c80,.M 0x7caf20c41,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7caf20c41,.A 4 [113,114,62,115,116,117,118,119,120,71,73,68,14,84,8,91,121,122,123,92,93,94,95,96,97,124,78,98,99,102,104,105,106,107,108,109,125] [.M 0x7dc418820,.M 0x7dc418820,.M 0x7dc418820],.M 0x7caf20c41,.A 4 [113,114,62,116,126,127,128,129,130,131,81,132,133,134,135,136,26,84,137,73,138,83,8,139,14,90,91,121,92,140,93,94,95,96,97,78,98,99,141,142,143,144,145,146,117,100,102,104,105,106,107,108,109,71,147,148,149] [.M 0x7dc418820]],.M 0xa418820,.M 0x7c466b880]
private theorem st8 : Vr0 11 (extend rw0 13 7496) 14 sc8 = true := by decide +kernel
private def sc9 : Cert := .A 13 [14,26,7,150,151,52] [.M 0x7c466b880]
private theorem st9 : Vr0 11 (extend rw0 13 3912) 14 sc9 = true := by decide +kernel
private def rw1 : Rows := extend rw0 13 8008
private def sc11 : Cert := .A 4 [0,1,152,6,14,153,154,155,156,47,157,8,158,10,12,91,13,159,160] [.M 0x7cca79062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cca79062,.M 0x7cca79062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [0,1,152,6,14,153,154,155,156,47,157,8,158,10,12,91,13,159,160] [.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,162,163,164,165] [],.M 0x7cb020c41,.A 6 [161,166,167,168,165] [],.M 0x7cb020c41,.A 6 [161,169,165,170,6,68,26] [.M 0x7ca41c420]],.M 0x7caf20c41,.A 4 [0,43,152,153,26,14,171,6,172,37,173,35,174,175,18,176,177,178,41,179,8,158,139,180,154,156,181,10,90,12,91,13,159,160,182] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cca81062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,166,167,168,165] [],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,165,169,170,183,68,175,26,6] [.M 0x7ca41c420],.A 6 [161,165,169,184,185,183] [],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,166,167,168,165] [],.A 6 [161,166,167,168,165] [],.M 0x7cb020c41,.A 6 [161,165,183,186,3,0,178] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 6 [161,165,183,186,187,26,188,153] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420]],.M 0x7caf20c41,.A 4 [52,153,189,1,68,14,155,172,190,191,6,192,47,193,8,158,194,195,154,196,156,197,198,10,12,91,13,159,160,199,200,201,202,203] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,169,165,170,6,68,26] [.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [161,165,183,186,188,52,153] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [161,165,183,186,187,26,188,153] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 4 [161,1,35,178,191,172,199,204,196,68,14,47,200,193,177,41,158,194,52,154,91,159,202] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.A 4 [161,52,1,6,158,191,199,194,153,14,35,200,193,68,154,47,91,159,202] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41]]]
set_option maxHeartbeats 16000000 in
private theorem st11 : Vr0 10 (extend rw1 14 7378) 15 sc11 = true := by decide +kernel
private def sc12 : Cert := .A 4 [0,43,152,153,26,14,171,6,172,37,173,35,205,175,18,206,177,178,41,179,8,158,139,180,154,156,181,10,90,12,91,13,159,160,207] [.M 0x7cca79062,.M 0x7cc979062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cca79062,.M 0x7cca79062,.M 0x7cca79062,.M 0x7cc979062,.M 0x7cc979062,.M 0x7cc979062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [0,43,152,153,26,14,171,6,172,37,173,35,205,175,18,206,177,178,41,179,8,158,139,180,154,156,181,10,90,12,91,13,159,160,207] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cca81062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,166,167,168,165] [],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,165,169,170,183,68,175,26,6] [.M 0x7ca41c420],.A 6 [161,165,169,208,209,183] [],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,166,167,168,165] [],.A 6 [161,166,167,168,165] [],.M 0x7cb020c41,.A 6 [161,165,183,186,3,0,178] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 6 [161,165,183,186,187,26,188,153] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420]],.M 0x7caf20c41,.M 0x7caf20c41,.A 3 [26,1,6,210,7,211,212,213,188,214,215,216,3,5,52,37,217,178,4,0,11,218,157,219,43,220,8,9,221,139,222,2,198,10,90,12,91,13,159,223] [.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7d2a80c80,.A 16 [7,224,14,225,26,171,160] [],.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.A 16 [14,226,227,26,160] [],.M 0x7d703bc83,.M 0x7d903b883,.A 6 [228,227,229,230,214,30,18,157,219,9] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.A 16 [224,14,231,26,232,160] [],.M 0x7d7033c83,.M 0x7d9033883,.A 3 [232,229,230,26,52,224,175,188,192] [.M 0x7d0a88c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d7033c83,.M 0x7d9033883,.A 7 [227,229,230,35,26,157,213,219,57,45,9,196] [.M 0x7d0788c80,.M 0x7d0788c80,.M 0x7d0788c80,.M 0x7d0788c80,.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d9033883,.M 0x7d7033c83,.M 0x7d9033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 6 [228,232,229,230,24,18,68,3] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 6 [228,227,229,230,214,30,18,157,219,9] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7cb0191c1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 3 [232,229,230,26,52,224,175,188,192] [.M 0x7d0a88c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7cb0191c1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7cb0191c1,.M 0x7cb0191c1],.A 4 [0,43,152,153,26,14,171,6,172,37,173,35,205,233,175,18,206,234,177,178,41,179,8,158,139,180,154,156,181,10,90,12,91,13,159,160,207,235] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cca81062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,165,169,236,237,183] [],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,165,169,170,187,26,188,180] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 6 [161,165,169,238,239,240] [],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,165,183,186,187,26,188,153] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 6 [161,165,183,241,242,240] [],.M 0x7cb020c41,.A 4 [161,0,35,175,177,180,205,233,243,11,43,41,6,14,158,154,91,159,207,235,244,245,246] [.M 0x7cc889062,.M 0x7cca89062,.M 0x7cc989062,.M 0x7cc989062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.A 6 [161,165,240,247,188,52,3,47] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1]],.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [26,6,171,47,52,172,189,14,68,175,0,37,11,248,3,35,249,187,188,152,18,250,193,177,41,179,8,158,194,195,139,154,156,198,181,10,90,12,91,13,159,160,207,251,205,206,252] [.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ccb81062,.M 0x7cca81062,.M 0x7cca81062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7ce981062,.M 0x7ce981062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,166,167,168,165] [],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,165,183,186,187,26,188,153] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [161,165,183,186,187,26,188,153] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 6 [161,165,183,186,187,26,188,153] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,166,167,168,165] [],.M 0x7cb020c41,.A 6 [161,166,167,168,165] [],.A 6 [161,166,167,168,165] [],.M 0x7cb020c41,.A 6 [161,165,183,186,187,26,188,153] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 6 [161,165,183,186,187,26,188,153] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 6 [161,165,183,186,187,26,188,153] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420]],.A 4 [0,43,152,153,26,14,171,6,172,37,173,35,205,175,18,206,177,178,41,179,8,158,139,180,154,156,181,10,90,12,91,13,159,160,207] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cca81062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,166,167,168,165] [],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,165,183,186,187,26,188,153] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 6 [161,165,183,238,239,240] [],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,166,167,168,165] [],.A 6 [161,166,167,168,165] [],.M 0x7cb020c41,.A 6 [161,165,183,186,3,0,178] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 6 [161,165,183,186,240,6,191,26,153] [.M 0x7ca41c420]],.M 0x7caf20c41,.A 3 [0,62,253,7,178,4,215,213,3,254,214,255,256,37,257,26,11,258,219,220,8,139,222,2,47,10,90,12,91,13,159,259] [.M 0x7d2a80c80,.A 16 [7,224,14,225,26,171,160] [],.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d703bc83,.M 0x7d903b883,.A 9 [230,228,227,26,62,177,180,260,261,43,158] [.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d7033c83,.M 0x7d9033883,.A 3 [232,230,0,26,224,253,178,3,262,263,264] [.M 0x7d2a88c80,.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d5033c83,.M 0x7d9033883,.M 0x7d7033c83,.M 0x7d9033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 6 [228,232,230,24,18,3,178,265,264] [.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7cb0191c1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7cb0191c1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7cb0191c1],.A 3 [52,62,175,210,7,266,217,213,188,214,196,4,255,267,0,173,258,6,57,16,254,268,157,219,220,8,9,221,269,195,139,222,2,198,10,90,12,91,13,159,205] [.M 0x7d0a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.A 16 [7,224,14,225,26,171,160] [],.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.A 16 [14,226,227,26,160] [],.M 0x7d703bc83,.M 0x7d903b883,.A 6 [228,227,230,270,214,30,18,9,269,2] [.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.A 16 [224,14,231,26,232,160] [],.M 0x7d7033c83,.M 0x7d9033883,.A 3 [232,230,270,52,0,224,191,3,263] [.M 0x7d2a88c80,.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d7033c83,.M 0x7d9033883,.A 7 [227,230,270,35,26,9,57,269,196,45,2,11] [.M 0x7d0788c80,.M 0x7d2788c80,.M 0x7d2788c80,.M 0x7d2788c80,.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d9033883,.M 0x7d7033c83,.M 0x7d9033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 6 [228,232,230,270,24,18,6,173] [.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 6 [228,227,230,270,214,30,18,9,269,2] [.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7cb0191c1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 3 [232,230,270,52,0,224,191,3,263] [.M 0x7d2a88c80,.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7cb0191c1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7cb0191c1,.M 0x7cb0191c1]]
set_option maxHeartbeats 16000000 in
private theorem st12 : Vr0 10 (extend rw1 14 3538) 15 sc12 = true := by decide +kernel
private def sc13 : Cert := .A 4 [52,153,189,1,68,14,155,172,271,191,6,192,47,193,8,158,194,195,154,196,156,197,198,10,12,91,13,159,160,272,273,274,275,276] [.M 0x7cc879062,.M 0x7cc879062,.M 0x7cca79062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [52,153,189,1,68,14,155,172,271,191,6,192,47,193,8,158,194,195,154,196,156,197,198,10,12,91,13,159,160,272,273,274,275,276] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,169,165,170,6,68,26] [.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [161,165,183,186,188,52,153] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [161,165,183,186,187,26,188,153] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 4 [161,1,35,178,191,172,272,204,196,68,14,47,273,193,177,41,158,194,52,154,91,159,275] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.A 4 [161,52,1,6,158,191,272,194,153,14,35,273,193,68,154,47,91,159,275] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41]],.M 0x7caf20c41,.A 3 [52,62,277,7,278,153,279,57,3,254,214,280,281,16,282,0,11,5,8,9,221,269,191,2,198,10,90,12,91,13,159,272] [.M 0x7d2a80c80,.A 16 [7,224,14,225,26,171,160] [],.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d503bc83,.M 0x7d903b883,.A 9 [230,228,227,0,62,158,283,284,285,193,180] [.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d5033c83,.M 0x7d9033883,.A 3 [232,230,52,0,224,277,191,3,286,263,276] [.M 0x7d2a88c80,.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d9033883,.M 0x7d5033c83,.M 0x7d7033883,.M 0x7d9033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 6 [228,232,230,24,18,188,153,274,276] [.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7ca41c020,.M 0x7cb0191c1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7ca41c020,.M 0x7cb0191c1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.M 0x7cb0191c1],.M 0x7caf20c41,.A 3 [52,62,175,210,7,287,288,213,188,214,196,4,289,290,0,173,258,6,57,16,254,286,157,219,220,8,9,221,269,195,139,222,2,198,10,90,12,91,13,159,174] [.M 0x7d0a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.A 16 [7,224,14,225,26,171,160] [],.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.A 16 [14,226,227,26,160] [],.M 0x7d703b883,.M 0x7d903b883,.A 6 [228,227,230,270,214,30,18,9,269,2] [.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.A 16 [224,14,231,26,232,160] [],.M 0x7d7033883,.M 0x7d9033883,.A 3 [232,230,270,52,0,224,191,3,263] [.M 0x7d2a88c80,.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d7033883,.M 0x7d9033883,.A 7 [227,230,270,35,26,9,57,269,196,45,2,11] [.M 0x7d0788c80,.M 0x7d2788c80,.M 0x7d2788c80,.M 0x7d2788c80,.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d7033883,.M 0x7d7033883,.M 0x7d9033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 6 [228,232,230,270,24,18,6,173] [.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 6 [228,227,230,270,214,30,18,9,269,2] [.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7cb0191c1,.M 0x7cb0191c1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 3 [232,230,270,52,0,224,191,3,263] [.M 0x7d2a88c80,.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7cb0191c1,.M 0x7cb0191c1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.M 0x7cb0191c1,.M 0x7cb0191c1],.M 0x7caf20c41,.A 3 [1,26,210,7,6,289,291,213,188,4,214,292,153,258,293,11,5,280,220,178,8,9,269,139,2,196,198,10,12,91,13,159,294] [.M 0x7d2a80c80,.A 16 [7,224,14,225,26,171,160] [],.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d503bc83,.M 0x7d703b883,.M 0x7d903b883,.A 12 [270,228,227,26,52,178,272,193,295,68,177] [.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d5033c83,.M 0x7d7033883,.M 0x7d9033883,.A 3 [232,270,1,52,210,224,6,278,173,192,156] [.M 0x7d2a88c80,.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d9133883,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d7033883,.M 0x7d9033883,.M 0x7d5033c83,.M 0x7d7033883,.M 0x7d7033883,.M 0x7d9033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 6 [228,232,270,24,18,173,6,195,156] [.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d9133883,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7ca41c020,.M 0x7cb0191c1,.M 0x7cb0191c1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7ca41c020,.M 0x7cb0191c1,.M 0x7cb0191c1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.M 0x7cb0191c1,.M 0x7cb0191c1],.A 4 [52,153,189,1,68,14,155,172,271,191,6,192,47,193,8,158,194,195,154,196,156,197,198,10,12,91,13,159,160,272,273,274,275,276] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [161,52,1,6,158,191,272,194,153,14,35,273,193,68,154,47,91,159,275] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7cb020c41,.A 4 [161,52,35,6,158,283,271,296,11,68,194,180,14,193,297,154,91,159,284,272,273,298,275] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cca89062,.M 0x7cc989062,.M 0x7cc989062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7cb020c41,.A 6 [161,165,240,247,188,52,3,47] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7cb020c41,.A 6 [161,165,240,247,173,1,6] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1],.A 6 [161,299,165,300,153,26,47] [.M 0x7ca41c420]]]
set_option maxHeartbeats 16000000 in
private theorem st13 : Vr0 10 (extend rw1 14 2002) 15 sc13 = true := by decide +kernel
private def sc10 : Cert := .A 4 [0,1,152,6,14,153,154,155,156,47,157,8,158,10,12,91,13,159,160] [.M 0x7cca71062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7cca71062,.M 0x7cca71062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,sc11,.M 0x7cae20c41,sc12,.M 0x7cae20c41,sc13]
set_option maxHeartbeats 16000000 in
private theorem st10 : Vr0 11 rw1 14 sc10 = true := by
  refine verify_ask_split (surv := [7184,3344,7440,7952,3216,7312,1424,3472,7568,3984,8080,3152,7248,1360,3408,7504,3920,8016,7376,3536,7632,2000,4048,7442,3858,7954,7314,3474,7570,1938,3986,7250,3410,7506,1874,3922,3282,7378,1490,3538,978,2002]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : Vr0 10 (extend rw1 14 7184) 15 (.M 0x7cca71062) = true),(by decide +kernel : Vr0 10 (extend rw1 14 3344) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw1 14 7440) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw1 14 7952) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw1 14 3216) 15 (.M 0x7cca71062) = true),(by decide +kernel : Vr0 10 (extend rw1 14 7312) 15 (.M 0x7cca71062) = true),(by decide +kernel : Vr0 10 (extend rw1 14 1424) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw1 14 3472) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw1 14 7568) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw1 14 3984) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw1 14 8080) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw1 14 3152) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw1 14 7248) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw1 14 1360) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw1 14 3408) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw1 14 7504) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw1 14 3920) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw1 14 8016) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw1 14 7376) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw1 14 3536) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw1 14 7632) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw1 14 2000) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw1 14 4048) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw1 14 7442) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw1 14 3858) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw1 14 7954) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw1 14 7314) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw1 14 3474) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw1 14 7570) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw1 14 1938) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw1 14 3986) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw1 14 7250) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw1 14 3410) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw1 14 7506) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw1 14 1874) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw1 14 3922) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw1 14 3282) 15 (.M 0x7cae20c41) = true),st11,(by decide +kernel : Vr0 10 (extend rw1 14 1490) 15 (.M 0x7cae20c41) = true),st12,(by decide +kernel : Vr0 10 (extend rw1 14 978) 15 (.M 0x7cae20c41) = true),st13⟩
private def sc14 : Cert := .A 13 [14,43,7,301,302] [.M 0x7c466b880]
private theorem st14 : Vr0 11 (extend rw0 13 7368) 14 sc14 = true := by decide +kernel
private def sc15 : Cert := .A 13 [14,62,7,29,303,32] [.M 0x7c466b880]
private theorem st15 : Vr0 11 (extend rw0 13 3528) 14 sc15 = true := by decide +kernel
private def sc16 : Cert := .A 4 [0,24,152,14,6,16,156,155,153,8,158,10,90,12,13,304,305] [.M 0x7cca71062,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7cc871062,.M 0x7cc871062,.M 0x7d2668c80,.M 0x7cea71062,.M 0x7cea71062,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7c2d33883,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7cae20c41,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7cae20c41,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7cae20c41,.A 4 [0,24,152,14,6,16,156,155,153,8,158,10,90,12,13,304,305] [.M 0x7cca79062,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7cc879062,.M 0x7cc879062,.M 0x7d2668c80,.M 0x7cea79062,.M 0x7cea79062,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7c2d33c83,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7caf20c41,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7caf20c41,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7caf20c41,.A 4 [306,307,308,1,47,8,14,12] [.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80],.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7caf20c41,.A 4 [306,307,26,43,180,16,8,139,14,90,12,305] [.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80],.M 0x7d2668c80,.M 0x7d2668c80],.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7cae20c41,.A 4 [0,24,152,175,14,16,171,309,6,156,173,47,206,42,179,8,158,139,181,10,90,12,13,304,305,207] [.M 0x7cca79062,.M 0x7d2668c80,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7d2668c80,.M 0x7cea79062,.M 0x7cea79062,.M 0x7cea79062,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7c2d33c83,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7caf20c41,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7caf20c41,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [306,307,26,43,180,16,8,139,14,90,12,305] [.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80],.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [306,307,16,24,43,283,8,139,180,198,14,90,12,305] [.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80],.A 4 [306,307,26,43,180,16,8,139,14,90,12,305] [.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80],.M 0x7d2668c80,.M 0x7d2668c80,.M 0x7d2668c80],.M 0x7d2668c80,.M 0x7d2668c80]
set_option maxHeartbeats 16000000 in
private theorem st16 : Vr0 11 (extend rw0 13 7624) 14 sc16 = true := by decide +kernel
private def sc17 : Cert := .A 13 [14,26,310,311] [.M 0x7c466b880]
private theorem st17 : Vr0 11 (extend rw0 13 1992) 14 sc17 = true := by decide +kernel
private def rw2 : Rows := extend rw0 13 4040
private def sc19 : Cert := .A 4 [0,173,152,14,24,177,175,171,179,6,47,42,8,158,139,156,181,10,12,13,312,313] [.M 0x7cca79062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cea79062,.M 0x7cea79062,.M 0x7cea79062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [0,173,152,14,24,177,175,171,179,6,47,42,8,158,139,156,181,10,12,13,312,313] [.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [314,315,14] [],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,166,167,316,317,169,318,90] [.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.A 6 [161,169,317,316,170,213] [.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083],.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [24,68,319,0,43,14,171,153,172,320,26,283,189,3,173,152,250,193,177,179,8,158,321,195,139,156,198,181,10,90,12,13,312,313,252] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ceb81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,166,167,316,317,169,322,90] [.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,317,316,169,170,183,213] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [161,317,316,169,323,324,183] [],.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.A 10 [161,166,162,317,325,316,321,326,139,90] [.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [161,166,167,316,317,323,139,198,90] [.M 0x7ca41c420,.M 0x7cb1191e1],.M 0x7d8d34083,.M 0x7cb020c41,.A 10 [161,183,186,317,316,6,321,326,180,10] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7d8d34083],.M 0x7d8d33c83,.M 0x7caf20c41,.A 4 [0,173,152,14,24,177,175,171,259,179,6,47,265,42,8,158,139,156,181,10,12,13,312,313,264] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,169,317,316,170,213] [.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 10 [161,183,186,317,316,6,321,327,180,10] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.A 6 [161,317,316,219,220,213,139,10,13] [.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d5133c83,.M 0x7d7133c83,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191e1],.M 0x7d8d34083],.M 0x7d8d33c83]
set_option maxHeartbeats 16000000 in
private theorem st19 : Vr0 10 (extend rw2 14 7378) 15 sc19 = true := by decide +kernel
private def sc20 : Cert := .A 4 [24,68,319,0,43,14,171,153,172,328,26,283,189,3,173,152,329,193,177,179,8,158,321,195,139,156,198,181,10,90,12,13,312,313,330] [.M 0x7cca79062,.M 0x7cc979062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7ceb79062,.M 0x7cea79062,.M 0x7cea79062,.M 0x7cea79062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [24,68,319,0,43,14,171,153,172,328,26,283,189,3,173,152,329,193,177,179,8,158,321,195,139,156,198,181,10,90,12,13,312,313,330] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ceb81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,166,167,316,317,169,331,90] [.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,317,316,169,170,183,213] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [161,317,316,169,332,333,183] [],.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.A 10 [161,166,162,317,325,316,321,334,139,90] [.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [161,166,167,316,317,332,139,198,90] [.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7d8d34083,.M 0x7cb020c41,.A 10 [161,183,186,317,316,6,321,334,180,10] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7d8d34083],.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [24,68,319,0,43,14,171,153,172,328,26,283,189,3,173,335,152,329,336,193,177,179,8,158,321,195,139,156,198,181,10,90,12,13,312,313,330,337] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ceb81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,317,316,169,170,183,213] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 11 [161,169,170,317,316,6,338,339,283,90] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 10 [161,169,170,317,334,316,6,297,180,90] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.A 11 [161,183,186,317,339,316,6,283,59,10] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 10 [161,183,186,317,316,6,321,334,180,10] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.A 6 [161,317,316,157,219,25,220,213,139,198,10,90,13] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d7133883,.M 0x7d5133c83,.M 0x7d7133883,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7d8d34083,.M 0x7d8d34083],.M 0x7caf20c41,.A 4 [24,68,319,0,43,14,171,153,172,328,340,26,283,189,3,173,152,329,341,193,177,179,8,158,195,139,156,198,181,10,90,12,13,312,313,330,223] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ceb81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,317,316,169,342,343,183] [],.M 0x7cb020c41,.M 0x7cb020c41,.A 10 [161,169,170,317,334,316,6,297,180,90] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [161,317,316,169,344,345,299] [],.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.A 10 [161,183,186,317,346,316,6,180,338,10] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [161,317,316,183,347,348,299] [],.M 0x7d8d34083,.M 0x7cb020c41,.A 10 [161,299,300,317,14,316,6,52,139] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7d8d34083],.M 0x7d8d33c83,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [24,68,319,0,43,14,171,153,172,328,26,283,189,3,173,349,152,329,193,177,179,8,158,321,195,139,156,198,181,10,90,12,13,312,313,330] [.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ceb81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 10 [161,166,162,317,325,316,321,334,139,90] [.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 11 [161,183,186,317,350,316,6,283,59,10] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 10 [161,183,186,317,351,316,6,180,338,10] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [161,166,162,317,325,316,42,321,139,198,7] [.M 0x7cb1191c1],.M 0x7cb020c41,.A 8 [161,166,162,317,325,316,42,321,139,198,7] [.M 0x7cb1191c1],.M 0x7d8d34083,.M 0x7cb020c41,.A 8 [161,183,186,317,352,316,283,353,180,10] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7d8d34083],.M 0x7caf20c41,.A 4 [24,68,319,0,43,14,171,153,172,328,26,283,189,3,173,152,329,193,177,179,8,158,321,195,139,156,198,181,10,90,12,13,312,313,330] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ceb81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,166,167,316,317,342,139,198,90] [.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7cb020c41,.M 0x7cb020c41,.A 10 [161,183,186,317,316,6,321,334,180,10] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [161,317,316,183,344,345,299] [],.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [161,166,162,317,325,316,42,321,139,198,7] [.M 0x7cb1191c1],.M 0x7cb020c41,.A 6 [161,166,167,316,317,299,344,139] [.M 0x7cb1191c1],.M 0x7d8d34083,.M 0x7cb020c41,.A 6 [161,317,316,183,186,299,213] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7d8d34083],.M 0x7d8d33c83,.M 0x7caf20c41,.A 4 [24,68,319,0,43,14,171,153,172,328,26,283,189,3,173,259,152,329,265,193,177,179,8,158,321,195,139,156,198,181,10,90,12,13,312,313,330,264] [.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ceb81062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 10 [161,183,186,317,316,6,321,334,180,10] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,317,316,157,219,25,220,213,139,198,10,90,13] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d7133883,.M 0x7d5133c83,.M 0x7d7133883,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7cb020c41,.A 10 [161,299,300,317,14,316,6,52,139] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [161,183,186,317,354,316,283,353,180,10] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [161,317,316,183,186,299,213] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.A 8 [161,299,300,317,316,42,6,334,283,139] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7d8d34083,.M 0x7d8d34083],.M 0x7d8d33c83,.M 0x7d8d33c83]
set_option maxHeartbeats 16000000 in
private theorem st20 : Vr0 10 (extend rw2 14 5586) 15 sc20 = true := by decide +kernel
private def sc21 : Cert := .A 4 [0,173,152,14,24,177,175,171,355,179,6,47,356,42,8,158,139,156,181,10,12,13,312,313,357] [.M 0x7cc879062,.M 0x7cc879062,.M 0x7cea79062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7c2d33c83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [0,173,152,14,24,177,175,171,355,179,6,47,356,42,8,158,139,156,181,10,12,13,312,313,357] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,169,317,316,170,213] [.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 10 [161,183,186,317,316,6,321,327,180,10] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.A 6 [161,317,316,219,220,213,139,10,13] [.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d5133883,.M 0x7d7133883,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7d8d34083],.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [24,68,319,0,43,14,171,153,172,358,250,26,283,189,3,173,152,193,177,179,8,158,321,195,139,156,198,181,10,90,12,13,312,313,359,355,356,360,357] [.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ceb81062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 10 [161,183,186,317,316,6,321,326,180,10] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,317,316,157,219,25,220,213,139,198,10,90,13] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d5133883,.M 0x7d5133883,.M 0x7d7133883,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7cb020c41,.A 10 [161,299,300,317,14,316,6,52,139] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [161,183,186,317,361,316,283,353,180,10] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [161,317,316,183,186,299,213] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.A 8 [161,299,300,317,316,42,6,326,283,139] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7d8d34083,.M 0x7d8d34083],.M 0x7d8d33c83,.M 0x7caf20c41,.A 4 [0,173,152,14,24,177,175,171,355,179,6,47,356,42,8,158,139,156,181,10,12,13,312,313,357] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7c2d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,317,316,219,220,213,139,10,13] [.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d5133883,.M 0x7d7133883,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [161,299,300,317,316,42,6,327,283,139] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7d8d34083,.M 0x7cb020c41,.A 6 [161,362,317,316,363,213] [.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7d8d34083],.M 0x7d8d33c83]
set_option maxHeartbeats 16000000 in
private theorem st21 : Vr0 10 (extend rw2 14 5074) 15 sc21 = true := by decide +kernel
private def sc18 : Cert := .A 4 [0,173,152,14,24,177,175,171,179,6,47,42,8,158,139,156,181,10,12,13,312,313] [.M 0x7cca71062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7cea71062,.M 0x7cea71062,.M 0x7cea71062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7c2d33883,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,sc19,.M 0x7cae20c41,.M 0x7cae20c41,sc20,.M 0x7d8d33883,.M 0x7cae20c41,sc21,.M 0x7d8d33883]
set_option maxHeartbeats 16000000 in
private theorem st18 : Vr0 11 rw2 14 sc18 = true := by
  refine verify_ask_split (surv := [7184,5392,3344,7440,7952,5200,3152,7248,4432,1360,5456,3408,7504,5968,3920,8016,7376,5584,3536,7632,5072,2000,6096,4048,7442,5906,3858,7954,7250,5458,3410,7506,4946,1874,5970,3922,5330,3282,7378,4562,1490,5586,3538,978,5074,2002]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : Vr0 10 (extend rw2 14 7184) 15 (.M 0x7cca71062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 5392) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 3344) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 7440) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 7952) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 5200) 15 (.M 0x7cea71062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 3152) 15 (.M 0x7cea71062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 7248) 15 (.M 0x7cea71062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 4432) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 1360) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 5456) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 3408) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 7504) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 5968) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 3920) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 8016) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw2 14 7376) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw2 14 5584) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw2 14 3536) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw2 14 7632) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw2 14 5072) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw2 14 2000) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw2 14 6096) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw2 14 4048) 15 (.M 0x7c2d33883) = true),(by decide +kernel : Vr0 10 (extend rw2 14 7442) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw2 14 5906) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw2 14 3858) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw2 14 7954) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw2 14 7250) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw2 14 5458) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw2 14 3410) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw2 14 7506) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw2 14 4946) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw2 14 1874) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw2 14 5970) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw2 14 3922) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw2 14 5330) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw2 14 3282) 15 (.M 0x7cae20c41) = true),st19,(by decide +kernel : Vr0 10 (extend rw2 14 4562) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw2 14 1490) 15 (.M 0x7cae20c41) = true),st20,(by decide +kernel : Vr0 10 (extend rw2 14 3538) 15 (.M 0x7d8d33883) = true),(by decide +kernel : Vr0 10 (extend rw2 14 978) 15 (.M 0x7cae20c41) = true),st21,(by decide +kernel : Vr0 10 (extend rw2 14 2002) 15 (.M 0x7d8d33883) = true)⟩
private def rw3 : Rows := extend rw0 13 7946
private def sc23 : Cert := .A 14 [14,18,7,16,263,364,365,181,366,367,368] []
private theorem st23 : Vr0 10 (extend rw3 14 7176) 15 sc23 = true := by decide +kernel
private def sc24 : Cert := .A 14 [7,24,14,25,26,27,369,29,30,370,32,371,372] [.M 0x7d2a70c80]
private theorem st24 : Vr0 10 (extend rw3 14 3336) 15 sc24 = true := by decide +kernel
private def sc25 : Cert := .A 14 [7,35,14,36,37,370,373] [.M 0x7d2a73c80]
private theorem st25 : Vr0 10 (extend rw3 14 7432) 15 sc25 = true := by decide +kernel
private def sc26 : Cert := .A 14 [7,35,14,374,375] [.M 0x7caf20c41]
private theorem st26 : Vr0 10 (extend rw3 14 7944) 15 sc26 = true := by decide +kernel
private def sc27 : Cert := .A 14 [14,1,7,41,42,43,376,45,377,47,48,32,378,379] [.M 0x7d0670c80]
private theorem st27 : Vr0 10 (extend rw3 14 3144) 15 sc27 = true := by decide +kernel
private def sc28 : Cert := .A 14 [14,1,7,48,37,377,380] [.M 0x7c4673c80]
private theorem st28 : Vr0 10 (extend rw3 14 7240) 15 sc28 = true := by decide +kernel
private def sc29 : Cert := .A 14 [14,52,7,62,381,59,382,57,383,384,53,32,385,386,387] [.M 0x7de418820,.M 0x7d2670c80,.M 0x7c4673c80,.M 0x7d2670c80]
private theorem st29 : Vr0 10 (extend rw3 14 1352) 15 sc29 = true := by decide +kernel
private def sc30 : Cert := .A 14 [14,62,7,388,26,389,53] [.A 14 [14,62,390,391,392,393] [],.M 0xa418820,.M 0x7c4673c80]
private theorem st30 : Vr0 10 (extend rw3 14 3400) 15 sc30 = true := by decide +kernel
private def sc31 : Cert := .A 14 [14,62,7,29] [.A 9 [394,395,396,397,398,393,399,400,401,402,403,404,405,406,8,407,408,409,410,411,412,90,13,413,414,415,416,417,418,419,420,421,422] [.M 0x7de418820,.M 0x7de418820,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.A 10 [423,424,425,426,427,396,428,401,395,429,430,407,409,417,8,431,415,432,420,411] [],.M 0x7dec10c80],.M 0xa418820,.M 0x7c4673c80]
private theorem st31 : Vr0 10 (extend rw3 14 7496) 15 sc31 = true := by decide +kernel
private def sc32 : Cert := .A 14 [14,26,7,433,434,52] [.M 0x7c4673c80]
private theorem st32 : Vr0 10 (extend rw3 14 3912) 15 sc32 = true := by decide +kernel
private def sc33 : Cert := .A 4 [0,1,152,14,6,153,154,155,156,47,157,8,158,10,12,91,13,435,436] [.M 0x7cca79062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cca79062,.M 0x7cca79062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [0,1,152,14,6,153,154,155,156,47,157,8,158,10,12,91,13,435,436] [.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [437,0,438,14,439,35,68,435] [.M 0x7cca89062],.M 0x7cb020c41,.A 6 [438,440,441,442,26,192,175,171,6] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [438,442,441,52,188,192,443,171] [.M 0x7d0688c80,.M 0x7ca41c420]],.M 0x7caf20c41,.A 4 [0,35,175,152,14,180,11,171,172,174,43,6,173,18,444,176,177,42,41,179,8,158,139,154,156,10,90,12,91,13,435,436,182] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cca81062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [438,440,441,442,26,192,175,171,6] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [438,441,442,445,24,18,68,3] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420],.A 6 [438,441,442,445,26,446,192,6,171] [.M 0x7d0688c80],.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [447,438,440,26,52,14,175,191,171,297,435] [.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41],.A 6 [438,440,441,446,0,3,15,171] [.M 0x7d0688c80,.M 0x7d9133c83,.M 0x7d9133c83,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [438,441,445,24,18,3,178,448,449] [.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 6 [438,441,445,446,24,18,6,173] [.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420]],.M 0x7caf20c41,.A 4 [52,153,189,14,191,0,155,172,190,68,6,450,47,1,193,8,158,194,195,154,156,198,10,12,91,13,435,436,199,200,201,202,203] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [438,442,441,52,188,192,201,171] [.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [438,441,445,24,18,188,153,201,203] [.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [438,441,445,446,24,18,6,173] [.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [438,441,446,24,18,173,6,195,156] [.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d9133c83,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191e1],.A 6 [438,451,441,0,15,153,156,171,47] [.M 0x7d2688c80,.M 0x7ca41c420]]]
set_option maxHeartbeats 16000000 in
private theorem st33 : Vr0 10 (extend rw3 14 8008) 15 sc33 = true := by decide +kernel
private def sc34 : Cert := .A 14 [14,7,43,452,453] [.M 0x7c4673c80]
private theorem st34 : Vr0 10 (extend rw3 14 7368) 15 sc34 = true := by decide +kernel
private def sc35 : Cert := .A 14 [14,62,7,29,454,32] [.M 0x7c4673c80]
private theorem st35 : Vr0 10 (extend rw3 14 3528) 15 sc35 = true := by decide +kernel
private def sc36 : Cert := .A 4 [0,24,14,152,6,16,156,155,153,8,158,10,90,12,13,455,456] [.M 0x7cca79062,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7cc879062,.M 0x7cc879062,.M 0x7d2670c80,.M 0x7cea79062,.M 0x7cea79062,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7c2e33c83,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7caf20c41,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7caf20c41,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7caf20c41,.A 4 [0,24,14,152,6,16,156,155,153,8,158,10,90,12,13,455,456] [.M 0x7cca81062,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7cc881062,.M 0x7cc881062,.M 0x7d2670c80,.M 0x7cea81062,.M 0x7cea81062,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7c2e34083,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7cb020c41,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7cb020c41,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7cb020c41,.A 4 [438,457,0,437,14,458,459] [],.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7cb020c41,.A 12 [438,442,458,168,460,457,25,14,90] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d2670c80,.M 0x7d2670c80],.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7caf20c41,.A 4 [0,24,152,14,175,16,171,461,6,156,173,47,176,42,179,8,158,139,181,10,90,12,13,455,456,182] [.M 0x7cca81062,.M 0x7d2670c80,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7d2670c80,.M 0x7cea81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7c2e34083,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7cb020c41,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7cb020c41,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7cb020c41,.M 0x7cb020c41,.A 12 [438,442,458,168,462,457,25,14,90] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7cb020c41,.M 0x7cb020c41,.A 1 [438,463,457,227,37,8,139,198,14,90] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb119201,.M 0x7cb1191e1,.M 0x7cb1191e1],.A 8 [438,463,446,457,227,458,321,8,181,7] [.M 0x7d9133c83,.M 0x7d9133c83,.M 0x7ca41c420,.M 0x7cb1191e1],.M 0x7d2670c80,.M 0x7d2670c80,.M 0x7d2670c80],.M 0x7d2670c80,.M 0x7d2670c80]
set_option maxHeartbeats 16000000 in
private theorem st36 : Vr0 10 (extend rw3 14 7624) 15 sc36 = true := by decide +kernel
private def sc37 : Cert := .A 14 [14,464,26,465] [.M 0x7c4673c80]
private theorem st37 : Vr0 10 (extend rw3 14 1992) 15 sc37 = true := by decide +kernel
private def sc38 : Cert := .A 4 [0,24,14,153,152,155,177,187,179,6,47,42,8,158,139,156,10,12,13,466,467] [.M 0x7cca79062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cea79062,.M 0x7cea79062,.M 0x7cea79062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7c2e33c83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [0,24,14,153,152,155,177,187,179,6,47,42,8,158,139,156,10,12,13,466,467] [.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [437,438,52,14,68,171,26,466] [.M 0x7cca89062],.M 0x7cb020c41,.M 0x7cb020c41,.A 11 [438,442,227,468,447,469,157,68,14,470,9,6,321,221,57,90] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8e34083,.M 0x7cb020c41,.A 12 [438,442,227,445,471,177,219,43,213,14,32] [.M 0x7cc889062,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8e34083],.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [24,26,319,6,14,43,171,191,172,320,187,189,153,0,16,152,250,193,177,179,8,158,321,195,139,156,198,181,10,90,12,13,466,467,252] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ceb81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 11 [438,442,227,472,447,473,157,68,14,470,9,6,321,221,57,90] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 10 [438,445,442,227,466,474,219,177,158,9,180,196,14,471] [.M 0x7cc889062,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 12 [438,442,445,451,475,219,187,193,14,32,227] [.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7d8e34083,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [438,447,26,52,14,175,191,171,297,466] [.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41],.M 0x7cb020c41,.A 8 [438,451,227,42,447,297,68,220,476,326,6,321,139,2,181,11] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7d7133c83,.M 0x7d7133c83,.M 0x7d7133c83,.M 0x7d7133c83,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191e1,.M 0x7cb1191e1],.M 0x7d8e34083,.M 0x7cb020c41,.A 8 [438,451,445,227,42,193,220,297,158,283,2,11,7,477] [.M 0x7cc889062,.M 0x7d2688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8e34083,.M 0x7d8e34083],.M 0x7d8e33c83,.M 0x7caf20c41,.A 4 [0,24,14,153,152,155,177,187,259,179,6,47,265,42,8,158,139,156,10,12,13,466,467,264] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7c2e34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 12 [438,442,227,445,471,177,219,43,213,14,32] [.M 0x7cc889062,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [438,451,445,227,42,193,220,297,158,283,2,11,7,477] [.M 0x7cc889062,.M 0x7d2688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8e34083,.M 0x7cb020c41,.A 12 [438,478,227,451,479,220,259,68,213,14,32] [.M 0x7cc889062,.M 0x7d5133c83,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7cb1191e1],.M 0x7d8e34083],.M 0x7d8e33c83]
set_option maxHeartbeats 16000000 in
private theorem st38 : Vr0 10 (extend rw3 14 4040) 15 sc38 = true := by decide +kernel
private def sc39 : Cert := .A 3 [0,1,2,3,4,5,6,7,8,9,10,11,12,13] [.A 3 [394,35,480,2,258,481,8,196,10,7,13,482] [.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d0a78c80,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020],.A 3 [394,483,62,484,485,220,8,139,181,10,11,13,486,487] [.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2a78c80,.M 0x7d2a78c80,.M 0x7d2a78c80,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d2a78c80],.A 15 [7,35,14,36,488,37,489] [],.A 15 [7,35,14,490,491,492] [],.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.A 15 [14,7,26,493,494,52,495] [],.A 3 [496,398,497,394,498,8] [.M 0x7ca41c020,.A 3 [496,398,499,394,497,498,198] []],.M 0x7d0678c80,.M 0x7d2678c80,.M 0x7d2678c80,.A 15 [14,500,26,501] [.M 0x7c467c080],.A 3 [496,502,0,177,30,26,213,8,158,139,14,10] [.M 0x7d0a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.A 16 [7,14,35,225,503,496] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 4 [427,0,14,504,3,171,496,505] [.M 0x7cb120c41,.M 0x7cb120c41,.A 1 [506,507,496,68] []],.A 3 [496,508,509,502,321,510,213,198] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.A 4 [511,14,35,512] []]],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 3 [394,513,514,8,26] [.M 0x7ca41c020,.A 1 [394,515,516,513,517,198] []],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 3 [515,398,518,394,498,519,8,139,91] [.M 0x7ca41c020,.A 1 [394,520,509,521,522,523,524,198,14,498] [],.M 0x7ca41c020,.A 1 [394,398,525,523,515,498,8,91,519] [],.A 1 [394,509,508,525,515,498,519,198,523] []],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 4 [52,24,14,191,189,526,155,158,3,527,195,47,68,8,297,156,198,10,12,13] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [7,528,529,530] [.M 0x7ca41c420],.A 16 [7,531,532,26] [],.M 0x7d8f34083,.A 8 [531,533,534,535,6,68,26] [.M 0x7cb120c41],.M 0x7d8f34083,.A 8 [531,533,536,535,537,180] [.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d6f34083,.M 0x7d8f34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [528,533,26,14,68,171,538] [.M 0x7cb120c41],.M 0x7cb020c41,.A 8 [531,533,536,534,6,297,539] [.M 0x7cc889062,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020de1]]
set_option maxHeartbeats 16000000 in
private theorem st39 : Vr0 10 (extend rw3 14 7946) 15 sc39 = true := by decide +kernel
private def rw4 : Rows := extend rw3 14 3914
private def sc41 : Cert := .A 15 [14,7,1,194,543,191,544,545,48,546,547,548] [.M 0x7d2780c80]
private theorem st41 : Vr0 9 (extend rw4 15 5200) 16 sc41 = true := by decide +kernel
private def sc42 : Cert := .A 15 [7,14,254,47,545,48,549,550] []
private theorem st42 : Vr0 9 (extend rw4 15 7248) 16 sc42 = true := by decide +kernel
private def sc43 : Cert := .A 15 [7,0,551,552,62,553,554,6,197,180,53,555,515] [.M 0x7d0780c80,.M 0x7d0780c80]
private theorem st43 : Vr0 9 (extend rw4 15 4432) 16 sc43 = true := by decide +kernel
private def sc44 : Cert := .A 15 [7,35,14,556,52,557,558,543,53] [.M 0xa418820]
private theorem st44 : Vr0 9 (extend rw4 15 5456) 16 sc44 = true := by decide +kernel
private def sc45 : Cert := .A 15 [7,14,35,559,558,543] [.M 0xa418820]
private theorem st45 : Vr0 9 (extend rw4 15 7504) 16 sc45 = true := by decide +kernel
private def sc46 : Cert := .A 15 [7,14,35,560,559,32] [.M 0x7ca41c020]
private theorem st46 : Vr0 9 (extend rw4 15 5968) 16 sc46 = true := by decide +kernel
private def sc47 : Cert := .A 3 [515,552,26,213,196,11,8,139,10,7,91,561] [.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ce879062,.M 0x7ce879062]
private theorem st47 : Vr0 9 (extend rw4 15 8016) 16 sc47 = true := by decide +kernel
private def sc48 : Cert := .A 15 [7,14,62,562,563] [.M 0x7ca41c020]
private theorem st48 : Vr0 9 (extend rw4 15 7376) 16 sc48 = true := by decide +kernel
private def sc49 : Cert := .A 15 [7,564,26,565,32] [.M 0x7ca41c020]
private theorem st49 : Vr0 9 (extend rw4 15 5584) 16 sc49 = true := by decide +kernel
private def sc50 : Cert := .A 3 [0,43,4,196,26,3,7,258,214,178,6,62,30,566,254,5,567,219,25,220,8,9,139,222,2,10,90,12,91,13,542,568,569] [.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7c3043c83,.M 0x7c3043c83,.M 0x7c3043c83,.M 0x7c3043c83,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [570,571,572,573,574] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [570,575,574,576,577,68,175,26,6] [.M 0x7cb120c41],.A 8 [570,575,574,578,579,577] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [570,571,572,573,574] [],.A 8 [570,571,572,573,574] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [570,577,574,580,153,0,178] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.A 8 [570,577,574,580,178,26,191,153] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41]]
set_option maxHeartbeats 16000000 in
private theorem st50 : Vr0 9 (extend rw4 15 7632) 16 sc50 = true := by decide +kernel
private def sc51 : Cert := .A 15 [7,581,52,582] [.M 0x7ca41c020]
private theorem st51 : Vr0 9 (extend rw4 15 5072) 16 sc51 = true := by decide +kernel
private def sc52 : Cert := .A 3 [1,68,210,0,213,7,353,153,214,542,57,278,52,3,173,4,583,157,219,220,27,8,9,269,139,2,198,181,10,12,91,13,567,584,585] [.M 0x7d0a80c80,.M 0x7d2b80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7c3043c83,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [570,571,572,586,587,575,588,91] [.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [570,587,586,575,576,577,283] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7d703bc83,.A 8 [570,587,586,575,578,579,577] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 10 [570,571,589,587,590,586,27,558,8,91] [.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7d7033c83,.A 8 [570,571,572,586,587,578,8,198,91] [.M 0x7cb120c41,.M 0x7cb120dc1],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d7033c83,.A 10 [570,577,580,587,586,175,27,558,196,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7d7033c83]
private theorem st52 : Vr0 9 (extend rw4 15 6096) 16 sc52 = true := by decide +kernel
private def sc53 : Cert := .A 4 [0,35,153,14,152,540,175,172,47,155,541,187,6,177,179,8,158,139,154,156,263,10,12,91,13,542] [.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.A 11 [438,591,592,437,593,572,594,68,595,8,6,544] [.M 0x7cb120c41],.M 0x7d8e34083,.A 12 [438,591,572,437,596,597,598,592,139,542,599] [.M 0x7cb120c41],.A 12 [438,591,600,572,592,447,601,567,442,178,14] [.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d8e34083,.A 12 [438,591,600,572,592,447,602,540,442,14,601] [.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d8e34083,.A 16 [7,14,442,26,558,603] [],.A 16 [7,14,442,604,68] [],.M 0x7d8e34083,.A 12 [442,438,591,573,601,572,41,14,91] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41],.A 16 [14,7,62,529,605,441] [],.A 16 [7,606,442,26] [],.M 0x7d8e34083,.A 6 [438,440,441,442,26,192,175,171,6] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420],.A 16 [7,607,442,68] [],.M 0x7d8e34083,.A 11 [442,438,445,608,441,609,193,610,558,68,158,283,194,611,91,32,542] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7d8e34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [437,438,0,439,14,35,68] [.M 0x7cca89062,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [438,440,441,442,24,18,68,3] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7cb020dc1,.M 0x7cb020c41,.A 1 [442,438,445,441,175,612,613,47,558,244,43,6,91] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7cb020dc1]
set_option maxHeartbeats 16000000 in
private theorem st53 : Vr0 9 (extend rw4 15 7378) 16 sc53 = true := by decide +kernel
private def sc54 : Cert := .A 3 [26,6,614,47,615,213,52,7,214,616,187,4,1,30,617,191,180,153,5,0,618,157,219,25,220,41,8,9,269,139,222,2,198,10,90,12,91,13,542,583,566,567] [.M 0x7d0a80c80,.M 0x7d0a80c80,.A 10 [575,570,589,587,590,619,588,180,558,620,621,91,622] [.M 0x7d2b80c80,.M 0x7cb120c41],.M 0x7d7043c83,.A 8 [570,587,589,575,623,624,625,91,583] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7d2a80c80,.M 0x7cb120c41,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80],.A 8 [570,587,589,575,588,91,583] [.M 0x7cc889062,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7d2a80c80],.A 8 [570,587,589,573,574] [],.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.A 8 [570,587,575,626,627,577] [],.M 0x7d703bc83,.A 8 [570,587,575,626,627,577] [],.A 8 [570,587,575,626,627,577] [],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d7033c83,.A 10 [570,589,587,590,628,629,43,579,630,631,578,8,10,91,13,632] [.M 0x7c3034483,.M 0x7d2680c80,.M 0x7cb120c41,.M 0x7cb120dc1],.A 10 [570,589,587,590,629,628,43,558,633,634,635,8,10,91,13,636] [.M 0x7d8e34483,.M 0x7c3034483,.M 0x7d2680c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120dc1],.M 0x7d7033c83,.M 0x7d7033c83,.A 3 [590,589,26,7] [],.A 16 [7,14,62,637,29,558,589] [],.A 8 [570,587,589,573,574] [],.M 0x7d7033c83,.A 8 [570,587,589,573,574] [],.A 8 [570,587,589,573,574] [],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d7033c83,.A 16 [14,638,577,52] [],.A 8 [570,587,577,627,574,191,68] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d7033c83,.M 0x7d7033c83,.A 8 [570,587,577,627,574,191,68] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 1 [573,589,575,570,587,572,639,574] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [570,587,575,577,574,68,6,321] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7cb0191e1,.A 8 [570,587,575,578,579,577] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 1 [573,589,570,587,572,639,574] [],.M 0x7ca41c020,.M 0x7cb0191e1,.A 1 [573,589,570,587,572,639,574] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.A 8 [570,587,577,574,191,52,640] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7cb0191e1]
set_option maxHeartbeats 16000000 in
private theorem st54 : Vr0 9 (extend rw4 15 5586) 16 sc54 = true := by decide +kernel
private def sc55 : Cert := .A 3 [0,1,4,253,178,7,196,258,567,219,173,262,220,187,641,27,179,8,9,139,2,10,12,91,13] [.M 0x7d2a80c80,.A 16 [7,14,26,225,642,643] [],.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d703bc83,.A 8 [570,587,586,575,626,627,577] [],.A 8 [570,587,586,575,626,627,577] [],.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d7033c83,.A 16 [7,558,14,26,644,52,578] [],.A 12 [570,589,645,586,541,587,646,27,14,91,13,628] [],.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d5033c83,.M 0x7d7033c83,.M 0x7d7033c83,.A 8 [570,587,586,577,627,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 1 [570,589,575,645,588,213,558,586,91,587] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.A 1 [570,575,577,645,579,578,213,14] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.A 1 [570,589,645,586,187,572,587,8,91,578] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7cb0191e1]
set_option maxHeartbeats 16000000 in
private theorem st55 : Vr0 9 (extend rw4 15 5074) 16 sc55 = true := by decide +kernel
private def sc40 : Cert := .A 4 [0,35,153,14,152,540,175,172,47,155,541,187,6,177,179,8,158,139,154,156,263,10,12,91,13,542] [.M 0x7cca79062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cca79062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,sc41,.M 0x7d8e33c83,sc42,sc43,.M 0x7d8e33c83,sc44,.M 0x7d8e33c83,sc45,sc46,.M 0x7d8e33c83,sc47,sc48,sc49,.M 0x7d8e33c83,sc50,sc51,.M 0x7d8e33c83,sc52,.M 0x7d8e33c83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,sc53,.M 0x7caf20c41,.M 0x7caf20c41,sc54,.M 0x7caf20dc1,.M 0x7caf20c41,sc55,.M 0x7caf20dc1]
set_option maxHeartbeats 16000000 in
private theorem st40 : Vr0 10 rw4 15 sc40 = true := by
  refine verify_ask_split (surv := [7184,5392,3344,7440,7952,3216,1424,3472,7568,6032,3984,8080,5200,3152,7248,4432,1360,5456,3408,7504,5968,3920,8016,7376,5584,3536,7632,5072,2000,6096,4048,18,7442,5906,3858,7954,7314,5522,3474,7570,5010,1938,6034,3986,7250,5458,3410,7506,4946,1874,5970,3922,5330,3282,7378,4562,1490,5586,3538,978,5074,2002]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : Vr0 9 (extend rw4 15 7184) 16 (.M 0x7cca79062) = true),(by decide +kernel : Vr0 9 (extend rw4 15 5392) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw4 15 3344) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw4 15 7440) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw4 15 7952) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw4 15 3216) 16 (.M 0x7cca79062) = true),(by decide +kernel : Vr0 9 (extend rw4 15 1424) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw4 15 3472) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw4 15 7568) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw4 15 6032) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw4 15 3984) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw4 15 8080) 16 (.M 0x7cc879062) = true),st41,(by decide +kernel : Vr0 9 (extend rw4 15 3152) 16 (.M 0x7d8e33c83) = true),st42,st43,(by decide +kernel : Vr0 9 (extend rw4 15 1360) 16 (.M 0x7d8e33c83) = true),st44,(by decide +kernel : Vr0 9 (extend rw4 15 3408) 16 (.M 0x7d8e33c83) = true),st45,st46,(by decide +kernel : Vr0 9 (extend rw4 15 3920) 16 (.M 0x7d8e33c83) = true),st47,st48,st49,(by decide +kernel : Vr0 9 (extend rw4 15 3536) 16 (.M 0x7d8e33c83) = true),st50,st51,(by decide +kernel : Vr0 9 (extend rw4 15 2000) 16 (.M 0x7d8e33c83) = true),st52,(by decide +kernel : Vr0 9 (extend rw4 15 4048) 16 (.M 0x7d8e33c83) = true),(by decide +kernel : Vr0 9 (extend rw4 15 18) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 7442) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 5906) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 3858) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 7954) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 7314) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 5522) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 3474) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 7570) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 5010) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 1938) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 6034) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 3986) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 7250) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 5458) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 3410) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 7506) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 4946) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 1874) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 5970) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 3922) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 5330) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 3282) 16 (.M 0x7caf20c41) = true),st53,(by decide +kernel : Vr0 9 (extend rw4 15 4562) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw4 15 1490) 16 (.M 0x7caf20c41) = true),st54,(by decide +kernel : Vr0 9 (extend rw4 15 3538) 16 (.M 0x7caf20dc1) = true),(by decide +kernel : Vr0 9 (extend rw4 15 978) 16 (.M 0x7caf20c41) = true),st55,(by decide +kernel : Vr0 9 (extend rw4 15 2002) 16 (.M 0x7caf20dc1) = true)⟩
private def sc56 : Cert := .A 4 [52,24,14,191,189,647,155,158,3,648,195,47,68,8,297,156,198,10,12,13] [.M 0x7cc879062,.M 0x7cc879062,.M 0x7cea79062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.A 15 [7,14,62,562,563] [.M 0x7ca41c020],.A 15 [7,649,26,650,32] [.M 0x7ca41c020],.M 0x7d8e33c83,.A 3 [52,3,278,24,68,7,5,214,271,188,6,297,30,157,8,9,221,269,222,180,338,2,198,10,90,12,13,651,652,653,654,655,568,569] [.M 0x7d0a80c80,.M 0x7c3043c83,.M 0x7c3043c83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [570,575,574,576,6,68,26] [.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [570,656,574,580,191,52,153] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.A 8 [570,656,574,580,178,26,191,153] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 3 [570,24,62,187,283,214,651,657,3,175,7,30,653,157,219,25,9,221,52,222,90,654,568] [.M 0x7d0a88c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 3 [570,52,24,6,9,188,651,221,3,62,7,653,157,68,222,37,90,654,568] [.M 0x7d0a88c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420]],.M 0x7d8e33c83,.A 3 [52,173,278,1,7,68,9,4,652,6,269,30,653,157,8,2,192,198,181,10,12,13,655,658,659] [.M 0x7d2a80c80,.M 0x7c3043c83,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [570,575,645,576,586,180] [.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d5033c83,.M 0x7ca41c020,.A 11 [570,656,580,645,586,68,27,660,57,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d5033c83,.A 8 [570,645,586,158,8,180,156,12,13] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7d6e34483,.M 0x7d8e34483,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120dc1]],.M 0x7d6e33c83,.M 0x7d8e33c83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [52,24,14,191,189,647,155,158,3,648,195,47,68,8,297,156,198,10,12,13] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [14,7,62,529,605] [.M 0x7ca41c420],.A 16 [7,532,442,26] [],.M 0x7d8e34083,.A 8 [442,438,447,52,191,297,652,353] [.M 0x7cc889062,.M 0x7cb120c41],.M 0x7d8e34083,.A 10 [442,438,227,445,465,158,9,180,196,14,32] [.M 0x7cc889062,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d6e34083,.M 0x7d8e34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [437,438,26,14,68,661,171] [.M 0x7cb120c41],.M 0x7cb020c41,.A 1 [438,442,227,447,6,661,662,30,651,663,68,213,90] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020dc1,.M 0x7cb020c41,.M 0x7cb020dc1,.M 0x7cb020dc1],.M 0x7caf20c41,.A 4 [52,24,189,664,14,3,283,444,665,195,173,647,153,666,667,8,297,2,156,198,10,90,12,13,655] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [7,14,529,26,668,442] [],.A 16 [7,669,445,26] [],.M 0x7d8e34083,.A 10 [438,442,445,227,465,158,9,670,180,196] [.M 0x7cc889062,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.A 16 [7,671,532,26,672,478] [],.M 0x7d8e34083,.A 4 [438,447,52,673,0,664,171,6,652] [.M 0x7cc889062,.M 0x7cb120c41],.M 0x7d8e34083,.A 8 [438,478,445,227,465,158,269,674,180,11] [.M 0x7cc889062,.M 0x7d2688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d6e34083,.M 0x7d8e34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 1 [438,442,227,447,6,661,285,30,651,671,68,213,90] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 1 [438,442,445,478,57,675,68,180] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020dc1,.M 0x7cb020c41,.A 1 [438,478,227,447,321,191,676,30,14,677,193,213,198] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191e1],.M 0x7cb020c41,.M 0x7cb020dc1,.M 0x7cb020c41,.M 0x7cb020dc1,.M 0x7cb020dc1],.M 0x7caf20c41,.M 0x7caf20dc1,.M 0x7caf20c41,.M 0x7caf20dc1,.M 0x7caf20dc1]
set_option maxHeartbeats 16000000 in
private theorem st56 : Vr0 10 (extend rw3 14 1994) 15 sc56 = true := by decide +kernel
private def sc22 : Cert := .A 3 [0,1,2,3,4,5,6,7,8,9,10,11,12,13] [sc23,sc24,sc25,sc26,sc27,sc28,sc29,sc30,sc31,sc32,sc33,sc34,sc35,sc36,sc37,sc38,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,sc39,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,sc40,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,sc56]
set_option maxHeartbeats 16000000 in
private theorem st22 : Vr0 11 rw3 14 sc22 = true := by
  refine verify_ask_split (surv := [7176,3336,7432,7944,3144,7240,1352,3400,7496,3912,8008,7368,3528,7624,1992,4040,10,7434,3850,7946,7242,3402,7498,1866,3914,3274,7370,1482,3530,970,1994]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨st23,st24,st25,st26,st27,st28,st29,st30,st31,st32,st33,st34,st35,st36,st37,st38,(by decide +kernel : Vr0 10 (extend rw3 14 10) 15 (.M 0x7ca41b820) = true),(by decide +kernel : Vr0 10 (extend rw3 14 7434) 15 (.M 0x7ca41b820) = true),(by decide +kernel : Vr0 10 (extend rw3 14 3850) 15 (.M 0x7ca41b820) = true),st39,(by decide +kernel : Vr0 10 (extend rw3 14 7242) 15 (.M 0x7ca41b820) = true),(by decide +kernel : Vr0 10 (extend rw3 14 3402) 15 (.M 0x7ca41b820) = true),(by decide +kernel : Vr0 10 (extend rw3 14 7498) 15 (.M 0x7ca41b820) = true),(by decide +kernel : Vr0 10 (extend rw3 14 1866) 15 (.M 0x7ca41b820) = true),st40,(by decide +kernel : Vr0 10 (extend rw3 14 3274) 15 (.M 0x7ca41b820) = true),(by decide +kernel : Vr0 10 (extend rw3 14 7370) 15 (.M 0x7ca41b820) = true),(by decide +kernel : Vr0 10 (extend rw3 14 1482) 15 (.M 0x7ca41b820) = true),(by decide +kernel : Vr0 10 (extend rw3 14 3530) 15 (.M 0x7ca41b820) = true),(by decide +kernel : Vr0 10 (extend rw3 14 970) 15 (.M 0x7ca41b820) = true),st56⟩
private def rw5 : Rows := extend rw0 13 3914
private def sc58 : Cert := .A 14 [14,1,7,194,52,680,321,681,47,559,32,682,683] [.M 0x7c477b880]
private theorem st58 : Vr0 10 (extend rw5 14 5200) 15 sc58 = true := by decide +kernel
private def sc59 : Cert := .A 14 [14,7,254,47,680,48,380] [.M 0x7ca41bc20]
private theorem st59 : Vr0 10 (extend rw5 14 7248) 15 sc59 = true := by decide +kernel
private def sc60 : Cert := .A 14 [7,0,684,685,686,283,687,196,688,26,544,338,32,689,690] [.M 0x7de418820,.M 0x7d0a78c80,.M 0x7d0778c80,.M 0x7d0778c80]
private theorem st60 : Vr0 10 (extend rw5 14 4432) 15 sc60 = true := by decide +kernel
private def sc61 : Cert := .A 14 [7,35,14,691,52,692,693,53] [.A 14 [7,35,694,695,696,68,697] [],.M 0xa418820,.M 0x7ca41bc20]
private theorem st61 : Vr0 10 (extend rw5 14 5456) 15 sc61 = true := by decide +kernel
private def sc62 : Cert := .A 14 [7,14,35,559,693] [.A 3 [502,698,35,699,700,701,702,703,704,705,706,707,708,709,710,711,26,712,713,714,715,716,8,139,90,7,91,413,407,717,431,408,414,409,415,406,416,718,719,720,721,722,723,724,429,725,726,727,418,410,419,728,420,729,730,731,411] [.M 0x7de418820],.M 0xa418820,.M 0x7ca41bc20]
private theorem st62 : Vr0 10 (extend rw5 14 7504) 15 sc62 = true := by decide +kernel
private def sc63 : Cert := .A 14 [7,14,35,732,559,32] [.M 0x7ca41bc20]
private theorem st63 : Vr0 10 (extend rw5 14 5968) 15 sc63 = true := by decide +kernel
private def sc64 : Cert := .A 3 [0,1,4,175,11,7,353,733,219,6,173,220,30,27,8,9,139,2,181,10,12,91,13,734,435,735] [.M 0x7d0a78c80,.M 0x7d2a78c80,.M 0x7d2a78c80,.M 0x7d2a78c80,.M 0x7c2f43883,.M 0x7d0778c80,.M 0x7d2778c80,.M 0x7d2778c80,.M 0x7d2778c80,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7d0678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 3 [736,737,26,213,196,11,8,139,10,7,91,735] [.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ce871062,.M 0x7ce871062],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 3 [736,737,11,1,213,57,8,139,196,198,10,7,91,735] [.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ce871062,.M 0x7ca41c020,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062],.A 3 [736,737,26,213,196,11,8,139,10,7,91,735] [.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ce871062,.M 0x7ce871062],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ce871062,.M 0x7ce871062]
private theorem st64 : Vr0 10 (extend rw5 14 8016) 15 sc64 = true := by decide +kernel
private def sc65 : Cert := .A 14 [14,7,62,452,453] [.M 0x7ca41bc20]
private theorem st65 : Vr0 10 (extend rw5 14 7376) 15 sc65 = true := by decide +kernel
private def sc66 : Cert := .A 14 [14,7,26,738,739,59] [.M 0x7ca41bc20]
private theorem st66 : Vr0 10 (extend rw5 14 5584) 15 sc66 = true := by decide +kernel
private def sc67 : Cert := .A 3 [0,43,4,196,26,3,7,258,214,178,6,62,30,740,254,5,733,219,25,220,8,9,139,222,2,10,90,12,91,13,734,455,741] [.M 0x7d0a78c80,.M 0x7d0a78c80,.M 0x7d0a78c80,.M 0x7d0a78c80,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 3 [0,43,4,196,26,3,7,258,214,178,6,62,30,740,254,5,733,219,25,220,8,9,139,222,2,10,90,12,91,13,734,455,741] [.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7c3043883,.M 0x7c3043883,.M 0x7c3043883,.M 0x7c3043883,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,743,744,745,746] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,747,746,748,749,68,175,26,6] [.M 0x7cb120c41],.A 8 [742,747,746,750,751,749] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,743,744,745,746] [],.A 8 [742,743,744,745,746] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,749,746,752,153,0,178] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.A 8 [742,749,746,752,178,26,191,153] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41]],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 4 [26,24,6,319,14,678,753,43,191,172,679,754,153,155,52,37,755,178,3,152,0,756,193,177,179,8,158,194,139,154,156,198,47,10,90,12,91,13,455,757] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [14,758,7,529,26,353,741] [],.A 16 [7,669,759,26,741] [],.M 0x7d6f3c083,.M 0x7d8d34083,.A 6 [760,227,761,759,214,30,18,157,219,9] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 16 [758,7,532,26,762,741] [],.M 0x7d6f3c083,.M 0x7d8d34083,.A 4 [762,760,227,26,52,758,175,191,297] [.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41],.M 0x7d6f3c083,.M 0x7d8d34083,.A 9 [759,760,227,62,26,193,43,177,283,763,158,180] [.M 0x7cc989062,.M 0x7cc989062,.M 0x7cc989062,.M 0x7cc989062,.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d8d34083,.M 0x7d6f3c083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [761,760,762,227,1,530,68,153] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [760,227,761,759,214,30,18,157,219,9] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [762,760,227,26,52,758,175,191,297] [.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020da1,.M 0x7cb020da1],.A 3 [0,43,4,196,26,3,7,258,214,178,6,62,30,740,764,254,5,733,765,219,25,220,8,9,139,222,2,10,90,12,91,13,734,455,741,766] [.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7c3043883,.M 0x7c3043883,.M 0x7c3043883,.M 0x7c3043883,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,747,746,767,768,656] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,747,746,748,178,26,191,153] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.A 8 [742,747,746,769,770,771] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,656,746,752,178,26,191,153] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.A 8 [742,656,746,772,773,771] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 3 [742,0,62,175,219,196,740,764,243,16,25,213,6,7,9,222,90,734,455,766,774,775,776] [.M 0x7d0a88c80,.M 0x7d0788c80,.M 0x7d0788c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 8 [742,746,771,777,191,52,153,11] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1]],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 3 [26,6,353,30,52,214,278,7,68,175,0,37,16,778,153,62,779,178,191,4,254,780,157,219,25,220,8,9,221,269,139,222,2,198,181,10,90,12,91,13,734,781,740,733,455,741,782] [.M 0x7d0a80c80,.M 0x7d0b80c80,.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7c3043883,.M 0x7c3043883,.M 0x7c3043883,.M 0x7c3043883,.M 0x7c3043883,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,743,744,745,746] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,749,746,752,178,26,191,153] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.A 8 [742,749,746,752,178,26,191,153] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.A 8 [742,749,746,752,178,26,191,153] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,743,744,745,746] [],.M 0x7ca41c020,.A 8 [742,743,744,745,746] [],.A 8 [742,743,744,745,746] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,749,746,752,178,26,191,153] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.A 8 [742,749,746,752,178,26,191,153] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.A 8 [742,749,746,752,178,26,191,153] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41]],.A 3 [0,43,4,196,26,3,7,258,214,178,6,62,30,740,254,5,733,219,25,220,8,9,139,222,2,10,90,12,91,13,734,455,741] [.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7c3043883,.M 0x7c3043883,.M 0x7c3043883,.M 0x7c3043883,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,743,744,745,746] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,749,746,752,178,26,191,153] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.A 8 [742,749,746,769,770,771] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,743,744,745,746] [],.A 6 [771,783,743,745,742,784,770,746] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,749,746,752,153,0,178] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.A 8 [742,749,746,752,771,6,191,26,153] [.M 0x7cb120c41]],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 4 [0,35,785,14,43,152,679,178,171,172,786,787,180,11,788,3,16,18,177,41,179,8,139,154,156,181,10,90,12,91,13,455,789] [.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [14,758,7,529,26,353,741] [],.M 0x7d6f34083,.M 0x7d8d34083,.A 7 [227,761,759,26,35,219,196,790,791,213,9] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d6f34083,.M 0x7d8d34083,.A 4 [762,227,0,26,758,785,178,3,792,263,793] [.M 0x7cc889062,.M 0x7cea89062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d4f34083,.M 0x7d8d34083,.M 0x7d6f34083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [761,227,762,1,530,153,187,794,793] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020da1],.A 4 [52,35,175,319,14,795,755,43,191,172,180,152,796,797,0,444,173,6,283,11,18,526,193,177,179,8,158,269,194,195,139,154,156,198,10,90,12,91,13,740,455] [.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [14,758,7,529,26,353,741] [],.A 16 [7,669,759,26,741] [],.M 0x7d6f34083,.M 0x7d8d34083,.A 7 [227,798,761,759,778,213,678,157,219,734] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 16 [758,7,532,26,762,741] [],.M 0x7d6f34083,.M 0x7d8d34083,.A 4 [762,227,798,52,0,758,191,3,263] [.M 0x7cc889062,.M 0x7cea89062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41],.M 0x7d6f34083,.M 0x7d8d34083,.A 9 [759,227,798,62,26,158,283,195,180,763,156,47] [.M 0x7cc989062,.M 0x7ce989062,.M 0x7ce989062,.M 0x7ce989062,.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d8d34083,.M 0x7d6f34083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [761,227,762,798,1,530,6,173] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020c41,.A 7 [227,798,761,759,778,213,678,157,219,734] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [762,227,798,52,0,758,191,3,263] [.M 0x7cc889062,.M 0x7cea89062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020da1,.M 0x7cb020da1]]
set_option maxHeartbeats 16000000 in
private theorem st67 : Vr0 10 (extend rw5 14 7632) 15 sc67 = true := by decide +kernel
private def sc68 : Cert := .A 14 [7,799,52,800] [.M 0x7ca41bc20]
private theorem st68 : Vr0 10 (extend rw5 14 5072) 15 sc68 = true := by decide +kernel
private def sc69 : Cert := .A 3 [1,68,210,0,213,7,353,153,214,734,57,278,52,3,173,4,801,157,219,220,27,8,9,269,139,2,198,181,10,12,91,13,733,466,802] [.M 0x7d0a78c80,.M 0x7d2b78c80,.M 0x7d2a78c80,.M 0x7d2a78c80,.M 0x7d2a78c80,.M 0x7c2f43883,.M 0x7d0778c80,.M 0x7d2778c80,.M 0x7d2778c80,.M 0x7d2778c80,.M 0x7d2778c80,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7c2f3b883,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7d0678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 3 [1,68,210,0,213,7,353,153,214,734,57,278,52,3,173,4,801,157,219,220,27,8,9,269,139,2,198,181,10,12,91,13,733,466,802] [.M 0x7d0a80c80,.M 0x7d2b80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7c3043883,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,743,744,803,804,747,805,91] [.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,804,803,747,748,749,283] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7d703b883,.A 8 [742,804,803,747,750,751,749] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 10 [742,743,783,804,806,803,27,693,8,91] [.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7d7033883,.A 8 [742,743,744,803,804,750,8,198,91] [.M 0x7cb120c41,.M 0x7cb120da1],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d7033883,.A 10 [742,749,752,804,803,175,27,693,196,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7d7033883],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 3 [1,68,210,0,213,7,353,153,214,734,57,278,52,3,173,807,4,801,808,157,219,220,27,8,9,269,139,2,198,181,10,12,91,13,733,466,802,809] [.M 0x7d0a80c80,.M 0x7d2b80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7c3043883,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,804,803,747,748,656,283] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 12 [742,747,748,804,803,175,197,810,213,91] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7d703b883,.A 10 [742,747,748,804,693,803,175,192,196,91] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 12 [742,656,752,804,810,803,175,213,45,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7d7033883,.A 10 [742,656,752,804,803,175,27,693,196,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d7033883,.A 8 [742,804,803,193,8,158,283,194,195,198,12,91,13] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7d8d34483,.M 0x7d4f3c483,.M 0x7d8d34483,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1],.M 0x7d7033883],.M 0x7ca41bc20,.M 0x7d6f3b883,.A 3 [1,68,210,0,213,7,353,153,214,734,766,57,278,52,3,173,4,801,811,157,219,220,8,9,269,139,2,198,181,10,12,91,13,733,466,802,765] [.M 0x7d0a80c80,.M 0x7d2b80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7c3043883,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,804,803,747,767,768,656] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 10 [742,747,748,804,693,803,175,192,196,91] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7d703b883,.A 8 [742,804,803,747,769,770,771] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 10 [742,656,752,804,812,803,175,196,197,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7d7033883,.A 8 [742,804,803,656,772,773,771] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d7033883,.A 10 [742,804,771,777,7,803,175,26,8] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7d7033883],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 3 [1,68,210,0,213,7,353,153,214,734,57,278,52,3,173,813,4,801,157,219,220,27,8,9,269,139,2,198,181,10,12,91,13,733,466,802] [.M 0x7d0a80c80,.M 0x7d2b80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7c3043883,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 10 [742,743,783,804,806,803,27,693,8,91] [.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 12 [742,749,752,804,814,803,175,213,45,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7d703b883,.A 10 [742,749,752,804,815,803,175,196,197,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 6 [742,743,783,804,806,803,27,693,8,198] [.M 0x7cb120da1],.M 0x7ca41c020,.M 0x7d7033883,.A 6 [742,743,783,804,806,803,27,693,8,198] [.M 0x7cb120da1],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d7033883,.A 6 [742,749,752,804,816,803,213,171,196,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7d7033883],.M 0x7ca41bc20,.M 0x7d6f33883,.A 3 [1,68,210,0,213,7,353,153,214,734,57,278,52,3,173,4,801,157,219,220,27,8,9,269,139,2,198,181,10,12,91,13,733,466,802] [.M 0x7d0a80c80,.M 0x7d2b80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7c3043883,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,743,744,803,804,767,8,198,91] [.M 0x7cb120c41,.M 0x7cb120da1],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 10 [742,749,752,804,803,175,27,693,196,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7d703b883,.A 8 [742,804,803,749,769,770,771] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 6 [742,743,783,804,806,803,27,693,8,198] [.M 0x7cb120da1],.M 0x7ca41c020,.M 0x7d7033883,.A 6 [742,743,783,804,771,784,770,803,8] [.M 0x7cb120da1],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d7033883,.A 6 [742,771,749,752,804,816,803,213] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7d7033883],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7d6f33883,.A 3 [1,68,210,0,213,7,353,153,214,734,57,278,52,3,173,817,4,801,818,157,219,220,27,8,9,269,139,2,198,181,10,12,91,13,733,466,802,819] [.M 0x7d2b80c80,.M 0x7d2a80c80,.M 0x7c3043883,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 10 [742,656,752,804,803,175,27,693,196,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,804,803,193,8,158,283,194,195,198,12,91,13] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7d8d34483,.M 0x7d4f34483,.M 0x7d8d34483,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1],.M 0x7ca41c020,.M 0x7d703b883,.A 10 [742,804,771,777,7,803,175,26,8] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 6 [742,656,752,804,820,803,213,171,196,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7d7033883,.A 6 [742,771,656,752,804,820,803,213] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d7033883,.A 6 [742,771,804,777,803,175,27,693,213,8] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1,.M 0x7ca41c420],.M 0x7d7033883],.M 0x7d6f33883]
set_option maxHeartbeats 16000000 in
private theorem st69 : Vr0 10 (extend rw5 14 6096) 15 sc69 = true := by decide +kernel
private def rw6 : Rows := extend rw5 14 7378
private def sc71 : Cert := .A 15 [14,1,7,194,52,545,321,821,47,559,32,822,823] [.M 0x7c4783c80]
private theorem st71 : Vr0 9 (extend rw6 15 5200) 16 sc71 = true := by decide +kernel
private def sc72 : Cert := .A 15 [14,62,7,48,545,47,549] [.M 0x7ca41c020]
private theorem st72 : Vr0 9 (extend rw6 15 7248) 16 sc72 = true := by decide +kernel
private def sc73 : Cert := .A 15 [14,0,7,62,824,553,338,825,196,826,53,32,555,827,828] [.M 0x7e0418820,.M 0x7d0a80c80,.M 0x7d0780c80,.M 0x7d0780c80]
private theorem st73 : Vr0 9 (extend rw6 15 4432) 16 sc73 = true := by decide +kernel
private def sc74 : Cert := .A 15 [14,52,7,62,556,557,693,53] [.A 15 [829,14,7,26,830] [],.M 0xa418820,.M 0x7ca41c020]
private theorem st74 : Vr0 9 (extend rw6 15 5456) 16 sc74 = true := by decide +kernel
private def sc75 : Cert := .A 15 [14,7,35,559,693] [.A 1 [829,831,832,833,834,325,835,836,837,838,839,840,841,842] [],.M 0xa418820,.M 0x7ca41c020]
private theorem st75 : Vr0 9 (extend rw6 15 7504) 16 sc75 = true := by decide +kernel
private def sc76 : Cert := .A 15 [7,14,35,560,559,32] [.M 0x7ca41c020]
private theorem st76 : Vr0 9 (extend rw6 15 5968) 16 sc76 = true := by decide +kernel
private def sc77 : Cert := .A 3 [0,1,4,7,175,11,353,733,219,6,173,220,30,27,8,9,139,2,181,10,12,91,13,734,843,561] [.M 0x7d0a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7c3043c83,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 12 [229,228,844,745,845,846,41,14,91] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 1 [229,847,846,230,47,8,139,198,14,91] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120e01,.M 0x7cb120da1,.M 0x7cb120da1],.A 6 [229,847,848,846,230,844,611,8,14,181] [.M 0x7d8d34483,.M 0x7d8d34483,.M 0x7cb120c41,.M 0x7cb120da1],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ce879062,.M 0x7ce879062]
private theorem st77 : Vr0 9 (extend rw6 15 8016) 16 sc77 = true := by decide +kernel
private def sc78 : Cert := .A 15 [14,62,7,562,563] [.M 0x7ca41c020]
private theorem st78 : Vr0 9 (extend rw6 15 7376) 16 sc78 = true := by decide +kernel
private def sc79 : Cert := .A 15 [14,7,26,564,849,59] [.M 0x7ca41c020]
private theorem st79 : Vr0 9 (extend rw6 15 5584) 16 sc79 = true := by decide +kernel
private def sc80 : Cert := .A 3 [0,62,175,4,7,196,16,353,214,740,213,6,254,173,258,733,219,25,220,27,8,9,139,222,2,10,90,12,91,13,734,568,569] [.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7d0a80c80,.M 0x7c3043c83,.M 0x7c3043c83,.M 0x7c3043c83,.M 0x7c3043c83,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 6 [228,850,232,229,26,192,175,171,6] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [229,228,851,227,1,530,68,153] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41],.A 8 [229,228,851,227,26,848,297,6,353] [.M 0x7cc889062],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 3 [232,229,850,26,52,7,175,188,353,192,568] [.M 0x7d0a88c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420],.A 8 [229,850,851,848,0,153,263,353] [.M 0x7cc889062,.M 0x7d8d34483,.M 0x7d8d34483,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [229,227,851,1,530,153,187,852,853] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.A 8 [229,227,851,848,1,530,6,173] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41]]
set_option maxHeartbeats 16000000 in
private theorem st80 : Vr0 9 (extend rw6 15 7632) 16 sc80 = true := by decide +kernel
private def sc81 : Cert := .A 15 [14,7,52,581,582] [.M 0x7ca41c020]
private theorem st81 : Vr0 9 (extend rw6 15 5072) 16 sc81 = true := by decide +kernel
private def sc82 : Cert := .A 3 [1,26,210,6,7,213,353,191,214,187,278,52,153,30,734,4,0,801,157,219,220,8,9,269,139,2,198,181,10,12,91,13,733,584,585] [.M 0x7d0a80c80,.M 0x7d2b80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7c3043c83,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7c303bc83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 11 [229,228,230,501,232,854,193,855,693,68,158,283,194,611,91,32,734] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 10 [229,227,228,230,584,856,177,219,158,9,180,196,14,845] [.M 0x7cc889062,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7d703bc83,.A 11 [229,228,227,848,857,158,191,157,14,32,230] [.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 3 [229,232,26,52,7,175,188,353,192,584] [.M 0x7d0a88c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7d7033c83,.A 6 [229,848,230,27,232,611,68,9,195,693,858,175,8,156,181,47] [.M 0x7d8d34483,.M 0x7d8d34483,.M 0x7d8d34483,.M 0x7d8d34483,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1,.M 0x7cb120da1,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d7033c83,.A 6 [229,848,227,230,27,858,195,157,219,213,611,156,14,47] [.M 0x7ce889062,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d7033c83]
private theorem st82 : Vr0 9 (extend rw6 15 6096) 16 sc82 = true := by decide +kernel
private def sc83 : Cert := .A 4 [0,178,152,26,14,6,155,172,678,153,679,187,47,177,41,179,8,158,139,154,156,263,10,12,91,13] [.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.A 4 [314,315,859] [],.M 0x7d8d34083,.A 4 [314,315,860] [],.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 6 [161,162,317,164,165] [],.A 6 [161,317,162,168,165] [],.M 0x7d8d34083,.A 6 [161,317,162,168,165] [],.A 6 [161,169,861,165,175,862] [],.M 0x7d8d34083,.A 6 [161,169,861,165,68,175,6] [.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 1 [162,164,167,161,863,165] [],.M 0x7cb020c41,.M 0x7cb020c41,.A 1 [168,162,161,317,169,167,864,165] [],.M 0x7cb020da1,.M 0x7cb020c41,.A 6 [161,169,317,165,175,27,448] [.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7cb020da1]
set_option maxHeartbeats 16000000 in
private theorem st83 : Vr0 9 (extend rw6 15 7378) 16 sc83 = true := by decide +kernel
private def sc84 : Cert := .A 4 [26,6,171,62,678,178,283,172,189,180,14,11,755,865,187,52,152,173,679,0,37,193,177,41,179,8,158,194,195,139,154,156,198,181,263,10,90,12,91,13,320,250,249,252] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.A 10 [161,169,162,317,325,866,322,196,326,867,868,90,869] [.M 0x7d0688c80,.M 0x7ca41c420],.A 6 [161,317,162,169,870,871,872,90,250] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.A 6 [161,317,162,169,322,90,250] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.A 10 [161,162,317,325,873,874,57,324,875,876,323,139,90,12,13,877] [.M 0x7c3134083,.M 0x7ce881062,.M 0x7ca41c420,.M 0x7cb1191e1],.M 0x7d8d34083,.A 10 [161,162,317,325,874,873,213,326,878,633,879,139,90,12,13,880] [.M 0x7d7133c83,.M 0x7c3134083,.M 0x7ce881062,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191e1],.M 0x7d8d34083,.A 4 [325,162,26,14] [],.M 0x7d8d34083,.A 16 [14,7,35,881,559,693,326,162] [],.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.A 6 [161,317,162,168,165] [],.A 6 [161,317,165,169,882,883,183] [],.A 6 [161,317,165,169,882,883,183] [],.M 0x7d8d34083,.A 6 [161,317,165,169,882,883,183] [],.A 6 [161,317,162,168,165] [],.A 6 [161,317,162,168,165] [],.M 0x7d8d34083,.A 6 [161,317,162,168,165] [],.A 16 [14,7,183,607,26] [],.M 0x7d8d34083,.A 6 [161,317,165,183,883,187,68] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.A 6 [161,317,165,183,883,187,68] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 1 [168,162,161,317,169,167,864,165] [],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [161,317,165,169,183,68,175,27] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [161,317,165,169,323,324,183] [],.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020c41,.A 1 [168,162,161,317,167,864,165] [],.M 0x7cb020c41,.A 1 [168,162,161,317,167,864,165] [],.M 0x7cb020da1,.M 0x7cb020c41,.A 6 [161,317,165,183,187,26,448] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020da1]
set_option maxHeartbeats 16000000 in
private theorem st84 : Vr0 9 (extend rw6 15 5586) 16 sc84 = true := by decide +kernel
private def sc85 : Cert := .A 3 [0,1,4,253,7,178,196,258,733,219,173,262,220,187,641,27,179,8,9,139,2,10,12,91,13] [.M 0x7d2a80c80,.A 16 [14,7,225,26,642,228] [],.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d703bc83,.A 16 [14,884,227,52] [],.A 12 [229,228,227,230,582,177,219,885,43,213] [.M 0x7cc889062,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d7033c83,.A 16 [14,693,644,26,52,544,848] [],.A 3 [229,232,0,886,26,253,175,353,265] [.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d5033c83,.M 0x7d7033c83,.M 0x7d7033c83,.A 6 [229,848,227,230,582,219,156,887,213,47] [.M 0x7ce889062,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 1 [229,228,230,232,175,790,888,47,693,889,43,6,91] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.A 1 [229,228,227,848,180,354,213,6] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.A 1 [229,848,230,232,180,192,890,175,47,7,891,8] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7cb0191e1]
set_option maxHeartbeats 16000000 in
private theorem st85 : Vr0 9 (extend rw6 15 5074) 16 sc85 = true := by decide +kernel
private def sc70 : Cert := .A 4 [0,178,152,26,14,6,155,172,678,153,679,187,47,177,41,179,8,158,139,154,156,263,10,12,91,13] [.M 0x7cca79062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cca79062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,.M 0x7cc879062,sc71,.M 0x7d8d33c83,sc72,sc73,.M 0x7d8d33c83,sc74,.M 0x7d8d33c83,sc75,sc76,.M 0x7d8d33c83,sc77,sc78,sc79,.M 0x7d8d33c83,sc80,sc81,.M 0x7d8d33c83,sc82,.M 0x7d8d33c83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,sc83,.M 0x7caf20c41,.M 0x7caf20c41,sc84,.M 0x7caf20da1,.M 0x7caf20c41,sc85,.M 0x7caf20da1]
set_option maxHeartbeats 16000000 in
private theorem st70 : Vr0 10 rw6 15 sc70 = true := by
  refine verify_ask_split (surv := [7184,5392,3344,7440,7952,3216,1424,3472,7568,6032,3984,8080,5200,3152,7248,4432,1360,5456,3408,7504,5968,3920,8016,7376,5584,3536,7632,5072,2000,6096,4048,18,7442,5906,3858,7954,7314,5522,3474,7570,5010,1938,6034,3986,7250,5458,3410,7506,4946,1874,5970,3922,5330,3282,7378,4562,1490,5586,3538,978,5074,2002]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : Vr0 9 (extend rw6 15 7184) 16 (.M 0x7cca79062) = true),(by decide +kernel : Vr0 9 (extend rw6 15 5392) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw6 15 3344) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw6 15 7440) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw6 15 7952) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw6 15 3216) 16 (.M 0x7cca79062) = true),(by decide +kernel : Vr0 9 (extend rw6 15 1424) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw6 15 3472) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw6 15 7568) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw6 15 6032) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw6 15 3984) 16 (.M 0x7cc879062) = true),(by decide +kernel : Vr0 9 (extend rw6 15 8080) 16 (.M 0x7cc879062) = true),st71,(by decide +kernel : Vr0 9 (extend rw6 15 3152) 16 (.M 0x7d8d33c83) = true),st72,st73,(by decide +kernel : Vr0 9 (extend rw6 15 1360) 16 (.M 0x7d8d33c83) = true),st74,(by decide +kernel : Vr0 9 (extend rw6 15 3408) 16 (.M 0x7d8d33c83) = true),st75,st76,(by decide +kernel : Vr0 9 (extend rw6 15 3920) 16 (.M 0x7d8d33c83) = true),st77,st78,st79,(by decide +kernel : Vr0 9 (extend rw6 15 3536) 16 (.M 0x7d8d33c83) = true),st80,st81,(by decide +kernel : Vr0 9 (extend rw6 15 2000) 16 (.M 0x7d8d33c83) = true),st82,(by decide +kernel : Vr0 9 (extend rw6 15 4048) 16 (.M 0x7d8d33c83) = true),(by decide +kernel : Vr0 9 (extend rw6 15 18) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 7442) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 5906) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 3858) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 7954) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 7314) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 5522) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 3474) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 7570) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 5010) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 1938) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 6034) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 3986) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 7250) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 5458) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 3410) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 7506) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 4946) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 1874) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 5970) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 3922) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 5330) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 3282) 16 (.M 0x7caf20c41) = true),st83,(by decide +kernel : Vr0 9 (extend rw6 15 4562) 16 (.M 0x7caf20c41) = true),(by decide +kernel : Vr0 9 (extend rw6 15 1490) 16 (.M 0x7caf20c41) = true),st84,(by decide +kernel : Vr0 9 (extend rw6 15 3538) 16 (.M 0x7caf20da1) = true),(by decide +kernel : Vr0 9 (extend rw6 15 978) 16 (.M 0x7caf20c41) = true),st85,(by decide +kernel : Vr0 9 (extend rw6 15 2002) 16 (.M 0x7caf20da1) = true)⟩
private def rw7 : Rows := extend rw5 14 5586
private def sc87 : Cert := .A 15 [7,14,62,895,152,0,896,338,897,898,192,16,32,899] [.M 0x7d2b78c80,.M 0x7d2b78c80]
private theorem st87 : Vr0 9 (extend rw7 15 6408) 16 sc87 = true := by decide +kernel
private def sc88 : Cert := .A 15 [7,693,26,171,14,62,900,895,901,43,27,902,53,903] [.M 0x7d2a78c80]
private theorem st88 : Vr0 9 (extend rw7 15 3336) 16 sc88 = true := by decide +kernel
private def sc89 : Cert := .A 15 [7,14,62,895,444,29,25,855] [.M 0x7d2a7c080]
private theorem st89 : Vr0 9 (extend rw7 15 7432) 16 sc89 = true := by decide +kernel
private def sc90 : Cert := .A 15 [7,14,490,26,904] [.M 0x7dac7c080]
private theorem st90 : Vr0 9 (extend rw7 15 7944) 16 sc90 = true := by decide +kernel
private def sc91 : Cert := .A 15 [14,905,62,27,175,906,907,192,908,43,29,909,180,32,693,910] [.M 0x7d2778c80,.M 0x7c477c080,.M 0x7d2778c80,.M 0x7d2778c80]
private theorem st91 : Vr0 9 (extend rw7 15 2440) 16 sc91 = true := by decide +kernel
private def sc92 : Cert := .A 15 [14,7,62,693,911,29,27,334,912] [.A 15 [14,913,914,52] [],.M 0xa418820,.M 0x7c477c080]
private theorem st92 : Vr0 9 (extend rw7 15 3464) 16 sc92 = true := by decide +kernel
private def sc93 : Cert := .A 15 [14,7,62,693,915,29] [.M 0x7c477c080]
private theorem st93 : Vr0 9 (extend rw7 15 7560) 16 sc93 = true := by decide +kernel
private def sc94 : Cert := .A 15 [14,916,26,917,32] [.M 0x7c477c080]
private theorem st94 : Vr0 9 (extend rw7 15 7048) 16 sc94 = true := by decide +kernel
private def sc95 : Cert := .A 15 [14,918,52,919,32] [.M 0x7c477c080]
private theorem st95 : Vr0 9 (extend rw7 15 3976) 16 sc95 = true := by decide +kernel
private def sc96 : Cert := .A 4 [26,6,171,62,678,14,178,283,172,189,180,11,755,920,187,52,152,173,679,0,37,193,177,41,179,8,158,194,195,139,154,156,198,181,263,10,90,12,91,13,328,329,921,330,922,923] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ceb81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2f3c083,.M 0x7c2f3c083,.M 0x7c2f3c083,.M 0x7d8d34083,.M 0x7c2f3c083,.M 0x7c2f3c083,.M 0x7c2f3c083,.M 0x7d8d34083,.M 0x7c2f3c083,.M 0x7c2f3c083,.M 0x7d8d34083,.M 0x7c2f3c083,.M 0x7d8d34083,.M 0x7c2f3c083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [761,760,762,227,1,530,68,153] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [760,227,761,759,214,30,18,157,219,9] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 12 [760,227,761,759,924,925,193,219,213,14,906] [.M 0x7cc889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [762,760,227,26,52,14,175,191,297,922] [.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41],.M 0x7cb020c41,.A 11 [924,760,762,227,52,926,68,153] [.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41],.M 0x7cb020da1,.M 0x7cb020c41,.A 6 [760,227,759,924,214,30,18,219,220,2] [.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020da1]
private theorem st96 : Vr0 9 (extend rw7 15 8072) 16 sc96 = true := by decide +kernel
private def sc97 : Cert := .A 15 [693,14,62,927,679,0,928,338,929,197,37,906,763,32,930] [.M 0x7d2678c80,.M 0x7d2678c80]
private theorem st97 : Vr0 9 (extend rw7 15 2376) 16 sc97 = true := by decide +kernel
private def sc98 : Cert := .A 15 [14,7,62,693,931,0,932,334,53] [.A 15 [14,933,806,62,29,934] [],.M 0xa418820,.M 0x7c467c080]
private theorem st98 : Vr0 9 (extend rw7 15 6472) 16 sc98 = true := by decide +kernel
private def sc99 : Cert := .A 15 [693,14,62,935,756,29,544,936] [.M 0x7c467c080]
private theorem st99 : Vr0 9 (extend rw7 15 3400) 16 sc99 = true := by decide +kernel
private def sc100 : Cert := .A 15 [14,7,62,693,29,334] [.A 1 [742,804,833,934,806,783,937,938,939,940,8,198,91,941,942,943] [],.M 0xa418820,.M 0x7c467c080]
private theorem st100 : Vr0 9 (extend rw7 15 7496) 16 sc100 = true := by decide +kernel
private def sc101 : Cert := .A 15 [14,944,26,945,32] [.M 0x7c467c080]
private theorem st101 : Vr0 9 (extend rw7 15 6984) 16 sc101 = true := by decide +kernel
private def sc102 : Cert := .A 15 [693,14,494,26,52,544] [.M 0x7c467c080]
private theorem st102 : Vr0 9 (extend rw7 15 3912) 16 sc102 = true := by decide +kernel
private def sc103 : Cert := .A 4 [26,6,171,62,678,14,178,283,172,189,180,11,755,920,187,52,152,173,679,0,37,193,177,41,179,8,158,194,195,139,154,156,198,181,263,10,90,12,91,13,328,329,921,330,843,946] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [761,947,762,1,530,178,6,173] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7c2f34483,.M 0x7d8d34483,.M 0x7c2f34483,.M 0x7d8d34483,.M 0x7c2f34483,.M 0x7d8d34483,.M 0x7c2f34483,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020c41,.A 3 [948,761,759,26,52,949,175,188,192] [.M 0x7d0a88c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7cb020c41,.A 8 [761,759,924,193,530,8,158,283,194,195,198,12,91,13] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7c2f34483,.M 0x7d8d34483,.M 0x7c2f34483,.M 0x7d8d34483,.M 0x7c2f34483,.M 0x7d8d34483,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1],.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [762,947,26,6,52,14,178,187,0,173,263,843] [.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7c2f34483,.M 0x7c2f34483,.M 0x7d8d34483,.M 0x7c2f34483,.M 0x7c2f34483,.M 0x7d8d34483,.M 0x7c2f34483,.M 0x7d8d34483,.M 0x7c2f34483,.M 0x7d8d34483,.M 0x7c2f34483,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7cb020c41,.A 11 [924,947,762,52,926,68,6,173] [.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7c2f34483,.M 0x7d8d34483,.M 0x7c2f34483,.M 0x7d8d34483,.M 0x7c2f34483,.M 0x7d8d34483,.M 0x7c2f34483,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7cb020da1,.M 0x7cb020c41,.A 3 [948,759,924,26,0,949,178,3,263] [.M 0x7d2a88c80,.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020da1]
private theorem st103 : Vr0 9 (extend rw7 15 8008) 16 sc103 = true := by decide +kernel
private def sc104 : Cert := .A 15 [14,7,649,62,29,32] [.M 0x7c467c080]
private theorem st104 : Vr0 9 (extend rw7 15 6600) 16 sc104 = true := by decide +kernel
private def sc105 : Cert := .A 15 [14,693,62,7,950,29] [.M 0x7c467c080]
private theorem st105 : Vr0 9 (extend rw7 15 3528) 16 sc105 = true := by decide +kernel
private def sc106 : Cert := .A 4 [26,6,171,62,678,14,178,283,172,189,180,11,755,920,187,52,152,173,679,0,37,193,177,41,179,8,158,194,195,139,154,156,198,181,263,10,90,12,91,13,328,329,921,330,568,951] [.M 0x7cca81062,.M 0x7d2678c80,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7d2678c80,.M 0x7cca81062,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7ceb81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7c2f34083,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7cb020c41,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7cb020c41,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7cb020c41,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [952,168,761,953,227,27,25,611,221,222,14,37,90] [.M 0x7e2778c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [953,227,952,168,14,68] [],.M 0x7cb020c41,.A 6 [952,168,924,953,227,27,25,192,139,222,14,181,37] [.M 0x7e2f3b883,.M 0x7d0688c80,.M 0x7d7133883,.M 0x7d7133883,.M 0x7d7133883,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1,.M 0x7cb1191c1],.M 0x7cb020da1,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80]
private theorem st106 : Vr0 9 (extend rw7 15 7624) 16 sc106 = true := by decide +kernel
private def sc107 : Cert := .A 15 [14,954,52,955,32] [.M 0x7c467c080]
private theorem st107 : Vr0 9 (extend rw7 15 3016) 16 sc107 = true := by decide +kernel
private def sc108 : Cert := .A 4 [26,6,171,62,678,14,178,283,172,189,180,11,755,920,187,52,152,173,679,0,37,193,177,41,179,8,158,194,195,139,154,156,198,181,263,10,90,12,91,13,328,329,921,330,658,956] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ceb81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [761,227,762,1,530,178,6,173] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7d4f34083,.M 0x7cb020c41,.A 6 [227,761,759,924,27,192,213,957,219,171,195,14,12] [.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7d4f34083,.M 0x7cb020c41,.A 11 [924,227,762,52,926,68,6,173] [.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7ceb89062,.M 0x7cea89062,.M 0x7cea89062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7d4f34083,.M 0x7cb020da1,.M 0x7cb020da1]
private theorem st108 : Vr0 9 (extend rw7 15 7112) 16 sc108 = true := by decide +kernel
private def sc109 : Cert := .A 4 [52,175,958,14,47,959,26,172,57,188,152,24,756,920,178,180,153,444,43,0,155,755,193,177,179,8,158,194,195,139,154,156,198,10,90,12,91,13,733,328,329,921,330,584,960] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ceb81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [761,227,762,798,1,530,6,173] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020c41,.A 7 [227,798,761,759,778,213,678,157,219,734] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 6 [798,227,761,759,924,27,219,213,195,192,14] [.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [762,227,798,52,0,14,191,3,263,584] [.M 0x7cc889062,.M 0x7cea89062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41],.M 0x7cb020c41,.A 11 [924,227,762,798,52,926,6,173] [.M 0x7cc889062,.M 0x7cea89062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41],.M 0x7cb020da1,.M 0x7cb020c41,.A 7 [227,798,759,924,778,213,678,219,220,733] [.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020da1]
private theorem st109 : Vr0 9 (extend rw7 15 4040) 16 sc109 = true := by decide +kernel
private def sc110 : Cert := .A 3 [26,6,614,47,892,213,52,7,214,893,187,4,1,30,778,191,180,153,5,0,894,157,219,25,220,41,8,9,269,139,222,2,198,10,90,12,91,13,734,801,740,733] [.M 0x7d0a80c80,.M 0x7d0a80c80,.A 10 [747,742,783,804,806,619,805,180,693,620,961,91,962] [.M 0x7d2b80c80,.M 0x7cb120c41],.M 0x7d7043883,.A 8 [742,804,783,747,963,624,625,91,801] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7d2a80c80,.M 0x7cb120c41,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80],.A 8 [742,804,783,747,805,91,801] [.M 0x7cc889062,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7d2a80c80],.A 8 [742,804,783,745,746] [],.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.A 8 [742,804,747,964,965,749] [],.M 0x7d703b883,.A 8 [742,804,747,964,965,749] [],.A 8 [742,804,747,964,965,749] [],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d7033883,.A 10 [742,783,804,806,966,967,43,751,630,631,750,8,10,91,13,632] [.M 0x7c3034483,.M 0x7d2680c80,.M 0x7cb120c41,.M 0x7cb120da1],.A 10 [742,783,804,806,967,966,43,693,633,634,635,8,10,91,13,636] [.M 0x7d8d34483,.M 0x7c3034483,.M 0x7d2680c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1],.M 0x7d7033883,.M 0x7d7033883,.A 3 [806,783,26,7] [],.A 16 [7,14,62,968,29,693,783] [],.A 8 [742,804,783,745,746] [],.M 0x7d7033883,.A 8 [742,804,783,745,746] [],.A 8 [742,804,783,745,746] [],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d7033883,.A 16 [14,638,749,52] [],.A 8 [742,804,749,965,746,191,68] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d7033883,.M 0x7d7033883,.A 8 [742,804,749,965,746,191,68] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 1 [745,783,747,742,804,744,784,746] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,804,747,749,746,68,6,321] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7cb0191c1,.A 8 [742,804,747,750,751,749] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 1 [745,783,742,804,744,784,746] [],.M 0x7ca41c020,.M 0x7cb0191c1,.A 1 [745,783,742,804,744,784,746] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.A 8 [742,804,749,746,191,52,640] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7cb0191c1]
set_option maxHeartbeats 16000000 in
private theorem st110 : Vr0 9 (extend rw7 15 7946) 16 sc110 = true := by decide +kernel
private def sc111 : Cert := .A 4 [26,24,6,319,14,678,969,43,191,172,755,970,153,155,328,0,37,679,971,178,188,756,972,193,177,179,8,158,321,194,195,139,154,198,47,10,90,12,91,13,329,921] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ceb81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [14,7,529,26,668,761] [],.M 0x7d4f3c083,.A 16 [7,973,759,26] [],.M 0x7d8d34083,.A 6 [760,227,761,759,214,30,18,157,219,9] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d4f3c083,.A 16 [334,7,606,26,974,924] [],.M 0x7d8d34083,.A 4 [762,760,227,26,52,673,175,191,297] [.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41],.M 0x7d4f3c083,.M 0x7d8d34083,.M 0x7d4f3c083,.M 0x7d8d34083,.A 6 [760,227,759,924,214,30,18,219,220,2] [.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [761,760,762,227,1,530,68,153] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020c41,.A 1 [760,227,761,759,924,213,32,283,196,14,906] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020c41,.A 11 [924,760,762,227,52,926,68,153] [.M 0x7cca89062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cb120c41],.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020da1,.M 0x7cb020da1]
set_option maxHeartbeats 16000000 in
private theorem st111 : Vr0 9 (extend rw7 15 7050) 16 sc111 = true := by decide +kernel
private def sc112 : Cert := .A 4 [52,175,18,959,14,47,975,172,68,35,6,189,37,11,920,976,3,755,977,188,152,0,679,193,177,41,8,158,194,195,139,154,156,198,181,10,90,12,91,13,328,921,330,766] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [14,7,529,26,668,761] [],.A 16 [7,669,759,26] [],.A 16 [7,973,759,26] [],.M 0x7d8d34083,.A 11 [761,759,760,227,798,978,157,158,283,14,979] [.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.A 16 [7,532,26,762,32] [.M 0x7ca41c420],.A 16 [334,7,606,26,974,924] [],.M 0x7d8d34083,.A 6 [760,227,798,157,18,219,25,220,213,139,198,10,90,13] [.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7c3134083,.M 0x7d7133883,.M 0x7c3134083,.M 0x7d7133883,.M 0x7c3134083,.M 0x7d7133883,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1],.A 16 [7,607,759,26] [],.M 0x7d8d34083,.A 8 [760,227,759,798,321,297,283,980,220,353,158,10,7] [.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.A 8 [924,759,760,227,798,321,220,158,283,297,7] [.M 0x7d2688c80,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 1 [760,227,761,798,6,981,762,32,213,14,90,979] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 1 [760,227,761,759,798,283,32,213,180,14,979] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.A 1 [760,227,761,759,924,798,213,283,14,32] [.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [762,760,227,52,798,334,0,6] [.M 0x7cc889062,.M 0x7cb120c41],.M 0x7cb020c41,.A 1 [760,227,924,798,6,297,32,283,213,139,338,14,762] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7cb020da1,.M 0x7cb020c41,.A 1 [760,227,759,924,798,6,297,352,213,283] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020da1]
set_option maxHeartbeats 16000000 in
private theorem st112 : Vr0 9 (extend rw7 15 3978) 16 sc112 = true := by decide +kernel
private def sc113 : Cert := .A 4 [26,35,6,319,14,755,43,982,191,172,52,153,444,796,920,187,0,37,16,983,155,18,193,177,179,8,158,194,195,139,154,156,198,10,90,12,91,13,328,329,330] [.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7d4f34083,.A 1 [761,924,984,985,762,866,986,987,191,10,988,989] [.M 0x7cb120c41,.M 0x7cb120de1,.M 0x7cb120da1],.M 0x7d8d34083,.A 16 [14,7,593,990,762,26,48,986] [],.M 0x7d4f34083,.M 0x7d8d34083,.A 6 [745,984,761,924,744,986,18,27,8,198,14,13,989] [.M 0x7d8d34483,.M 0x7d4f34483,.M 0x7d8d34483],.A 16 [7,14,990,693,759,334,991] [],.M 0x7d4f34083,.M 0x7d8d34083,.M 0x7d4f34083,.M 0x7d8d34083,.A 16 [334,7,992,990,762,26,544,985] [],.M 0x7d8d34083,.A 16 [7,14,334,762,693,26,985,993] [],.M 0x7d4f34083,.A 16 [7,334,990,14,604,759] [],.M 0x7d8d34083,.A 3 [744,759,984,745,7,68] [],.A 16 [14,7,529,26,668,948] [],.M 0x7d4f34083,.A 16 [7,973,759,26] [],.M 0x7d8d34083,.A 3 [948,761,759,26,52,7,175,188,192,994] [.M 0x7d0a88c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7d4f34083,.A 16 [334,7,606,26,974,948] [],.M 0x7d8d34083,.A 3 [948,947,26,6,693,178,52,187,0,173,263,995] [.M 0x7d0a88c80,.M 0x7c3144083,.M 0x7d7143883,.M 0x7c3144083,.M 0x7c3144083,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d7133883,.M 0x7c3134083,.M 0x7c3134083,.M 0x7d7133883,.M 0x7d7133883,.M 0x7c3134083,.M 0x7c3134083,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d4f34083,.M 0x7d8d34083,.M 0x7d4f34083,.M 0x7d8d34083,.A 3 [948,759,924,26,0,7,178,3,263,996] [.M 0x7d2a88c80,.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 3 [948,761,947,26,52,7,175,188,353,192] [.M 0x7d0a88c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020c41,.A 3 [948,761,759,26,924,693,0,175] [.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020c41,.A 3 [948,947,924,26,0,7,178,3,59,263] [.M 0x7d7143883,.M 0x7d0688c80,.M 0x7d7133883,.M 0x7d7133883,.M 0x7d7133883,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020da1,.M 0x7cb020da1]
set_option maxHeartbeats 16000000 in
private theorem st113 : Vr0 9 (extend rw7 15 6986) 16 sc113 = true := by decide +kernel
private def sc114 : Cert := .A 3 [26,6,614,47,892,213,52,7,214,893,187,4,1,30,778,191,180,153,5,0,894,157,219,25,220,41,8,9,269,139,222,2,198,10,90,12,91,13,734,801,740,733] [.M 0x7d0a80c80,.M 0x7d0a80c80,.A 10 [742,783,804,806,997,768,16,998,999,1000,767,8,10,91,13,962] [.M 0x7d2b80c80,.M 0x7c3044483,.M 0x7cb120c41,.M 0x7cb120da1],.M 0x7d7043883,.A 8 [742,804,783,771,1001,624,625,8,269] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7cb120da1,.M 0x7d2a80c80],.A 3 [806,783,26,7] [],.A 8 [742,804,783,745,746] [],.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.A 16 [14,226,749,26] [],.M 0x7d703b883,.A 8 [742,804,749,965,1002,771] [],.A 8 [742,804,749,965,746,191,68] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d7033883,.A 10 [742,771,783,804,806,1003,1004,769,43,961,8,632] [.M 0x7d2680c80,.M 0x7cb120da1],.A 10 [742,783,804,806,998,997,43,7,634,1005,1006,8,10,91,13,636] [.M 0x7cc889062,.M 0x7d2680c80,.M 0x7c3034483,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1],.M 0x7d7033883,.M 0x7d7033883,.A 6 [771,783,742,804,784,770,8,269] [.M 0x7d8d34483,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7cb120c41,.M 0x7cb120da1,.M 0x7d2680c80],.A 16 [693,14,62,968,29,7,783] [],.A 6 [745,783,742,804,806,746,27,192,14,1007] [],.M 0x7d7033883,.A 6 [771,783,745,742,804,784,770,746] [],.A 8 [742,804,783,745,746] [],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d7033883,.A 8 [742,804,749,965,1002,771] [],.A 8 [742,804,749,965,746,191,68] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d7033883,.M 0x7d7033883,.A 8 [742,804,749,965,1002,771] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 1 [745,783,742,804,744,784,746] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,804,749,746,191,52,1008] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7cb0191c1,.A 8 [742,804,749,769,770,771] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 1 [745,783,742,804,744,784,746] [],.M 0x7ca41c020,.M 0x7cb0191c1,.A 1 [745,783,742,804,771,744,784,746] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.A 8 [742,804,749,746,771,6,321,191] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41],.M 0x7cb0191c1]
set_option maxHeartbeats 16000000 in
private theorem st114 : Vr0 9 (extend rw7 15 3914) 16 sc114 = true := by decide +kernel
private def sc115 : Cert := .A 4 [52,175,958,1009,14,47,959,172,26,57,188,152,756,920,1010,178,180,153,444,24,1011,43,155,193,179,8,158,194,195,139,154,156,198,10,90,12,91,13,801,329,921,330,1012] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ceb81062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [14,7,529,26,668,761] [],.M 0x7d4f34083,.A 16 [7,973,759,26] [],.M 0x7d8d34083,.A 7 [227,798,761,759,778,213,678,157,219,734] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d4f34083,.A 16 [334,7,606,26,974,924] [],.M 0x7d8d34083,.A 4 [762,227,798,52,0,673,191,3,263] [.M 0x7cc889062,.M 0x7cea89062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41],.M 0x7d4f34083,.M 0x7d8d34083,.M 0x7d4f34083,.M 0x7d8d34083,.A 7 [227,798,759,924,778,213,678,219,220,733] [.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [761,227,762,798,1,530,6,173] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020c41,.A 1 [227,761,759,924,798,175,192,820,213,283] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020c41,.A 11 [924,227,762,798,52,926,6,173] [.M 0x7cc889062,.M 0x7cea89062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41],.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020da1,.M 0x7cb020da1]
set_option maxHeartbeats 16000000 in
private theorem st115 : Vr0 9 (extend rw7 15 3018) 16 sc115 = true := by decide +kernel
private def sc86 : Cert := .A 3 [26,6,614,47,892,213,52,7,214,893,187,4,1,30,778,191,180,153,5,0,894,157,219,25,220,41,8,9,269,139,222,2,198,10,90,12,91,13,734,801,740,733] [.M 0x7d0a78c80,.M 0x7d0a78c80,sc87,.M 0x7d6f43883,sc88,sc89,sc90,.M 0x7d0778c80,.M 0x7d0778c80,.M 0x7d0778c80,sc91,.M 0x7d6f3b883,sc92,sc93,sc94,.M 0x7d6f3b883,sc95,sc96,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d6f33883,sc97,sc98,.M 0x7d6f33883,.M 0x7d6f33883,sc99,sc100,sc101,.M 0x7d6f33883,sc102,sc103,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,sc104,.M 0x7d6f33883,sc105,sc106,.M 0x7d6f33883,sc107,sc108,.M 0x7d6f33883,.M 0x7d6f33883,sc109,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,sc110,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,sc111,.M 0x7ca41bc20,.M 0x7caf191c1,sc112,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,sc113,.M 0x7ca41bc20,.M 0x7caf191c1,sc114,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7caf191c1,sc115,.M 0x7caf191c1]
set_option maxHeartbeats 16000000 in
private theorem st86 : Vr0 10 rw7 15 sc86 = true := by
  refine verify_ask_split (surv := [7176,5640,6408,5384,3336,7432,7944,3208,1672,7816,2440,1416,3464,7560,7048,6024,3976,8072,6216,5192,3144,7240,4680,1608,5704,7752,4424,2376,6472,1352,5448,3400,7496,6984,5960,3912,8008,7368,6856,5832,3784,7880,6600,5576,3528,7624,5064,3016,7112,1992,6088,4040,10,7690,7434,6922,5898,3850,7946,7306,6794,5770,3722,7818,6538,5514,3466,7562,5002,2954,7050,1930,6026,3978,7242,6730,5706,3658,7754,6474,5450,3402,7498,4938,2890,6986,1866,5962,3914,6346,5322,3274,7370,4810,2762,6858,1738,5834,3786,4554,2506,6602,1482,5578,3530,970,5066,3018,1994]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : Vr0 9 (extend rw7 15 7176) 16 (.M 0x7d0a78c80) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5640) 16 (.M 0x7d0a78c80) = true),st87,(by decide +kernel : Vr0 9 (extend rw7 15 5384) 16 (.M 0x7d6f43883) = true),st88,st89,st90,(by decide +kernel : Vr0 9 (extend rw7 15 3208) 16 (.M 0x7d0778c80) = true),(by decide +kernel : Vr0 9 (extend rw7 15 1672) 16 (.M 0x7d0778c80) = true),(by decide +kernel : Vr0 9 (extend rw7 15 7816) 16 (.M 0x7d0778c80) = true),st91,(by decide +kernel : Vr0 9 (extend rw7 15 1416) 16 (.M 0x7d6f3b883) = true),st92,st93,st94,(by decide +kernel : Vr0 9 (extend rw7 15 6024) 16 (.M 0x7d6f3b883) = true),st95,st96,(by decide +kernel : Vr0 9 (extend rw7 15 6216) 16 (.M 0x7d0678c80) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5192) 16 (.M 0x7d0678c80) = true),(by decide +kernel : Vr0 9 (extend rw7 15 3144) 16 (.M 0x7d0678c80) = true),(by decide +kernel : Vr0 9 (extend rw7 15 7240) 16 (.M 0x7d0678c80) = true),(by decide +kernel : Vr0 9 (extend rw7 15 4680) 16 (.M 0x7d0678c80) = true),(by decide +kernel : Vr0 9 (extend rw7 15 1608) 16 (.M 0x7d0678c80) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5704) 16 (.M 0x7d0678c80) = true),(by decide +kernel : Vr0 9 (extend rw7 15 7752) 16 (.M 0x7d0678c80) = true),(by decide +kernel : Vr0 9 (extend rw7 15 4424) 16 (.M 0x7d6f33883) = true),st97,st98,(by decide +kernel : Vr0 9 (extend rw7 15 1352) 16 (.M 0x7d6f33883) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5448) 16 (.M 0x7d6f33883) = true),st99,st100,st101,(by decide +kernel : Vr0 9 (extend rw7 15 5960) 16 (.M 0x7d6f33883) = true),st102,st103,(by decide +kernel : Vr0 9 (extend rw7 15 7368) 16 (.M 0x7d0678c80) = true),(by decide +kernel : Vr0 9 (extend rw7 15 6856) 16 (.M 0x7d0678c80) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5832) 16 (.M 0x7d0678c80) = true),(by decide +kernel : Vr0 9 (extend rw7 15 3784) 16 (.M 0x7d0678c80) = true),(by decide +kernel : Vr0 9 (extend rw7 15 7880) 16 (.M 0x7d0678c80) = true),st104,(by decide +kernel : Vr0 9 (extend rw7 15 5576) 16 (.M 0x7d6f33883) = true),st105,st106,(by decide +kernel : Vr0 9 (extend rw7 15 5064) 16 (.M 0x7d6f33883) = true),st107,st108,(by decide +kernel : Vr0 9 (extend rw7 15 1992) 16 (.M 0x7d6f33883) = true),(by decide +kernel : Vr0 9 (extend rw7 15 6088) 16 (.M 0x7d6f33883) = true),st109,(by decide +kernel : Vr0 9 (extend rw7 15 10) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 7690) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 7434) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 6922) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5898) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 3850) 16 (.M 0x7ca41bc20) = true),st110,(by decide +kernel : Vr0 9 (extend rw7 15 7306) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 6794) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5770) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 3722) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 7818) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 6538) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5514) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 3466) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 7562) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5002) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 2954) 16 (.M 0x7ca41bc20) = true),st111,(by decide +kernel : Vr0 9 (extend rw7 15 1930) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 6026) 16 (.M 0x7caf191c1) = true),st112,(by decide +kernel : Vr0 9 (extend rw7 15 7242) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 6730) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5706) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 3658) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 7754) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 6474) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5450) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 3402) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 7498) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 4938) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 2890) 16 (.M 0x7ca41bc20) = true),st113,(by decide +kernel : Vr0 9 (extend rw7 15 1866) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5962) 16 (.M 0x7caf191c1) = true),st114,(by decide +kernel : Vr0 9 (extend rw7 15 6346) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5322) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 3274) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 7370) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 4810) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 2762) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 6858) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 1738) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5834) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 3786) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 4554) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 2506) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 6602) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 1482) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5578) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 3530) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 970) 16 (.M 0x7ca41bc20) = true),(by decide +kernel : Vr0 9 (extend rw7 15 5066) 16 (.M 0x7caf191c1) = true),st115,(by decide +kernel : Vr0 9 (extend rw7 15 1994) 16 (.M 0x7caf191c1) = true)⟩
private def sc116 : Cert := .A 3 [0,1,4,1013,178,7,196,258,733,219,173,1014,220,187,1015,27,179,8,9,139,2,10,12,91,13] [.M 0x7d2a78c80,.A 15 [7,14,490,26,904] [.M 0x7dac7c080],.M 0x7d2778c80,.M 0x7d2778c80,.M 0x7d6f3b883,.A 15 [14,918,52,919,32] [.M 0x7c477c080],.A 4 [0,178,14,152,26,6,155,172,678,358,153,679,187,47,177,41,179,8,158,139,154,156,263,10,12,91,13,355,356,1016,357,922,923] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2f3c083,.M 0x7c2f3c083,.M 0x7d8d34083,.M 0x7c2f3c083,.M 0x7c2f3c083,.M 0x7d8d34083,.M 0x7c2f3c083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 12 [761,760,227,759,800,177,219,1017,43,213] [.M 0x7cc889062,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [760,227,759,924,214,30,18,219,220,2] [.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020c41,.A 12 [1018,760,227,924,479,220,355,1017,68,213] [.M 0x7cc889062,.M 0x7d5133883,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7cb020da1],.M 0x7d0678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d6f33883,.A 15 [693,14,494,26,52,544] [.M 0x7c467c080],.A 4 [0,178,14,152,26,6,155,172,678,358,153,679,187,47,177,41,179,8,158,139,154,156,263,10,12,91,13,355,356,1016,357,843,946] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 3 [761,948,0,949,26,1013,175,353,356] [.M 0x7d0688c80,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 3 [948,759,924,26,0,949,178,3,263] [.M 0x7d2a88c80,.M 0x7d0688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020c41,.A 3 [1018,948,1,949,26,210,178,179,52] [.M 0x7d2688c80,.M 0x7ca41c420],.M 0x7cb020da1],.M 0x7d0678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d4f33883,.M 0x7d6f33883,.M 0x7d6f33883,.A 4 [0,178,14,152,26,6,155,172,678,358,153,679,187,47,177,41,179,8,158,139,154,156,263,10,12,91,13,355,356,1016,357,584,960] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7c2f34083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 6 [761,798,227,759,800,219,156,1019,213,47] [.M 0x7ce889062,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 7 [227,798,759,924,778,213,678,219,220,733] [.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020c41,.A 6 [1018,798,227,924,479,220,357,1019,213,6] [.M 0x7ce889062,.M 0x7d5133883,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7cb020da1],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 3 [0,1,4,1013,178,7,196,258,733,219,173,1014,220,187,1015,27,179,8,9,139,2,10,12,91,13] [.M 0x7d2a80c80,.A 16 [7,14,26,225,642,1020] [],.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d703b883,.A 8 [742,804,803,747,964,965,749] [],.A 8 [742,804,803,747,964,965,749] [],.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d7033883,.A 16 [7,693,14,26,644,52,750] [],.A 12 [742,783,1021,803,786,804,1022,27,14,91,13,966] [],.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d5033883,.M 0x7d7033883,.M 0x7d7033883,.A 8 [742,804,803,749,965,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 1 [742,783,747,1021,805,213,693,803,91,804] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.A 1 [742,747,749,1021,751,750,213,14] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.A 1 [742,783,1021,803,187,744,804,8,91,750] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.M 0x7cb0191c1],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7caf191c1,.A 4 [0,178,14,152,26,6,155,172,678,358,1023,153,679,47,1024,177,41,213,179,8,158,139,154,156,10,12,91,13,355,1016,357] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [14,7,529,62,605,761] [],.A 16 [7,606,26,974,32,759] [],.M 0x7d8d34083,.A 8 [760,227,759,798,297,180,530,1025,220,10,7] [.M 0x7d2688c80,.M 0x7d2688c80,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.A 16 [7,607,52,1026,1018] [],.M 0x7d8d34083,.A 10 [760,227,924,798,1027,158,191,14,219,139,52] [.M 0x7d2688c80,.M 0x7d7133883,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 1 [761,760,227,798,180,361,213,6] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020c41,.A 1 [760,227,759,924,798,6,297,361,213,283] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020da1,.M 0x7cb020c41,.A 1 [1018,760,227,798,191,14,213,180] [.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7cb1191c1],.M 0x7cb020da1],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7caf191c1,.A 3 [0,1,4,1013,178,7,196,258,733,219,173,1014,220,187,1015,27,179,8,9,139,2,10,12,91,13] [.M 0x7d2a80c80,.A 16 [693,7,14,26,225,171,767] [],.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d703b883,.A 8 [742,804,803,749,965,1002,771] [],.A 8 [742,804,803,749,965,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d7033883,.A 16 [693,14,26,644,52,544,1028] [],.A 6 [742,783,1021,803,18,804,1029,27,8,14,13,997] [],.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d5033883,.M 0x7d7033883,.M 0x7d7033883,.A 6 [742,771,749,965,1002,1021,213,14] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 1 [742,783,1021,803,187,744,804,8,91,767] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.A 1 [742,749,1021,771,770,769,187,14] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.A 1 [742,783,1021,771,769,187,7,803,8,804] [],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.M 0x7cb0191c1],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7caf191c1,.M 0x7caf191c1]
set_option maxHeartbeats 16000000 in
private theorem st116 : Vr0 10 (extend rw5 14 5074) 15 sc116 = true := by decide +kernel
private def sc57 : Cert := .A 4 [0,178,152,26,14,6,155,172,678,153,679,187,47,177,41,179,8,158,139,154,156,263,10,12,91,13] [.M 0x7cca71062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7cca71062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7cc871062,.M 0x7cc871062,sc58,.M 0x7d8d33883,sc59,sc60,.M 0x7d8d33883,sc61,.M 0x7d8d33883,sc62,sc63,.M 0x7d8d33883,sc64,sc65,sc66,.M 0x7d8d33883,sc67,sc68,.M 0x7d8d33883,sc69,.M 0x7d8d33883,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,sc70,.M 0x7cae20c41,.M 0x7cae20c41,sc86,.M 0x7cae20da1,.M 0x7cae20c41,sc116,.M 0x7cae20da1]
set_option maxHeartbeats 16000000 in
private theorem st57 : Vr0 11 rw5 14 sc57 = true := by
  refine verify_ask_split (surv := [7184,5392,3344,7440,7952,3216,1424,3472,7568,6032,3984,8080,5200,3152,7248,4432,1360,5456,3408,7504,5968,3920,8016,7376,5584,3536,7632,5072,2000,6096,4048,18,7442,5906,3858,7954,7314,5522,3474,7570,5010,1938,6034,3986,7250,5458,3410,7506,4946,1874,5970,3922,5330,3282,7378,4562,1490,5586,3538,978,5074,2002]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : Vr0 10 (extend rw5 14 7184) 15 (.M 0x7cca71062) = true),(by decide +kernel : Vr0 10 (extend rw5 14 5392) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw5 14 3344) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw5 14 7440) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw5 14 7952) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw5 14 3216) 15 (.M 0x7cca71062) = true),(by decide +kernel : Vr0 10 (extend rw5 14 1424) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw5 14 3472) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw5 14 7568) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw5 14 6032) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw5 14 3984) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw5 14 8080) 15 (.M 0x7cc871062) = true),st58,(by decide +kernel : Vr0 10 (extend rw5 14 3152) 15 (.M 0x7d8d33883) = true),st59,st60,(by decide +kernel : Vr0 10 (extend rw5 14 1360) 15 (.M 0x7d8d33883) = true),st61,(by decide +kernel : Vr0 10 (extend rw5 14 3408) 15 (.M 0x7d8d33883) = true),st62,st63,(by decide +kernel : Vr0 10 (extend rw5 14 3920) 15 (.M 0x7d8d33883) = true),st64,st65,st66,(by decide +kernel : Vr0 10 (extend rw5 14 3536) 15 (.M 0x7d8d33883) = true),st67,st68,(by decide +kernel : Vr0 10 (extend rw5 14 2000) 15 (.M 0x7d8d33883) = true),st69,(by decide +kernel : Vr0 10 (extend rw5 14 4048) 15 (.M 0x7d8d33883) = true),(by decide +kernel : Vr0 10 (extend rw5 14 18) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 7442) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 5906) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 3858) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 7954) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 7314) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 5522) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 3474) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 7570) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 5010) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 1938) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 6034) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 3986) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 7250) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 5458) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 3410) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 7506) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 4946) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 1874) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 5970) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 3922) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 5330) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 3282) 15 (.M 0x7cae20c41) = true),st70,(by decide +kernel : Vr0 10 (extend rw5 14 4562) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw5 14 1490) 15 (.M 0x7cae20c41) = true),st86,(by decide +kernel : Vr0 10 (extend rw5 14 3538) 15 (.M 0x7cae20da1) = true),(by decide +kernel : Vr0 10 (extend rw5 14 978) 15 (.M 0x7cae20c41) = true),st116,(by decide +kernel : Vr0 10 (extend rw5 14 2002) 15 (.M 0x7cae20da1) = true)⟩
private def rw8 : Rows := extend rw0 13 1994
private def sc118 : Cert := .A 14 [14,7,62,452,453] [.M 0x7ca41bc20]
private theorem st118 : Vr0 10 (extend rw8 14 7376) 15 sc118 = true := by decide +kernel
private def sc119 : Cert := .A 14 [14,7,26,1032,1033,338] [.M 0x7ca41bc20]
private theorem st119 : Vr0 10 (extend rw8 14 6608) 15 sc119 = true := by decide +kernel
private def sc120 : Cert := .A 3 [52,3,278,24,68,7,5,214,1034,188,6,297,30,157,8,9,221,269,222,180,338,2,198,10,90,12,13,1035,1036,1037,1038,1039,455,741] [.M 0x7d0a78c80,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7d0678c80,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 3 [52,3,278,24,68,7,5,214,1034,188,6,297,30,157,8,9,221,269,222,180,338,2,198,10,90,12,13,1035,1036,1037,1038,1039,455,741] [.M 0x7d0a80c80,.M 0x7c3043883,.M 0x7c3043883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,747,746,748,6,68,26] [.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,1040,746,752,191,52,153] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.A 8 [742,1040,746,752,178,26,191,153] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 3 [742,24,62,187,283,214,1035,657,3,175,7,30,1037,157,219,25,9,221,52,222,90,1038,455] [.M 0x7d0a88c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 3 [742,52,24,6,9,188,1035,221,3,62,7,1037,157,68,222,37,90,1038,455] [.M 0x7d0a88c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420]],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 4 [52,35,1041,14,189,180,983,191,3,444,172,1042,1043,0,1031,283,47,18,8,158,194,195,156,198,10,11,90,12,91,13,1037,455] [.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [14,758,7,529,26,353,741] [],.M 0x7d4f34083,.M 0x7d8d34083,.A 7 [1044,761,759,0,35,9,57,1045,1046,157,196] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d4f34083,.M 0x7d8d34083,.A 4 [762,1044,52,0,1041,758,191,3,1030,263,1039] [.M 0x7cc889062,.M 0x7cea89062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d8d34083,.M 0x7d4f34083,.M 0x7d6d34083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [761,1044,762,1,530,191,3,1036,1039] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020da1],.M 0x7ca41bc20,.A 4 [52,35,175,319,14,1047,1048,43,191,172,180,152,1049,1050,0,444,173,6,283,11,18,1030,193,177,179,8,158,269,194,195,139,154,156,198,10,90,12,91,13,455,1051] [.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cca81062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [14,758,7,529,26,353,741] [],.A 16 [7,669,759,26,741] [],.M 0x7d6d34083,.M 0x7d8d34083,.A 7 [1044,798,761,759,1052,213,1053,157,219,1045] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 16 [758,7,532,26,762,741] [],.M 0x7d6d34083,.M 0x7d8d34083,.A 4 [762,1044,798,52,0,758,191,3,263] [.M 0x7cc889062,.M 0x7cea89062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41],.M 0x7d6d34083,.M 0x7d8d34083,.A 9 [759,1044,798,62,26,158,283,195,180,763,156,47] [.M 0x7cc989062,.M 0x7ce989062,.M 0x7ce989062,.M 0x7ce989062,.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7d6d34083,.M 0x7d6d34083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [761,1044,762,798,1,530,6,173] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020c41,.A 7 [1044,798,761,759,1052,213,1053,157,219,1045] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [762,1044,798,52,0,758,191,3,263] [.M 0x7cc889062,.M 0x7cea89062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41],.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020da1,.M 0x7cb020da1],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 4 [24,26,319,14,6,1049,1009,43,191,152,172,1011,3,444,1054,47,155,1042,178,179,8,158,283,195,139,156,198,10,90,12,13,455,1012] [.M 0x7cc981062,.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [14,758,7,529,26,353,741] [],.M 0x7d4f34083,.M 0x7d6d34083,.M 0x7d8d34083,.A 12 [798,761,759,26,52,187,1037,157,1055,68,219] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d4f34083,.M 0x7d6d34083,.M 0x7d8d34083,.A 4 [762,798,24,52,319,758,6,189,173,297,2] [.M 0x7cc889062,.M 0x7cea89062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7d8d34483,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1],.M 0x7d6d34083,.M 0x7d8d34083,.M 0x7d4f34083,.M 0x7d6d34083,.M 0x7d6d34083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 8 [761,762,798,1,530,173,6,269,2] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7d8d34483,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1],.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020de1,.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020da1,.M 0x7cb020da1],.A 3 [52,3,278,24,68,7,5,214,1034,188,6,297,30,157,8,9,221,269,222,180,338,2,198,10,90,12,13,1035,1036,1037,1038,1039,455,741] [.M 0x7d0a80c80,.M 0x7c3043883,.M 0x7c3043883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 3 [742,52,24,6,9,188,1035,221,3,62,7,1037,157,68,222,37,90,1038,455] [.M 0x7d0a88c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 3 [742,52,62,6,9,57,1034,1056,16,68,221,196,7,157,222,192,90,1035,1045,1037,1057,1038,455] [.M 0x7d0a88c80,.M 0x7d0788c80,.M 0x7d0788c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.A 8 [742,746,771,777,191,52,153,11] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,746,771,777,173,24,6] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1],.A 8 [742,1058,746,1059,3,26,11] [.M 0x7cb120c41]]]
set_option maxHeartbeats 16000000 in
private theorem st120 : Vr0 10 (extend rw8 14 7632) 15 sc120 = true := by decide +kernel
private def sc121 : Cert := .A 3 [52,173,278,1,7,68,9,4,1036,6,269,30,1037,157,8,2,192,198,181,10,12,13,1039,477,1060] [.M 0x7d2a78c80,.M 0x7c2f43883,.M 0x7d0678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7d0678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7d2678c80,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7c2f33883,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 3 [52,173,278,1,7,68,9,4,1036,6,269,30,1037,157,8,2,192,198,181,10,12,13,1039,477,1060] [.M 0x7d2a80c80,.M 0x7c3043883,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,747,1021,748,803,180] [.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d5033883,.M 0x7ca41c020,.A 11 [742,1040,752,1021,803,68,27,660,57,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d5033883,.A 8 [742,1021,803,158,8,180,156,12,13] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7d6d34483,.M 0x7d8d34483,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1]],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7d4f33883,.M 0x7ca41bc20,.A 3 [1,68,210,0,213,7,353,153,214,1036,1061,57,278,3,173,52,4,1062,1063,157,219,220,8,9,269,139,2,198,181,10,12,91,13,1037,1039,477,1060,1064] [.M 0x7d2a80c80,.M 0x7d2a80c80,.M 0x7c3043883,.M 0x7d0780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7d2780c80,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7c303b883,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 11 [742,1040,752,1021,803,68,27,1065,57,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d503b883,.M 0x7ca41c020,.A 8 [742,1021,803,177,8,158,139,180,154,156,12,91,13] [.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7d6d34483,.M 0x7d6d34483,.M 0x7d8d34483,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1],.A 11 [742,1021,771,777,7,803,68,26,8] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d5033883,.M 0x7ca41c020,.A 6 [742,1040,752,1021,1066,803,213,171,57,12] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.A 6 [742,771,1040,752,1021,1066,803,213] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d5033883,.M 0x7d5033883,.A 6 [742,771,1021,777,803,68,27,1065,213,8] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1,.M 0x7ca41c420]],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7d4f33883,.A 3 [52,173,278,1,7,68,9,4,1036,6,269,30,1037,157,8,2,192,198,181,10,12,13,1039,477,1060] [.M 0x7d2a80c80,.M 0x7c3043883,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7c3033883,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [742,1021,803,158,8,180,156,12,13] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7d6d34483,.M 0x7d8d34483,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d5033883,.M 0x7ca41c020,.A 6 [742,771,1021,777,803,68,27,660,213,8] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d5033883,.A 8 [742,1058,1021,803,1059,180] [.M 0x7cb120c41,.M 0x7cb120da1]]]
set_option maxHeartbeats 16000000 in
private theorem st121 : Vr0 10 (extend rw8 14 7120) 15 sc121 = true := by decide +kernel
private def sc122 : Cert := .A 4 [52,24,191,189,14,1030,155,158,3,1031,195,47,68,8,297,156,198,10,12,13] [.M 0x7cc879062,.M 0x7cc879062,.M 0x7cea79062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.A 15 [14,62,7,562,563] [.M 0x7ca41c020],.A 15 [14,7,26,649,1067,338] [.M 0x7ca41c020],.M 0x7d8d33c83,.A 3 [52,3,278,7,188,0,5,214,1034,68,6,1068,30,24,157,8,9,221,269,222,2,198,10,90,12,13,1035,1036,1037,1038,1039,568,569] [.M 0x7d0a80c80,.M 0x7c3043c83,.M 0x7c3043c83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [229,228,851,52,191,297,1036,353] [.M 0x7cc889062,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [229,1069,851,1,530,191,3,1036,1039] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.A 8 [229,1069,851,848,1,530,6,173] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [229,851,848,1,530,173,6,269,2] [.M 0x7cc889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7d8d34483,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120da1],.A 8 [229,1070,851,0,263,2,153,353,11] [.M 0x7ce889062,.M 0x7cb120c41]],.M 0x7d8d33c83,.A 3 [52,1,7,188,278,5,9,153,1036,68,269,30,1037,157,8,2,192,198,10,12,13,1039,658,659] [.M 0x7d2a80c80,.M 0x7c3043c83,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 10 [229,228,1069,230,311,158,9,180,196,14,32] [.M 0x7cc889062,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d5033c83,.M 0x7ca41c020,.A 6 [229,848,1069,230,27,858,195,157,219,213,611,156,14,47] [.M 0x7ce889062,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d5033c83,.A 10 [229,1070,230,848,1071,156,1037,68,180,14,32] [.M 0x7d6d34483,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120da1,.M 0x7ca41c420,.M 0x7ca41c420]],.M 0x7d6d33c83,.M 0x7d8d33c83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [52,24,191,189,14,1030,155,158,3,1031,195,47,68,8,297,156,198,10,12,13] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [14,62,7,529,605,1072] [],.A 6 [161,317,162,316,169,861,1073] [],.M 0x7d8d34083,.A 6 [161,317,162,316,169,861,1073] [],.M 0x7d8d34083,.A 10 [169,161,1074,861,6,180,14,316,317] [.M 0x7ca41c420],.M 0x7d6d34083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 1 [162,161,1074,863,316,32,317,198,14] [],.M 0x7cb020c41,.A 1 [161,162,169,1074,1075,180,663,316,90,317] [],.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020da1],.M 0x7caf20c41,.A 4 [52,24,189,1041,3,14,283,444,665,195,173,1030,153,1042,667,8,297,2,156,198,10,90,12,13,1039] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [14,7,26,529,668,1076] [],.A 6 [161,317,316,169,882,883,183] [],.M 0x7d8d34083,.A 6 [161,317,316,169,882,883,183] [],.A 16 [14,671,7,26,532,0,1077] [],.M 0x7d8d34083,.A 10 [161,162,1074,316,1078,317,1079,297,14,90,13,873] [],.M 0x7d8d34083,.A 6 [161,317,316,183,883,10] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d6d34083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 1 [161,162,169,1074,1080,180,671,316,90,317] [],.M 0x7cb020c41,.A 1 [161,169,183,1074,1081,1077,180,14] [],.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020c41,.A 1 [161,162,1074,316,153,167,317,198,90,1077] [],.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020da1],.M 0x7caf20c41,.M 0x7caf20da1,.M 0x7caf20c41,.M 0x7caf20da1,.M 0x7caf20da1]
set_option maxHeartbeats 16000000 in
private theorem st122 : Vr0 10 (extend rw8 14 7378) 15 sc122 = true := by decide +kernel
private def sc123 : Cert := .A 4 [52,24,189,1041,3,14,283,444,1082,195,173,1030,153,1042,1083,8,297,2,156,198,10,90,12,13,1039] [.M 0x7cc879062,.M 0x7cc879062,.M 0x7cea79062,.M 0x7ce979062,.M 0x7ce979062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.M 0x7ce879062,.A 15 [14,7,562,26,1084] [.M 0x7ca41c020],.A 15 [7,1085,26,1086,32] [.M 0x7ca41c020],.M 0x7d8d33c83,.A 3 [52,3,7,278,0,68,5,214,1034,1087,188,1088,153,30,157,8,9,221,269,222,2,198,263,10,90,12,13,1036,1037,1038,1039,1089,1090] [.M 0x7d2a80c80,.M 0x7c304bc83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d5033883,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d5033883,.M 0x7d5033883,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 10 [228,229,230,1069,311,158,9,1091,180,196] [.M 0x7cc889062,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.M 0x7ca41c020,.A 7 [1069,848,229,230,1092,213,1093,157,219,1045] [.M 0x7d0688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.A 10 [1070,229,230,848,1071,156,1037,1091,68,180] [.M 0x7d6d34483,.M 0x7d0688c80,.M 0x7cb120c41,.M 0x7cb120da1,.M 0x7ca41c420,.M 0x7ca41c420]],.A 15 [1094,7,649,26,650] [.M 0x7ca41c020],.M 0x7d8d33c83,.A 3 [52,3,7,278,0,68,5,214,1034,1087,188,1088,153,30,157,8,9,221,269,222,2,198,263,10,90,12,13,1036,1037,1038,1039,568,569] [.M 0x7c3043c83,.M 0x7c3043c83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d5033883,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7d5033883,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d5033883,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7d5033883,.M 0x7d5033883,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 4 [228,851,52,1095,0,1041,171,6,1036] [.M 0x7cc889062,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.M 0x7ca41c020,.A 4 [851,1069,848,52,0,1095,191,3,263] [.M 0x7cc889062,.M 0x7cea89062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.A 4 [1070,851,24,1095,0,319,26,2,153] [.M 0x7ce889062,.M 0x7cb120c41]],.M 0x7d8d33c83,.A 3 [52,3,7,278,0,68,5,214,1034,1087,188,1088,153,30,157,8,9,221,269,222,2,198,263,10,90,12,13,1036,1037,1038,1039,658,659] [.M 0x7d2a80c80,.M 0x7c3043c83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d5033883,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d5033883,.M 0x7d5033883,.M 0x7c3033c83,.M 0x7c3033c83,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 8 [228,1096,230,1069,311,158,269,1097,180,11] [.M 0x7cc889062,.M 0x7d2688c80,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.M 0x7ca41c020,.A 7 [1069,848,230,1096,1092,213,1093,157,220,1098] [.M 0x7d2688c80,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.A 8 [1070,1096,230,848,1071,297,1039,68,180,156,7] [.M 0x7d6d34483,.M 0x7d2688c80,.M 0x7cb120c41,.M 0x7cb120da1,.M 0x7ca41c420,.M 0x7ca41c420]],.M 0x7d6d33c83,.M 0x7d8d33c83,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [52,24,189,1041,3,14,283,444,1082,195,173,1030,153,1042,1083,8,297,2,156,198,10,90,12,13,1039] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [14,7,26,529,668,1076] [],.A 6 [161,317,316,169,882,883,183] [],.M 0x7d8d34083,.A 6 [161,317,316,169,882,883,183] [],.A 16 [14,1094,7,26,532,0,1099] [],.M 0x7d8d34083,.A 10 [161,162,1074,316,1100,317,1101,297,14,90,13,873] [],.M 0x7d8d34083,.A 6 [161,317,316,183,883,10] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.M 0x7d6d34083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 1 [161,162,169,1074,1102,180,1094,316,90,317] [],.M 0x7cb020c41,.A 1 [161,169,183,1074,1103,1099,180,14] [],.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020c41,.A 1 [161,162,1074,316,153,167,317,198,90,1099] [],.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020da1],.M 0x7caf20c41,.A 3 [52,3,7,278,0,68,5,214,1034,1087,1104,188,1088,30,1105,157,8,9,221,269,222,180,2,198,10,90,12,13,1037,1038,1039] [.A 16 [14,225,18,35,1106,228] [],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d5033883,.A 16 [14,644,52,1107,32,1069] [],.A 6 [1069,229,230,1096,611,57,18,1108,156,14,12] [.M 0x7ce889062,.M 0x7ce889062,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d0680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d2680c80,.M 0x7d5033883,.M 0x7d5033883,.A 16 [14,1109,26,608,1070] [],.A 11 [229,230,1096,848,1110,157,187,7,8,26,158] [.M 0x7ce889062,.M 0x7d8d34483,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 1 [228,229,230,1096,57,1066,68,180] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.M 0x7ca41c020,.A 1 [1069,229,230,1096,848,68,611,1066,213,180] [.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7ca41c420],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cb0191c1,.A 1 [1070,229,230,1096,187,7,57,180] [.M 0x7cb120c41,.M 0x7cb120da1,.M 0x7ca41c420]],.M 0x7caf20c41,.M 0x7caf20da1,.M 0x7caf20c41,.A 4 [52,24,189,1041,3,14,283,444,1082,195,173,1030,153,1042,1083,8,297,2,156,198,10,90,12,13,1039] [.M 0x7cc881062,.M 0x7cc881062,.M 0x7cea81062,.M 0x7ce981062,.M 0x7ce981062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.M 0x7ce881062,.A 16 [1094,14,7,26,529,353,1111] [],.A 6 [161,317,316,183,883,1112,362] [],.M 0x7d8d34083,.A 6 [161,317,316,183,883,10] [.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7ca41c420],.A 16 [1094,7,26,532,672,1113] [],.M 0x7d8d34083,.A 8 [161,162,1074,316,530,317,1068,297,198,7,13,1114] [],.M 0x7d8d34083,.A 6 [161,317,316,183,883,1112,362] [],.M 0x7d6d34083,.M 0x7d8d34083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 1 [161,162,1074,316,153,167,317,198,90,1111] [],.M 0x7cb020c41,.A 1 [161,183,362,1074,1115,1116,153,14] [],.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020c41,.A 1 [161,162,362,1074,1116,153,14,316,198,317] [],.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020c41,.M 0x7cb020da1,.M 0x7cb020da1],.M 0x7caf20c41,.M 0x7caf20da1,.M 0x7caf20c41,.M 0x7caf20da1,.M 0x7caf20da1]
set_option maxHeartbeats 16000000 in
private theorem st123 : Vr0 10 (extend rw8 14 6610) 15 sc123 = true := by decide +kernel
private def sc117 : Cert := .A 4 [52,24,191,189,14,1030,155,158,3,1031,195,47,68,8,297,156,198,10,12,13] [.M 0x7cc871062,.M 0x7cc871062,.M 0x7cea71062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,.M 0x7ce871062,sc118,sc119,.M 0x7d8d33883,sc120,.M 0x7d8d33883,sc121,.M 0x7d6d33883,.M 0x7d8d33883,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,sc122,.M 0x7cae20c41,sc123,.M 0x7cae20c41,.M 0x7cae20da1,.M 0x7cae20c41,.M 0x7cae20da1,.M 0x7cae20da1]
set_option maxHeartbeats 16000000 in
private theorem st117 : Vr0 11 rw8 14 sc117 = true := by
  refine verify_ask_split (surv := [3344,7952,3152,2384,1360,3408,7504,6992,3920,8016,7376,6608,3536,7632,3024,7120,2000,4048,18,7442,6930,3858,7954,7250,6482,3410,7506,2898,6994,1874,3922,6354,3282,7378,2514,6610,1490,3538,978,3026,2002]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨(by decide +kernel : Vr0 10 (extend rw8 14 3344) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw8 14 7952) 15 (.M 0x7cc871062) = true),(by decide +kernel : Vr0 10 (extend rw8 14 3152) 15 (.M 0x7cea71062) = true),(by decide +kernel : Vr0 10 (extend rw8 14 2384) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw8 14 1360) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw8 14 3408) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw8 14 7504) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw8 14 6992) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw8 14 3920) 15 (.M 0x7ce871062) = true),(by decide +kernel : Vr0 10 (extend rw8 14 8016) 15 (.M 0x7ce871062) = true),st118,st119,(by decide +kernel : Vr0 10 (extend rw8 14 3536) 15 (.M 0x7d8d33883) = true),st120,(by decide +kernel : Vr0 10 (extend rw8 14 3024) 15 (.M 0x7d8d33883) = true),st121,(by decide +kernel : Vr0 10 (extend rw8 14 2000) 15 (.M 0x7d6d33883) = true),(by decide +kernel : Vr0 10 (extend rw8 14 4048) 15 (.M 0x7d8d33883) = true),(by decide +kernel : Vr0 10 (extend rw8 14 18) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 7442) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 6930) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 3858) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 7954) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 7250) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 6482) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 3410) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 7506) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 2898) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 6994) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 1874) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 3922) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 6354) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 3282) 15 (.M 0x7cae20c41) = true),st122,(by decide +kernel : Vr0 10 (extend rw8 14 2514) 15 (.M 0x7cae20c41) = true),st123,(by decide +kernel : Vr0 10 (extend rw8 14 1490) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 3538) 15 (.M 0x7cae20da1) = true),(by decide +kernel : Vr0 10 (extend rw8 14 978) 15 (.M 0x7cae20c41) = true),(by decide +kernel : Vr0 10 (extend rw8 14 3026) 15 (.M 0x7cae20da1) = true),(by decide +kernel : Vr0 10 (extend rw8 14 2002) 15 (.M 0x7cae20da1) = true)⟩
private def r0c0 : Cert := .A 3 [0,1,2,3,4,5,6,7,8,9,10,11,12,13] [sc0,sc1,sc2,sc3,sc4,sc5,sc6,sc7,sc8,sc9,sc10,sc14,sc15,sc16,sc17,sc18,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,sc22,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,sc57,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,sc117]
set_option maxHeartbeats 16000000 in
private theorem r0t0 : Vr0 12 rw0 13 r0c0 = true := by
  refine verify_ask_split (surv := [7176,3336,7432,7944,3144,7240,1352,3400,7496,3912,8008,7368,3528,7624,1992,4040,10,7434,3850,7946,7242,3402,7498,1866,3914,3274,7370,1482,3530,970,1994]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨st0,st1,st2,st3,st4,st5,st6,st7,st8,st9,st10,st14,st15,st16,st17,st18,(by decide +kernel : Vr0 11 (extend rw0 13 10) 14 (.M 0x7ca41b420) = true),(by decide +kernel : Vr0 11 (extend rw0 13 7434) 14 (.M 0x7ca41b420) = true),(by decide +kernel : Vr0 11 (extend rw0 13 3850) 14 (.M 0x7ca41b420) = true),st22,(by decide +kernel : Vr0 11 (extend rw0 13 7242) 14 (.M 0x7ca41b420) = true),(by decide +kernel : Vr0 11 (extend rw0 13 3402) 14 (.M 0x7ca41b420) = true),(by decide +kernel : Vr0 11 (extend rw0 13 7498) 14 (.M 0x7ca41b420) = true),(by decide +kernel : Vr0 11 (extend rw0 13 1866) 14 (.M 0x7ca41b420) = true),st57,(by decide +kernel : Vr0 11 (extend rw0 13 3274) 14 (.M 0x7ca41b420) = true),(by decide +kernel : Vr0 11 (extend rw0 13 7370) 14 (.M 0x7ca41b420) = true),(by decide +kernel : Vr0 11 (extend rw0 13 1482) 14 (.M 0x7ca41b420) = true),(by decide +kernel : Vr0 11 (extend rw0 13 3530) 14 (.M 0x7ca41b420) = true),(by decide +kernel : Vr0 11 (extend rw0 13 970) 14 (.M 0x7ca41b420) = true),st117⟩
private def roundCerts0 : List (List ℕ × Cert) := [
  ([1,1,4,4,5,5,5], r0c0)
]
private theorem round0_ok : checkRound fTab liveSeeds 0 roundCerts0 = true := by
  unfold checkRound; rw [Bool.and_eq_true]; refine ⟨by decide +kernel, ?_⟩
  simp only [roundCerts0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact r0t0


private theorem solve_target : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro V _ _ G _ hdeg ht htf hsc v x w hv ha hx hw hwadj ⟨a0, i0, ha0i⟩
  have hcan : ∀ s ∈ liveSeeds 0, s.length = 7 ∧ canon6 s = s ∧ ∀ m ∈ s, m < 32 := by decide +kernel
  have r0 : RoundInv G (liveSeeds 0) := roundInv_of_seedClause htf hcan hsc
  have r1 := round_step hdeg htf ht round0_ok r0
  let W := (List.finRange 7).map w
  have hmem := r1 v hv ha x hx W ((List.nodup_finRange 7).map hw) (by simp [W])
    (fun u hu => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu; exact hwadj a)
    ⟨w a0, List.mem_map_of_mem (List.mem_finRange a0), i0, ha0i⟩
  simp [liveSeeds] at hmem

end

end OMA

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  exact OMA.solve_target
