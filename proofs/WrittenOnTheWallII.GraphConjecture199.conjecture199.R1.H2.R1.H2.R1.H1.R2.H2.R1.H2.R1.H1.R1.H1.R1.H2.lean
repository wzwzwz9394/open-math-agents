import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Conjecture 199 k = 7 missed pentagons: rounds 14..16 (12 -> 4 live seeds).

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

private def fTab_0 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x853254b60443) (.L 0x182730dca5b1a1)) (.L 0x182c50d6f3a5a1)) (.N (.N (.L 0x180e304434298b) (.L 0x102b191c84a981)) (.L 0x23d222b8c7))) (.N (.N (.N (.L 0x186c59da84a861) (.L 0x1c0b4186479d2a)) (.L 0x180b304474b1aa)) (.N (.L 0x218e95890d) (.L 0x1c0c5988f4254d)))) (.N (.N (.N (.N (.L 0xa531d0b60c81) (.L 0x1c0c59c2f1990a)) (.L 0x100a0b8e8690cb)) (.N (.L 0x1f2e5250719161) (.L 0xa53a96c68c81))) (.N (.N (.N (.L 0x100a0b8895b5e7) (.L 0x23698a752d81)) (.L 0x11eb4352e39881)) (.N (.L 0x110da4594c7) (.L 0x1006005021a5e7))))) (.N (.N (.N (.N (.N (.L 0x89ed718a7) (.L 0x1c08398221a98d)) (.L 0x24a984798eb)) (.N (.N (.L 0x1c2a4986b71d01) (.L 0x180a385e332584)) (.L 0x9102298ee))) (.N (.N (.N (.L 0x23231c531d21) (.L 0x10070110c708cd)) (.L 0x2194b71c50)) (.N (.L 0x102a231e84ada1) (.L 0x1e0c59c617992a)))) (.N (.N (.N (.N (.L 0x886d798a7) (.L 0x1e0b398617a14c)) (.L 0x180b308e84b48a)) (.N (.L 0x1c2a498645b8e1) (.L 0xa0434bcc7))) (.N (.N (.N (.L 0x90e850d8e) (.L 0x23698e84a961)) (.L 0x110d24298e8)) (.N (.L 0x20d8e7c0ad) (.L 0x1c0d49c647194b)))))) (.N (.N (.N (.N (.N (.N (.L 0x180c5844f21d2a) (.L 0x100700488135c6)) (.L 0x110d242b8c7)) (.N (.N (.L 0x1c2a4a06b71d81) (.L 0x1807300244a86f)) (.L 0xa53a54b68c81))) (.N (.N (.N (.L 0x3594c74254c) (.L 0x180c585c33214d)) (.L 0x10271914b72121)) (.N (.L 0x180d400243a543) (.L 0x182c38c8f32da1)))) (.N (.N (.N (.N (.L 0x231a5708ef) (.L 0x180730443511e8)) (.L 0x98a76386d)) (.N (.L 0x1c2a4986463d01) (.L 0xa531d2b68c81))) (.N (.N (.N (.L 0x180a48c8b6b0e8) (.L 0x182c38c8d52dc1)) (.L 0x182b3118d3a541)) (.N (.L 0x102d191653a141) (.L 0x1c0c4186479d6d))))) (.N (.N (.N (.N (.N (.L 0x180c384437192a) (.L 0x89e3694c7)) (.L 0x110d04794c7)) (.N (.L 0x10eb3b90951881) (.L 0x10060050278d27))) (.N (.N (.N (.L 0x4615a64254b) (.L 0x182c58c8d42541)) (.L 0x1c293986b6a181)) (.N (.L 0x1003028ae821af) (.L 0x10693bd0b634c3)))) (.N (.N (.N (.N (.L 0x100f0058e28ccd) (.L 0x1c2d59ccf4a983)) (.L 0x1c0d61c0132163)) (.N (.L 0x1e2f520e322d81) (.L 0x1c0d61c2f1994b))) (.N (.N (.N (.L 0x110ce84a98f) (.L 0x23238c742541)) (.L 0x531d0952d8d)) (.N (.L 0x11386a634c7) (.L 0x10090218d70cc7))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x10060886d4254b) (.L 0x1e0d61c617990b)) (.L 0x1e0a4a0e4634cb)) (.N (.N (.L 0xbcc56346e) (.L 0x178cc471d4b)) (.L 0x1c0930c0152d8d))) (.N (.N (.N (.L 0x180a385c332d84) (.L 0x906f394cd)) (.L 0x2463cc74a961)) (.N (.L 0x182d391e642561) (.L 0x1869399e863461)))) (.N (.N (.N (.N (.L 0x231a573c47) (.L 0x2216273cc7)) (.L 0x180c380264a96d)) (.N (.L 0x1e0a41cc3231c9) (.L 0xa53a12b60c81))) (.N (.N (.N (.L 0x91432b5e6) (.L 0x182c38c8d4a961)) (.L 0x102e1916542541)) (.N (.L 0x8a03431cf) (.L 0x1808384434ad84))))) (.N (.N (.N (.N (.N (.L 0x18073002952c43) (.L 0x100d0bc875b8cc)) (.L 0x90c7589ee)) (.N (.L 0x1006088695116e) (.L 0x415e63b862))) (.N (.N (.N (.L 0x10261b4ec73d41) (.L 0x1c0d61c647190a)) (.L 0x1718e86914b)) (.N (.L 0x1003028ae431af) (.L 0x1fcd62d2839864)))) (.N (.N (.N (.N (.L 0x2790c85b8ea) (.L 0x1e0b51c617a18d)) (.L 0x1007004864296c)) (.N (.L 0x168cc74258f) (.L 0x10070050d78cc9))) (.N (.N (.N (.L 0x1f2a4a0e619181) (.L 0x914b60dc6)) (.L 0x110da4298e8)) (.N (.L 0x102d191c742541) (.L 0x1c0d61c2e1a124)))))) (.N (.N (.N (.N (.N (.N (.L 0x1007089c43212a) (.L 0x110d6c238c8)) (.L 0x90c7589c8)) (.N (.N (.L 0x847adc53044d) (.L 0x1c2c398647a561)) (.L 0x1fad6290730c81))) (.N (.N (.N (.L 0x2322da532121) (.L 0x10070b9e33296c)) (.L 0x1c2b3988f42541)) (.N (.L 0x1f2d5250619161) (.L 0x1c0930c014296c)))) (.N (.N (.N (.N (.L 0x180c384436994b) (.L 0x18071802a5bccd)) (.L 0x90c3695c7)) (.N (.L 0x1c2a4186b71d81) (.L 0x22065138c7))) (.N (.N (.N (.L 0x182930da7431c1) (.L 0x1807300884a963)) (.L 0x186b399a84a881)) (.N (.L 0x1003028a873e0d) (.L 0x1c0d49c2e19904))))) (.N (.N (.N (.N (.N (.L 0x10531d6c08864) (.L 0x42695cf31c04)) (.L 0x20479962429c7)) (.N (.L 0x2212a5b4ce) (.L 0x182938dc6431a1))) (.N (.N (.N (.L 0x110ce84a88b) (.L 0x1fce5a92839864)) (.L 0x10070048642543)) (.N (.L 0x182d391e642961) (.L 0x1c0d41c2e1992c)))) (.N (.N (.N (.N (.L 0x180b385c33212a) (.L 0x10080b8665bcec)) (.L 0x182730de84b1a1)) (.N (.L 0x1006088684a98d) (.L 0x806780886c04e))) (.N (.N (.N (.L 0x1f2e5250719181) (.L 0x904d79ca6)) (.L 0xa53a54c68c81)) (.N (.L 0xc0d78c0174185) (.L 0x180730c8e4a96c))))))))
private def fTab_1 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x18073002a5b043) (.L 0x1e0d398600a12a)) (.L 0x1008004863a96c)) (.N (.N (.L 0x113c69530ce) (.L 0x677212a5b061)) (.L 0x1fad5250730c81))) (.N (.N (.N (.L 0x18073044f4254b) (.L 0x100701103139a6)) (.L 0x170cc74114b)) (.N (.L 0x110d0a638c7) (.L 0x182730c8f425a1)))) (.N (.N (.N (.N (.L 0x9182714c7) (.L 0x18073002442983)) (.L 0x1007004864a96c)) (.N (.L 0x23595c642981) (.L 0x110d84298e8))) (.N (.N (.N (.L 0x23a9af710cb) (.L 0x916c1b4ce)) (.L 0x11eb4352a39881)) (.N (.L 0x18073044342544) (.L 0x1808385c33296c))))) (.N (.N (.N (.N (.N (.L 0x20dae7c0c5) (.L 0x89e36b8a7)) (.L 0x180c400e952c6d)) (.N (.L 0x1c6b524ee43c81) (.L 0x1c08398221ad8d))) (.N (.N (.N (.L 0x436b1cf29801) (.L 0x10070304f1b5c6)) (.L 0x100f0048652c4e)) (.N (.L 0x906c73cad) (.L 0x180b385e4425a3)))) (.N (.N (.N (.N (.L 0x1f0c5a0e608864) (.L 0x18071812a5bccd)) (.L 0x1c0b5182242584)) (.N (.L 0x19ab51dc831181) (.L 0x1807300887a44e))) (.N (.N (.N (.L 0x1006005095346c) (.L 0x168d04298ec)) (.L 0x1e09398600a18d)) (.N (.L 0x24614e84a961) (.L 0x18072096c6b8c8)))))) (.N (.N (.N (.N (.N (.N (.L 0x20dae7c0e5) (.L 0x1006021821b5e7)) (.L 0x9ca86386d)) (.N (.N (.L 0xac4d2bcce) (.L 0x1c29398647ad81)) (.L 0x10070bc865b98d))) (.N (.N (.N (.L 0x1c2a4a06b69d81) (.L 0x180c585c33212a)) (.L 0x1007004884a96c)) (.N (.L 0x102d191853a141) (.L 0x1e0c398617a12d)))) (.N (.N (.N (.N (.L 0x180b305c33a984) (.L 0x182730c8f431a1)) (.L 0x1006088674248a)) (.N (.L 0x182a311e742561) (.L 0x1808204496b8c7))) (.N (.N (.N (.L 0x111cad32dc4) (.L 0x18073008952d83)) (.L 0x90cf195ae)) (.N (.L 0x1003028a8639ed) (.L 0x170cc852d84))))) (.N (.N (.N (.N (.N (.L 0x1f0c4a0e608864) (.L 0x1c0730c014a96c)) (.L 0x100a0b8684b1a6)) (.N (.L 0xa54d1998e) (.L 0x1c0d4182f21d23))) (.N (.N (.N (.L 0x322daf29909) (.L 0x1006191a84a96c)) (.L 0x90c850d8e)) (.N (.L 0x1e2d520c322d81) (.L 0x415e74886e)))) (.N (.N (.N (.N (.L 0x853212a58443) (.L 0x170da429d0c)) (.L 0x1c293986f431a1)) (.N (.L 0x1807304434254c) (.L 0x10070058d78cc9))) (.N (.N (.N (.L 0x1006004884a86c) (.L 0x916c1bcc7)) (.L 0x18073002442963)) (.N (.L 0x1003028af431ae) (.L 0x1c0d4a02e19d6c))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1f0a4a0e608864) (.L 0x4531d2a5b464)) (.L 0x729728e619181)) (.N (.N (.L 0x1f2e520e619181) (.L 0x10070b8884a983)) (.L 0x1fad5a92830c81))) (.N (.N (.N (.L 0x1006088684a88b) (.L 0x108710dae3010f)) (.L 0x1c283988c6a961)) (.N (.L 0x100d191653a12a) (.L 0x1e09398600a96c)))) (.N (.N (.N (.N (.L 0x186c399a952c61) (.L 0x1c0c3982e1a96d)) (.L 0x3515a63a12c)) (.N (.L 0x22532143239e1) (.L 0x1c08398221a96d))) (.N (.N (.N (.L 0x1c2a4986469d01) (.L 0x1fae6292830c81)) (.L 0x1f2e5250619181)) (.N (.L 0x102a191c7425a1) (.L 0xa53212b68c81))))) (.N (.N (.N (.N (.N (.L 0x853212a60443) (.L 0x430436b8c7)) (.L 0x10070890d2196f)) (.N (.L 0x90e848d8f) (.L 0x1c093980442d83))) (.N (.N (.N (.L 0x219d0a639e6) (.L 0x22062734c7)) (.L 0x246a96f3a121)) (.N (.L 0x1028191c63a5a1) (.L 0x180938024431a3)))) (.N (.N (.N (.N (.L 0x1053256c08864) (.L 0x1807180284a96c)) (.L 0x246a8a742561)) (.N (.L 0x1c0b5102d31d09) (.L 0x453a12a5b464))) (.N (.N (.N (.L 0x89856be0e) (.L 0x1007191c64254b)) (.L 0x1fcd62d4839864)) (.N (.L 0x24798e84ada1) (.L 0x180d605c34254b)))))) (.N (.N (.N (.N (.N (.N (.L 0x1f0c5250608864) (.L 0x1808384434a964)) (.L 0x23234c53a541)) (.N (.N (.L 0x1253212a191c1) (.L 0x20dc26bce6)) (.L 0x1c0d61c2f22123))) (.N (.N (.N (.L 0x138a4392730c8c) (.L 0x1c0d3980442583)) (.L 0x23231af32121)) (.N (.L 0x906c73cb0) (.L 0x18071814b63cc9)))) (.N (.N (.N (.N (.L 0x102c234c84a961) (.L 0x1c0c398647216d)) (.L 0x90ca589c7)) (.N (.L 0x138a43d2730c8b) (.L 0x180c38de64254b))) (.N (.N (.N (.L 0x1130856996e) (.L 0x180c185c74254b)) (.L 0x182b5118d31d21)) (.N (.L 0x10281918f31da1) (.L 0x1c0930c2f3a14b))))) (.N (.N (.N (.N (.N (.L 0x2191e84a96c) (.L 0x1c0c41c2f1996d)) (.L 0x180c400264a963)) (.N (.L 0x180e300244a96c) (.L 0x10070048852d83))) (.N (.N (.N (.L 0x1006004874a96d) (.L 0x408ad798ee)) (.L 0x111ca65b88d)) (.N (.L 0x102a231c84ada1) (.L 0x2695e63a08e)))) (.N (.N (.N (.N (.L 0x18073002442563) (.L 0x10070b9e332d0c)) (.L 0x10090b867431ab)) (.N (.L 0x1f2d524e619181) (.L 0x180d305c34256c))) (.N (.N (.N (.L 0x89ec2b4ce) (.L 0x168cc429d6c)) (.L 0x237212a5b1a1)) (.N (.L 0x1029231e852da1) (.L 0x904d2b8c7))))))))
private def fTab_2 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x8531d0b60443) (.L 0xa53a14c68c81)) (.L 0x805505d020ded)) (.N (.N (.L 0x180e304434a98b) (.L 0x168ccb238ec)) (.L 0x1c08398434ad84))) (.N (.N (.N (.L 0x1807305c342544) (.L 0x10060216278da7)) (.L 0x2047a9623a5c6)) (.N (.L 0x90ea1b1c8) (.L 0x415cf31c62)))) (.N (.N (.N (.N (.L 0x9162714c7) (.L 0x1c08398434a98d)) (.L 0x90c84a96c)) (.N (.L 0x180a48c8b6990e) (.L 0x182938c8e331a1))) (.N (.N (.N (.L 0x1c2a398645bd21) (.L 0x10070048b60da6)) (.L 0x1006088684b16e)) (.N (.L 0x1e2d51cc322d81) (.L 0x182830c8f3a5a1))))) (.N (.N (.N (.N (.N (.L 0x906d718a7) (.L 0x1c0b398647a18d)) (.L 0x1c2a41c8c69961)) (.N (.N (.L 0x80e7808a115a6) (.L 0x180c585a33a12a)) (.L 0x4531d2b63464))) (.N (.N (.N (.L 0x182a48da763901) (.L 0x100d0b8cb790ec)) (.L 0x1006088e86914b)) (.N (.L 0x102d1aca74a981) (.L 0x186c5a1e9534e3)))) (.N (.N (.N (.N (.L 0xb867299af) (.L 0x10eb43d2a69cc3)) (.L 0x100610ce84b1ab)) (.N (.L 0x1698e87914b) (.L 0x182940c8f5b1a1))) (.N (.N (.N (.L 0x3231cf298e8) (.L 0x179183698eb)) (.L 0x1c0730c0142d8d)) (.N (.L 0x100d005632b9ec) (.L 0x18072044e634c8)))))) (.N (.N (.N (.N (.N (.N (.L 0x1fab5250730c81) (.L 0x1c0d3980442963)) (.L 0x1007088684b1a6)) (.N (.N (.L 0x220456bcce) (.L 0x1807300244a96f)) (.L 0x1c2d61ccf42563))) (.N (.N (.N (.L 0x9d095346c) (.L 0xa531d0a60c81)) (.L 0x1006088674b14b)) (.N (.L 0x102d191853a121) (.L 0x1e09398604296c)))) (.N (.N (.N (.N (.L 0xad8e68ce6) (.L 0x608af198ee)) (.L 0x1c0b518223a184)) (.N (.L 0x2322ca742541) (.L 0x434434b8c7))) (.N (.N (.N (.L 0x1c2a498645b501) (.L 0x3234c84a96c)) (.L 0x1e0e5988111d2a)) (.N (.L 0x24a9af218eb) (.L 0x1c0d49c2e1990c))))) (.N (.N (.N (.N (.N (.L 0x89ed740e5) (.L 0x180d3002452d83)) (.L 0x218eb7a04e)) (.N (.L 0x4254d1998e) (.L 0x1006021a21a5e7))) (.N (.N (.N (.L 0x1c2a3988e42561) (.L 0x236a0a63ad81)) (.L 0x1e2b49cc463501)) (.N (.L 0x91436390d) (.L 0x10060892d790e8)))) (.N (.N (.N (.N (.L 0x100c089a43212a) (.L 0x180c405c332964)) (.L 0x1853296e2044f)) (.N (.L 0x10eb4392a79881) (.L 0x1c093980442963))) (.N (.N (.N (.L 0x3231c531d09) (.L 0x10060b8684a964)) (.L 0x91022b8c7)) (.N (.L 0x21a98d5b8c7) (.L 0x180d485c33a96c))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x10060886e4254b) (.L 0x1e0d61c617994b)) (.L 0x1f0c525071ada6)) (.N (.N (.L 0x102e1aca642581) (.L 0x904d7b8e5)) (.L 0xa53216c68c81))) (.N (.N (.N (.L 0x180c58443698e9) (.L 0x10ed3bd0b61861)) (.L 0x180b485c63b48a)) (.N (.L 0x9c4e78d0c) (.L 0x110d6c23cc8)))) (.N (.N (.N (.N (.L 0x453a12a5b064) (.L 0x40531c01209d0)) (.L 0x1e2c41cc352da1)) (.N (.L 0x4a9cf68ccc) (.L 0x237190952d81))) (.N (.N (.N (.L 0x1006088674254c) (.L 0x100e088684a96c)) (.L 0x1f2e5250619161)) (.N (.L 0x185431cd1802f) (.L 0x10081b8cb63ced))))) (.N (.N (.N (.N (.N (.L 0x1807300244a962) (.L 0x182d38c8e32961)) (.L 0x180c4002752c6d)) (.N (.L 0x2322ca63a121) (.L 0x182838dc95b1a1))) (.N (.N (.N (.L 0x32390531d2a) (.L 0x180c405c331d4b)) (.L 0x170cc74314b)) (.N (.L 0x1028238e952da1) (.L 0xa54254c68c81)))) (.N (.N (.N (.N (.L 0x5b1c3389e6) (.L 0x1c0d30c014254b)) (.L 0x1c29398645b1a1)) (.N (.L 0x12531d0a191e1) (.L 0x18083044352d8d))) (.N (.N (.N (.L 0x40533c01209cd) (.L 0x23718a752d81)) (.L 0x1c08398434b1a4)) (.N (.L 0x90ea1b1e8) (.L 0x10070b9e332d8d)))))) (.N (.N (.N (.N (.N (.N (.L 0x100300585698ee) (.L 0x18072044b638c8)) (.L 0x1c2941c64634c1)) (.N (.N (.L 0x1006004874256e) (.L 0x182a30de84ad81)) (.L 0x1fcd6292839864))) (.N (.N (.N (.L 0x10060048742543) (.L 0x180c585c34254d)) (.L 0x1827311e84a961)) (.N (.L 0x180d4002431d6c) (.L 0x1c2c49ccf52da3)))) (.N (.N (.N (.N (.L 0xadcd78ce6) (.L 0x1c0c3982e1a1a4)) (.L 0x1c0b518223a12c)) (.N (.L 0x21d626b8cf) (.L 0x20c4e798a7))) (.N (.N (.N (.L 0x369d0c73d2a) (.L 0x1807304434254b)) (.L 0x102a1916d31d21)) (.N (.L 0x1807304434258b) (.L 0x10070344f1a5c6))))) (.N (.N (.N (.N (.N (.L 0x10060050952c43) (.L 0x1c0c3982f1a14b)) (.L 0x171d09690cb)) (.N (.L 0x1006004874296c) (.L 0x237190a5b1a1))) (.N (.N (.N (.L 0x100a0b8864256d) (.L 0x40531c0120dae)) (.L 0x2322da53a541)) (.N (.L 0x8868695f0) (.L 0x170d2429d0d)))) (.N (.N (.N (.N (.L 0x180b505c331d2c) (.L 0x1c0c41c2e1992a)) (.L 0x2194b79c4e)) (.N (.L 0x1f0d525061916c) (.L 0xa53a14b60c81))) (.N (.N (.N (.L 0x322da74254e) (.L 0x170cc742544)) (.L 0x180930024431a3)) (.N (.L 0x24798e852da1) (.L 0x23720a63ad81))))))))
private def fTab_3 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1f8c5a92830443) (.L 0x1e0d61c617a14b)) (.L 0x180c400263a963)) (.N (.N (.L 0x180a485e43206c) (.L 0x20dc26bcc5)) (.L 0x23cc53a44e))) (.N (.N (.N (.L 0x1053254c08864) (.L 0x170d8429d0d)) (.L 0x180c380264296d)) (.N (.L 0x10281918e31da1) (.L 0x904e798a7)))) (.N (.N (.N (.N (.L 0x40531c01209cf) (.L 0x10070056c78ccd)) (.L 0x1c283986452d81)) (.N (.L 0x3231c531d0a) (.L 0x182d38dc642d81))) (.N (.N (.N (.L 0x1006004874adaf) (.L 0x886d338a7)) (.L 0x10261916d3a541)) (.N (.L 0x102d230a63a161) (.L 0x1c0d41c6e3296c))))) (.N (.N (.N (.N (.N (.L 0x1141c7610cb) (.L 0x23ce5335c2)) (.L 0x1e2c520e35b4c1)) (.N (.L 0x1006004884a96e) (.L 0x100700488125c6))) (.N (.N (.N (.L 0x906c73ca6) (.L 0x1006089eb690e8)) (.L 0x8ea6a1e961cc1)) (.N (.L 0x3b9ed10d0c) (.L 0x1fad62d0730c81)))) (.N (.N (.N (.N (.L 0x1053a14b08864) (.L 0x1c0d30c014256c)) (.L 0x1e2b4a0c463541)) (.N (.L 0x182930dc7431e1) (.L 0x1808385e33256c))) (.N (.N (.N (.L 0x10262392a5b501) (.L 0x1807300245b06e)) (.L 0x1c0930c0142d8d)) (.N (.L 0x315cf6086d) (.L 0x170cc429d8d)))))) (.N (.N (.N (.N (.N (.N (.L 0x1a07308604a96c) (.L 0x180838dc652d8d)) (.L 0x182a40dc9634c1)) (.N (.N (.L 0x24615c642961) (.L 0x1c2a398647a561)) (.L 0x1c08398434a964))) (.N (.N (.N (.L 0x1e2b52504634e1) (.L 0x1c0c59c2e1a1a4)) (.L 0x46a96e31d09)) (.N (.L 0x1807308684a98b) (.L 0x1007089e9610c8)))) (.N (.N (.N (.N (.L 0x1053254b08864) (.L 0x4531d0953064)) (.L 0x1006088674258a)) (.N (.L 0x100a0b4664248b) (.L 0x821a5c63810f))) (.N (.N (.N (.L 0x1c2a4986d3a181) (.L 0x20dcf134e5)) (.L 0x10271916d32541)) (.N (.L 0x113e03534ae) (.L 0x1c0d49c647196c))))) (.N (.N (.N (.N (.N (.L 0x180c5844e21d2a) (.L 0x1207135c0221e6)) (.L 0x100a0b867431a6)) (.N (.L 0x168cc74388b) (.L 0x9049298ee))) (.N (.N (.N (.L 0x80530024139af) (.L 0x182730c8d52d81)) (.L 0x10070048640d8e)) (.N (.L 0x102a1918e31da1) (.L 0x1c0941c2e19984)))) (.N (.N (.N (.N (.L 0x170cc429d4b) (.L 0x10070b8665bd0c)) (.L 0x2192a589cf)) (.N (.L 0x98e21a18d) (.L 0x806780888244e))) (.N (.N (.N (.L 0x1f0e525071916c) (.L 0x10070b86642544)) (.L 0x906e494c7)) (.N (.L 0x1028191e63a5a1) (.L 0x1e0d398600a16c))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0xa0ad73cc7) (.L 0x100d0110952d83)) (.L 0x1253a12a191a1)) (.N (.N (.L 0x1e2a4a0c371d81) (.L 0x106b3b909530c3)) (.L 0x182730c8e42581))) (.N (.N (.N (.L 0x1e2941cc322d81) (.L 0x1c0d41c647194b)) (.L 0x3595a63a12c)) (.N (.L 0x1003005457218f) (.L 0x186c399e84b461)))) (.N (.N (.N (.N (.L 0x89cf834c5) (.L 0x170d64298ec)) (.L 0x100608867431ab)) (.N (.L 0x110d09531ee) (.L 0x182d38dc642961))) (.N (.N (.N (.L 0x1ccb524ed4188c) (.L 0x1fce62d4941864)) (.L 0x994d19d8e)) (.N (.L 0x1e2d5250322d81) (.L 0x1c0c4186479d2b))))) (.N (.N (.N (.N (.N (.L 0x180b305e33a54c) (.L 0x18082044c6b8c7)) (.L 0x9ca863c6d)) (.N (.L 0x80530083135cf) (.L 0x414c773c62))) (.N (.N (.N (.L 0x3a9a3639e6) (.L 0x1c0d6202e19d64)) (.L 0x1007004864286c)) (.N (.L 0xc0d70c017c105) (.L 0x415e63a5c2)))) (.N (.N (.N (.N (.L 0x180c305c33a964) (.L 0x1c0c398647214d)) (.L 0x1e2c49cc352da1)) (.N (.L 0x23594c84a981) (.L 0x18072044f634c8))) (.N (.N (.N (.L 0x1006004e84a963) (.L 0x20de26b8c5)) (.L 0x1fcd62d4941864)) (.N (.L 0x182c50d6f31da1) (.L 0x1c0d61c2e1a12b)))))) (.N (.N (.N (.N (.N (.N (.L 0x110dc64254b) (.L 0x1c08398221a54c)) (.L 0x10261916e3a141)) (.N (.N (.L 0x19ab49dc831181) (.L 0x1c0730c014254c)) (.L 0x10070110a5b1a3))) (.N (.N (.N (.L 0x10060048750d8e) (.L 0x180d605c33214b)) (.L 0x33e0710d8d)) (.N (.L 0xc5641ae78c01) (.L 0x17912329d6c)))) (.N (.N (.N (.N (.L 0x170ce55b5f0) (.L 0x186d399e852c61)) (.L 0x232296e31d21)) (.N (.L 0x1006004884ad8e) (.L 0x1e09398600a16c))) (.N (.N (.N (.L 0x709729071916c) (.L 0x100c0b88742543)) (.L 0x110d44298e8)) (.N (.L 0x102a1918f31da1) (.L 0x1c0c30c2f3a14b))))) (.N (.N (.N (.N (.N (.L 0x180c589a43212a) (.L 0x10070296c78ccd)) (.L 0x23595a84a981)) (.N (.L 0x1e2a49cc322d81) (.L 0xa53296c68c81))) (.N (.N (.N (.L 0x1006004884ad8d) (.L 0x914b60da6)) (.L 0x1c2a3986d42581)) (.N (.L 0x100d230a63a12b) (.L 0x182730c8f42581)))) (.N (.N (.N (.N (.L 0x180c384436992b) (.L 0x1c0b4186479d4d)) (.L 0x1006088674b1ab)) (.N (.L 0x1f2d4a0e619181) (.L 0xa04578cc7))) (.N (.N (.N (.L 0x17990d1a54c) (.L 0x182b50c8e42581)) (.L 0x1807304434ad8d)) (.N (.L 0x182c48d6f31da1) (.L 0x1c083984352da4))))))))
private def fTab_4 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1053a16c08864) (.L 0x10071296c790c8)) (.L 0x113a03534af)) (.N (.N (.L 0x180a48c8c798e8) (.L 0x10070b466591cc)) (.L 0x1e0d398617a16c))) (.N (.N (.N (.L 0x110da63a12a) (.L 0x1c0b4182f21da3)) (.L 0x10090b866431ab)) (.N (.L 0x1131a4298eb) (.L 0x1006191e84a96d)))) (.N (.N (.N (.N (.L 0x110da64254b) (.L 0x10070216c78ccd)) (.L 0x180a3044742584)) (.N (.L 0x180a485a33388b) (.L 0x182938c8e32d81))) (.N (.N (.N (.L 0x24615a64ade1) (.L 0x1007088684a984)) (.L 0x90c848d8e)) (.N (.L 0x1807308684a9a4) (.L 0x182830c8f3a581))))) (.N (.N (.N (.N (.N (.L 0x18073002442962) (.L 0x1c0d3980442983)) (.L 0x23231a53a121)) (.N (.N (.L 0x10060b4674298b) (.L 0x180a385e332d84)) (.L 0x10090110a5b1a3))) (.N (.N (.N (.L 0x12531d2a191c1) (.L 0x10060896d790e8)) (.L 0x1140ce7914b)) (.N (.L 0xac6573d8d) (.L 0x1c2c59ccf429a3)))) (.N (.N (.N (.N (.L 0x8531d0950864) (.L 0x1e0d398604254b)) (.L 0x1f2b4a0e623541)) (.N (.L 0x2429af3116e) (.L 0x220a74bc4e))) (.N (.N (.N (.L 0x110ce84b1cf) (.L 0x171183698eb)) (.L 0x453a12b63464)) (.N (.L 0x395cf6086d) (.L 0x100702d8d70cc9)))))) (.N (.N (.N (.N (.N (.N (.L 0x1f8c5a50730864) (.L 0x182838dc652d81)) (.L 0x3a97298730d61)) (.N (.N (.L 0x1e0a4a0c35b8ec) (.L 0x323d0531d2a)) (.L 0x1e0d61c617992b))) (.N (.N (.N (.L 0x1006004874a86c) (.L 0x170d0429d6c)) (.L 0x110d2452dc6)) (.N (.L 0x110d0d214c7) (.L 0x231e22b8c7)))) (.N (.N (.N (.N (.L 0x8077808c6b846) (.L 0x1806180284a96c)) (.L 0x1006088684b14b)) (.N (.L 0x1698e87112b) (.L 0x1c0c398647a12d))) (.N (.N (.N (.L 0x4614c84a96d) (.L 0x23234c84a961)) (.L 0x102e1918532541)) (.N (.L 0x102a238c742da1) (.L 0x180d485c33216c))))) (.N (.N (.N (.N (.N (.L 0x91ed740e5) (.L 0x182d40c8e3ad81)) (.L 0x90c7589e8)) (.N (.L 0x1f2f4a0e619181) (.L 0x454254b63464))) (.N (.N (.N (.L 0x2322ca642541) (.L 0x91632b4c7)) (.L 0x1c2a49c6b6a181)) (.N (.L 0x110d2a638c7) (.L 0x10e93bd6c69861)))) (.N (.N (.N (.N (.L 0x8066802c73c67) (.L 0x10070216c70ccd)) (.L 0x2194b71c4f)) (.N (.L 0x182b3118e3a121) (.L 0x1c0d61c2f19909))) (.N (.N (.N (.L 0x1e2e41cc3231e1) (.L 0x3238c74254b)) (.L 0x1807300244092e)) (.N (.L 0x180d505c43a06c) (.L 0x18082044e4b4c7))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x110da84a96c) (.L 0x182730c8e42da1)) (.L 0x1e2c524e35b4c1)) (.N (.N (.L 0x100610ce84a98b) (.L 0x178cc471d6c)) (.L 0xa53a16c68c81))) (.N (.N (.N (.L 0x180c584436992a) (.L 0x106d3bd0a5b0c3)) (.L 0x102c1a9af3a121)) (.N (.L 0x110da4798a7) (.L 0x10070892d790c8)))) (.N (.N (.N (.N (.L 0x100c0886d3212a) (.L 0x22445740c7)) (.L 0x246a8a642561)) (.N (.L 0x180a485a33a18b) (.L 0x9183298e9))) (.N (.N (.N (.L 0x18eb51de849881) (.L 0x10ae298eb60c81)) (.L 0x90cb11dae)) (.N (.L 0x509f01b1ae) (.L 0x1c094182f21d83))))) (.N (.N (.N (.N (.N (.L 0x180ce86b986) (.L 0x1e0d6186179d0b)) (.L 0x23234c542541)) (.N (.L 0x1c283988f4a961) (.L 0x182838dc65b1a1))) (.N (.N (.N (.L 0x110d095116d) (.L 0x1e0d5986179d4c)) (.L 0x10092354b718e8)) (.N (.L 0x1028238c74ada1) (.L 0x1809405c332d8d)))) (.N (.N (.N (.N (.L 0xadcf80ce6) (.L 0x1c0b50c2f4258d)) (.L 0x1809405e63a96c)) (.N (.L 0x23231e53a141) (.L 0x42495c63bc04))) (.N (.N (.N (.L 0x1006088e8611cb) (.L 0x1c2b51c6e32121)) (.L 0x1808304434b1a4)) (.N (.L 0x1c0d51c8f3212b) (.L 0x18072094c6b8c8)))))) (.N (.N (.N (.N (.N (.N (.L 0x100b0886e3212a) (.L 0x10070056c70ccd)) (.L 0x23231a53a141)) (.N (.N (.L 0x4615c64254b) (.L 0x100f00482698a7)) (.L 0x1fad6292830c81))) (.N (.N (.N (.L 0x1006004e84b46c) (.L 0x1c0a398647a18d)) (.L 0x13ac43d2730d61)) (.N (.L 0x180d4002431d23) (.L 0xa53a14b68c81)))) (.N (.N (.N (.N (.L 0x2690c85b8ec) (.L 0x186b399e84a861)) (.L 0x182730dc84b1a1)) (.N (.L 0x1e2b520c4638e1) (.L 0x9102715e7))) (.N (.N (.N (.L 0x1c0a4986d3a18e) (.L 0x1710e36996c)) (.L 0x1c6b524cd3a081)) (.N (.L 0x110d8d5b8c7) (.L 0x1c0d49c2e19984))))) (.N (.N (.N (.N (.N (.L 0x18073002442542) (.L 0x1c0c3982f1a96d)) (.L 0x100708909690cb)) (.N (.L 0x16990f2254b) (.L 0x10070048813926))) (.N (.N (.N (.L 0x10060048952d8d) (.L 0x1c0e3980122d83)) (.L 0x90c84a96d)) (.N (.L 0x1003005457a18e) (.L 0x180d385c33256c)))) (.N (.N (.N (.N (.L 0x8531d2b60443) (.L 0x182830c8f3a961)) (.L 0x90ca589e7)) (.N (.L 0x31d631218d) (.L 0x1c0d398301a16c))) (.N (.N (.N (.L 0x1f0e4a0e61916c) (.L 0x180c585c331d2a)) (.L 0x1c0939801221a3)) (.N (.L 0x1003028af821ae) (.L 0x182b30dc84a9a1))))))))
private def fTab_5 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x910952d83) (.L 0x1e0c59c617990d)) (.L 0x11212a690cb)) (.N (.N (.L 0x1f2e524e619181) (.L 0x904d7b8c7)) (.L 0x1fad5a92730c81))) (.N (.N (.N (.L 0x22dae788c7) (.L 0x220a63b5c2)) (.L 0x180c380c84a96d)) (.N (.L 0x10281918e3a9a1) (.L 0x102c23cc852da1)))) (.N (.N (.N (.N (.L 0x8531d0b60864) (.L 0xa531d2a68c81)) (.L 0x110ce84914b)) (.N (.L 0x1c283986463921) (.L 0x10070058d70cc9))) (.N (.N (.N (.L 0x1c2a498645b5e1) (.L 0x23699c53ad81)) (.L 0x90c852da7)) (.N (.L 0x1807304434298b) (.L 0x1c0d41c2e1992b))))) (.N (.N (.N (.N (.N (.L 0x615af31c6e) (.L 0x1c0d3980452d83)) (.L 0x1c0c40c0131d2d)) (.N (.L 0x224456bcce) (.L 0x453a12a63464))) (.N (.N (.N (.L 0xc0b718223a58f) (.L 0x1c0d61c2e19944)) (.L 0x1007004864246d)) (.N (.L 0x339f06886c) (.L 0x1c08398434a984)))) (.N (.N (.N (.N (.L 0x1139a7610cb) (.L 0x1e0b51c617998d)) (.L 0x23515a642581)) (.N (.L 0x10060886742544) (.L 0x414c778c4e))) (.N (.N (.N (.L 0x1c283986463941) (.L 0x1c2c5986e42541)) (.L 0x1c08398221a5a4)) (.N (.L 0x118d2a18e1802f) (.L 0x1c0d61c2e1990b)))))) (.N (.N (.N (.N (.N (.N (.L 0x1a07308604254b) (.L 0x10080bceb70ccc)) (.L 0x1c0b3982242584)) (.N (.N (.L 0x90e84a96e) (.L 0x91432bcc7)) (.L 0x1c2d61ccf42963))) (.N (.N (.N (.L 0x1006088674298b) (.L 0x170cc429d6c)) (.L 0x2194b7b8e2)) (.N (.L 0x180d400243a56c) (.L 0xa54296c68c81)))) (.N (.N (.N (.N (.L 0x1f0c5a50708864) (.L 0x110d4b23cc8)) (.L 0x180b30447425a4)) (.N (.L 0x1698ef2254b) (.L 0x23718ea5b1a1))) (.N (.N (.N (.L 0x1006088695116d) (.L 0x1c0b30c2f3a12a)) (.L 0x110cea22da6)) (.N (.L 0x102d1918531d41) (.L 0x10e943d6c69861))))) (.N (.N (.N (.N (.N (.L 0x615a63b9e3) (.L 0x1e0d398604296c)) (.L 0x3231a53a12a)) (.N (.L 0x180a485a33218e) (.L 0x1c0d4182f21d83))) (.N (.N (.N (.L 0x1120ae311af) (.L 0x10ae29d0b60c81)) (.L 0x1006088674316e)) (.N (.L 0x10ad298e848c81) (.L 0x10070110c13926)))) (.N (.N (.N (.N (.L 0x180b505c33212c) (.L 0x2615e63a08e)) (.L 0x2190a589cf)) (.N (.L 0x1807304434298d) (.L 0x20c4e7c0e5))) (.N (.N (.N (.L 0x102e1aca64a981) (.L 0x20c4d73ce5)) (.L 0x23720a63b1a1)) (.N (.L 0x102823cc74ada1) (.L 0x10060048952d83))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x805300221b5cf) (.L 0x23718a7431a1)) (.L 0x3234c53a12a)) (.N (.N (.L 0x10060b4674a98b) (.L 0x20dcf11ca6)) (.L 0x1fad62d4938c81))) (.N (.N (.N (.L 0x24614c84a961) (.L 0x10070048952d83)) (.L 0x1c2941c8c6a961)) (.N (.L 0x102d1918531d01) (.L 0x1c08398221a564)))) (.N (.N (.N (.N (.L 0x615cf819a2) (.L 0x1c0c3982e1a16d)) (.L 0x1006088674258d)) (.N (.L 0x10060886a62dcf) (.L 0x182d38dc642561))) (.N (.N (.N (.L 0x19ab49da831181) (.L 0x1fce6292839864)) (.L 0x10261916d3a9c1)) (.N (.L 0x102a231c74ada1) (.L 0x1c0c4182f21d23))))) (.N (.N (.N (.N (.N (.L 0x10531d0b08864) (.L 0x100d0050c70cc7)) (.L 0x2610ae798eb)) (.N (.L 0x182a30dc742581) (.L 0x1c08398221a96c))) (.N (.N (.N (.L 0x23595c63a581) (.L 0x1807304434a96d)) (.L 0x1006088674a88b)) (.N (.L 0x20d8e7960d) (.L 0x18091802852d8d)))) (.N (.N (.N (.N (.L 0xb0451b5e7) (.L 0x1007089eb690c8)) (.L 0x1c0b5184742584)) (.N (.L 0x225626b8cf) (.L 0x453212a5b464))) (.N (.N (.N (.L 0x4472da57c022) (.L 0x3238c84a96c)) (.L 0x1fcd62d4939864)) (.N (.L 0x102a191e7425a1) (.L 0x180c385c342564)))))) (.N (.N (.N (.N (.N (.N (.L 0x1fac5250730c81) (.L 0x237190952da1)) (.L 0x100710d09531a6)) (.N (.N (.L 0x1c2a4986471d01) (.L 0x1710ec1bccb)) (.L 0x9143298e9))) (.N (.N (.N (.L 0x110ce84a98e) (.L 0x18072094b638c8)) (.L 0x1e2941cc322981)) (.N (.L 0xc543dae80c01) (.L 0x1e0c59c617a14d)))) (.N (.N (.N (.N (.L 0x10531d0908864) (.L 0x667a12a63461)) (.L 0x12531d09191a1)) (.N (.L 0x904d799c5) (.L 0x23445718ef))) (.N (.N (.N (.L 0x7297290719181) (.L 0x180b505e43a12c)) (.L 0x102a1916d3a121)) (.N (.L 0x8a03634af) (.L 0x1006089e9610e8))))) (.N (.N (.N (.N (.N (.L 0x10060bc684a964) (.L 0x1c0c41c647994b)) (.L 0x9c43431af)) (.N (.L 0x180e300244296c) (.L 0x20de271d26))) (.N (.N (.N (.L 0x1e0a4a0c322da7) (.L 0x232350952d81)) (.L 0x1007010c952d8d)) (.N (.L 0x180d400243a54b) (.L 0x10070b86663d0d)))) (.N (.N (.N (.N (.L 0x8531d0958443) (.L 0x10070214c70ccd)) (.L 0x3231a531d09)) (.N (.L 0x1e2a4a0c322d81) (.L 0x18083044352d84))) (.N (.N (.N (.L 0x8053002278dae) (.L 0x168cc84a964)) (.L 0x20de2494c7)) (.N (.L 0x110d2d214c7) (.L 0x1e0c398617a14b))))))))
private def fTab_6 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1f8b5250730443) (.L 0x1c2c59ccf4a9a3)) (.L 0x102d191e742541)) (.N (.N (.L 0x10261ada7431c1) (.L 0x1c0730c014254b)) (.L 0x113da42b8c7))) (.N (.N (.N (.L 0x180c5844d21d2a) (.L 0x414c76bc43)) (.L 0x1006088674114b)) (.N (.L 0x110da4718a7) (.L 0x88692bcc7)))) (.N (.N (.N (.N (.L 0x1053212c08864) (.L 0x1c0c59c2f1990d)) (.L 0x1007004864254b)) (.N (.L 0x100a0b466431c9) (.L 0x1e0d4986179d6c))) (.N (.N (.N (.L 0x1130856bccb) (.L 0x1c0c59c6d3212a)) (.L 0x1007004c84ac6e)) (.N (.L 0x1c0d620013a563) (.L 0x10070886952d8d))))) (.N (.N (.N (.N (.N (.L 0xad9070ce6) (.L 0x1c08398434a96c)) (.L 0x23234c53a121)) (.N (.N (.L 0x91232b8cf) (.L 0x168cc72396c)) (.L 0x1809300245b1a3))) (.N (.N (.N (.L 0x3595c63a98f) (.L 0x1c0d61c2e19964)) (.L 0x180c380c84ac6d)) (.N (.L 0x886c695d0) (.L 0xa53a12a68c81)))) (.N (.N (.N (.N (.L 0x1807300244a983) (.L 0x1007089ea590c8)) (.L 0x102b2354e31d21)) (.N (.L 0x168cc74248b) (.L 0x42495cf31c04))) (.N (.N (.N (.L 0x1006004884a96d) (.L 0x89cf1b4e5)) (.L 0x453a14b63464)) (.N (.L 0x100d00483639e5) (.L 0x1c0d61c6e3214b)))))) (.N (.N (.N (.N (.N (.N (.L 0x1fac5a92830c81) (.L 0x182838c8e331a1)) (.L 0x10080048748d8d)) (.N (.N (.L 0x58ca26b8cf) (.L 0x180730029531e3)) (.L 0x1e09398600a96d))) (.N (.N (.N (.L 0x23230a63a141) (.L 0x1c0c59c2e1990d)) (.L 0x246a96e31d01)) (.N (.L 0x1c0d620013a963) (.L 0xa531d2a60c81)))) (.N (.N (.N (.N (.L 0x1053a54b08864) (.L 0xb1c578cc7)) (.L 0x110ce84b1ab)) (.N (.L 0x11352a33c8b) (.L 0x10090050d70cc7))) (.N (.N (.N (.L 0x1c28398645b941) (.L 0x171103298ec)) (.L 0x10ae298e850c81)) (.N (.L 0x509e36360e) (.L 0x1c0d49c6e3216c))))) (.N (.N (.N (.N (.N (.L 0xb1e568cce) (.L 0x23045718ef)) (.L 0x1129a432de7)) (.N (.L 0x10040b50e2a54b) (.L 0x10070050c70cc9))) (.N (.N (.N (.L 0x90e84adaf) (.L 0x180730c8d4254b)) (.L 0x1e2b524e463501)) (.N (.L 0x102a1918e3a5a1) (.L 0x82494c77008f)))) (.N (.N (.N (.N (.L 0x170ceb699ec) (.L 0x180c385c33296d)) (.L 0x180b304474b48a)) (.N (.L 0x1e2f4a0e322d81) (.L 0x18093002442da3))) (.N (.N (.N (.L 0x1e2f41cc3231c1) (.L 0x40531c01209ae)) (.L 0x10060886952da4)) (.N (.L 0x1c0d49c8f3214b) (.L 0x22062724c7))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0xb0451b8c7) (.L 0x182c40dc64a961)) (.L 0x23231a53a541)) (.N (.N (.L 0x10ae298e848c81) (.L 0x1007088684a964)) (.L 0x1e0d49c617990c))) (.N (.N (.N (.L 0x180c5844369d2a) (.L 0x10060898d790e8)) (.L 0x111d096914b)) (.N (.L 0x1e2d4a0c322d81) (.L 0x10ec43d2b69c61)))) (.N (.N (.N (.N (.L 0x231ae788c7) (.L 0x220a66bc4e)) (.L 0x1e2c4a0e352da1)) (.N (.L 0x1c2a41864639e1) (.L 0x182d38dc652d81))) (.N (.N (.N (.L 0x2322ca63a141) (.L 0x1fae5a92838c81)) (.L 0x1026191a74a9c1)) (.N (.L 0x24718e84ada1) (.L 0x1808385c33254b))))) (.N (.N (.N (.N (.N (.L 0x178ce42996c) (.L 0x1006089ec690e8)) (.L 0x218ea589e8)) (.N (.L 0x102a1b8e84b1e1) (.L 0x1c08398221a56c))) (.N (.N (.N (.L 0x21d43639e6) (.L 0x180d605c33a54b)) (.L 0x10090b8663a18a)) (.N (.L 0x102d230a63a561) (.L 0x1c0941c2e1998d)))) (.N (.N (.N (.N (.L 0x170cec799ab) (.L 0x1808304434ada4)) (.L 0x2322da53a121)) (.N (.L 0x18eb49dc851881) (.L 0x1808384435b1a4))) (.N (.N (.N (.L 0xac4573e0d) (.L 0x102b191c642541)) (.L 0x1fad62d4730c81)) (.N (.L 0x89c3434af) (.L 0x1c0b398647a12d)))))) (.N (.N (.N (.N (.N (.N (.L 0x10531d4b08864) (.L 0x182c38dc642da1)) (.L 0x23595a742981)) (.N (.N (.L 0x1c2a3988f42561) (.L 0x16b8cb21d8f)) (.L 0x1c08398435b1a4))) (.N (.N (.N (.L 0x132a4392619161) (.L 0x1c0c59c2e1a12d)) (.L 0x906c6bca7)) (.N (.L 0x100d004863a96c) (.L 0x1007089eb610c8)))) (.N (.N (.N (.N (.L 0x5b4461bdc7) (.L 0x1c0d3980122983)) (.L 0x90ca588ee)) (.N (.L 0x7287a4e619161) (.L 0x1207125c0221e6))) (.N (.N (.N (.L 0x729728e619161) (.L 0x1006004884a983)) (.L 0x102a1ada63a581)) (.N (.L 0x906c795a8) (.L 0x100923ceb6b8cc))))) (.N (.N (.N (.N (.N (.L 0x1807305e342544) (.L 0x1808385e33296d)) (.L 0x180c400c74a963)) (.N (.L 0x1003005457998e) (.L 0x1007021cf19849))) (.N (.N (.N (.L 0x1006010e84a96d) (.L 0x80530083789ae)) (.L 0x1827311c952da1)) (.N (.L 0x805400241bdb0) (.L 0xa53254b60c81)))) (.N (.N (.N (.N (.L 0x10531d2b08864) (.L 0x1c0c41c6e3254b)) (.L 0x110d2452de6)) (.N (.L 0x110d095348b) (.L 0x170d84298ed))) (.N (.N (.N (.L 0x58caf134ce) (.L 0x180c585a33212a)) (.L 0x232390952d81)) (.N (.L 0x1029231e752da1) (.L 0x180730dc852d8d))))))))
private def fTab_7 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x2212a5b062) (.L 0x4531d0953464)) (.L 0x1c2a49c8c69961)) (.N (.N (.L 0x180a485e44386c) (.L 0x23045798ed)) (.L 0x1e0d49c617a16c))) (.N (.N (.N (.L 0x170ccb634ea) (.L 0x415e63b5c2)) (.L 0x111d0f2194b)) (.N (.L 0x10ad298e950c81) (.L 0x1869399e85b061)))) (.N (.N (.N (.N (.L 0x9182794c7) (.L 0x42695c63bc04)) (.L 0x1c2941c6452d81)) (.N (.L 0x1006088684a98e) (.L 0x18093002442d83))) (.N (.N (.N (.L 0x17190968cec) (.L 0x906d338a7)) (.L 0x1e2e5250322d81)) (.N (.L 0x1e0b398824254d) (.L 0x10060218278d27))))) (.N (.N (.N (.N (.N (.L 0x1f8c5250730443) (.L 0x1c0d30c014296c)) (.L 0x2371d09634c1)) (.N (.L 0x1e2a41cc47a561) (.L 0x237192a5b1a1))) (.N (.N (.N (.L 0xac6573ccc) (.L 0x100d0b9e6590ec)) (.L 0x10261914b79d21)) (.N (.L 0x89e3434ae) (.L 0x1fad62d2830c81)))) (.N (.N (.N (.N (.L 0x18073002442562) (.L 0x18071814b63ccd)) (.L 0x23a5847994b)) (.N (.L 0x80e7808a114cd) (.L 0x1c0d41c2f19924))) (.N (.N (.N (.L 0x1c0a498645b4e8) (.L 0x1006191c84a96c)) (.L 0x1fac5a92730c81)) (.N (.L 0x102d230a742961) (.L 0x170cc84a964)))))) (.N (.N (.N (.N (.N (.N (.L 0x1053212b08864) (.L 0x180b38dc64254d)) (.L 0x110d04714c7)) (.N (.N (.L 0x1006010e84a96e) (.L 0x18073002a5b1e3)) (.L 0xa531d4b68c81))) (.N (.N (.N (.L 0x90e84a96d) (.L 0x18072092b638c8)) (.L 0x111cae52de4)) (.N (.L 0x1f2d520e619161) (.L 0x1c0d398647212b)))) (.N (.N (.N (.N (.L 0x1f0c5250708864) (.L 0x886d298ef)) (.L 0x2190a589c7)) (.N (.L 0x100a0b4663a12c) (.L 0x9102714c7))) (.N (.N (.N (.L 0x23230a63a121) (.L 0x608ae198ef)) (.L 0x10271ada64a981)) (.N (.L 0x805505f020dcd) (.L 0x10e93bd0b61861))))) (.N (.N (.N (.N (.N (.L 0x1f0b4a0e608864) (.L 0x220a76bc4e)) (.L 0x180a305c33a18b)) (.N (.L 0x10090b4663a18b) (.L 0x1807204496b8c8))) (.N (.N (.N (.L 0x10262392a5b5e1) (.L 0x1fae5250730c81)) (.L 0x23231c53a141)) (.N (.L 0x218ea5890d) (.L 0x10070218d70cc9)))) (.N (.N (.N (.N (.L 0x180b385c332984) (.L 0x2216f138e6)) (.L 0x246a8a742de1)) (.N (.L 0x180d400243a86c) (.L 0x22845740c7))) (.N (.N (.N (.L 0x100e1aca64254c) (.L 0x23045698ee)) (.L 0x1808304434ad8d)) (.N (.L 0xc0d78c0174105) (.L 0x180d3002442d83))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1003005856b8ef) (.L 0x182838dca5b1a1)) (.L 0x1008004863a543)) (.N (.N (.L 0x1c294186b71d81) (.L 0x1c0b30c2e3a54c)) (.L 0x1e0d49c617996c))) (.N (.N (.N (.L 0x1e2a4a0e322d81) (.L 0x4531d0a63464)) (.L 0x23595a642581)) (.N (.L 0x102d1916531d21) (.L 0x186c399e952c61)))) (.N (.N (.N (.N (.L 0x595ae389f0) (.L 0x1c0b5188f4258d)) (.L 0x10070048640d8d)) (.N (.L 0x23595c6431e1) (.L 0xa53a12a58c81))) (.N (.N (.N (.L 0x1c2a4986b69d01) (.L 0x236990952dc1)) (.L 0x80d70024309e5)) (.N (.L 0x180d400863a543) (.L 0x1c0c4182f21da3))))) (.N (.N (.N (.N (.N (.L 0x8531d2a60443) (.L 0x1006004884a963)) (.L 0x182a40de9634c1)) (.N (.L 0x80e78024589a5) (.L 0x1006021a278d27))) (.N (.N (.N (.L 0x100a0bccd19d8e) (.L 0x1006088684a984)) (.L 0x1e2a49cc36a181)) (.N (.L 0xc0d70c017c185) (.L 0x906f394c9)))) (.N (.N (.N (.N (.L 0x1053a12a08864) (.L 0x1c08398434a9a4)) (.L 0x10070048648d8d)) (.N (.L 0x22845719ed) (.L 0x1c0d61c2f1990b))) (.N (.N (.N (.L 0x102a1b4e84b1c1) (.L 0x916c1b8c7)) (.L 0x10060886952d8d)) (.N (.L 0x21a54c6b8c7) (.L 0x1c0939804429a3)))))) (.N (.N (.N (.N (.N (.N (.L 0x886d718a7) (.L 0x182c38dc642541)) (.L 0x242984798eb)) (.N (.N (.L 0x1cab524ee41181) (.L 0x904d798a7)) (.L 0x1808384434a96c))) (.N (.N (.N (.L 0x1c2a4986d3b1c1) (.L 0x102b23ce84a981)) (.L 0xa60e78d8d)) (.N (.L 0x91232c10d) (.L 0x10070b9eb610cd)))) (.N (.N (.N (.N (.L 0xb867299b0) (.L 0x10070898d790c8)) (.L 0x23515a63a581)) (.N (.L 0x1e2a49cc47a161) (.L 0x10070110d789c6))) (.N (.N (.N (.L 0x100610ce85316e) (.L 0x100b191a63a12a)) (.L 0x4531d0a5b064)) (.N (.L 0x102a1918f3a5a1) (.L 0x10090b9e6610ed))))) (.N (.N (.N (.N (.N (.L 0x110da629d6c) (.L 0x1c0c59c6f3214d)) (.L 0x100a1b8e84b1a6)) (.N (.L 0x1f2e4a0e619161) (.L 0x182938c8e32181))) (.N (.N (.N (.L 0x24a9cf2196d) (.L 0x1007004884ad83)) (.L 0x182a38da84b1c1)) (.N (.L 0x102d230a84a961) (.L 0xa045198ef)))) (.N (.N (.N (.N (.L 0x1807300244a982) (.L 0x1c0b4182f21d83)) (.L 0x10090b8663b1ab)) (.N (.L 0x1f8d5250730c8c) (.L 0x100600488531a3))) (.N (.N (.N (.L 0x1004089056996e) (.L 0x6531d0a5b861)) (.L 0x182730dc95b1a1)) (.N (.L 0x91301bcad) (.L 0x20de2694c7))))))))
private def fTab_8 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1f0b5250608864) (.L 0x1c08398221ad84)) (.L 0x102a23cc742da1)) (.N (.N (.L 0x10261b509531c1) (.L 0x9163714c7)) (.L 0x235e22b8c7))) (.N (.N (.N (.L 0xa531d0950c81) (.L 0x1c0b4186479d4c)) (.L 0x1f0b4a0e6231aa)) (.N (.L 0x100d230a64254b) (.L 0x180730443591e8)))) (.N (.N (.N (.N (.L 0x1f0b5250708864) (.L 0x180d3002442983)) (.L 0x110ce84b14b)) (.N (.L 0x1f8e5250730c8b) (.L 0x18083844352d84))) (.N (.N (.N (.L 0x110c8b6bca6) (.L 0x1c0c5a86469909)) (.L 0x18eb521a971881)) (.N (.L 0x8868639f0) (.L 0x10080b86663ced))))) (.N (.N (.N (.N (.N (.L 0x18073008952c62) (.L 0x182c38dc64a9a1)) (.L 0x180a485e63a16c)) (.N (.N (.L 0x180a48c8b730e8) (.L 0x180c385a332564)) (.L 0x23718a7425a1))) (.N (.N (.N (.L 0x1006088674298e) (.L 0x1c0d61c647194b)) (.L 0x847994b70450)) (.N (.L 0x8868635ee) (.L 0x1e0c59c617992d)))) (.N (.N (.N (.N (.L 0x180b389e43212c) (.L 0xa54254b68c81)) (.L 0x1c2941c645b1a1)) (.N (.L 0x182a491e85b8e1) (.L 0x9102714ef))) (.N (.N (.N (.L 0x1ceb524ed41881) (.L 0x3234c74254b)) (.L 0x10060048852d83)) (.N (.L 0x509d01b1af) (.L 0x4531d095b464)))))) (.N (.N (.N (.N (.N (.N (.L 0x1a07308604254c) (.L 0x1c0d3980122163)) (.L 0x3595a74254c)) (.N (.N (.L 0x1e2b52504638e1) (.L 0x89c33bca6)) (.L 0x1e09398600a16d))) (.N (.N (.N (.L 0x90e84a86c) (.L 0x18072044e5b0c8)) (.L 0x10070048848d8d)) (.N (.L 0x102d1916531d41) (.L 0x10060048a5b1a3)))) (.N (.N (.N (.N (.L 0x20c4e79ca6) (.L 0x1006191e84a98d)) (.L 0x1007004864254c)) (.N (.L 0x10060048a1b1cf) (.L 0x182d38c8e32d81))) (.N (.N (.N (.L 0x9162715a6) (.L 0x1807304434296c)) (.L 0x182b3118d4a9c1)) (.N (.L 0x102a238e84ada1) (.L 0x18072092c6b8c8))))) (.N (.N (.N (.N (.N (.L 0x178ce55b5d0) (.L 0x821b5c63810f)) (.L 0x110c8b794c7)) (.N (.L 0x1f2f5250719161) (.L 0x1c094182f21da3))) (.N (.N (.N (.L 0x10060110952d8d) (.L 0x2531d0952d81)) (.L 0x1c2a4986b6a181)) (.N (.L 0x180d505e44256c) (.L 0x1c0941c647198d)))) (.N (.N (.N (.N (.L 0xb1c578ccd) (.L 0x10070b9eb690cc)) (.L 0x1e2b49cc463541)) (.N (.L 0x10af2990950c81) (.L 0x1c08398434a96d))) (.N (.N (.N (.L 0x10261b509639e1) (.L 0x23718e84a961)) (.L 0xa045198ee)) (.N (.L 0x180d400274a963) (.L 0x180d405c331d6c))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0xb0451b4c7) (.L 0x1c08398221ada4)) (.L 0x1e2c4a0e35b4c1)) (.N (.N (.L 0x20de2699c5) (.L 0x180b505e33212c)) (.L 0x10070bc866392d))) (.N (.N (.N (.L 0x1f0c5a90608864) (.L 0x10070110c139a6)) (.L 0x10091adc63a18d)) (.N (.L 0x1129a531de4) (.L 0x1c0d398647212c)))) (.N (.N (.N (.N (.L 0x20dae798a7) (.L 0x806780886404e)) (.L 0x23228a63a121)) (.N (.L 0x180a485a331d8b) (.L 0x1c08398434ad8d))) (.N (.N (.N (.L 0x180b204474254d) (.L 0x104e298e952c64)) (.L 0x102e1918531d41)) (.N (.L 0x315f06086d) (.L 0x414c74bc43))))) (.N (.N (.N (.N (.N (.L 0x615af30dd0) (.L 0x182d38c8e32161)) (.L 0x23595a74a981)) (.N (.L 0x10060048952d8e) (.L 0x453a54b63464))) (.N (.N (.N (.L 0x1eeb5250769881) (.L 0x1c0d61c647192a)) (.L 0x10090b8c76914b)) (.N (.L 0x1028191c74a9a1) (.L 0x180d305c342584)))) (.N (.N (.N (.N (.L 0x853a12a60864) (.L 0x1c2b51ccf425a3)) (.L 0x2425847994b)) (.N (.L 0x90e850d8f) (.L 0x1c0d41c2f19984))) (.N (.N (.N (.L 0x1c0a4986b69d0c) (.L 0x20c4d718a7)) (.L 0x91a3298e9)) (.N (.L 0x2425ae218eb) (.L 0x4531d4b63464)))))) (.N (.N (.N (.N (.N (.N (.L 0x11388629d6c) (.L 0x904d298ee)) (.L 0x9d4e1a18d)) (.N (.N (.L 0x110d095116e) (.L 0x1e0c51cc323d2b)) (.L 0x1fad6292730c81))) (.N (.N (.N (.L 0x728724e619161) (.L 0x1c0c59c2e1992a)) (.L 0x32296e31d09)) (.N (.L 0x1807304434a88b) (.L 0x1e09398600a14b)))) (.N (.N (.N (.N (.L 0x2191c74254c) (.L 0x1e0d398600a54b)) (.L 0x8ea6a1c961cc1)) (.N (.L 0x180b505a63a184) (.L 0x9049298ef))) (.N (.N (.N (.L 0x180a48d6d3a18e) (.L 0x180c585c43a12a)) (.L 0x90c952da7)) (.N (.L 0x180d400244a96c) (.L 0x10e93bd0c69861))))) (.N (.N (.N (.N (.N (.L 0x180c5844e218ea) (.L 0x18073008863c4e)) (.L 0x24a9cf390cb)) (.N (.L 0x16b1c42a54b) (.L 0xa531d2c68c81))) (.N (.N (.N (.L 0x100a0b8864ada7) (.L 0x10ae298e860c81)) (.L 0x182a38da863921)) (.N (.L 0x1125a531de4) (.L 0x180d405c33254c)))) (.N (.N (.N (.N (.L 0x180c385c332964) (.L 0x182830c8f3ada1)) (.L 0x90ca588ef)) (.N (.L 0x1807304434a98b) (.L 0x1c093980122d83))) (.N (.N (.N (.L 0x1f8e5250730c8c) (.L 0x904d73cc5)) (.L 0x182730dc85b1a1)) (.N (.L 0x1824af411a3) (.L 0x100608869531a4))))))))
private def fTab_9 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x8531d4b60443) (.L 0x1c0839843531a4)) (.L 0x10070890a690cb)) (.N (.N (.L 0x1c0b310223a12a) (.L 0x3238e84a96c)) (.L 0x1fad5a90730c81))) (.N (.N (.N (.L 0x1139ab610c7) (.L 0x180d405c34a96c)) (.L 0x1c293988f42961)) (.N (.L 0x906c715a8) (.L 0x4531d0a5b464)))) (.N (.N (.N (.N (.L 0x2191c84a96c) (.L 0x1808384434a984)) (.L 0x1006088674914b)) (.N (.L 0x100a0b4663a18e) (.L 0x110d8d238c8))) (.N (.N (.N (.L 0x100a0b8884adaf) (.L 0x180b38da64254e)) (.L 0x90c32b4ee)) (.N (.L 0x1f0d4a0e61916c) (.L 0x1c0c398647a12b))))) (.N (.N (.N (.N (.N (.L 0x89f06b8e5) (.L 0x1007021cf1984d)) (.L 0x10071212a690cb)) (.N (.L 0x80e7802b134a6) (.L 0x182838dc64b1a1))) (.N (.N (.N (.L 0x9cad30dcf) (.L 0x1e0d598617a14c)) (.L 0x7287a4e6231a1)) (.N (.L 0x8a03634ae) (.L 0x1808304434a984)))) (.N (.N (.N (.N (.L 0x1a07308604256c) (.L 0x1c0d30c084a96c)) (.L 0x1fab5250731181)) (.N (.L 0x100a0b4663a124) (.L 0x1807300886bc4e))) (.N (.N (.N (.L 0x10261b4e863941) (.L 0x100e011822b4c7)) (.L 0x1c09398045b1a3)) (.N (.L 0x3b9e810d8d) (.L 0x18093002442963)))))) (.N (.N (.N (.N (.N (.N (.L 0x8a0d73cc5) (.L 0x10070050b70ccd)) (.L 0x1008004874a96c)) (.N (.N (.L 0x80530024135ee) (.L 0x1e0a49cc323d6c)) (.L 0x18083044352da4))) (.N (.N (.N (.L 0x1e0a4a0c35b4ec) (.L 0x1c0c59c6e3214d)) (.L 0x1120ae7a964)) (.N (.L 0x102d1aca63a581) (.L 0x18071802852d8d)))) (.N (.N (.N (.N (.L 0x170cec234cb) (.L 0x180a391e64258d)) (.L 0x322da531d09)) (.N (.L 0x1006004874254b) (.L 0x182940dc63b1a1))) (.N (.N (.N (.L 0x182930c8b69d01) (.L 0x20dc2698a7)) (.L 0x8053044f191ae)) (.N (.L 0x182c50d6e3a5a1) (.L 0x102c23ce852da1))))) (.N (.N (.N (.N (.N (.L 0x8067002c7b467) (.L 0x1e0d398600a14b)) (.L 0x180a305c33a12c)) (.N (.L 0x180e304433a14c) (.L 0xa53212b60c81))) (.N (.N (.N (.L 0x22532123235e1) (.L 0xb0ad31c6e)) (.L 0x23231c532141)) (.N (.L 0x1006088684b1ab) (.L 0x1c08398221b1a4)))) (.N (.N (.N (.N (.L 0xb1c5199af) (.L 0x170d2429d0c)) (.L 0x182938d6f431a1)) (.N (.L 0x31d421a18d) (.L 0x2218273cc7))) (.N (.N (.N (.L 0x2369d09531c1) (.L 0x40679c04609ae)) (.L 0x180730c8e4254b)) (.N (.L 0x1028191e74a9a1) (.L 0x1809405c33ad84))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1134884a96c) (.L 0x10080886952d84)) (.L 0x10070892a690cb)) (.N (.N (.L 0x100e0048b134a6) (.L 0x180c38da64254b)) (.L 0x1fad5a92838c81))) (.N (.N (.N (.L 0x322ca63a12a) (.L 0x415e76886e)) (.L 0x1c294188c6a961)) (.N (.L 0x100d004863a54b) (.L 0x186c399e852c61)))) (.N (.N (.N (.N (.L 0x180b3086479d2a) (.L 0xa531d0b68c81)) (.L 0x90c848d8d)) (.N (.L 0x1006088684b1cf) (.L 0x1c093980122163))) (.N (.N (.N (.L 0x180b308e84a984) (.L 0x1fae6292838c81)) (.L 0x1004088e56996e)) (.N (.L 0x102d191653a541) (.L 0x180d385c33254b))))) (.N (.N (.N (.N (.N (.L 0x1807300244a963) (.L 0xa0436b8c7)) (.L 0x2322ca6425e1)) (.N (.L 0x3231e531d09) (.L 0x1c0d3982f22123))) (.N (.N (.N (.L 0x10060048748d8e) (.L 0x1c0d6202e19d4b)) (.L 0x246a96f31d21)) (.N (.L 0x395cf83443) (.L 0x220a63a5c2)))) (.N (.N (.N (.N (.L 0x91836bca7) (.L 0x1e0d59c617a14c)) (.L 0x1c293986452d81)) (.N (.L 0x20c4d719e5) (.L 0x100702d8d78cc9))) (.N (.N (.N (.L 0x9cad7c06e) (.L 0x20de269ca6)) (.L 0x1fad62d4930c81)) (.N (.L 0x102a191e63a1a1) (.L 0x1808304434a98d)))))) (.N (.N (.N (.N (.N (.N (.L 0x1f8c5a92838864) (.L 0x9163298ed)) (.L 0x1c2a49c64634c1)) (.N (.N (.L 0x180b3044742984) (.L 0x1710ea1bccb)) (.L 0x453214b63464))) (.N (.N (.N (.L 0x910952d8d) (.L 0x180a305e4431a3)) (.L 0x102c1adaf31d21)) (.N (.L 0x8868695d0) (.L 0x1c0930c014298d)))) (.N (.N (.N (.N (.L 0x170ce84a984) (.L 0x182b38c8f32981)) (.L 0x992e19d8d)) (.N (.L 0x2514cb6bc8e) (.L 0x110d8d23cc8))) (.N (.N (.N (.L 0x10060052a58dac) (.L 0x1790e36994b)) (.L 0x102a1ada642581)) (.N (.L 0x886c695f0) (.L 0x186c49de852cc3))))) (.N (.N (.N (.N (.N (.L 0x5b203138c7) (.L 0x140733c044304e)) (.L 0x1c0c40c063a54d)) (.N (.L 0x180a485a33a08b) (.L 0x23ce5325c2))) (.N (.N (.N (.L 0x1c2a4a0645b4e1) (.L 0x40531c041bc4d)) (.L 0x4615a63a54b)) (.N (.L 0x180d400243a96c) (.L 0xa531d2a58c81)))) (.N (.N (.N (.N (.L 0x180b505c331d09) (.L 0x1006021621b5e7)) (.L 0x10090b8663a18d)) (.N (.L 0x1006088684a98b) (.L 0x1c0d3986e4296c))) (.N (.N (.N (.L 0x10261ada9531c1) (.L 0x180c385a332964)) (.L 0x82495c63808f)) (.N (.L 0x10291918f3a141) (.L 0x23da22b8c7))))))))
private def fTab_10 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0xa12a5b043) (.L 0x1e0d398600a14c)) (.L 0x1824af511a3)) (.N (.N (.L 0x1e2e524e322d81) (.L 0x10060110952d83)) (.L 0x1e0d398617a12c))) (.N (.N (.N (.L 0x2690c75396c) (.L 0x1c0d4186479d4b)) (.L 0x2425cf3114b)) (.N (.L 0x104d298e84a864) (.L 0x688af198ee)))) (.N (.N (.N (.N (.L 0x10070b8684a984) (.L 0x178d0429d6c)) (.L 0x180b5044742584)) (.N (.L 0x102623ce952dc1) (.L 0x1006089e9690e8))) (.N (.N (.N (.L 0x10060886a22daf) (.L 0x180c58c8d3212a)) (.L 0x3595c63a12c)) (.N (.L 0x102d1916531d01) (.L 0x182830c8f3b1a1))))) (.N (.N (.N (.N (.N (.L 0x8531d0950443) (.L 0x415e63b443)) (.L 0x2371d2a634c1)) (.N (.N (.L 0x1c0a4986e3a18f) (.L 0x168cc742544)) (.L 0x180838dc64ad8d))) (.N (.N (.N (.L 0x110ce8531cf) (.L 0x1c0d61c2e19904)) (.L 0x1c293988c6a961)) (.N (.L 0x315cf83043) (.L 0xa53212a60c81)))) (.N (.N (.N (.N (.L 0x18073002442583) (.L 0x1e0b398617a18d)) (.L 0x2322da531d21)) (.N (.L 0x100a1ada63a12c) (.L 0x48679c4970088))) (.N (.N (.N (.L 0x22531d03239e1) (.L 0x1807305e442543)) (.L 0xa53a56c68c81)) (.N (.L 0x9c4573c6d) (.L 0x170d0429d8d)))))) (.N (.N (.N (.N (.N (.N (.L 0x18073002452d82) (.L 0x1c0c398647a16d)) (.L 0x1c2a41c6e4b1a1)) (.N (.N (.L 0x10060110b135ee) (.L 0x1e2a49cc323d61)) (.L 0xa53a12c68c81))) (.N (.N (.N (.L 0x1e2a4a0c369d81) (.L 0x1c0c59c2e1990a)) (.L 0x2047a96111dc6)) (.N (.L 0x1807304434248b) (.L 0x1e0c398617a56d)))) (.N (.N (.N (.N (.L 0x170cea634cb) (.L 0x886d2bcc7)) (.L 0x182938d6e431a1)) (.N (.L 0x24614c742561) (.L 0xa0434b8c7))) (.N (.N (.N (.L 0x2322da532541) (.L 0x10070b8884a963)) (.L 0x23594c742541)) (.N (.L 0x91501b8ad) (.L 0x180d385c342d84))))) (.N (.N (.N (.N (.N (.L 0x853a12a58443) (.L 0x904d298ef)) (.L 0x218ea5bc4e)) (.N (.L 0x10090b4663a18e) (.L 0x1c0d4186479d6c))) (.N (.N (.N (.L 0x1128a65b88d) (.L 0x1006088684a964)) (.L 0x1e2b524c463501)) (.N (.L 0x1807308684b1ab) (.L 0x182930c8f3a1a1)))) (.N (.N (.N (.N (.L 0x8531d0a58443) (.L 0x1c0c41c2e1994b)) (.L 0x180c380c84a86d)) (.N (.L 0x1f2f5250719181) (.L 0x18073002442da3))) (.N (.N (.N (.L 0x182a30da742581) (.L 0x170d04298ec)) (.L 0x180730024409c9)) (.N (.L 0x11394d218eb) (.L 0x1c0d4a06e3a96c))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0xa531d0960c81) (.L 0x9123298ed)) (.L 0x90e950d8d)) (.N (.N (.L 0x1f0e520e61916c) (.L 0x2304531daf)) (.L 0x1e093986052d8d))) (.N (.N (.N (.L 0x180c58443698ea) (.L 0x1c0d41c2e19984)) (.L 0x1006088e96914b)) (.N (.L 0xac6573d0c) (.L 0x180c591e64254d)))) (.N (.N (.N (.N (.L 0x904e79ca6) (.L 0x1807300888344e)) (.L 0x1e2c4a0c352da1)) (.N (.L 0x100a0b467431cf) (.L 0x182d38dc84ad81))) (.N (.N (.N (.L 0x1710c84ada7) (.L 0x182c38c8d32dc1)) (.L 0x102e230a74a961)) (.N (.L 0x102d191853a541) (.L 0x1c0c4182f21d63))))) (.N (.N (.N (.N (.N (.L 0x180c585e33a12a) (.L 0x182d38c8e32181)) (.L 0x218e9589cf)) (.N (.L 0x18eb51dc849881) (.L 0x1c093980122183))) (.N (.N (.N (.L 0x90e373ca6) (.L 0x18082044e634c7)) (.L 0x90c952de7)) (.N (.L 0x1807308684b48b) (.L 0x170da429d09)))) (.N (.N (.N (.N (.L 0x8531d0a60443) (.L 0x1c0b51c2f225a3)) (.L 0x23515a742581)) (.N (.L 0x1128a65bc8e) (.L 0x18072044f4b4c8))) (.N (.N (.N (.L 0x180b304495308d) (.L 0x20531dc00904d)) (.L 0x4531d0b63464)) (.N (.L 0x89c3634af) (.L 0x1c0d61c2e1992a)))))) (.N (.N (.N (.N (.N (.N (.L 0x853254b60864) (.L 0x180d3002442963)) (.L 0x2322ca63a541)) (.N (.N (.L 0x24615c642561) (.L 0x1710e84a983)) (.L 0x1808304435b1a4))) (.N (.N (.N (.L 0x1253212a191a1) (.L 0x1c0c59c2e1a144)) (.L 0x111dcf3114b)) (.N (.L 0x102d230a642561) (.L 0x10070b9e9610cd)))) (.N (.N (.N (.N (.L 0x1007004884a982) (.L 0x186b399e863461)) (.L 0x100b088e84b1aa)) (.N (.L 0x22d826b8cf) (.L 0x220af3a44e))) (.N (.N (.N (.L 0x1006088674258f) (.L 0x180c305c43a963)) (.L 0x102a1916d32121)) (.N (.L 0x8868635cf) (.L 0x1e0c498617a16d))))) (.N (.N (.N (.N (.N (.L 0x5b1e3138c7) (.L 0x1087135cf30088)) (.L 0x1c2a41c8f32561)) (.N (.L 0x1026231e742961) (.L 0x89e34b8a7))) (.N (.N (.N (.L 0x1c29418645b4e1) (.L 0x182730c8d5b1c1)) (.L 0x90c952d8d)) (.N (.L 0xc5439af80c01) (.L 0x1c0d41c2e1996c)))) (.N (.N (.N (.N (.L 0x1807300244ad83) (.L 0x1808304434a9a4)) (.L 0x2192a5bc4e)) (.N (.L 0x10ad29d0950c81) (.L 0x1c0d3982e1a56c))) (.N (.N (.N (.L 0x111cad799c4) (.L 0x170cc723d6c)) (.L 0xa531d6c68c81)) (.N (.L 0x1029191e7429a1) (.L 0x91832b8c7))))))))
private def fTab_11 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x910952d82) (.L 0x1c0d30c014a96c)) (.L 0x1c2941c8c69961)) (.N (.N (.L 0x180a485e43386c) (.L 0x20dc26bce5)) (.L 0x20de2718a7))) (.N (.N (.N (.L 0x180a385c33212c) (.L 0x180d405c332d84)) (.L 0x98433b1af)) (.N (.L 0x1008004874a86c) (.L 0x10e943d6c69c61)))) (.N (.N (.N (.N (.L 0x100f030ae31da2) (.L 0x10070110c789c6)) (.L 0x1c294186452d81)) (.N (.L 0x1c2a3986463921) (.L 0x1808304434a96c))) (.N (.N (.N (.L 0x10060048a5b1af) (.L 0x10ae298ea58c81)) (.L 0x2322da84a9c1)) (.N (.L 0x31d221a18d) (.L 0x10070b9e33310d))))) (.N (.N (.N (.N (.N (.L 0x180ce8638cb) (.L 0x20de271da6)) (.L 0x10261916e3a121)) (.N (.L 0x182a311e95b901) (.L 0x23238c952d81))) (.N (.N (.N (.L 0x23595cf31d81) (.L 0x186d59de84a8c3)) (.L 0x2023b9e02194b)) (.N (.L 0x58cae7a18d) (.L 0x1fad62d2730c81)))) (.N (.N (.N (.N (.L 0xadcd80ce6) (.L 0x1c2b51ccf42583)) (.L 0x1e2b4a0e463541)) (.N (.L 0xa4a66386f) (.L 0x140733c044344e))) (.N (.N (.N (.L 0x1c283988e4a961) (.L 0x120e298e00904d)) (.L 0x1fac5a90730c81)) (.N (.L 0x102d1916542541) (.L 0x180d605c332964)))))) (.N (.N (.N (.N (.N (.N (.L 0x1fac5a50730c81) (.L 0x10060050278da7)) (.L 0x182838dc9531a1)) (.N (.N (.L 0x1c2a4988f42dc1) (.L 0x323d0531d4c)) (.L 0x1c08398434ada4))) (.N (.N (.N (.L 0x1f0b52506231a7) (.L 0x1c0c59c2e19909)) (.L 0x246a96e3a121)) (.N (.L 0x1f2d4a0e619161) (.L 0x1c0938c2f3296d)))) (.N (.N (.N (.N (.L 0x1807300284a843) (.L 0x102b23cc84a981)) (.L 0x182730c8a72121)) (.N (.L 0x100a0b4663a58b) (.L 0x182940dc75b1a1))) (.N (.N (.N (.L 0x3230a63a12a) (.L 0x20dcf134c5)) (.L 0x10271916d42541)) (.N (.L 0xc0d70c0153e05) (.L 0x10060892c790e8))))) (.N (.N (.N (.N (.N (.L 0x1053a54c08864) (.L 0x910c1bcc7)) (.L 0x1e0a4a0e3231a6)) (.N (.L 0x4a9636998e) (.L 0x180938dc642d8d))) (.N (.N (.N (.L 0x4472daf29822) (.L 0x236a12a5b1c1)) (.L 0x23595c63a181)) (.N (.L 0x102a1918e3a1a1) (.L 0x453212a5b064)))) (.N (.N (.N (.N (.L 0x853a12a60443) (.L 0x182730c8f42da1)) (.L 0x1006088672296f)) (.N (.L 0x100608869531ab) (.L 0x220a64bc4e))) (.N (.N (.N (.L 0x180e300244a86c) (.L 0x10070b8664a964)) (.L 0x180730dc84ad8d)) (.N (.L 0x8a03434af) (.L 0x9183298ed))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x853212a60864) (.L 0x10070050c70ccd)) (.L 0x7297290719161)) (.N (.N (.L 0x3238e53212a) (.L 0x180c385a332544)) (.L 0x1007089e9690c8))) (.N (.N (.N (.L 0x1006004874a96c) (.L 0x1c0d41c2e19964)) (.L 0x23595a63a181)) (.N (.L 0x1807308684a88b) (.L 0x1c093980122da3)))) (.N (.N (.N (.N (.L 0x453212a5b022) (.L 0x1006004884ad83)) (.L 0x1c293986e431a1)) (.N (.L 0x100a0b468639e9) (.L 0x1c0c3982f22123))) (.N (.N (.N (.L 0x1006088674248b) (.L 0x1fce62d4941c64)) (.L 0x984f28dae)) (.N (.L 0x1c0b398484a984) (.L 0x1c0c4186479d4b))))) (.N (.N (.N (.N (.N (.L 0x18073002442543) (.L 0x182d40dc63ad81)) (.L 0x1c2a41c6f4b1a1)) (.N (.L 0x98e794cb2044d) (.L 0x2206f138e6))) (.N (.N (.N (.L 0x1006088674258e) (.L 0x110d0952d84)) (.L 0x23230a642541)) (.N (.L 0x8054002480dcd) (.L 0x1809311e74296c)))) (.N (.N (.N (.N (.L 0x2191c74254b) (.L 0x1e0d59c617990a)) (.L 0x2322da531d01)) (.N (.L 0x10261adc84a981) (.L 0x1808304434a96d))) (.N (.N (.N (.L 0x18eb51da849881) (.L 0x231e26b8e6)) (.L 0x910a5b1a3)) (.N (.L 0x118d2a18f1802e) (.L 0x180930024429a3)))))) (.N (.N (.N (.N (.N (.N (.L 0x854254b60443) (.L 0x1c0d3980122143)) (.L 0x2371d0a634c1)) (.N (.N (.L 0x90e952d8e) (.L 0x323cc84a96c)) (.L 0x4531d2a5b064))) (.N (.N (.N (.L 0x23595c63a981) (.L 0x180c385c33254b)) (.L 0xc0e573c6d)) (.N (.L 0x1e2d49cc322d81) (.L 0xa53a12a60c81)))) (.N (.N (.N (.N (.L 0x91cd7c0e5) (.L 0x186d399e85b061)) (.L 0x1c29418645b1a1)) (.N (.L 0x1006004874296e) (.L 0x100700488139e6))) (.N (.N (.N (.L 0x3595c63a14c) (.L 0x608a331dcf)) (.L 0x1807300244296c)) (.N (.L 0x102a1918f3a1a1) (.L 0x1e0c4986179d6d))))) (.N (.N (.N (.N (.N (.L 0x10070886d3212a) (.L 0x453212a63464)) (.L 0x2463cc742961)) (.N (.L 0x180a485a33208b) (.L 0x10090bc87638cd))) (.N (.N (.N (.L 0x180a385c43216c) (.L 0x182b50c8d32121)) (.L 0x1007004c84a963)) (.N (.L 0x1f0d524e61916c) (.L 0x100610d2a5b1a4)))) (.N (.N (.N (.N (.L 0x1053a96c08864) (.L 0x10080b9e332cec)) (.L 0x180b30447431aa)) (.N (.L 0x1f2d5250619181) (.L 0x18073002813c69))) (.N (.N (.N (.L 0x21a12a63cce) (.L 0x18eb521c961cc3)) (.L 0x453254b63464)) (.N (.L 0x24a9ae218eb) (.L 0x82695c63808f))))))))
private def fTab_12 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x18073002442d83) (.L 0x1e0c59c617990a)) (.L 0xc0d78c0153a05)) (.N (.N (.L 0x10261ada742981) (.L 0x1007191c84a96c)) (.L 0x453212b63464))) (.N (.N (.N (.L 0x5b1c3134c7) (.L 0x1c0b4186479d8d)) (.L 0x180b485c63b1aa)) (.N (.L 0x1c0d51c8e3212b) (.L 0x110c8f414c7)))) (.N (.N (.N (.N (.L 0x1053212a08864) (.L 0x1c0c59c2f1992a)) (.L 0x1e0b5188111d09)) (.N (.L 0x180a485a34388b) (.L 0x182938c8e321a1))) (.N (.N (.N (.L 0x4614c74a96f) (.L 0x102b191a642541)) (.L 0x23231c532121)) (.N (.L 0x60d73c600a8ac) (.L 0x182830c8f3ad81))))) (.N (.N (.N (.N (.N (.L 0x1fac5a92838c81) (.L 0x182c38c8e32961)) (.L 0x23231a542541)) (.N (.N (.L 0x1c2a4986e3a181) (.L 0x180c585a331d0a)) (.L 0x10070886952d84))) (.N (.N (.N (.L 0xa8a66346e) (.L 0x10ed3bd0a59861)) (.L 0x11412e7914b)) (.N (.L 0x1e0b398811212a) (.L 0x1c0c58c2f4254d)))) (.N (.N (.N (.N (.L 0x52dc3389e6) (.L 0x1e0b398617a98d)) (.L 0x1c28398645b1a1)) (.N (.L 0x168cc74258b) (.L 0x221a273cc7))) (.N (.N (.N (.L 0x90e81b1cf) (.L 0x1807305c442543)) (.L 0x4531d0963464)) (.N (.L 0x984573c6d) (.L 0x180d605c33212b)))))) (.N (.N (.N (.N (.N (.N (.L 0x1003005456b8c7) (.L 0x1c0c3982f221a3)) (.L 0x35b4ce3a54c)) (.N (.N (.L 0x1f0b52506231c7) (.L 0x18073002952de3)) (.L 0xa53a12b68c81))) (.N (.N (.N (.L 0x23594c74a981) (.L 0x1c0c59c6e3212a)) (.L 0x23595a63a581)) (.N (.L 0x180d4002431d2b) (.L 0x1e0c398617a16d)))) (.N (.N (.N (.N (.L 0x615c63b5e2) (.L 0x180730c8f4254b)) (.L 0x180b304484b1aa)) (.N (.L 0x1006088e84b88b) (.L 0x10281b8c752d81))) (.N (.N (.N (.L 0x1124ae32c8d) (.L 0x236990952d81)) (.L 0x1c0e598484a984)) (.N (.L 0x24614c74a961) (.L 0x18072044e4b4c8))))) (.N (.N (.N (.N (.N (.L 0x805380221b5d0) (.L 0x220a63b44e)) (.L 0x90c7589cf)) (.N (.L 0x180a485a331d0c) (.L 0x1808384434ad8d))) (.N (.N (.N (.L 0x1006004874256d) (.L 0x1807300245b06d)) (.L 0x1e0a49cc35b50c)) (.N (.L 0x110d4c5b8c7) (.L 0x1c0941c2e199a4)))) (.N (.N (.N (.N (.L 0x615e63b5c3) (.L 0x1c0c41c2e1a96d)) (.L 0x90ca589ee)) (.N (.L 0x1f2f520e619181) (.L 0x180d605e34254b))) (.N (.N (.N (.L 0x90e848d8e) (.L 0x179183718eb)) (.L 0xa53214b60c81)) (.N (.L 0x10040892d298eb) (.L 0x1c0d4a02e198ec))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x1006089a44254b) (.L 0x1007089ec690c8)) (.L 0x1e2c525035b4c1)) (.N (.N (.L 0x180e304434254c) (.L 0x100c0b46642544)) (.L 0x4531d0952c64))) (.N (.N (.N (.L 0x1f0c5a90708864) (.L 0x1c0d41c647196c)) (.L 0x10090b8663914b)) (.N (.L 0x886c695cf) (.L 0x180b391e64254d)))) (.N (.N (.N (.N (.L 0xad8f68ce6) (.L 0x42695d033c04)) (.L 0x46a8a63a12b)) (.N (.L 0x3a9af1998e) (.L 0x23238c84a961))) (.N (.N (.N (.L 0x110ce84a98b) (.L 0x1c0e398221a96c)) (.L 0x182b3118d42541)) (.N (.L 0x110d4d214c7) (.L 0x1006021821a5e7))))) (.N (.N (.N (.N (.N (.L 0x231c5788f0) (.L 0x1e0d6186179d4b)) (.L 0x18531d6e2044f)) (.N (.L 0x10061ada74254c) (.L 0x182838c8e325a1))) (.N (.N (.N (.L 0x322da53212a) (.L 0x100d0216c70cc7)) (.L 0x90c852de7)) (.N (.L 0x1807308685348b) (.L 0x10070110313926)))) (.N (.N (.N (.N (.L 0x886d818a7) (.L 0x10070b9ea590cc)) (.L 0x23231a531d01)) (.N (.L 0x3595e63a14c) (.L 0x1c0d49c6f3216c))) (.N (.N (.N (.L 0x40533c0110dae) (.L 0x1e0c5a8e371909)) (.L 0xa53212c68c81)) (.N (.L 0x1007088684a88b) (.L 0xa53214b68c81)))))) (.N (.N (.N (.N (.N (.N (.L 0x8531d2a58864) (.L 0x182c38dc642961)) (.L 0x246996e3a141)) (.N (.N (.L 0x2322dc542541) (.L 0x1007088684ad84)) (.L 0x1fad6292838c81))) (.N (.N (.N (.L 0x3234e53212a) (.L 0x1c0c59c2e1992d)) (.L 0x100611d096914b)) (.N (.L 0x1f2d520e619181) (.L 0x1e0c49c617990d)))) (.N (.N (.N (.N (.L 0x1053a12b08864) (.L 0x1c08398221a9a4)) (.L 0x90c84ad8d)) (.N (.L 0x221626bcce) (.L 0x20531de00904e))) (.N (.N (.N (.L 0x1c6b524ed43881) (.L 0x1710e84a963)) (.L 0x1c0b5248c698e8)) (.N (.L 0x180730443531ab) (.L 0x1c0d49c647190c))))) (.N (.N (.N (.N (.N (.L 0x110dc63a12a) (.L 0x1807300887b44e)) (.L 0x1008010c74a96c)) (.N (.L 0x180a485a6431c4) (.L 0x23238c852d81))) (.N (.N (.N (.L 0x24615a64a961) (.L 0x1fae62d4940c81)) (.L 0x110ce95116d)) (.N (.L 0x11212f218eb) (.L 0x180d405c33296c)))) (.N (.N (.N (.N (.L 0x170ce96354b) (.L 0x1c0b398647a14d)) (.L 0x90ca589cf)) (.N (.L 0x180730443431ab) (.L 0x4531d095b064))) (.N (.N (.N (.L 0x10eb3b52a71881) (.L 0x100b0b8663a544)) (.L 0x90492b8c7)) (.N (.L 0x180d505c44256c) (.L 0x180730443591c8))))))))
private def fTab_13 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x1f0c5a92808864) (.L 0x23cc53b44e)) (.L 0x1e2a4a0e469961)) (.N (.N (.L 0x1e2e4a0e322d81) (.L 0x100c0b4664254b)) (.L 0x1fcd5a92839864))) (.N (.N (.N (.L 0x916c1b4c7) (.L 0x180d3802442d83)) (.L 0x1006088684914b)) (.N (.L 0x1e0b398811214d) (.L 0x8869298ef)))) (.N (.N (.N (.N (.L 0x170d0952d84) (.L 0x1c0d3980442543)) (.L 0x1e2941cc322961)) (.N (.L 0x100610ce84a98e) (.L 0x18072044c6b8c8))) (.N (.N (.N (.L 0x22532543235e1) (.L 0x1007191a64254b)) (.L 0x100610ce84b16e)) (.N (.L 0x180d4002431d43) (.L 0x1c08398221a54b))))) (.N (.N (.N (.N (.N (.L 0x18073086d4a96c) (.L 0x1007004884a963)) (.L 0x10080048750d8d)) (.N (.L 0x10060112b135ee) (.L 0x1c0939804431a3))) (.N (.N (.N (.L 0x8985699cf) (.L 0x1e0d5986179d0a)) (.L 0x90c3695e7)) (.N (.L 0x89e3634ae) (.L 0x1fad5a50730c81)))) (.N (.N (.N (.N (.L 0x1f8c5a90730443) (.L 0x1e0d398600a56c)) (.L 0x1e2b41cc463541)) (.N (.L 0x80e78024134c5) (.L 0x1087125cf30088))) (.N (.N (.N (.L 0x1006004874246c) (.L 0x220456b8c7)) (.L 0xa531d0c68c81)) (.N (.L 0x1c0b398224a984) (.L 0x1c0d61c6e3212b)))))) (.N (.N (.N (.N (.N (.N (.L 0xa531d0958c81) (.L 0x10060218278da7)) (.L 0x1007088684a98b)) (.N (.N (.L 0x1124a65bc8e) (.L 0x91832bcc7)) (.L 0xa531d0a58c81))) (.N (.N (.N (.L 0x1e2b4a0c4634e1) (.L 0x10070b86653d6c)) (.L 0x7287a4e61a961)) (.N (.L 0x1807304434288b) (.L 0x1e0c49c617a16d)))) (.N (.N (.N (.N (.L 0x180b305c33a54c) (.L 0x180b511e64258d)) (.L 0x1c0d61c0642563)) (.N (.L 0x1006004884a96c) (.L 0x89e3494c7))) (.N (.N (.N (.L 0x23594c742981) (.L 0x89cf19ca6)) (.L 0x1c6b51ccd42481)) (.N (.L 0x102d230a63a961) (.L 0x10070110d708c9))))) (.N (.N (.N (.N (.N (.L 0x8531d4b60864) (.L 0x220af3b44e)) (.L 0x100708868531a6)) (.N (.L 0x180a48d6d31d0c) (.L 0x1c0d4186479d2c))) (.N (.N (.N (.L 0xac45719af) (.L 0x9185698ee)) (.L 0x1c2a3986d431c1)) (.N (.L 0x110d4c6b8c7) (.L 0x1c0941c647196c)))) (.N (.N (.N (.N (.L 0x10070048a589c6) (.L 0x180d180284a96c)) (.L 0x2192a589e7)) (.N (.L 0x102d1aca742981) (.L 0x904e7c0c5))) (.N (.N (.N (.L 0x10261ada84a981) (.L 0x40533c01209ae)) (.L 0x10060886952d84)) (.N (.L 0x102823ce952da1) (.L 0x1c0730c014296c))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0xb0451bcc7) (.L 0x10070886952da4)) (.L 0x10070892a634cb)) (.N (.N (.L 0x23230a63a541) (.L 0x609cf19da6)) (.L 0x1fcd62d4941c64))) (.N (.N (.N (.L 0x1f2a4a0e619161) (.L 0x10070110b139a6)) (.L 0x1e0941cc46354b)) (.N (.L 0x1e2d41cc322d81) (.L 0xa53a54b60c81)))) (.N (.N (.N (.N (.L 0x80530083139f0) (.L 0x180c305c34296d)) (.L 0x23231a532121)) (.N (.L 0x429af1998e) (.L 0x1c08398221a56d))) (.N (.N (.N (.L 0x1cab524ed41181) (.L 0x180e3002452d83)) (.L 0x10261916d4a9c1)) (.N (.L 0x1807308695348b) (.L 0x10080b9e3330ed))))) (.N (.N (.N (.N (.N (.L 0x18073002452d83) (.L 0x1807304435b1a4)) (.L 0x1007088684a98d)) (.N (.L 0x228456b8cf) (.L 0x1c0d398647a12c))) (.N (.N (.N (.L 0x11061b58e0052a) (.L 0x1c0d6206471d4b)) (.L 0x90c84a86c)) (.N (.L 0x8a03434ae) (.L 0x170d4429d09)))) (.N (.N (.N (.N (.L 0x8531d0960443) (.L 0x1c0d38c2f3254c)) (.L 0x246a8a63a161)) (.N (.L 0x2371d09531e1) (.L 0x1c0d61c6f3212b))) (.N (.N (.N (.L 0x110c8b695f0) (.L 0x20de26b8e5)) (.L 0x1fad62d4940c81)) (.N (.L 0x102a231e74ada1) (.L 0x1c0d61c2e1a12a)))))) (.N (.N (.N (.N (.N (.N (.L 0xa531d4b60c81) (.L 0x182c38dc852da1)) (.L 0x23234c53a141)) (.N (.N (.L 0x1006088674288b) (.L 0x904d315e7)) (.L 0x182d40dc652d81))) (.N (.N (.N (.L 0x3595c63a54c) (.L 0x180d3002442543)) (.L 0x8a033b1af)) (.N (.L 0x805400241b9b0) (.L 0xa53254c68c81)))) (.N (.N (.N (.N (.L 0x906d798a7) (.L 0x10ed43d4b61c61)) (.L 0x23231a531d21)) (.N (.L 0x182a311e85b8e1) (.L 0x10070110f3244e))) (.N (.N (.N (.L 0x1c0b310224254d) (.L 0x1790e36996c)) (.L 0x2322da742541)) (.N (.L 0x110d0a63cc7) (.L 0x1e0c4986179d0d))))) (.N (.N (.N (.N (.N (.L 0x18073060342544) (.L 0x10070050c78ccd)) (.L 0x11214f218eb)) (.N (.L 0x102623ce852dc1) (.L 0x1e0d498617a16c))) (.N (.N (.N (.L 0x1e2a41cc322d81) (.L 0x100e0204578cc7)) (.L 0x111d09710cb)) (.N (.L 0x1c0d6200131d63) (.L 0x1c083984352d8d)))) (.N (.N (.N (.N (.L 0x1807300284b043) (.L 0x1c0b4182f21d43)) (.L 0x1e2941cc3231a1)) (.N (.L 0x1e0b398811254d) (.L 0x18061802852d8d))) (.N (.N (.N (.L 0x10eb3b50951881) (.L 0x168cca591cc)) (.L 0x40531c041bc4e)) (.N (.L 0x102d1aca63a981) (.L 0x182730c8e431a1))))))))
private def fTab_14 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0x10531d0c08864) (.L 0x10070bc865396c)) (.L 0x1008004863a54b)) (.N (.N (.L 0x180a485e43a06c) (.L 0x23238e84a961)) (.L 0x1c083984352d84))) (.N (.N (.N (.L 0x5b1e3134c7) (.L 0x1c0d4182f21d63)) (.L 0x1007010c84a96c)) (.N (.L 0xac657218d) (.L 0xb5c578cc7)))) (.N (.N (.N (.N (.L 0x10070b8684a964) (.L 0x180c585e34254d)) (.L 0x246a8a63a561)) (.N (.L 0x1006088685316e) (.L 0x180c38dc64254b))) (.N (.N (.N (.L 0x2429cf2196d) (.L 0x102b1b4c84a9c1)) (.L 0x19eb521a939881)) (.N (.L 0x180d400874a96c) (.L 0xa54a96c68c81))))) (.N (.N (.N (.N (.N (.L 0x89f06b8c5) (.L 0x100700488139a6)) (.L 0x1c2a41c64634c1)) (.N (.N (.L 0x18eb49dc879881) (.L 0x168cc723d6c)) (.L 0x10070050d70cc9))) (.N (.N (.N (.L 0x100610cea62dee) (.L 0x1c0d61c647190b)) (.L 0x180c48d6d798e8)) (.N (.L 0x984e7c06c) (.L 0x1e093986042d8d)))) (.N (.N (.N (.N (.L 0x10531d2a08864) (.L 0x1e0b51c6179909)) (.L 0x235b8c74b1a1)) (.N (.L 0x180b3044742584) (.L 0x415e638c4e))) (.N (.N (.N (.L 0x10060048740d8e) (.L 0x10060b4684a964)) (.L 0xa531d0968c81)) (.N (.L 0x10ad2990950c81) (.L 0x1c0d61c2e19909)))))) (.N (.N (.N (.N (.N (.N (.L 0x2192084a96c) (.L 0x18083844352d8d)) (.L 0x23595a742581)) (.N (.N (.L 0x2515a65bc8e) (.L 0x1807300244a98f)) (.L 0xa53256c68c81))) (.N (.N (.N (.L 0x1c294186b69d81) (.L 0x180b385c332544)) (.L 0x1121cf3114b)) (.N (.L 0x1f8d5250730c8b) (.L 0x10ec43d2a59cc3)))) (.N (.N (.N (.N (.L 0x10531d4c08864) (.L 0x182730c8f42d81)) (.L 0x728724e6231a1)) (.N (.L 0x100a0b4663a08b) (.L 0x1807304434b1a4))) (.N (.N (.N (.L 0x13ac4b94730d61) (.L 0x89c3698a7)) (.L 0x10eb3b50a71881)) (.N (.L 0x90c74a96c) (.L 0x170d0429d2d))))) (.N (.N (.N (.N (.N (.L 0x8531d2a58443) (.L 0x10070110f3344e)) (.L 0x18531d6f2044e)) (.N (.L 0x180a48d6d3218e) (.L 0x10080bcec70ccd))) (.N (.N (.N (.L 0x110d0922daf) (.L 0x91832b4c7)) (.L 0x1f0b524e6231a8)) (.N (.L 0x180d400243a46c) (.L 0x108710d2e3010f)))) (.N (.N (.N (.N (.L 0xb1cf19ccd) (.L 0x1c0c41c2e1996d)) (.L 0x98a763c6d)) (.N (.L 0x90c74a86c) (.L 0x18083844352da4))) (.N (.N (.N (.L 0x1004089456996e) (.L 0x18073086952d84)) (.L 0x182c30dc84a961)) (.N (.L 0x24798e952da1) (.L 0x1807304434a96c))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x40531c0110dae) (.L 0x10070110952d83)) (.L 0x110d09531a6)) (.N (.N (.L 0x10ae298e950c81) (.L 0x171103298eb)) (.L 0x1c08398221a584))) (.N (.N (.N (.L 0x4614c74254b) (.L 0x82694c77008f)) (.L 0x1006089096914b)) (.N (.L 0x8868695cf) (.L 0x18071802b63cc9)))) (.N (.N (.N (.N (.L 0x853a12a58864) (.L 0x1c08398221a964)) (.L 0x1f0c4a0e61a96d)) (.N (.L 0x110d09531cf) (.L 0xa531d2b60c81))) (.N (.N (.N (.L 0x1006004874286c) (.L 0x1fae6250730c81)) (.L 0x180e3802432543)) (.N (.L 0x102a191c63a1a1) (.L 0x1c0d41c6e3254b))))) (.N (.N (.N (.N (.N (.L 0xaded70ce6) (.L 0x10281b8c74a961)) (.L 0x218ea589cf)) (.N (.L 0x91432b8cf) (.L 0x182838dc64ad81))) (.N (.N (.N (.L 0x17ac6571d4c) (.L 0x1c0d6202e198eb)) (.L 0x246a96f31d01)) (.N (.L 0x24614c742961) (.L 0x180730024431a3)))) (.N (.N (.N (.N (.L 0xadcd19ccf) (.L 0x180c305c342da4)) (.L 0x235b8c7431a1)) (.N (.L 0x168cc922dca) (.L 0x1c0d49c2f19984))) (.N (.N (.N (.L 0x91432be0d) (.L 0x10070048b60dc6)) (.L 0x1fad62d4830c81)) (.N (.L 0x185431ed1802e) (.L 0x1c0d61c2e1992b)))))) (.N (.N (.N (.N (.N (.N (.L 0x180c3844e2194b) (.L 0x1808304434a964)) (.L 0x1c2a4a064634c1)) (.N (.N (.L 0x322dc53212a) (.L 0x100f01182298ed)) (.L 0x1fad62d4838c81))) (.N (.N (.N (.L 0x110c8b695c6) (.L 0x180d3002442583)) (.L 0x246a96e31d21)) (.N (.L 0x9c4573e03) (.L 0x1e0c59c6179909)))) (.N (.N (.N (.N (.L 0x1134864254b) (.L 0x186b399e953461)) (.L 0x352dcd3212c)) (.N (.L 0x10060886a22dcf) (.L 0x1e09398600ad8d))) (.N (.N (.N (.L 0x23234e532541) (.L 0x89cf19da6)) (.L 0x182b5118d3a121)) (.N (.L 0x10281918f3a9a1) (.L 0x1c0d49c2e19964))))) (.N (.N (.N (.N (.N (.L 0x2710c753d6c) (.L 0x180c405e34a96d)) (.L 0x1008004863a56c)) (.N (.L 0x180a48c8b698e8) (.L 0x415e63a443))) (.N (.N (.N (.L 0x1c2a418645b4e1) (.L 0x608ad798ee)) (.L 0xc0c69c013254b)) (.N (.L 0x1003005457c10e) (.L 0x170cc952d84)))) (.N (.N (.N (.N (.L 0x180b505c331d24) (.L 0x1c0c41c2e1994d)) (.L 0x1853296f2044e)) (.N (.L 0x180d4002431c6c) (.L 0x1c0d3982e1a12c))) (.N (.N (.N (.L 0x100e0044f1b0a6) (.L 0x10070b46642544)) (.L 0x182730c8e425a1)) (.N (.L 0x102923cc742da1) (.L 0x1c0d3980122183))))))))
private def fTab_15 : FTree := (.N (.N (.N (.N (.N (.N (.N (.N (.L 0xa54254b60c81) (.L 0x1e0d398604a96c)) (.L 0x1c2a4a08c69961)) (.N (.N (.L 0x180a48c8c7990e) (.L 0x904d7b8c5)) (.L 0xa54256c68c81))) (.N (.N (.N (.L 0x180c5844369d09) (.L 0x180d311e74254b)) (.L 0x111d2f2194b)) (.N (.L 0x11212e218eb) (.L 0x1c0d3982e1a124)))) (.N (.N (.N (.N (.L 0x40531c04189cf) (.L 0x1c0d61c6f3214b)) (.L 0x1e0941cc32296c)) (.N (.L 0x1c2a41c6463921) (.L 0x182d38dc642581))) (.N (.N (.N (.L 0x23230a742541) (.L 0x10070056c68cce)) (.L 0x10261ada7531c1)) (.N (.L 0x984573e03) (.L 0x1c094186479d6c))))) (.N (.N (.N (.N (.N (.L 0x1f8c5a50730443) (.L 0x1e0d618617a14b)) (.L 0x218eb7204f)) (.N (.L 0x90e84a96c) (.L 0x89e3718a7))) (.N (.N (.N (.L 0x100610ce84b1cf) (.L 0x1e0d5986179d0c)) (.L 0x6277a0c46a961)) (.N (.L 0x24718e952da1) (.L 0x1fad62d2838c81)))) (.N (.N (.N (.N (.L 0x5b4461c1c7) (.L 0x1791a329d4b)) (.L 0x1007004864246c)) (.N (.L 0x182a30dc7431e1) (.L 0x1c0d41c6f3256c))) (.N (.N (.N (.L 0x1c08398646392a) (.L 0x40531c04189ae)) (.L 0x1fcc5a92839864)) (.N (.L 0x102d230a742561) (.L 0x10070b8665bd8d)))))) (.N (.N (.N (.N (.N (.N (.L 0xa53212a58c81) (.L 0x110d64298e8)) (.L 0x110c8b714c7)) (.N (.N (.L 0x111d2a73c8b) (.L 0x18073002452d8f)) (.L 0x1fad6250730c81))) (.N (.N (.N (.L 0x80d70024588a6) (.L 0xa53214c68c81)) (.L 0x180c3802642543)) (.N (.L 0x1f2d524e619161) (.L 0x1e0c49c617990b)))) (.N (.N (.N (.N (.L 0x180c384436992a) (.L 0x10eb43d4c69c61)) (.L 0x182730d4e42581)) (.N (.L 0x9d095386c) (.L 0x220a63a44e))) (.N (.N (.N (.L 0x1006088674258b) (.L 0x89cf1b4c5)) (.L 0x182b3918d32541)) (.N (.L 0x1824ae511a3) (.L 0x10090b8cc790ed))))) (.N (.N (.N (.N (.N (.L 0x853a54b60864) (.L 0x48679c4d70088)) (.L 0x100a0b8674b1a6)) (.N (.L 0x1e0b5248169d0e) (.L 0xa531d4c68c81))) (.N (.N (.N (.L 0x1e2f4a0c322da1) (.L 0x1fae5a92830c81)) (.L 0x98a76346e)) (.N (.L 0x11214e218eb) (.L 0x1c0d41c2e1a56c)))) (.N (.N (.N (.N (.L 0x1f0c5a50608864) (.L 0x1006005021b5e7)) (.L 0x2610ae7994b)) (.N (.L 0x10ad298e850c81) (.L 0x42495d033c04))) (.N (.N (.N (.L 0x1f2e4a0e619181) (.L 0x904d718a7)) (.L 0x1c08398221a58d)) (.N (.L 0x8054002480ded) (.L 0x9103298ed))))))) (.N (.N (.N (.N (.N (.N (.N (.L 0x886d73ce5) (.L 0x1c0d3980442d83)) (.L 0x100708869531a6)) (.N (.N (.L 0x1e2b4a0c4638e1) (.L 0x91232bcc7)) (.L 0x100712d8d790c8))) (.N (.N (.N (.L 0x1f0a4a0e61916c) (.L 0x10070296c70ccd)) (.L 0x1006088e84b48b)) (.N (.L 0x1e2d524c322d81) (.L 0x667a12a5b461)))) (.N (.N (.N (.N (.L 0x4531d0952c22) (.L 0x170d0952da4)) (.L 0x23515a63a181)) (.N (.L 0x3594c84a98f) (.L 0x1c093980442da3))) (.N (.N (.N (.L 0x90e952d8d) (.L 0x232356e29d81)) (.L 0x218a7135ee)) (.N (.L 0x182c50d6e31da1) (.L 0x1c0c4186479d2d))))) (.N (.N (.N (.N (.N (.L 0x1f8c5a92838443) (.L 0x23718e952d81)) (.L 0x182838de9531a1)) (.N (.L 0x110c8b715e6) (.L 0x1c094186479d8d))) (.N (.N (.N (.L 0x23594c742581) (.L 0x1c2b3986d42541)) (.L 0x99095346c)) (.N (.L 0x1824ae411a3) (.L 0x10070110d13926)))) (.N (.N (.N (.N (.L 0x63c436b8c7) (.L 0x1e0d59c617990c)) (.L 0x180c380264286d)) (.N (.L 0x102f1918542541) (.L 0x178d0429d8d))) (.N (.N (.N (.L 0x91432b4ce) (.L 0x100b191c63a12a)) (.L 0x110d2a5b1a4)) (.N (.L 0x1807304434b1ab) (.L 0x180b305e4425a3)))))) (.N (.N (.N (.N (.N (.N (.L 0x9162794c7) (.L 0x1c0b3982f221a3)) (.L 0x1008004c74a963)) (.N (.N (.L 0x1ccb524ee4188c) (.L 0x180c385a332124)) (.L 0x10080886a5b1a4))) (.N (.N (.N (.L 0x90e950d8e) (.L 0x10ed43d4b61861)) (.L 0x90ca58a0e)) (.N (.L 0x1003005457410f) (.L 0x1e09398600a98d)))) (.N (.N (.N (.N (.L 0x805380221b5f0) (.L 0x22de22b8c7)) (.L 0x100610ce84914b)) (.N (.L 0x10060110952d8e) (.L 0x1807304434a964))) (.N (.N (.N (.L 0x23231c531d01) (.L 0x23234c742541)) (.L 0x9103298e9)) (.N (.L 0x315d06086d) (.L 0x1c0d49c647190b))))) (.N (.N (.N (.N (.N (.L 0x180c3844d2194b) (.L 0x18072044f5b0c8)) (.L 0x102c1adaf3a121)) (.N (.L 0x1f2e524e619161) (.L 0x1e0d4986179d0c))) (.N (.N (.N (.L 0x90e952daf) (.L 0x1e0c5a8e369909)) (.L 0x1c0a3986d4258e)) (.N (.L 0x906e434b0) (.L 0x221e7489c6)))) (.N (.N (.N (.N (.L 0x180c5844d218ea) (.L 0x1c08398221a54d)) (.L 0x1e0941cc322d8d)) (.N (.L 0x102d1aca63a181) (.L 0xa53212a68c81))) (.N (.N (.N (.L 0x10ae2990950c81) (.L 0x1007004884a983)) (.L 0x1807304434ad84)) (.N (.L 0x489c36360f) (.L 0x18073044352d8d))))))))
private def fTab : FTree := (.N (.N (.N (.N fTab_0 fTab_1) (.N fTab_2 fTab_3)) (.N (.N fTab_4 fTab_5) (.N fTab_6 fTab_7))) (.N (.N (.N fTab_8 fTab_9) (.N fTab_10 fTab_11)) (.N (.N fTab_12 fTab_13) (.N fTab_14 fTab_15))))

private def liveSeeds : ℕ → List (List ℕ)
  | 0 => [[0,0,1,1,1,1,1],[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,5,5,5,5,5],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,4,5,5,5,5],[0,5,5,5,5,9,20],[1,1,4,4,5,5,5],[1,1,4,5,5,9,20],[1,4,5,5,5,9,20],[1,4,5,5,9,9,20]]
  | 1 => [[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,5,5,5,5,5],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,4,5,5,5,5],[1,1,4,4,5,5,5],[1,4,5,5,5,9,20]]
  | 2 => [[0,0,1,4,5,5,5],[0,0,1,5,5,5,5],[0,0,5,5,5,5,5],[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,4,5,5,5,5],[1,1,4,4,5,5,5]]
  | _ => [[0,1,1,4,4,5,5],[0,1,1,4,5,5,5],[0,1,4,5,5,5,5],[1,1,4,4,5,5,5]]

private abbrev Vr0 := verify fTab false (liveSeeds 0)
private def rw0 : Rows := seedRowsMissed [0,0,1,1,1,1,1]
private def sc0 : Cert := .A 13 [13,14,15,16,17] [.M 0x8a418820]
private theorem st0 : Vr0 11 (extend rw0 13 3860) 14 sc0 = true := by decide +kernel
private def sc1 : Cert := .A 2 [0,1,2,18,3,4,6,7,8,9,11,12] [.A 14 [13,14,19,18,20,21,22,23] [],.A 2 [0,23,4,24,18,8,6,7,11] [.A 15 [13,25,14,15,26,27] [],.A 2 [26,28,18] [],.A 3 [29,30,13,31,32,33,34,5,35,36,37,38] [.A 3 [39,40,41,42,43,44,36,45] [.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820],.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820]],.A 14 [13,46,18,47,48,49,50] [.M 0x8a418820],.A 3 [51,13,52,53,44,24,54,55,56,5,57,36,7,58,59,38] [.A 15 [10,18,60,61,62,63] [],.A 3 [51,64,13,65,62,24,59,66,36,58,37,5,38,67,55] [.A 16 [10,60,68,64,69,70] [],.A 8 [71,72,73,44,74,75,76,77,6,78,79,80,36,58,45] [.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7d3120c41,.M 0x7ceb78c80,.M 0x7ccc68820,.M 0x7ccc68820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820],.A 8 [71,72,73,81,82,83,80,78,84,58] [.M 0x7ce468820,.M 0x7d5120c41,.M 0x7cc468820],.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820],.A 15 [10,68,18,85,69,60,86] [],.A 2 [68,87,88,89,90,91,92,24,93,94,79,6,78,5,12,95,96] [.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.A 2 [97,98,99,100,101] [],.A 2 [97,98,99,100,101] [],.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820],.A 2 [102,103,68,44,62,104,105,106,78] [.M 0x7ce468820],.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820],.A 3 [29,107,13,108,109,110,111,5,44,1,112,113,114,24,36,45,38] [.A 15 [10,18,115,116,117,118] [],.A 3 [29,119,111,108,120,109,110,44,1,112,113,114,24,36,45,38] [.A 16 [10,18,115,121,122,123] [],.A 3 [40,120,71,42,43,44,36,45] [.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820],.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820],.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820,.M 0x7cc468820]]
set_option maxHeartbeats 16000000 in
private theorem st1 : Vr0 11 (extend rw0 13 7956) 14 sc1 = true := by decide +kernel
private def sc2 : Cert := .A 13 [13,124,14,47,125,126] [.M 0x8a418820]
private theorem st2 : Vr0 11 (extend rw0 13 1876) 14 sc2 = true := by decide +kernel
private def sc3 : Cert := .A 3 [51,53,44,54,13,24,112,11,127,128,5,1,129,36,56,58,59,38,67] [.A 14 [10,130,131,61,132,133] [.M 0x8a418820],.A 14 [10,130,116,134,135,136] [.M 0x8a418820],.A 3 [51,53,44,137,54,24,112,138,11,127,1,129,36,56,58,59,38,67] [.A 15 [10,130,131,61,139,140,63] [],.A 15 [10,130,116,141,135,139,142] [],.A 3 [143,144,138,44,145,104,58,13] [.M 0x7cc41b820],.A 15 [10,130,69,146,147,148] [],.A 3 [149,150,151,84,7,114,24,47,110,44,152,36,58,45,5,38,67,153] [.A 1 [154,72,155,156,157] [],.A 1 [158,72,155,156,159] [],.M 0x7cc41b820,.M 0x7cc41b820,.M 0x7cc41b820,.M 0x7cc41b820,.M 0x7cc41b820,.M 0x7cc41b820,.M 0x7cc41b820],.A 3 [160,51,149,44,161,104,162,163,58] [.M 0x7cc41b820],.M 0x7cc41b820,.M 0x7cc41b820,.M 0x7cc41b820,.M 0x7cc41b820,.M 0x7cc41b820,.M 0x7cc41b820],.A 14 [10,130,101,116,164,7] [],.A 2 [103,88,165,89,166,167,168,24,169,170,171,172,56,130,173,69,129,6,174,78,79,8,11,12,95,175,176] [.A 15 [13,177,178,179,15,180] [],.A 15 [13,177,179,130,181,182] [],.A 15 [13,183,184,185,180,186] [],.A 2 [187,180,88,89,90,91,171,24,93,94,79,6,78,5,12,95,175] [.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.A 2 [188,189,190,191,192,69] [],.A 2 [188,189,190,191,192,69] [],.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820],.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.A 15 [13,178,177,193,194,195] [],.A 2 [196,94,89,169,197,69,24,198,103,199,173,200,201,202,6,78,79,8,203,11] [.A 16 [13,177,178,204,205,15] [],.A 16 [13,177,178,151,205,206] [],.A 16 [13,177,183,179,207,181] [],.A 16 [13,177,208,209,210,114] [],.A 2 [188,189,196,191,211,69] [],.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820],.A 15 [13,183,177,184,194,212,90] [],.A 2 [196,213,89,214,215,198,24,216,79,5,173,6,78,4,8] [.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820],.A 2 [196,217,101,218,42,104,103,198,6,219,78,79,8] [.A 16 [13,183,178,14,15,205] [],.A 16 [13,177,183,179,181,207] [],.A 2 [188,189,196,191,211,69] [],.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820],.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820],.A 2 [103,0,44,130,54,24,112,4,11,220,1,129,6,174,78,9,12,95,176] [.A 15 [13,221,222,15,130,223] [],.A 15 [13,221,183,184,224,27] [],.A 2 [225,103,187,44,192,104,226,227,78] [.M 0x7ce468820],.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.A 15 [13,221,183,157,228,212,186] [],.A 2 [196,229,89,230,231,198,24,216,79,5,173,6,78,4,8] [.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820],.A 2 [196,217,232,233,218,104,80,78] [.M 0x7ce468820],.M 0x7ce468820,.M 0x7ce468820],.A 14 [10,130,234,232,235,236] [.M 0x8a418820],.M 0x7c0d33862,.A 2 [103,237,167,89,238,9,10,24,54,239,44,69,174,112,5,240,199,1,6,56,78,79,11,12,95,176] [.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 2 [103,0,44,130,54,24,112,4,11,241,1,129,6,56,78,9,12,95] [.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 2 [242,243,244,232,245,246,247,89,1,130,54,174,248,112,9,203,249,250,129,6,251,56,78,8,12,95,252,176] [.M 0x7cc478820,.M 0x7cc478820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7ce468820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7c0d33862]
set_option maxHeartbeats 16000000 in
private theorem st3 : Vr0 11 (extend rw0 13 3924) 14 sc3 = true := by decide +kernel
private def sc4 : Cert := .A 3 [51,209,253,254,1,107,13,255,37,167,34,5,256,257,36,38] [.A 14 [10,5,258,116,259,260] [],.A 3 [51,209,261,254,1,167,255,114,137,34,37,257,36,112,38,262] [.A 15 [10,258,116,263,264,7] [],.A 3 [150,209,265,254,143,114,24,138,34,266,36,37,5] [.M 0x7cc41b820,.M 0x7cc41b820,.M 0x7cc41b820],.M 0x7cc41b820,.M 0x7cc41b820,.M 0x7cc41b820,.M 0x7cc41b820,.M 0x7cc41b820,.M 0x7cc41b820,.M 0x7cc41b820],.M 0x7c0d33862,.A 2 [94,267,198,219,268,269,270,199,1,170,271,272,93,109,273,44,274,6,242,239,79,275,203,5,11,12,95,276,277,278] [.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc478820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7c0d33862,.M 0x7c0d33862,.M 0x7c0d33862,.M 0x7c0d33862,.M 0x7c0d33862]
private theorem st4 : Vr0 11 (extend rw0 13 2004) 14 sc4 = true := by decide +kernel
private def r0c0 : Cert := .A 2 [0,1,2,3,4,5,6,7,8,9,10,11,12] [sc0,sc1,sc2,sc3,sc4]
set_option maxHeartbeats 16000000 in
private theorem r0t0 : Vr0 12 rw0 13 r0c0 = true := by
  refine verify_ask_split (surv := [3860,7956,1876,3924,2004]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨st0,st1,st2,st3,st4⟩
private def rw1 : Rows := seedRowsMissed [0,5,5,5,5,9,20]
private def sc5 : Cert := .A 13 [288,289,290,291,292,293,294,295,296,297,257,298,299,300,301] [.A 14 [302,303,304,292,305,306,307,308,309,310,311,312,257,313] [.M 0x7dc418820,.M 0x7dc418820],.M 0x7dc72b080,.M 0x7dc418820,.M 0x7dc418820,.A 13 [314,315,316,317,318,319,320,321,292,297,322,323,324] [.A 13 [325,326,327,328,329,318,330] [],.M 0x7de72b080,.M 0x7de418820,.M 0x7de418820,.M 0x7de82ac62,.A 4 [331,26,332,333,334,335,336,337] [],.M 0x7deb18820,.A 15 [302,338,339,309,289,340,341] [],.M 0x7cc460820,.M 0x7caf20c41,.A 13 [342,343,344,345,318,346,347,348,349,350,351] [.M 0x7cc460820,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7c2b2b083]],.M 0x7dca2ac62,.A 14 [302,352,353,304,338,354,355,356,357] [.A 14 [358,359,360,361,362] []],.M 0x7dcb18820,.A 14 [302,338,339,309,289] [.A 3 [363,364,302,365,362,366,367,368] []],.M 0x7cc460820,.M 0x7cc460820,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.A 3 [302,352,369,370,371,372,373,374,339,283,375,376,377,378,284,379,286,287,380,381] [.A 3 [382,383,384,385,386,373,387,283,388,389,284,287,377] [.M 0x7cc418820,.M 0x7c2b2b083,.M 0x7cca10c80],.M 0x7de76b820,.A 3 [390,391,392,393,394,383,395,396,385,397,379] [.M 0x7cc418820,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7cca10c80],.M 0x7dea2b080,.A 15 [288,289,398,306,399,351,400,401,402] [],.A 15 [288,289,403,404,405,385] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7caf191c1,.M 0x7cca10c80,.M 0x7c2b2b083,.M 0x7cca10c80]]
set_option maxHeartbeats 16000000 in
private theorem st5 : Vr0 11 (extend rw1 13 4232) 14 sc5 = true := by decide +kernel
private def sc6 : Cert := .A 13 [289,288,406,407,298,408,294,409,410,368,411,412,413,351,414,415,416] [.M 0x7dc418820,.M 0x7dc418820,.M 0x7dc713080,.M 0x7dc418820,.M 0x7daa2b080,.A 3 [417,418,419,353,420,421,422,368,283,423,424,425,426] [],.M 0x7dab2b080]
private theorem st6 : Vr0 11 (extend rw1 13 392) 14 sc6 = true := by decide +kernel
private def sc7 : Cert := .A 13 [288,289,407,427,428,429,257,368,430,431] [.A 13 [288,289,432,433,404,430,323,434,257,413,303,435] [.A 13 [436,303,432,437,328,329] []],.A 14 [303,289,426,438,257,281,439,440,441,442,368,443,444] [.M 0x7dc418820,.M 0x7dc418820,.M 0x7dc418820,.M 0x7dc418820],.M 0x7dc72b080,.A 13 [314,445,446,447,448,294,349,449,357] [.A 13 [450,451,452,453,329] []],.M 0x7dcc2ac62,.A 6 [454,455,456,457,458,426,420,459,287,460,428,461,462,321,283,463,281,464,441,370,465,466] [.M 0x7de868c80,.M 0x7de868c80,.M 0x7dea71062,.M 0x7ded61563,.A 6 [467,468,454,455,321,426,308,287,428,461,281,462,469] [.M 0x7e0868c80,.M 0x7e0868c80,.M 0x7e0a71062,.M 0x7e0d61563,.A 7 [470,471,472,473,474,475] []],.M 0x7cc460820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7de868c80],.M 0x7cc460820,.M 0x7cae20c41,.M 0x7cae20c41]
set_option maxHeartbeats 16000000 in
private theorem st7 : Vr0 11 (extend rw1 13 4488) 14 sc7 = true := by decide +kernel
private def sc8 : Cert := .A 13 [288,289,399,476,431,257,368,477] [.A 13 [288,289,478,404,403,479] [.A 4 [331,26,480,328,329,481,482,289] []],.A 13 [314,483,484,485,368] [.A 4 [331,26,314,328,329,481,486,289] []]]
private theorem st8 : Vr0 11 (extend rw1 13 5000) 14 sc8 = true := by decide +kernel
private def sc9 : Cert := .A 13 [288,289,429,257,368] [.A 4 [288,487,488,489,490,284,281,491,492,493,494,311,464,286,287,495,496,497,498,499] [.M 0x7dc418820,.M 0x7dc418820,.A 15 [279,368,500,281,501,257] [],.M 0x7dc418820,.M 0x7cc460820,.M 0x7cc460820,.M 0x7dc418820,.M 0x7cc460820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [502,289,503,504,489,311,505,495,506,507] [.M 0x7c2b2b083],.A 4 [508,509,510,511,512,403,487,513,284,514,289,515,516,517,287,518,519,520,521,464,286,495,522,496,497,523,492,524,525,526,527] [.M 0x7dc418820,.M 0x7dc418820,.M 0x7cc460820,.M 0x7dc418820,.M 0x7cc460820,.M 0x7dc418820,.M 0x7cc460820,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083],.A 4 [528,288,529,530,531,532,505,523,281,533,513,521,464,534,535,495,536,496,497,498] [.M 0x7dc418820,.M 0x7dc418820,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083]]]
private theorem st9 : Vr0 11 (extend rw1 13 6024) 14 sc9 = true := by decide +kernel
private def sc10 : Cert := .A 3 [279,280,281,282,283,257,284,285,286,287] [.A 14 [288,289,537,538,539,540,404,291,541,542,407,543,544,545,546,547] [.A 3 [548,549,550,368,257] [],.M 0x7de418820,.A 3 [551,552,553,554,555,556,557,368,558,559,560] [.M 0x7c2b2b083],.A 15 [561,562,563,554,564,565,552,281,566] [],.A 15 [561,554,567,568,552] [],.M 0x7cc460820,.M 0x7cc460820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2b2b083],.A 14 [289,537,281,427,569,570,571,294,572,399,573,574,575,431,576,577] [.M 0x7de418820,.M 0x7dca2b080,.M 0x7dcb2b080],.A 14 [288,289,578,294,579,404,537,427,368,459] [.A 14 [288,580,289,581,404,427,582,537,583,584,585] [],.A 3 [586,587,550,368,257] [],.A 15 [368,560,553,552,588,589,590,591,592,429,593] [.M 0x7c2b2b083],.A 15 [368,279,588,560,552,592,289,594] [],.M 0x7cc460820,.M 0x7caf20c41,.M 0x7caf20c41],.M 0x7dca2b080,.A 14 [288,289,595,430,368,404,596,597] [.A 14 [288,289,595,598,403,404,599,585] [],.A 14 [480,600,601,602,368,552] []],.M 0x7dcb2b080,.A 14 [288,289,429,368,257] [.A 1 [603,604,550,605,606,607,257,286,283,608,609,610] [.M 0x7c2b2b083]],.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7c2b2b083,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7c2b2b083,.M 0x7c2b2b083]
set_option maxHeartbeats 16000000 in
private theorem st10 : Vr0 11 (extend rw1 13 6026) 14 sc10 = true := by decide +kernel
private def sc11 : Cert := .A 13 [289,288,611,368] [.A 4 [612,613,512,614,615,511,616,284,617,618,403,492,619,522,516,620,621,464,298,287,622,495,496,497,523,623] [.M 0x7dca10c80,.M 0x7dca10c80,.M 0x7dca10c80,.A 3 [624,625,626,511,627,628,629,630,279,284,631,632,517,287,633,634,635,368,283,636,286,637,638,639,640,641,523,492,642,643,644,645] [.M 0x7dc418820,.M 0x7dc418820,.M 0x7ccb18820,.M 0x7dc418820,.M 0x7ccb18820,.M 0x7dc418820,.M 0x7ccb18820,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7dca10c80,.M 0x7c2b2b083,.M 0x7cca10c80,.M 0x7caf20da1,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7cca10c80,.M 0x7c2b2b083,.M 0x7cc910c80,.M 0x7cc910c80,.M 0x7cca10c80],.A 4 [314,445,646,647,648,649,650,651,652,464,653,654,655,656,284,636,286,287,657,658] [.A 4 [334,659,660,661,662,663,664,665,332,666,636] [.M 0x7cc418820,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7cca10c80],.A 4 [667,668,669,332,670,650,671,464,672,673,284,287,655] [.M 0x7cc418820,.M 0x7c2b2b083,.M 0x7cca10c80],.M 0x7ded72441,.M 0x7dea2ac62,.A 15 [279,368,674,675,676,677,678,679,680] [],.A 15 [279,368,591,681,674,682] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2b2b083,.M 0x7caf20da1,.M 0x7cca10c80,.M 0x7c2b2b083,.M 0x7cca10c80]]
set_option maxHeartbeats 16000000 in
private theorem st11 : Vr0 11 (extend rw1 13 4554) 14 sc11 = true := by decide +kernel
private def sc12 : Cert := .A 3 [279,681,683,281,677,684,283,282,284,379,286,287] [.A 14 [288,289,685,539,530,686,687,290,540,430,542,688,544,546,298,427,689,543,690,545,547] [.A 3 [691,692,554,693,694,368,564,695,257,283,696] [.M 0x7ccb18820,.M 0x7c2b2b083],.M 0x7de72b080,.A 3 [697,698,554,699,700,562,555,701,565,702,703,704,368,379,564,559,705] [.M 0x7ccb18820,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083],.M 0x7dea2ac62,.A 3 [697,698,554,699,562,703,706,566,283,568,564,368] [],.A 15 [554,561,567,707,568,708] [],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7cca10c80,.M 0x7c2b2b083,.M 0x7cca10c80],.A 14 [289,288,709,571,294,710,711,298,570,596,399,686,572,712,573,574,575,713,576] [.M 0x7de418820,.M 0x7dca2b080],.A 14 [288,289,709,407,430,686,579,368,257,298,714,710] [.A 14 [288,715,289,716,404,709,717,718,719,581,584] [],.A 14 [720,721,722,480,437,723,579,724,725] [],.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7cca10c80],.M 0x7dc92b080,.A 14 [288,289,399,403,404,427,710,726,727] [.M 0x7daa73c80],.M 0x7dca2b080,.A 14 [288,289,709,403,404,602,710,728] [.A 14 [288,289,709,403,404,602,599,728] []],.M 0x7dcb2b080,.A 14 [288,289,403,404,710] [.A 1 [729,606,730,731,732,284,733,734,735,736,737,738,610,739,607,740,283,464,379,741,742,693] [.M 0x7d5058da1,.M 0x7e0810c80,.M 0x7e0910c80,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7cca10c80,.M 0x7c2b2b083,.M 0x7cca10c80]],.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7c2b2b083,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7c2b2b083,.M 0x7ca41b820,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083]
set_option maxHeartbeats 16000000 in
private theorem st12 : Vr0 11 (extend rw1 13 5066) 14 sc12 = true := by decide +kernel
private def r0c1 : Cert := .A 3 [279,280,281,282,283,257,284,285,286,287] [sc5,sc6,sc7,.M 0x7daa2b080,sc8,.M 0x7dab2b080,sc9,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ccb18820,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,sc10,.M 0x7ca41b420,.M 0x7ca41b420,sc11,sc12]
set_option maxHeartbeats 16000000 in
private theorem r0t1 : Vr0 12 rw1 13 r0c1 = true := by
  refine verify_ask_split (surv := [4232,392,4488,904,5000,1928,6024,4552,968,5064,6088,4490,906,5002,6026,4298,458,4554,5066]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨st5,st6,st7,(by decide +kernel : Vr0 11 (extend rw1 13 904) 14 (.M 0x7daa2b080) = true),st8,(by decide +kernel : Vr0 11 (extend rw1 13 1928) 14 (.M 0x7dab2b080) = true),st9,(by decide +kernel : Vr0 11 (extend rw1 13 4552) 14 (.M 0x7ccb18820) = true),(by decide +kernel : Vr0 11 (extend rw1 13 968) 14 (.M 0x7ccb18820) = true),(by decide +kernel : Vr0 11 (extend rw1 13 5064) 14 (.M 0x7ccb18820) = true),(by decide +kernel : Vr0 11 (extend rw1 13 6088) 14 (.M 0x7ccb18820) = true),(by decide +kernel : Vr0 11 (extend rw1 13 4490) 14 (.M 0x7ca41b420) = true),(by decide +kernel : Vr0 11 (extend rw1 13 906) 14 (.M 0x7ca41b420) = true),(by decide +kernel : Vr0 11 (extend rw1 13 5002) 14 (.M 0x7ca41b420) = true),st10,(by decide +kernel : Vr0 11 (extend rw1 13 4298) 14 (.M 0x7ca41b420) = true),(by decide +kernel : Vr0 11 (extend rw1 13 458) 14 (.M 0x7ca41b420) = true),st11,st12⟩
private def rw2 : Rows := seedRowsMissed [1,1,4,5,5,9,20]
private def sc13 : Cert := .A 4 [745,746,288,747,748,749,750,284,751,752,753,754,755,756,757,758,759,760,464,761,762,763,764,765,766,767] [.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.A 14 [768,279,769,770,771,281,257,772] [],.M 0x7dcc2ac62,.A 14 [279,768,281,743,773,774] [],.M 0x7da72b080,.A 4 [775,745,751,776,744,777,284,753,750,747,778,756,779,759,760,780,781,464,762,782,763,748,764,765,766,767] [.M 0x7da72b080,.A 15 [279,768,783,770,784,785] [],.A 15 [279,758,281,768,773,786] [],.M 0x7da72b080,.A 4 [787,788,789,777,757,790,791,751,753,764,760,765,767] [.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080],.A 13 [787,792,757,793,794,795,796,797,798,799,800,801,802,803,804,805,806,807,808,809,810,811,812,751,813,814,815,816,790,783,817,287,818,764,819,760,765,820,821,822] [.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.A 9 [823,824,825,826,827,828,829,830,831,787,832,813,760,811,751,816,807,764] [.M 0x7d0464420,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da72b080],.M 0x7e0418820,.M 0x7e0418820,.M 0x7da72b080,.M 0x7da72b080,.M 0x7dab2b080,.M 0x7dab2b080,.M 0x7daa2b080,.M 0x7da62b080,.M 0x7d0464020,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7d0464020,.M 0x7d0464020,.M 0x7dab2b080,.M 0x7e0910c80,.M 0x7dab2b080,.M 0x7daa2b080,.M 0x7dab2b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7ca41c020,.M 0x7da72b080,.M 0x7da72b080,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7daa2b080],.A 4 [833,834,747,777,751,750,745,764,835,760,765,836,778,464,763,759,766,767,780] [.M 0x7da72b080,.A 4 [837,838,839,840] [],.M 0x7da62b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [837,841,842,840] []],.M 0x7da62b080,.M 0x7caf20c41,.M 0x7da72b080,.M 0x7da72b080,.M 0x7caf20c41,.M 0x7caf20c41,.A 4 [843,844,845,777,757,790,846,751,753,764,760,765,767] [.M 0x7da62b080,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7cb020c41],.M 0x7caf20c41,.A 1 [843,676,757,847,794,795,848,797,798,799,849,801,802,804,850,379,851,808,809,852,283,762,812,751,768,813,853,814,815,816,854,790,855,764,819,760,765,821,856] [.M 0x7ccc82c62,.M 0x7cec82c62,.M 0x7d50611e1,.M 0x7c2e39584,.M 0x7cec82c62,.M 0x7cec82c62,.M 0x7cec82c62,.M 0x7d50611e1,.M 0x7da72b080,.M 0x7cec82c62,.M 0x7e0879062,.M 0x7d50611e1,.M 0x7dab2b080,.A 9 [857,858,859,860,861,862,829,863,864,843,865,813,760,283,751,851,816,764] [.M 0x7d51611e1,.M 0x7cb120c41,.M 0x7d0a83080,.M 0x7d0a83080],.M 0x7e0910c80,.M 0x7dab2b080,.M 0x7e0971062,.M 0x7dab2b080,.M 0x7d50611e1,.M 0x7dab2b080,.M 0x7da62b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7cb0191e1,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7cb0191e1,.M 0x7c2b2b083,.M 0x7d50191e1]],.A 4 [748,866,744,782,754,755,867,753,767,868,284,869,870,763,871,745,872,747,760,766,873,464,291,762,874,779,759,764,750,819,765,756,776,875,876,877] [.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.A 15 [279,878,879,770,880,881] [],.M 0x7dec2ac62,.A 15 [279,758,281,768,773,786] [],.M 0x7da72b080,.A 13 [787,792,757,793,794,795,882,797,798,799,800,801,802,803,804,805,806,807,808,809,810,811,812,751,813,814,815,816,790,879,817,287,818,764,819,760,765,820,821,883] [.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.A 9 [823,824,884,885,886,828,829,830,887,787,888,813,760,811,751,816,807,764] [.M 0x7d0464420,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da72b080],.M 0x7e0418820,.M 0x7e0418820,.M 0x7da72b080,.M 0x7da72b080,.M 0x7dab2b080,.M 0x7dab2b080,.M 0x7daa2b080,.M 0x7da62b080,.M 0x7d0464020,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7d0464020,.M 0x7d0464020,.M 0x7dab2b080,.M 0x7e0910c80,.M 0x7dab2b080,.M 0x7daa2b080,.M 0x7dab2b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7ca41c020,.M 0x7da72b080,.M 0x7da72b080,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7daa2b080],.A 13 [787,792,757,793,794,795,797,800,798,799,889,801,879,805,804,811,890,802,807,808,891,809,812,751,813,814,815,816,820,810,892,893,894,764,819,760,765,790,883] [.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.A 11 [823,824,787,895,802,896,897,898,764,819,283,815] [.M 0x7d0464420,.M 0x7d0464420,.M 0x7e2910c80,.M 0x7da464420,.M 0x7da464420,.M 0x7da62b080],.M 0x7e0418820,.M 0x7e0418820,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7dab2b080,.M 0x7da92b080,.M 0x7daa2b080,.M 0x7da62b080,.M 0x7d0464020,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7d0464020,.M 0x7d0464020,.M 0x7dab2b080,.M 0x7e0910c80,.M 0x7da92b080,.M 0x7daa2b080,.M 0x7dab2b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7ca41c020,.M 0x7da72b080,.M 0x7da72b080,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7da92b080],.A 13 [787,792,899,804,757,793,900,901,800,790,811,782,902,802,794,903,904,795,818,813,814,815,816,807,808,820,767,905,879,805,906,907,764,819,760,765,908,809] [.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7daa2b080,.M 0x7e0418820,.M 0x7e0418820,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7daa2b080,.M 0x7daa2b080,.M 0x7da62b080,.M 0x7d0464020,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7d0464020,.M 0x7d0464020,.M 0x7dab2b080,.M 0x7e0910c80,.M 0x7dab2b080,.M 0x7daa2b080,.M 0x7dab2b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7da62b080,.M 0x7ca41c020,.M 0x7da72b080,.M 0x7da72b080,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7daa2b080],.A 4 [834,840,757,909,776,874,812,745,790,835,910,871,767,819,760,464,751,759,764,750,765,766,809,876,877,870] [.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.A 4 [837,838,839,840] [],.A 4 [837,897,838,802,911] [],.A 4 [837,897,838,802,911] [],.M 0x7da62b080,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [837,912,841,802,913] [],.M 0x7cb020c41,.A 4 [837,914,841,915,913] [],.A 4 [837,841,842,840] []],.M 0x7da62b080,.M 0x7da72b080,.M 0x7caf20c41,.M 0x7da72b080,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7da72b080,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 1 [843,676,916,917,757,795,918,901,797,799,919,782,915,920,851,921,922,923,924,283,636,812,925,926,813,878,814,815,816,790,927,874,928,764,819,760,765,809] [.M 0x7ccc82c62,.M 0x7d0464020,.M 0x7d0464020,.M 0x7cec82c62,.M 0x7cec82c62,.M 0x7c2e39584,.M 0x7cec82c62,.M 0x7daa2b080,.M 0x7da72b080,.M 0x7cec82c62,.M 0x7d0464020,.M 0x7d0464020,.M 0x7dab2b080,.M 0x7d0464020,.M 0x7e0910c80,.M 0x7dab2b080,.M 0x7e0971062,.M 0x7daa2b080,.M 0x7c2e41584,.M 0x7dab2b080,.M 0x7da62b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7daa2b080,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7daa2b080,.M 0x7c2b2b083,.M 0x7c2b2b083],.M 0x7caf20c41,.A 1 [843,676,757,918,794,795,797,798,799,920,801,929,878,808,851,379,930,931,923,809,900,283,762,915,813,814,815,816,917,829,854,790,284,636,751,764,819,760,765,919,932] [.M 0x7ccc82c62,.M 0x7d0464020,.M 0x7d0464020,.M 0x7d30611e1,.M 0x7d30611e1,.M 0x7c2e39584,.M 0x7cec82c62,.M 0x7daa2b080,.M 0x7da72b080,.M 0x7cec82c62,.M 0x7d0464020,.M 0x7d0464020,.M 0x7dab2b080,.M 0x7d0464020,.M 0x7e0910c80,.M 0x7dab2b080,.M 0x7d30611e1,.M 0x7daa2b080,.A 11 [857,858,843,933,743,934,904,935,915,819,760,813,807] [.M 0x7da464020,.M 0x7e2418820,.M 0x7d0464420,.M 0x7d0464420,.M 0x7e2910c80,.M 0x7cb120c41],.M 0x7dab2b080,.M 0x7da62b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7daa2b080,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d041c020,.M 0x7daa2b080,.M 0x7d30191e1,.M 0x7c2b2b083],.A 1 [843,676,757,918,794,795,936,797,798,799,937,938,915,804,930,851,922,283,809,790,888,812,898,813,878,814,815,816,808,939,919,464,800,923,764,819,760,765,932] [.M 0x7ccc82c62,.M 0x7d0464020,.M 0x7d0464020,.M 0x7cec82c62,.M 0x7cec82c62,.M 0x7c2e39584,.M 0x7cec82c62,.M 0x7daa2b080,.M 0x7da72b080,.M 0x7cec82c62,.M 0x7d0464020,.M 0x7d0464020,.M 0x7dab2b080,.M 0x7d0464020,.M 0x7e0910c80,.M 0x7dab2b080,.M 0x7e0971062,.M 0x7daa2b080,.A 9 [857,858,940,941,942,862,829,943,944,843,945,815,764,283,874,851,816,760] [.M 0x7d0464420,.M 0x7cb120c41,.M 0x7c2b2b083,.M 0x7ca41c420],.M 0x7dab2b080,.M 0x7da62b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7cb0191e1,.M 0x7daa2b080,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d041c020,.M 0x7daa2b080,.M 0x7c2b2b083,.M 0x7c2b2b083]],.A 4 [745,746,875,751,761,946,947,636,747,288,750,756,835,758,748,764,836,464,948,291,762,763,443,759,760,765,766,754,767] [.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.A 15 [279,935,768,281,773,786] [],.M 0x7da72b080,.A 4 [949,834,747,950,751,750,745,764,835,760,765,836,951,464,763,759,766,767,952] [.M 0x7da72b080,.A 4 [837,953,839,840] [],.M 0x7da62b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [837,954,842,840] []],.A 4 [834,840,757,909,955,874,812,745,790,835,910,871,767,819,760,464,751,759,764,750,765,766,809,956,957,958] [.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.A 4 [837,953,839,840] [],.A 4 [837,897,953,802,911] [],.A 4 [837,897,953,802,911] [],.M 0x7da62b080,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [837,912,959,960] [],.M 0x7cb020c41,.A 4 [837,961,959,960] [],.A 4 [837,954,842,840] []],.A 4 [962,949,963,964,802,965,966,967,764,760] [.M 0x7cb020c41,.M 0x7cb020c41],.M 0x7caf20c41,.M 0x7da62b080,.M 0x7caf20c41,.M 0x7da72b080,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7da72b080,.M 0x7caf20c41,.M 0x7caf20c41,.A 1 [962,968,846,969,928,829,970,921,797,878,284,901,923,406,283,812,813,801,851,816,760,799,971,636,764] [.M 0x7ccc82c62,.M 0x7d0464020,.M 0x7cec82c62,.M 0x7d0464020,.M 0x7c2b2b083,.M 0x7e0910c80,.M 0x7c2b2b083,.M 0x7d4b83083,.M 0x7c2b2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d041c020,.M 0x7c2b2b083,.M 0x7c2b2b083],.M 0x7caf20c41,.A 1 [962,968,972,973,909,795,901,853,636,798,768,754,851,974,812,801,878,923,816,975,976,875,283,925,813,814,815,924,284,379,782,764,819,760,932] [.M 0x7c2e31584,.M 0x7ccc82c62,.M 0x7d0464020,.M 0x7cec82c62,.M 0x7d50611e1,.M 0x7d0464020,.M 0x7d0464020,.M 0x7c2b2b083,.M 0x7d0464020,.M 0x7e0910c80,.M 0x7c2b2b083,.M 0x7d2b83083,.M 0x7c2b2b083,.M 0x7d50611e1,.M 0x7c2b2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7cb0191e1,.M 0x7cb0191e1,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d041c020,.M 0x7cb0191e1,.M 0x7c2b2b083,.M 0x7d50191e1]],.M 0x7cae20c41,.M 0x7da62b080,.M 0x7cae20c41,.M 0x7da72b080,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7da72b080,.M 0x7cae20c41,.M 0x7cae20c41,.A 4 [745,746,288,747,748,749,750,284,751,752,753,754,755,756,757,758,759,760,464,761,762,763,764,765,766,767] [.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.A 15 [279,977,281,978,743,257,979,802,980] [],.M 0x7dec2ac62,.A 15 [279,935,768,769,281,786] [],.M 0x7da72b080,.A 4 [981,844,845,950,757,790,982,751,753,764,760,765,767] [.M 0x7da62b080,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7cb020c41],.A 1 [981,676,983,917,757,795,984,901,797,799,985,782,915,986,851,921,987,923,924,283,636,812,925,926,813,878,814,815,816,790,988,874,928,764,819,760,765,809] [.M 0x7ccc82c62,.M 0x7d0464020,.M 0x7d0464020,.M 0x7cec82c62,.M 0x7cec82c62,.M 0x7c2f39584,.M 0x7cec82c62,.M 0x7daa2b080,.M 0x7da72b080,.M 0x7cec82c62,.M 0x7d0464020,.M 0x7d0464020,.M 0x7dab2b080,.M 0x7d0464020,.M 0x7e0910c80,.M 0x7dab2b080,.M 0x7e0979062,.M 0x7daa2b080,.M 0x7c2f41584,.M 0x7dab2b080,.M 0x7da62b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7daa2b080,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7daa2b080,.M 0x7c2b2b083,.M 0x7c2b2b083],.A 1 [962,968,982,969,928,829,989,921,797,878,284,901,923,406,283,812,813,801,851,816,760,799,971,636,764] [.M 0x7ccc82c62,.M 0x7d0464020,.M 0x7cec82c62,.M 0x7d0464020,.M 0x7c2b2b083,.M 0x7e0910c80,.M 0x7c2b2b083,.M 0x7d4b83083,.M 0x7c2b2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d041c020,.M 0x7c2b2b083,.M 0x7c2b2b083],.M 0x7caf20c41,.M 0x7da62b080,.M 0x7caf20c41,.M 0x7da72b080,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7da72b080,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2b2b083,.M 0x7caf20c41,.M 0x7c2b2b083],.M 0x7cae20c41,.A 4 [748,990,744,782,755,754,761,759,767,991,284,992,812,758,993,910,872,994,757,760,752,766,947,464,762,995,871,909,764,750,745,819,765,790,756,996] [.M 0x7da72b080,.A 15 [279,878,770,769,997,998,881] [],.M 0x7dec2ac62,.A 15 [279,768,935,281,773,786] [],.M 0x7da72b080,.A 1 [981,676,757,999,794,795,1000,797,798,799,1001,801,802,804,1002,379,851,808,809,1003,283,762,812,751,768,813,853,814,815,816,854,790,855,764,819,760,765,821,1004] [.M 0x7ccc82c62,.M 0x7cec82c62,.M 0x7d50611c1,.M 0x7c2f39584,.M 0x7cec82c62,.M 0x7cec82c62,.M 0x7cec82c62,.M 0x7d50611c1,.M 0x7da72b080,.M 0x7cec82c62,.M 0x7e0871062,.M 0x7d50611c1,.M 0x7dab2b080,.A 9 [857,858,1005,1006,1007,1008,829,1009,1010,981,1011,813,760,283,751,851,816,764] [.M 0x7d51611c1,.M 0x7cb120c41,.M 0x7d0a83080,.M 0x7d0a83080],.M 0x7e0910c80,.M 0x7dab2b080,.M 0x7e0979062,.M 0x7dab2b080,.M 0x7d50611c1,.M 0x7dab2b080,.M 0x7da62b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7cb0191c1,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7cb0191c1,.M 0x7c2b2b083,.M 0x7d50191c1],.A 1 [981,676,757,1012,794,795,797,798,799,1013,1014,768,804,853,801,923,1015,1016,283,931,809,1017,379,812,1018,813,814,815,816,854,1019,1020,800,764,819,760,765,821,1021] [.M 0x7ccc82c62,.M 0x7d0464020,.M 0x7d0464020,.M 0x7d50611c1,.M 0x7c2f39584,.M 0x7cec82c62,.M 0x7da92b080,.M 0x7d50611c1,.M 0x7da72b080,.M 0x7cec82c62,.M 0x7d0464020,.M 0x7d0464020,.M 0x7dab2b080,.M 0x7d0464020,.M 0x7e0910c80,.M 0x7da92b080,.A 11 [857,858,981,1022,743,1023,904,935,1018,764,760,814,807] [.M 0x7da464020,.M 0x7e2418820,.M 0x7d0464420,.M 0x7d0464420,.M 0x7e2910c80,.M 0x7cb120c41],.M 0x7dab2b080,.M 0x7d50611c1,.M 0x7dab2b080,.M 0x7da62b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7da92b080,.M 0x7cb0191c1,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d041c020,.M 0x7da92b080,.M 0x7c2b2b083,.M 0x7d50191c1],.A 1 [981,676,757,984,794,795,936,797,798,799,1024,938,915,804,1025,851,987,283,809,790,832,812,898,813,878,814,815,816,808,939,985,464,800,923,764,819,760,765,1021] [.M 0x7ccc82c62,.M 0x7d0464020,.M 0x7d0464020,.M 0x7cec82c62,.M 0x7cec82c62,.M 0x7c2f39584,.M 0x7cec82c62,.M 0x7daa2b080,.M 0x7da72b080,.M 0x7cec82c62,.M 0x7d0464020,.M 0x7d0464020,.M 0x7dab2b080,.M 0x7d0464020,.M 0x7e0910c80,.M 0x7dab2b080,.M 0x7e0979062,.M 0x7daa2b080,.A 9 [857,858,1026,1027,1028,1008,829,1029,944,981,945,815,764,283,874,851,816,760] [.M 0x7d0464420,.M 0x7cb120c41,.M 0x7c2b2b083,.M 0x7ca41c420],.M 0x7dab2b080,.M 0x7da62b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7da72b080,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7cb0191c1,.M 0x7daa2b080,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d041c020,.M 0x7daa2b080,.M 0x7c2b2b083,.M 0x7c2b2b083],.A 1 [962,968,972,973,909,795,901,853,636,798,768,754,851,974,812,801,878,923,816,975,992,1030,283,925,813,814,815,924,284,379,782,764,819,760,1021] [.M 0x7c2f31584,.M 0x7ccc82c62,.M 0x7d0464020,.M 0x7cec82c62,.M 0x7d50611c1,.M 0x7d0464020,.M 0x7d0464020,.M 0x7c2b2b083,.M 0x7d0464020,.M 0x7e0910c80,.M 0x7c2b2b083,.M 0x7d2b83083,.M 0x7c2b2b083,.M 0x7d50611c1,.M 0x7c2b2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7cb0191c1,.M 0x7cb0191c1,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d041c020,.M 0x7cb0191c1,.M 0x7c2b2b083,.M 0x7d50191c1],.M 0x7caf20c41,.M 0x7da62b080,.M 0x7caf20c41,.M 0x7da72b080,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7da72b080,.M 0x7caf20c41,.M 0x7da72b080,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2b2b083,.M 0x7caf20c41,.M 0x7c2b2b083,.M 0x7c2b2b083]]
set_option maxHeartbeats 16000000 in
private theorem st13 : Vr0 11 (extend rw2 13 4) 14 sc13 = true := by decide +kernel
private def sc14 : Cert := .A 13 [279,1031,406,1032,1033,354,1034,1035,1036,855,1037,1038,1039,1040,281,743,931,1041,1042,1043,1044] [.A 14 [1045,1046,1034,1047,1048,1049,1050,744,1031,1051,1052,1053,1054,904,257,1055,1056] [],.A 14 [1057,1045,1046,1047,1051,935,1058,835,1054,753,1055,1056] [],.M 0x7dc62b080,.A 14 [1057,1045,935,1046,1059,1054] [],.A 14 [1057,1045,1060,1046,1055,1061,1062,1063,1064,835,753,1065,1066,1067,1068] [.M 0x7c087b862,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41],.M 0x7dc72b080,.A 14 [1057,1045,1046,1047,744,1069,743,1067,1070] [],.A 14 [1057,1047,1045,744,761,1067,1071] [],.M 0x7dc62b080,.A 14 [1057,1045,429,1046,1054,1034,1072] [],.A 14 [1057,1045,399,1073,1052,1047] [.M 0x7c4773c80],.A 1 [1074,1075,1052,1076,1077,1038,1078,1079,354,284,797,855,1080,1081,1043,1082,1037,1039,283,636,931,1083,1084,1085,596,743,464,753,971,762,1049,1035,1041,1042] [.M 0x7c2e39563,.M 0x7c2e41563,.M 0x7c2e61563,.M 0x7c2e61563,.M 0x7cef58c41,.M 0x7cef58c41,.M 0x7cef58c41,.A 15 [935,279,1047,1086,1087] [],.A 1 [1074,1075,1052,1076,1077,1038,1078,1079,354,284,797,855,1080,1081,1043,1082,1037,1039,283,636,931,1083,1084,1085,596,743,464,753,971,762,1049,1035,1041,1042] [.M 0x7c2e39563,.M 0x7c2e41563,.M 0x7c2e61563,.M 0x7c2e61563,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7c2e39563,.M 0x7c2e39563,.M 0x7c2e39563,.M 0x7c2e39563,.M 0x7cb020c41,.M 0x7d077b080,.M 0x7d077b080,.M 0x7cb020c41,.M 0x7c2e39563,.M 0x7d097b080,.M 0x7d0a7b080,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d067b080,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d067b080,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d0b7b080,.M 0x7d0b7b080,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d0b1c020,.M 0x7ca41c020,.M 0x7d0b7b080,.M 0x7d0b7b080],.A 15 [935,1088,1047,1089] [],.A 1 [1090,1075,1052,1077,1076,1091,1092,677,1078,1081,1079,282,1093,284,1094,1095,1042,1039,1096,1083,1082,1037,1038,596,283,797,379,762,812,1097,406,743,464,1032,636,1080,1035,1098,1099,1063,1041,1100,1043,1101,1102] [.M 0x7d4b7b083,.M 0x7d4b7b083,.M 0x7d4b7b083,.M 0x7c2e51563,.M 0x7d4b7b083,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7c2e39563,.M 0x7c2e39563,.M 0x7c2e39563,.M 0x7c2e39563,.M 0x7c2e39563,.M 0x7c2e39563,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7d4b7b083,.M 0x7cb020c41,.M 0x7d4b7b083,.M 0x7c2e39563,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d4b7b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d4b7b083,.M 0x7d50699e1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cf033441,.M 0x7ca41c020,.M 0x7cf033441,.M 0x7cf033441,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d0b1c020,.M 0x7ca41c020,.M 0x7d501ade1,.M 0x7d4b7b083,.M 0x7d501ade1],.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 1 [1074,1075,1052,1076,1077,1038,1078,1079,354,284,797,855,1080,1081,1043,1082,1037,1039,283,636,931,1083,1084,1085,596,743,464,753,971,762,1049,1035,1041,1042] [.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7d4b83083,.M 0x7c2e39563,.M 0x7d2b83083,.M 0x7d4b83083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cf033441,.M 0x7cf033441,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d0b1c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083],.M 0x7caf20c41,.A 1 [1090,1075,1052,1077,1076,1091,1092,677,1078,1081,1079,282,1093,284,1094,1095,1042,1039,1096,1083,1082,1037,1038,596,283,797,379,762,812,1097,406,743,464,1032,636,1080,1035,1098,1099,1063,1041,1100,1043,1101,1102] [.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d0a83080,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7d0a83080,.M 0x7c2e39563,.M 0x7d0a83080,.M 0x7d2b83083,.M 0x7d2b83083,.M 0x7c2e39563,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7cb0191e1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cf033441,.M 0x7ca41c020,.M 0x7cf033441,.M 0x7cf033441,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d041c020,.M 0x7ca41c020,.M 0x7cb0191e1,.M 0x7c2b2b083,.M 0x7d50191e1],.M 0x7ca41bc20,.M 0x7ca41bc20,.A 1 [1103,1074,1104,1076,1105,1106,1037,1107,636,1052,1079,354,1035,1046,1081,797,464,284,931,762,1082,906,1083,1049,1041,1108,1038,1039] [.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d0683080,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7d0683080,.M 0x7d0683080,.M 0x7d2b83083,.M 0x7d4b83083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7cf033441,.M 0x7cf033441,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d0b1c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 1 [1090,1075,1052,1077,1076,1091,1092,677,1078,1081,1079,282,1093,284,1094,1095,1042,1039,1096,1083,1082,1037,1038,596,283,797,379,762,812,1097,406,743,464,1032,636,1080,1035,1098,1099,1063,1041,1100,1043,1101,1102] [.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d0683080,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7d0683080,.M 0x7d0683080,.M 0x7d0683080,.M 0x7d5058de1,.M 0x7d2b83083,.M 0x7d5058de1,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7cb020de1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cf033441,.M 0x7ca41c020,.M 0x7cf033441,.M 0x7cf033441,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d0b1c020,.M 0x7ca41c020,.M 0x7d50335e1,.M 0x7c2b2b083,.M 0x7d50335e1],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7cef33441,.M 0x7cef33441,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7d0b1bc20,.M 0x7ca41bc20,.M 0x7d2f33563,.M 0x7d4f33563],.M 0x7ca41b820,.M 0x7ca41b820,.A 13 [279,1031,406,1032,1033,354,1034,1035,1036,855,1037,1038,1039,1040,281,743,931,1041,1042,1043,1044] [.A 13 [1109,1110,279,1111,1035,1112,1113,743,1040,1050,1038,1044] [.M 0x7c697b4c0,.M 0x7ca41c020],.A 13 [1109,1114,1110,1111,281,1050,1035,1112,1042,1044] [.M 0x7c697b4c0,.M 0x7ca41c020],.M 0x7de62b080,.M 0x7c677b4c5,.A 15 [1057,1045,1115,1046,1060,1116,1117,1062,1063,753,1065,1055,1066,1067,1118] [.M 0x7d097b080,.M 0x7d097b080,.M 0x7cb020c41,.M 0x7d097b080],.M 0x7de72b080,.A 15 [1057,1045,1047,1046,744,1119,743,1067,1120] [],.A 15 [1057,1047,1045,744,761,1067,1121] [],.M 0x7de62b080,.A 15 [1057,1045,429,1046,1034,1054,1122] [],.A 13 [1123,1124,1125,1126,1035,1092,1100] [.M 0x7c2b2b083],.A 1 [1124,1074,1123,1076,1105,1106,1037,1127,636,1052,1079,354,1035,1046,1081,797,464,284,931,762,1082,906,1083,1049,1041,1108,1038,1039] [.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d0683080,.M 0x7cf058c41,.M 0x7cf058c41,.M 0x7d0683080,.M 0x7d0683080,.M 0x7d2b83083,.M 0x7d4b83083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7cf033441,.M 0x7cf033441,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d0b1c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083],.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.A 4 [1057,1047,1128,1078,744,1105,1129,1099,1130,1076,948,1131,1132,464,1095,1081,1079,1133,284,906,379,636,762,1067,287,1055,1134,1135] [.A 15 [1136,1137,1138,1139,1140,1141,1142,1143,596,1144,1145,677] [.M 0x7c4783c80,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020],.A 15 [279,1034,281,743,1140,257,1146] [],.A 15 [279,935,1031,883,1034] [],.A 15 [279,1034,281,883,257,743] [.M 0x7d0983080],.A 15 [279,1140,281,743,1034,257,1147] [],.A 1 [677,1074,1052,1094,1076,1077,1092,1148,1081,1079,1149,1106,284,1097,1046,1150,1095,1042,1039,1151,1037,1078,1038,596,283,797,379,762,1145,1082,406,743,464,1066,636,931,1083,1035,1063,1041,1108,1100,1043,1152] [.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7d0464020,.M 0x7cea82c62,.M 0x7c2f41584,.M 0x7cea82c62,.M 0x7d0464020,.M 0x7d0464020,.M 0x7d0464020,.M 0x7d2b83083,.M 0x7d2b83083,.M 0x7d4e3c163,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7cb020dc1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ced34062,.M 0x7ca41c020,.M 0x7ced34062,.M 0x7ced34062,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d041c020,.M 0x7ca41c020,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7c2b2b083],.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2b2b083,.M 0x7caf20c41,.M 0x7c2b2b083,.M 0x7caf20dc1]]
set_option maxHeartbeats 16000000 in
private theorem st14 : Vr0 11 (extend rw2 13 2132) 14 sc14 = true := by decide +kernel
private def r0c2 : Cert := .A 2 [743,744,288] [sc13,sc14]
set_option maxHeartbeats 16000000 in
private theorem r0t2 : Vr0 12 rw2 13 r0c2 = true := by
  refine verify_ask_split (surv := [4,2132]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨st13,st14⟩
private def rw3 : Rows := seedRowsMissed [1,4,5,5,9,9,20]
private def sc15 : Cert := .A 3 [279,1158,1159,1160,1161,1162,1163,968,1164,931,1165,1166,1167,1168,1169,1170,1171,1172,1173,1174,1175] [.A 14 [1176,1177,1178,1179,1180,1181,1182,1183,1184,1185,1186,1187,1188,873,1189] [.M 0x7c077b862,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41],.A 14 [1177,1179,1162,1190,1191,1192,1193,1178,1158,413,1194,1195,596,1196,1185,1197,1198] [],.M 0x7dc62b080,.A 14 [1176,1177,1179,1178,1156,1196,1199,1200,1201,1185] [],.A 14 [1176,1177,1179,1178,1190,1202,1203,413,1198] [],.A 14 [1176,1190,1177,1204,1205,413,1206] [],.M 0x7dca2b080,.M 0x7dca2b080,.A 14 [1176,1177,1156,1179,1207,1185] [],.A 14 [1176,1177,1193,1179,1162,1185,1208] [],.A 14 [1176,1177,430,1209,1210,1190] [.M 0x7c4673c80],.A 1 [1211,1212,1210,1164,1170,1213,1214,1166,1215,931,1172,1165,304,1216,1217,1218,1219,1220,1221,1159,1173,1174,1222,1223,1162,1163,1224,282,1225,1226,1227,1228,1229] [.M 0x7ca46bc20,.M 0x7ca46bc20,.M 0x7ccf50c41,.M 0x7ca46bc20,.M 0x7ccf58c41,.M 0x7ccf50c41,.M 0x7c2e31543,.M 0x7ccf58c41,.M 0x7ccf50c41,.M 0x7ca46bc20,.M 0x7ca46bc20,.A 15 [1156,1153,1230,1231,1232] [],.M 0x7c2e39543,.M 0x7cea6bc20,.A 1 [1211,1212,1210,1164,1170,1213,1214,1166,1215,931,1172,1165,304,1216,1217,1218,1219,1220,1221,1159,1173,1174,1222,1223,1162,1163,1224,282,1225,1226,1227,1228,1229] [.M 0x7ca46c020,.M 0x7ca46c020,.M 0x7cd050c41,.M 0x7ca46c020,.M 0x7cea7b080,.M 0x7cd050c41,.M 0x7c2e31543,.M 0x7cea7b080,.M 0x7cd050c41,.M 0x7ca46c020,.M 0x7ca46c020,.M 0x7c2e31543,.M 0x7c2e39543,.M 0x7cea6c020,.M 0x7c2e31543,.M 0x7ca46c020,.M 0x7cea7b080,.M 0x7c2e31543,.M 0x7c2e61543,.M 0x7cea7b080,.M 0x7c2e31543,.M 0x7c2e61543,.M 0x7cb020c41,.M 0x7ce67b080,.M 0x7ce67b080,.M 0x7cb020c41,.M 0x7c2e31543,.M 0x7ce87b080,.M 0x7ce97b080,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cea7b080,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7cea7b080],.M 0x7ca46bc20,.M 0x7d0b7b543,.A 15 [1156,1233,1153,1234] [],.M 0x7c2e61543,.M 0x7d2b7b543,.A 1 [1235,1212,1210,304,1164,855,1236,1237,1165,1166,282,1238,1239,1240,1172,1222,1241,1213,1217,1218,1214,1219,1215,1242,1243,1216,1220,1244,1173,1174,1162,1163,931,1225,1245,1159,1246,1247,1183,1248,1227,1249,1228,1229,1223] [.M 0x7ca46c020,.M 0x7ca46c020,.M 0x7cd050c41,.M 0x7ca46c020,.M 0x7cd058c41,.M 0x7cd050c41,.M 0x7ca46c020,.M 0x7cd058c41,.M 0x7cd050c41,.M 0x7d2a7b083,.M 0x7cd058c41,.M 0x7cd050c41,.M 0x7ca46c020,.M 0x7ca46c020,.M 0x7c2e31543,.M 0x7ca46c020,.M 0x7ca46c020,.M 0x7c2e31543,.M 0x7d2a7b083,.M 0x7cea6c020,.M 0x7c2e31543,.M 0x7ca46c020,.M 0x7d306a9e1,.M 0x7c2e31543,.M 0x7d2a7b083,.M 0x7d0b83483,.M 0x7c2e31543,.M 0x7c2e49543,.M 0x7d306a9e1,.M 0x7c2e31543,.M 0x7d2a7b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7d2a7b083,.M 0x7cb020c41,.M 0x7d2a7b083,.M 0x7c2e31543,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d2a7b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7d2a7b083,.M 0x7d301a9e1],.M 0x7c2e61543,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 1 [1211,1212,1210,1164,1170,1213,1214,1166,1215,931,1172,1165,304,1216,1217,1218,1219,1220,1221,1159,1173,1174,1222,1223,1162,1163,1224,282,1225,1226,1227,1228,1229] [.M 0x7ca46c020,.M 0x7ca46c020,.M 0x7cd050c41,.M 0x7ca46c020,.M 0x7cd058c41,.M 0x7cd050c41,.M 0x7c2a2b083,.M 0x7cd058c41,.M 0x7cd050c41,.M 0x7ca46c020,.M 0x7ca46c020,.M 0x7d2a83083,.M 0x7c2a2b083,.M 0x7cea6c020,.M 0x7c2e31543,.M 0x7ca46c020,.M 0x7d0b83083,.M 0x7d0a83083,.M 0x7c2a2b083,.M 0x7d2b83083,.M 0x7d2a83083,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2a2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2a2b083],.M 0x7caf20c41,.A 1 [1235,1212,1210,304,1164,855,1236,1237,1165,1166,282,1238,1239,1240,1172,1222,1241,1213,1217,1218,1214,1219,1215,1242,1243,1216,1220,1244,1173,1174,1162,1163,931,1225,1245,1159,1246,1247,1183,1248,1227,1249,1228,1229,1223] [.M 0x7ca46c020,.M 0x7ca46c020,.M 0x7ce983080,.M 0x7ca46c020,.M 0x7cd058c41,.M 0x7cd050c41,.M 0x7ca46c020,.M 0x7cd058c41,.M 0x7cd050c41,.M 0x7c2a2b083,.M 0x7cd058c41,.M 0x7cd050c41,.M 0x7ca46c020,.M 0x7ca46c020,.M 0x7ce983080,.M 0x7ca46c020,.M 0x7ca46c020,.M 0x7c2e31543,.M 0x7c2a2b083,.M 0x7ce46c020,.M 0x7ce983080,.M 0x7ca46c020,.M 0x7cb0691e1,.M 0x7d0a83083,.M 0x7c2a2b083,.M 0x7d0b83083,.M 0x7d0a83083,.M 0x7c2a2b083,.M 0x7d30691e1,.M 0x7c2e31543,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7c2a2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2a2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2a2b083,.M 0x7cb0191e1],.M 0x7ca41bc20,.M 0x7ca41bc20,.A 1 [1250,1211,1251,1164,1226,1238,1213,1252,1215,1172,1166,1179,1228,1253,1219,1220,1163,282,1225,1217,1165,1221,1254,1170,1214,1227,1174] [.M 0x7cea83080,.M 0x7ca46c020,.M 0x7cd058c41,.M 0x7cd050c41,.M 0x7cd058c41,.M 0x7cd050c41,.M 0x7ca46c020,.M 0x7ca46c020,.M 0x7cea83080,.M 0x7cea6c020,.M 0x7cea83080,.M 0x7ca46c020,.M 0x7d0b83083,.M 0x7d0a83083,.M 0x7c2a2b083,.M 0x7d2b83083,.M 0x7d2a83083,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7ca41c020,.M 0x7c2a2b083],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.A 1 [1235,1212,1210,304,1164,855,1236,1237,1165,1166,282,1238,1239,1240,1172,1222,1241,1213,1217,1218,1214,1219,1215,1242,1243,1216,1220,1244,1173,1174,1162,1163,931,1225,1245,1159,1246,1247,1183,1248,1227,1249,1228,1229,1223] [.M 0x7ca46c020,.M 0x7ca46c020,.M 0x7cea83080,.M 0x7ca46c020,.M 0x7cd058c41,.M 0x7cd050c41,.M 0x7ca46c020,.M 0x7cd058c41,.M 0x7cd050c41,.M 0x7c2a2b083,.M 0x7cd058c41,.M 0x7cd050c41,.M 0x7ca46c020,.M 0x7ca46c020,.M 0x7cea83080,.M 0x7ca46c020,.M 0x7ca46c020,.M 0x7cea83080,.M 0x7c2a2b083,.M 0x7cea6c020,.M 0x7cea83080,.M 0x7ca46c020,.M 0x7d3058de1,.M 0x7d3050de1,.M 0x7c2a2b083,.M 0x7d0b83083,.M 0x7d0a83083,.M 0x7c2a2b083,.M 0x7d3058de1,.M 0x7d3050de1,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7cb020de1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2a2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2a2b083,.M 0x7c2a2b083]],.M 0x7ca41b820,.M 0x7ca41b820,.A 3 [279,1158,1159,1160,1161,1162,1163,968,1164,931,1165,1166,1167,1168,1169,1170,1171,1172,1173,1174,1175] [.A 15 [1176,1177,1178,1179,1180,1255,1256,1182,1183,1185,1186,1187,1188,873,1257] [.M 0x7ce87b080,.M 0x7ce87b080,.M 0x7cb020c41,.M 0x7ce87b080],.A 3 [1258,1259,279,1260,1163,1261,1262,1162,1167,1169,1165,1175] [.M 0x7dab1bd00,.M 0x7ca41c020],.M 0x7de62b080,.A 3 [1258,1263,1259,1260,1169,1162,1163,1261,1173,1175] [.M 0x7dab1bd00,.M 0x7ca41c020],.A 15 [1176,1177,1178,1179,1255,1264,1196,1185] [],.A 15 [1176,1190,1177,1204,1205,413,1265] [],.M 0x7dea2b080,.M 0x7dea2b080,.M 0x7daf31563,.A 15 [1176,1177,1193,1179,1162,1185,1266] [],.A 3 [1267,1268,1269,1270,1163,1241,1244] [.M 0x7c2a2b083],.A 1 [1268,1211,1267,1164,1226,1238,1213,1271,1215,1172,1166,1179,1228,1253,1219,1220,1163,282,1225,1217,1165,1221,1254,1170,1214,1227,1174] [.M 0x7cea83080,.M 0x7ca46c020,.M 0x7cd058c41,.M 0x7cd050c41,.M 0x7cd058c41,.M 0x7cd050c41,.M 0x7ca46c020,.M 0x7ca46c020,.M 0x7cea83080,.M 0x7cea6c020,.M 0x7cea83080,.M 0x7ca46c020,.M 0x7d0b83083,.M 0x7d0a83083,.M 0x7c2a2b083,.M 0x7d2b83083,.M 0x7d2a83083,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7ca41c020,.M 0x7c2a2b083],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2a2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2a2b083],.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.A 4 [1176,1190,1272,1214,1178,1226,1273,1246,1274,1275,1276,1277,1278,1219,1236,1213,1217,1279,413,873,1227,1280,1249,1228,1229,1281,1282,1283] [.A 15 [1284,1285,1286,1287,1288,1289,1290,1232,1291,855,1243,1248,1292] [.M 0x7c4683c80,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020],.A 15 [279,1162,1156,1171,1288,1215,1293] [],.A 15 [279,1156,1158,1294,1162] [],.A 15 [279,1162,1171,1294,1169,931] [.M 0x7ce883080],.A 15 [279,1288,1156,1162,855,1295] [],.A 1 [855,1211,1210,1164,1245,1170,1236,1237,1165,1166,1296,1215,1179,1297,1172,1298,1241,1213,1217,1218,1214,1219,1221,1243,1253,1195,1220,1244,1173,1174,1162,1163,1188,282,1225,304,1159,1183,1227,1249,1228,1229,1299,1300] [.M 0x7ca46c020,.M 0x7ce464020,.M 0x7ce464020,.M 0x7ca46c020,.M 0x7cc982c62,.M 0x7cc982862,.M 0x7ca46c020,.M 0x7ccd82c62,.M 0x7c2f39584,.M 0x7c2a2b083,.M 0x7cc982c62,.M 0x7cc982862,.M 0x7ca46c020,.M 0x7ce464020,.M 0x7ce464020,.M 0x7ca46c020,.M 0x7ce464020,.M 0x7ce464020,.M 0x7c2a2b083,.M 0x7ce464020,.M 0x7ce464020,.M 0x7ca46c020,.M 0x7d0b83083,.M 0x7d0a83083,.M 0x7c2a2b083,.M 0x7d0b83083,.M 0x7d0a83083,.M 0x7c2a2b083,.M 0x7d2b83543,.M 0x7d2e34143,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7cb020dc1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2a2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2a2b083,.M 0x7c2a2b083],.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2a2b083,.M 0x7caf20c41,.M 0x7c2a2b083,.M 0x7caf20dc1]]
set_option maxHeartbeats 16000000 in
private theorem st15 : Vr0 11 (extend rw3 13 1044) 14 sc15 = true := by decide +kernel
private def sc16 : Cert := .A 3 [279,1158,1301,1160,1302,931,1163,1162,968,1164,1165,1166,1167,1169,1303,1304,1305,1306,1307] [.A 14 [1308,1177,1178,1179,1309,1182,1181,1184,1188,1186,1185,1310] [.M 0x7deb18820,.M 0x7c077b862,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41],.A 14 [1308,1162,1177,1179,1178,1191,279,1311,1224,1312,1185,1242,1198] [],.M 0x7dc62b080,.A 14 [1308,1177,279,1313,1237,1201,1157,1200,1155,1210] [],.A 14 [1308,1177,1179,1178,1184,1202,1157] [],.A 14 [1176,1177,1178,1153,1196,1156,1206] [],.A 14 [1176,1177,1178,1153,1196,1206] [],.M 0x7dca2b080,.A 14 [1176,1177,1179,1185,1162,1208] [],.A 14 [1176,1177,1183,1153,1308,1314] [.M 0x7c4673c80],.A 4 [1308,1274,1178,1315,1246,1275,1310,1316,1196,1164,1165,1166,1167] [.A 15 [1317,1162,1318,1303,1319,1289,1158,855,1320,1215] [.M 0x7c4683c80,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020],.A 3 [1321,1251,1322,279,1323,1163,1324,1162,1158,1215] [],.A 15 [279,1302,1325,1177,1158,1326,1327,1328,282,1329,1330] [],.A 15 [279,1302,1287,1329,1291,1319,1331,1332] [],.M 0x7dec2a862,.M 0x7dec2ac62,.A 15 [1329,279,1162,1215,1333] [],.M 0x7dee39563,.A 15 [279,1329,1156,1158,1334] [],.M 0x7dee49563,.A 15 [1329,279,1302,855,1295] [.M 0x7ce983080],.M 0x7dec2ac62,.A 1 [1315,1335,1336,1164,931,1305,1166,1331,1211,1275,1063,1337,282,1151,1162,1163,1338,1165,1304,1306] [.M 0x7ce464020,.M 0x7cd050c41,.M 0x7c2e33c83,.M 0x7cd050c41,.M 0x7e0673080,.M 0x7cd050c41,.M 0x7ce464020,.M 0x7c2e3bc83,.M 0x7ce464020,.M 0x7e0c23ce2,.M 0x7ce464020,.M 0x7d0a83083,.M 0x7c2e61543,.M 0x7d2a83083,.M 0x7e0913080,.M 0x7d2a83083,.M 0x7c2e61543,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [1339,913,1340,1177,1308] [.M 0x7ccc24502,.M 0x7ccc24502,.M 0x7ccc24502,.M 0x7ccc24502],.M 0x7cb020c41,.M 0x7cb020c41,.A 4 [913,1341,1342,1274,1308,1309,1155,1166] [.M 0x7ccc24502,.M 0x7cb120c41,.M 0x7cb120c41,.M 0x7cb120c41],.M 0x7ca41c020,.M 0x7ca41c020,.A 3 [1343,1344,1162,1345,1156,1302] [.M 0x7cea1c500,.M 0x7cea1c500,.M 0x7e262b080,.M 0x7cea1c500,.M 0x7cea1c500],.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.A 3 [1346,1347,1156,279,1158,1163,1162,855,1241,1165,1348,1302,1349,1305] [.M 0x7cea1c500,.M 0x7ca41c420,.M 0x7ca41c420,.M 0x7c2a2b083]],.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7caf20c41,.A 1 [1315,1335,1179,1164,931,1305,1166,1331,1211,1275,1063,282,1350,1162,1163,1338,1165,1242,1304,1306] [.M 0x7cd050c41,.M 0x7cd050c41,.M 0x7cd050c41,.M 0x7c2a2b083,.M 0x7cd050c41,.M 0x7e0673080,.M 0x7cd050c41,.M 0x7d2a83083,.M 0x7d2a83083,.M 0x7c2a2b083,.M 0x7c2e31543,.M 0x7c2e31543,.M 0x7c2e31543,.M 0x7d0a83083,.M 0x7c2a2b083,.M 0x7d2a83083,.M 0x7e0913080,.M 0x7d2a83083,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2a2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2a2b083],.M 0x7caf20c41,.M 0x7caf20c41,.A 1 [1309,1318,1211,282,1164,1310,1325,1349,1165,1166,1090,1350,931,1275,1351,1315,1162,1163,1338,855,1241,1182,1304,1305,1306,1335] [.M 0x7ce983080,.M 0x7cd050c41,.M 0x7cd050c41,.M 0x7c2a2b083,.M 0x7cd050c41,.M 0x7e0673080,.M 0x7cd050c41,.M 0x7ce983080,.M 0x7c2e31543,.M 0x7c2e31543,.M 0x7c2a2b083,.M 0x7ce983080,.M 0x7e0c23ce2,.M 0x7ce983080,.M 0x7d0a83083,.M 0x7c2a2b083,.M 0x7d0a83083,.M 0x7e0813080,.M 0x7d0a83083,.M 0x7c2a2b083,.M 0x7c2e31543,.M 0x7e0913080,.M 0x7c2e31543,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2a2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2a2b083,.M 0x7cb0191e1]],.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.A 3 [279,1158,1301,1160,1302,931,1163,1162,968,1164,1165,1166,1167,1169,1303,1304,1305,1306,1307] [.A 15 [1308,1177,1178,1179,1309,1255,1182,1256,1188,1186,1185,1310] [.M 0x7e0b18820,.M 0x7ce87b080,.M 0x7ce87b080,.M 0x7cb020c41,.M 0x7ce87b080],.A 15 [1308,1177,1352,1090,1178,1353,1354,1355,1291,1157,1156,1210] [],.M 0x7de62b080,.A 15 [1308,1177,279,1313,1204,1226,1355,1356,1157] [],.A 15 [1308,1177,1179,1178,1255,1264,1157] [],.A 3 [1258,1263,1265,1357,1162,1158,1358,1305,1359] [],.A 15 [1176,1177,1178,1153,1196,1265] [],.M 0x7dea2b080,.A 15 [1176,1177,1153,1185,1210,1266] [],.A 3 [1267,1268,1269,1270,1163,1241,1349] [.M 0x7c2a2b083],.A 1 [1268,1315,1267,1179,1164,1211,1331,1275,1237,1305,1166,1350,1163,1338,282,1242,1310,1304,1271] [.M 0x7cea83080,.M 0x7cd050c41,.M 0x7cd050c41,.M 0x7e067b080,.M 0x7cd050c41,.M 0x7cea83080,.M 0x7cea83080,.M 0x7cea83080,.M 0x7c2f31543,.M 0x7cea83080,.M 0x7d0a83083,.M 0x7c2a2b083,.M 0x7d2a83083,.M 0x7e0913080,.M 0x7d2a83083,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7ca41c020,.M 0x7c2a2b083],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2a2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2a2b083],.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.A 3 [279,1158,1348,1360,931,1232,1301,1163,968,1361,1288,1164,1241,1165,1166,1167,1362,1169,1160,1303,1304,1349,1305,1306,1307] [.A 15 [1308,1177,1178,1179,1255,1309,1182,1256,1188,1186,1185,1310] [.M 0x7e0b18820,.M 0x7ce87b080,.M 0x7ce87b080,.M 0x7cb020c41,.M 0x7ce87b080],.A 15 [1176,1177,1178,1153,1265,1196] [],.M 0x7dea2b080,.A 15 [1176,1177,1153,1185,1210,1266] [],.A 15 [1176,1177,1214,1363,1169,1308] [.M 0x7c467c080],.A 15 [1176,1177,1273,1364,1365,1366] [],.A 1 [1309,1367,1211,282,1164,1310,1368,1349,1165,1166,1090,1350,931,1275,1235,1315,1162,1163,1338,855,1241,1304,1305,1306,1369] [.M 0x7cea83080,.M 0x7cea83080,.M 0x7cd050c41,.M 0x7cd050c41,.M 0x7c2a2b083,.M 0x7cd050c41,.M 0x7e0673080,.M 0x7cd050c41,.M 0x7cea83080,.M 0x7cea83080,.M 0x7cea83080,.M 0x7cea83080,.M 0x7c2a2b083,.M 0x7cea83080,.M 0x7c2f39543,.M 0x7cea83080,.M 0x7d3050dc1,.M 0x7c2a2b083,.M 0x7d0a83083,.M 0x7e0813080,.M 0x7d0a83083,.M 0x7c2a2b083,.M 0x7d3050dc1,.M 0x7e0913080,.M 0x7d3050dc1,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7cb020c41,.M 0x7c2a2b083,.M 0x7cb020c41,.M 0x7cb020dc1,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2a2b083,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7ca41c020,.M 0x7c2a2b083,.M 0x7c2a2b083],.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2a2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2a2b083,.M 0x7c2a2b083]]
set_option maxHeartbeats 16000000 in
private theorem st16 : Vr0 11 (extend rw3 13 3092) 14 sc16 = true := by decide +kernel
private def r0c3 : Cert := .A 2 [1153,1154,1155,431,1156,1157] [sc15,sc16]
set_option maxHeartbeats 16000000 in
private theorem r0t3 : Vr0 12 rw3 13 r0c3 = true := by
  refine verify_ask_split (surv := [1044,3092]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨st15,st16⟩
private def roundCerts0 : List (List ℕ × Cert) := [
  ([0,0,1,1,1,1,1], r0c0),
  ([0,5,5,5,5,9,20], r0c1),
  ([1,1,4,5,5,9,20], r0c2),
  ([1,4,5,5,9,9,20], r0c3)
]
private theorem round0_ok : checkRound fTab liveSeeds 0 roundCerts0 = true := by
  unfold checkRound; rw [Bool.and_eq_true]; refine ⟨by decide +kernel, ?_⟩
  simp only [roundCerts0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨r0t0, r0t1, r0t2, r0t3⟩

private def roundCerts1 : List (List ℕ × Cert) := [
  ([1,4,5,5,5,9,20], .A 3 [279,1158,1160,1370,281,931,283,968,284,762,286,287] [.A 13 [288,1371,298,294,1372,404,1373,1374,1375,427,1376,1377,1378,1379,711,761,1380,1381,1382,1383] [.M 0x7dc418820,.M 0x7dc418820,.A 13 [314,1384,1385,1386,1387,445,1388,349,1389,654,1390,1391,1392,1376,1393] [.M 0x7ce86b080,.M 0x7ce86b080,.M 0x7caf20c41,.M 0x7ce86b080],.M 0x7dcb18820,.A 14 [1394,1395,1396,1397,1398,279,1399,714,1400] [],.M 0x7dcb18820,.M 0x7ce86b080,.A 14 [1394,1401,1395,1402,257,1403] [],.M 0x7ce86b080,.M 0x7ce86b080,.M 0x7cae20c41,.M 0x7ce86b080,.M 0x7ce86b080,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7ce86b080,.M 0x7ce86b080],.M 0x7da62b080,.A 13 [288,1371,530,1231,1373,404,1404,430,368,1405,431,351] [.A 13 [288,1371,530,1406,1231,1373,404,1391,430,1407,1405,1408,1409] [],.A 13 [314,1410,1411,1412,1413,1414,651,1415,1400] [],.M 0x7ce86b080,.M 0x7ce86b080,.M 0x7cae20c41,.M 0x7ce86b080],.M 0x7da62b080,.A 13 [288,1371,530,1373,521,368,1405,1416] [.A 13 [288,1371,530,1373,521,1417,1405,1416] []],.A 13 [288,403,404,351,1371,485,1418] [.A 13 [314,1413,1410,1419,257,1418] []],.M 0x7da62b080,.A 13 [288,1371,404,403] [.A 1 [539,1420,1421,284,535,1077,1422,1423,440,1424,505,1425,257,762,286,523,1426,487,283,1427,638,1428,640,1429,1430,464,1431,495,1432,496,311,1433,1434,1435,1436] [.M 0x7d4b7b083,.M 0x7c2d39563,.M 0x7c2d39563,.M 0x7c2d39563,.M 0x7d2b7b083,.M 0x7c2d61563,.M 0x7d4b7b083,.M 0x7dea10c80,.M 0x7c2b2b083,.A 11 [1437,1438,1439,404,1440,1436,1441,1442,311,283,1443,638,1444,1428,714,1445,464,1446,495,1432,496,497,1447,1448,1449] [.M 0x7dc418820,.M 0x7dc418820,.M 0x7ce683080,.M 0x7e0910c80,.M 0x7dc62b080,.M 0x7dc62b080,.M 0x7cb020c41,.M 0x7c2b2b083,.M 0x7cb020c41,.M 0x7c2b2b083],.M 0x7dea10c80,.M 0x7c2b2b083,.M 0x7c2d39563,.M 0x7de910c80,.M 0x7c2b2b083,.M 0x7dea68c80,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7caf20c41,.M 0x7dc62b080,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7dc62b080,.M 0x7caf20c41,.M 0x7caf20c41,.M 0x7c2b2b083,.M 0x7caf20c41,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7ca41bc20,.M 0x7c2b2b083]],.M 0x7daa2b080,.A 13 [288,1371,1373,1405,351,368,1231,1450,1451] [.M 0x7c466b880],.M 0x7dab2b080,.A 1 [539,257,1452,1077,284,1453,762,286,1454,368,676,283,291,931,1455,464,1456] [.M 0x7cce58c41,.M 0x7c2b2b083,.M 0x7c2d31563,.M 0x7cce58c41,.M 0x7cce58c41,.M 0x7dc668c80,.M 0x7ceb1b4c0,.M 0x7dc668c80,.M 0x7d2b73083,.M 0x7c2b2b083,.M 0x7c2d51563,.M 0x7c2d31563,.M 0x7d4b73083,.M 0x7c2b2b083,.M 0x7c2d31563,.M 0x7dc968c80,.M 0x7ceb1b540,.M 0x7dca68c80,.M 0x7c2b2b083,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7ce668c80,.M 0x7ce668c80,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7c2b2b083,.M 0x7ce96b080,.M 0x7cea6b080,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ceb1b4c0,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7c2b2b083],.A 13 [288,1371,430,619,1457,257,1458,1459] [.M 0x7c466b880,.M 0x7c466b880],.M 0x7daa2b080,.A 1 [539,257,1460,1077,284,1461,399,1462,379,762,286,1463,291,931,354,368,283,968,1464,1465,464,761,1466] [.M 0x7cce58c41,.M 0x7dc668c80,.M 0x7cce58c41,.M 0x7dc668c80,.M 0x7c2b2b083,.M 0x7c2d31563,.M 0x7cce58c41,.M 0x7cce58c41,.M 0x7c2b2b083,.M 0x7dc668c80,.M 0x7d2b73083,.M 0x7dc968c80,.M 0x7c2b2b083,.M 0x7c2d39563,.M 0x7c2d31563,.M 0x7c2d31563,.M 0x7c2b2b083,.M 0x7c2d31563,.M 0x7d0b73083,.M 0x7dc868c80,.M 0x7c2b2b083,.M 0x7c2d49563,.M 0x7c2d31563,.M 0x7d2b73083,.M 0x7c2b2b083,.M 0x7dc968c80,.M 0x7c2b2b083,.M 0x7c2d31563,.M 0x7c2b2b083,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7c2b2b083,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7c2b2b083,.M 0x7c2b2b083,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7c2b2b083,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7c2b2b083,.M 0x7c2b2b083],.A 1 [1077,732,284,1467,257,762,286,539,931,283,1373,291,368,464,282] [.M 0x7cce58c41,.M 0x7c2b2b083,.M 0x7c2d31563,.M 0x7cce58c41,.M 0x7cce58c41,.M 0x7cce58c41,.M 0x7c2b2b083,.M 0x7c2d31563,.M 0x7cce58c41,.M 0x7cce58c41,.M 0x7c2b2b083,.M 0x7cce58c41,.M 0x7d2b73083,.M 0x7c2b2b083,.M 0x7c2d39563,.M 0x7c2d31563,.M 0x7d4b73083,.M 0x7c2b2b083,.M 0x7c2d31563,.M 0x7d0b73083,.M 0x7c2b2b083,.M 0x7c2d49563,.M 0x7c2d31563,.M 0x7d2b73083,.M 0x7c2b2b083,.M 0x7d4b73083,.M 0x7c2b2b083,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7c2b2b083,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7cae20c41,.M 0x7c2b2b083,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7c2b2b083,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7ca41b820,.M 0x7c2b2b083],.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7c2b2b083,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7ca41b420,.M 0x7c2b2b083])
]
set_option maxHeartbeats 16000000 in
private theorem round1_ok : checkRound fTab liveSeeds 1 roundCerts1 = true := by decide +kernel

private abbrev Vr2 := verify fTab false (liveSeeds 2)
private def rw4 : Rows := seedRowsMissed [0,0,1,4,5,5,5]
private def rw5 : Rows := extend rw4 13 37
private def sc18 : Cert := .A 14 [1501,1502,1503,1504,1505,1506] [.M 0xaf20c41]
private theorem st18 : Vr2 10 (extend rw5 14 15880) 15 sc18 = true := by decide +kernel
private def sc19 : Cert := .A 14 [1501,1503,1507,1504,1508,1509] [.M 0x7c4873c80]
private theorem st19 : Vr2 10 (extend rw5 14 15624) 15 sc19 = true := by decide +kernel
private def sc20 : Cert := .A 14 [1501,148,1510,1472,1511,1508,257,1512,1513,1514] []
private theorem st20 : Vr2 10 (extend rw5 14 3848) 15 sc20 = true := by decide +kernel
private def sc21 : Cert := .A 14 [1501,1515,1504,47,1516,1513] [.M 0x7c4873c80]
private theorem st21 : Vr2 10 (extend rw5 14 7944) 15 sc21 = true := by decide +kernel
private def sc22 : Cert := .A 4 [1474,1475,1517,1471,1518,1483,1479,1519,1520,1521,1522,1493,1508,1523,36,1485,1486,38,1487,1524,1525,1494,1495,1496,1497,1498,1499,1500,1526,1527,1528] [.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7d0a79062,.M 0x7d0a79062,.M 0x7d0979062,.M 0x7d0979062,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7d0a79062,.M 0x7d0a79062,.M 0xcaf20c41,.A 4 [1529,1530,1531,1532,1533,1534,1535,1522,1519,1202,1471,36,1485,1486,1487,1494,1496,1498] [.M 0x7d0a81062,.M 0x7d0a81062],.A 3 [1536,1537,1476,1508,1531,1538,1539,1540,1481,1471,1480,1541,1542,1482,1527,36,1485,1543,1486,1487,1544,1545,1546,1547,1492,1494,1496,1498] [.M 0x7d2a80c80],.M 0x7d0f20c41,.M 0x7d0f20c41,.A 3 [1548,1508,1478,1549,1476,1550,1551,1552,1553,1540,59,1480,1554,1555,1556,1557,1558,36,1559,1485,1486,38,67,1487,1482,1544,1545,1546,1560,1561,1547,1492,1494,1496,1497,1562,1498,1500,1563,1564,1527,1565,1566] [.M 0x7db043c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7db0191e1,.M 0x7db0191e1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [1508,1523,1567,1493,1568,1549,1569,1570,1571,1476,1572,1482,1573,1574,1575,1576,1471,1577,1480,1578,1579,36,1580,58,1485,1486,38,67,1487,1479,1581,1582,1583,1492,1584,1585,1586,1587,1588,1525,1589,1590,1494,1495,1591,1496,1497,1562,1498,1500,1563,1527,1592] [.M 0x7db043c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7db0191e1,.M 0x7d241c020,.M 0x7db0191e1,.M 0x7d90191e1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]]
private theorem st22 : Vr2 10 (extend rw5 14 16136) 15 sc22 = true := by decide +kernel
private def sc23 : Cert := .A 14 [1501,1593,1594,1595,1596,1468,1597,1598,1599,1600,1601] []
private theorem st23 : Vr2 10 (extend rw5 14 7240) 15 sc23 = true := by decide +kernel
private def sc24 : Cert := .A 14 [1501,1593,1503,1602,1504,1600] [.M 0xaf20c41]
private theorem st24 : Vr2 10 (extend rw5 14 15432) 15 sc24 = true := by decide +kernel
private def sc25 : Cert := .A 14 [1594,1504,1597,1603,1472,257,1600] [.M 0xaf20c41]
private theorem st25 : Vr2 10 (extend rw5 14 7752) 15 sc25 = true := by decide +kernel
private def sc26 : Cert := .A 4 [1604,1539,1605,1483,1606,1471,1607,1554,1608,1479,1600,1609,1522,1573,1610,36,1485,1486,38,67,1487,1489,1482,1524,1490,1611,1494,1495,1591,1496,1497,1562,1498,1499,1500,1563,1612,1613,1614] [.M 0x7c2e53c83,.M 0x7c2e4bc83,.M 0x7c2e4bc83,.M 0x7c2e4bc83,.M 0x7c2e4bc83,.M 0x7c2e53c83,.M 0x7c2e4bc83,.M 0x7c2e4bc83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0xcaf20c41,.A 4 [1615,1616,1617,1532,1600,1556,1502,1618,1519,1594,1522,1573,36,1485,1486,38,67,1487,1611,1525,1494,1495,1591,1496,1498,1607,1619] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1615,1616,1617,1600,1532,1620,1551,1621,1502,1622,1477,1623,1594,1624,1519,1609,1625,36,59,1626,1485,1486,38,67,1487,1522,1544,1545,1546,1560,1561,1547,1611,1494,1495,1591,1496,1498,1607,1627] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1628,1604,1629,1532,1630,1605,1478,1631,1519,1611,1618,1632,1471,36,1485,1486,38,67,1487,1522,1494,1495,1591,1496,1498,1500,1563,1607,1619,1633] [.M 0x7c2e54083,.M 0x7c2e4c083,.M 0x7c2e4c083],.A 4 [1628,1629,1617,1634,1635,1620,1636,1624,1637,1598,1519,1638,1623,1639,1621,1626,1609,1640,1471,36,1641,1485,1486,38,67,1487,1522,1544,1545,1546,1560,1561,1547,1611,1525,1494,1495,1591,1496,1498,1500,1563,1607,1642,1643] [.M 0x7c2e54083,.M 0x7c2e4c083,.M 0x7c2e4c083,.M 0x7c2e4c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st26 : Vr2 10 (extend rw5 14 15944) 15 sc26 = true := by decide +kernel
private def sc27 : Cert := .A 14 [1501,1593,1504,1468,1596,1644] [.M 0x7c4873c80]
private theorem st27 : Vr2 10 (extend rw5 14 7496) 15 sc27 = true := by decide +kernel
private def sc28 : Cert := .A 4 [1604,1539,1645,1518,1573,1471,1646,1479,1524,1590,1519,1647,1648,1488,1644,36,1485,1486,38,67,1487,1522,1649,1475,1525,1494,1495,1591,1496,1497,1562,1498,1499,1500,1563,1650,1651,1652] [.M 0x7d2870c80,.M 0x7d2870c80,.M 0x7d2870c80,.M 0x7d2870c80,.M 0x7d2870c80,.M 0x7c2e43c83,.M 0x7d2870c80,.M 0x7d2870c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d2870c80,.A 4 [1653,1615,1654,1634,1530,1525,1481,1655,1519,1656,1522,1648,36,1485,1486,38,67,1487,1483,1497,1498] [.M 0x7cc418820,.M 0x7cc418820],.M 0x7d2870c80,.M 0x7d0f20c41,.A 3 [1657,1658,1593,1650,1484,1634,1659,1540,1660,1661,1480,1557,1662,1663,1559,1573,1664,1472,36,1641,1665,1485,1486,38,67,1487,1482,1544,1545,1546,1560,1561,1547,1492,1494,1496,1497,1562,1498,1500,1563,1666,1667,1668,1669,1670] [.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7db043c83,.M 0x7db0191e1,.M 0x7db0191e1,.M 0x7ce418820,.M 0x7ce418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st28 : Vr2 10 (extend rw5 14 15688) 15 sc28 = true := by decide +kernel
private def sc29 : Cert := .A 14 [1471,1504,1671,1672,21,1673] [.M 0x7c4873c80]
private theorem st29 : Vr2 10 (extend rw5 14 3912) 15 sc29 = true := by decide +kernel
private def sc30 : Cert := .A 4 [1604,148,1674,128,1519,1675,1676,1475,1554,1471,1677,1479,1678,1626,1470,1649,1679,1680,59,1518,1681,1607,36,1672,1682,1621,3,1665,1485,1486,38,67,1487,1488,1489,1522,1544,1545,1546,1560,1561,1547,1524,1491,1611,1525,1494,1495,1591,1496,1497,1562,1498,1499,1500,1563,1683,1684] [.M 0x7d0979062,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7d0979062,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0xcaf20c41,.A 4 [1615,1655,1617,1549,1532,1551,1685,1608,1621,59,1502,1519,1554,1649,1556,1679,1686,36,1687,1485,1486,38,67,1487,1522,1544,1545,1546,1560,1561,1547,1611,1494,1495,1591,1496,1497,1562,1498,1684,1607] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7d1020c41,.M 0x7dae44083,.M 0x7dae44083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1615,1549,1551,1532,1685,148,1582,1688,1689,1680,1690,1691,1607,1571,1519,1556,1692,1693,1694,1580,1621,1626,1695,1649,1554,1501,1679,36,58,59,1485,1486,38,67,1487,1522,1544,1696,1545,1546,1560,1561,1547,1611,1583,1584,1585,1586,1587,1588,1608,1494,1495,1591,1496,1497,1562,1498,1684,1697,1698] [.M 0x7cc418820,.M 0x7d1020c41,.M 0x7dae44083,.M 0x7dae44083,.M 0x7dae44083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7dae43c83,.M 0x7d0f20c41,.M 0x7dae43c83,.M 0x7dae43c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st30 : Vr2 10 (extend rw5 14 8008) 15 sc30 = true := by decide +kernel
private def sc31 : Cert := .A 14 [1594,1504,1597,1468,1699,1700] []
private theorem st31 : Vr2 10 (extend rw5 14 7368) 15 sc31 = true := by decide +kernel
private def sc32 : Cert := .A 4 [1474,1701,1617,1481,1702,1483,1471,1519,1703,1573,1704,1705,1522,36,1555,1485,1486,38,1487,1611,1589,1494,1495,1496,1497,1498,1499,1500,1706] [.M 0x7d2a70c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d2a70c80,.A 4 [1707,1474,1655,1532,1554,1708,1471,1589,1519,1709,1522,1702,36,1555,1485,1486,38,1487,1491,1611,1494,1496,1497,1498,1500] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st32 : Vr2 10 (extend rw5 14 15560) 15 sc32 = true := by decide +kernel
private def sc33 : Cert := .A 3 [1710,1474,1711,1476,1477,1471,1606,1480,1482,1483,1590,36,1555,1485,1486,38,1487,1490,1491,1492,1494,1495,1496,1497,1498,1499,1500] [.A 15 [1501,1712,1470,1471,1468,1713] [],.A 3 [1714,1715,1713,1476,1716,1717,1718,1492,1719,36,1485,1487,1482,1496] [],.A 15 [1471,1504,1720,1672,1712,1721] [],.A 3 [1714,1722,1715,1716,1723,1724,1540,1710,1725,1719,1559,1726,1727,36,1485,1543,1487,1482,1544,1545,1546,1547,1492,1496] [],.A 15 [1594,1712,1470,1501,1468,1728] [],.A 3 [1729,1730,1731,1476,1471,1492,1732,1480,1733,36,1485,1486,1487,1482,1496,1499,1710] [],.A 4 [1734,1735,1502,1712,143,1736,1622,1624,1501,1519,1737,1543,1594,36,1621,1485,1487,1544,1545,1546,1547,1608,1496,1498] [],.A 4 [1738,1604,1712,1532,1739,1740,1594,1624,1677,59,1519,1741,1626,1477,1518,1742,1743,1575,36,1621,1485,38,67,1487,1544,1545,1546,1560,1561,1547,1608,1495,1591,1496,1498,1500,1563,1744,1745] [.M 0x7daf4c083,.M 0x7daf4c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7db020de1,.M 0x7db020de1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1746,1716,1478,1532,1593,1747,1718,1622,1554,1590,1501,1519,1551,1621,1748,1749,36,1678,59,1626,1485,1486,38,67,1487,1522,1544,1545,1546,1560,1561,1547,1524,1611,1525,1750,1494,1496,1497,1498,1500,1563,1751] [.M 0x7d241bc20,.M 0x7d241bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d241bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1716,1752,1753,1754,1755,1691,1756,1571,1471,1695,1757,1758,1608,1477,1726,1759,1760,1694,1582,1761,1573,1518,1762,1763,1764,36,58,1485,1486,38,67,1487,1522,1765,1766,1767,1519,1611,1583,1584,1585,1586,1587,1588,1494,1495,1591,1496,1497,1562,1498,1500,1563,1768] [.M 0x7daf44083,.M 0x7daf44083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7db020de1,.M 0x7db020de1,.M 0x7d9020de1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [1730,1769,1733,1712,1724,1540,1480,1481,1710,1559,1711,1727,36,1485,1543,1486,1487,1482,1544,1545,1546,1547,1492,1496,1498,1499] [.A 10 [1770,1771,1772,1773,1774,1775,1776,1777,1733,1544,1608,1778,36,1487,1546,1547,1498] []]]
set_option maxHeartbeats 16000000 in
private theorem st33 : Vr2 10 (extend rw5 14 15882) 15 sc33 = true := by decide +kernel
private def sc34 : Cert := .A 4 [1474,1779,1532,1780,1781,1489,1573,1518,128,1590,1782,1479,1519,1611,1783,1784,1687,1525,1785,1471,36,1672,1682,1786,1485,1470,1486,38,1487,1488,1522,1544,1545,1546,1560,1547,1524,1494,1495,1496,1497,1498,1499,1500] [.M 0x7d0979062,.A 15 [1501,1503,1787,1504,139,1788,1789] [.M 0xa41c020],.A 15 [1503,1790,1536,1791,1471,1792,139,1793] [],.A 15 [1503,1794,1754,1536,1795] [],.M 0x7dae43c83,.A 4 [1796,1797,1532,1798,1531,1781,1539,1624,1590,1471,1519,1783,1799,1522,1800,36,1626,1485,1486,1487,1544,1545,1546,1547,1611,1494,1496,1498] [.M 0x7d0a81062],.M 0x7d0a79062,.M 0x7d0a79062,.M 0x7d0979062,.M 0x7d0979062,.M 0x7d0979062,.A 15 [1468,1504,1801,1501,1802,1803,1548] [],.M 0x7dae43c83,.A 3 [1804,1548,1478,1803,1476,1805,1551,1559,1787,1724,1554,1806,1468,1540,1480,1807,1808,36,59,1485,1543,1486,38,67,1487,1482,1544,1545,1546,1560,1561,1547,1492,1494,1496,1497,1562,1498,1809,1810] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [1472,1504,1811,1812,1813] [.M 0xa41c020],.M 0x7dae43c83,.A 3 [1804,1549,1551,1476,1814,1780,1815,1816,1507,1571,1801,1817,1818,1724,1807,1819,1491,1573,1480,1820,1559,1821,1525,1557,1822,1472,36,58,1540,1485,1486,38,67,1487,1482,1544,1582,1545,1546,1560,1561,1547,1583,1492,1584,1585,1586,1587,1588,1494,1495,1591,1496,1497,1562,1498,1809,1823,1824] [.M 0x7cc418820,.M 0x7d904bc83,.M 0x7d241c020,.M 0x7d9043c83,.M 0x7d9043c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7dae43c83,.M 0x7d0a79062,.M 0xaf20c41,.M 0xcaf20c41,.A 4 [1529,1530,1531,1532,1781,1825,1624,1626,1519,1783,1522,1474,1471,36,1485,1486,1487,1544,1545,1546,1547,1491,1611,1608,1494,1496,1498] [.M 0x7d0a81062,.M 0x7d1020c41],.A 3 [1536,1826,1531,1476,1539,1827,1682,15,1828,1829,1559,1830,1634,1480,1540,1816,1557,1807,1831,1472,36,58,1485,1486,1487,1544,1545,1546,1547,1491,1583,1492,1584,1585,1588,1494,1496,1498,1809,1832,1796] [],.M 0x8af20dc1,.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7d0f20c41,.A 3 [1548,1549,1833,1834,1484,1835,1836,1818,1837,1468,1838,1724,1554,1839,1580,1840,1492,1556,1557,1841,59,1470,1842,1480,1551,1843,1844,36,1559,58,1540,1485,1486,38,67,1487,1482,1544,1765,1581,1577,1545,1546,1560,1561,1547,1583,1584,1585,1586,1587,1588,1494,1496,1497,1562,1498,1500,1563,1807,1809,1845] [.M 0x7d9043c83,.M 0x7d9043c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d90191e1,.M 0x7d90191e1,.M 0x7d90191e1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7daf20dc1,.A 3 [1549,1634,1846,1847,1848,1849,1573,1850,1724,1610,1851,1852,1559,1853,1854,1855,1477,1809,1856,1857,1858,1859,1860,1472,1861,1780,1840,1828,1862,1863,1815,1864,36,1865,1866,45,1540,1485,1486,38,67,1487,1544,1867,1545,1546,1560,1561,1547,1483,1490,1492,1647,1589,1868,1869,1870,1871,1872,1494,1495,1591,1496,1497,1562,1498,1500,1563,1873] [.M 0x7d9043c83,.M 0x7d9043c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d90191e1,.M 0x7d241c020,.M 0x7d90191e1,.M 0x7d70191e1,.M 0x7d90191e1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7daf20dc1,.M 0x7d0f20c41]
set_option maxHeartbeats 16000000 in
private theorem st34 : Vr2 10 (extend rw5 14 7946) 15 sc34 = true := by decide +kernel
private def sc35 : Cert := .A 4 [1604,1539,1635,1483,1471,1524,1874,1479,1554,1590,1519,1875,1488,1649,1876,1877,1878,36,1485,1486,38,67,1487,1489,1522,1879,1490,1880,1611,1494,1495,1591,1496,1497,1562,1498,1499,1500,1563,1881] [.M 0x7d241b820,.A 15 [1503,1501,1882,1504,1883,1884,47] [],.M 0x7d241b820,.M 0x7d241b820,.M 0x7d241b820,.M 0x7d241b820,.A 15 [1501,1881,1504,1885,1886,1657] [],.A 3 [1657,1493,1658,1476,1887,1888,1533,1889,1480,1492,1890,1650,1472,36,1485,1486,38,67,1487,1482,1494,1496,1497,1562,1498,1500,1563,1891,1892,1893] [.M 0x7c3053c83,.M 0x7c3043c83,.M 0x7c3043c83],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d241b820,.A 4 [1894,1616,1895,1478,1896,1881,1481,1598,1522,1471,36,1486,38,1487,1897,1611,1525,1589,1498,1500] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d241b820,.M 0x7d241b820,.A 3 [1657,1658,1898,1484,1533,1659,1540,1899,1678,1650,1480,1554,1881,1663,1559,1543,1900,1887,1670,36,1485,1486,38,67,1487,1482,1544,1545,1546,1560,1561,1547,1492,1590,1494,1496,1497,1562,1498,1500,1563,1891,1889,1669] [.M 0x7db043c83,.M 0x7db043c83,.M 0x7db0191e1,.M 0x7db0191e1],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st35 : Vr2 10 (extend rw5 14 15434) 15 sc35 = true := by decide +kernel
private def sc36 : Cert := .A 4 [1604,1901,1902,1518,128,1475,1903,1678,59,1471,1624,1479,1750,1607,1680,1779,1649,1519,1904,1905,1621,1626,1525,1906,1907,36,1672,1485,1486,38,67,1487,1488,1489,1522,1544,1545,1546,1560,1561,1547,1483,1524,1611,1608,1494,1495,1591,1496,1497,1562,1498,1499,1500,1563,1908,1909] [.A 15 [1503,1501,1504,1910,1911,1912,1913] [],.A 15 [1501,1503,1882,1504,1911,47,1788] [.M 0xa41c020],.M 0x7dae4bc83,.A 15 [1503,1504,1634,1908,1596,1795] [.M 0xa41c020],.M 0x7dae4bc83,.A 4 [1616,1798,1617,1549,1532,1903,1551,1748,1914,1624,59,1519,1477,1555,1575,1915,1904,36,1621,1485,1486,38,67,1487,1522,1544,1545,1546,1560,1561,1547,1611,1494,1495,1591,1496,1498,1500,1563,1607,1909,1916,1800] [.M 0x7dae4c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7db020dc1,.M 0x7db020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [1503,1504,1617,1594,1917,1918,1919] [],.A 4 [1628,1629,1617,1920,1635,1634,1903,1624,1664,1921,1519,1915,1904,1922,1621,1491,1660,1471,36,1641,1786,1485,1486,38,67,1487,1522,1544,1545,1546,1560,1561,1547,1611,1494,1495,1591,1496,1498,1500,1563,1607,1909,1923,1924,1925] [.M 0x7dae4c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7db020dc1,.M 0x7db020dc1,.M 0x7cc418820,.M 0x7cc418820],.M 0x7dae4bc83,.M 0x7dae4bc83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0xaf20c41,.M 0xcaf20c41,.A 4 [1616,1707,1617,1549,1532,1903,1551,1748,1621,1593,1519,1477,1909,1624,1575,1915,1607,36,59,1485,1486,38,67,1487,1522,1544,1545,1546,1560,1561,1547,1611,1750,1494,1495,1591,1496,1498,1500,1563,1904] [.M 0x7dae4c083,.M 0x7dae4c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7db020dc1,.M 0x7db020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1616,1549,1926,1927,1518,1903,1607,1689,1928,1594,1929,1691,1477,1930,1764,1677,1611,1575,1915,1931,1819,1597,1582,1519,1551,1904,1932,36,1621,58,3,1624,1485,1486,38,67,1487,1522,1544,1695,1577,1545,1546,1560,1561,1547,1583,1584,1585,1586,1587,1588,1494,1495,1591,1496,1498,1500,1563,1693,1698,1933] [.M 0x7dae4c083,.M 0x7dae4c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7db020dc1,.M 0x7db020dc1,.M 0x7db020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7daf20dc1,.A 4 [1628,1629,1934,1635,1478,1903,1624,1935,1936,1632,1519,1575,1904,1937,1621,1626,1909,1938,1630,36,1485,1486,38,67,1487,1522,1544,1545,1546,1560,1561,1547,1611,1608,1494,1495,1591,1496,1498,1500,1563,1607,1633,1631] [.M 0x7dae4c083,.M 0x7dae4c083,.M 0x7db020dc1,.M 0x7db020dc1],.A 4 [1628,1629,1939,1635,1903,1752,1689,1940,1941,1688,1942,1764,1943,1691,1568,1611,1607,1904,1594,1944,1519,1915,1945,1909,1946,1947,47,36,1621,58,1624,59,1786,1485,1486,38,67,1487,1522,1544,1695,1582,1545,1546,1560,1561,1547,1649,1583,1584,1585,1586,1587,1588,1494,1495,1591,1496,1498,1500,1563,1948,1949,1950,1951,1952] [.M 0x7dae4c083,.M 0x7dae4c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7db020dc1,.M 0x7db020dc1,.M 0x7db020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7daf20dc1,.M 0x7daf20dc1,.M 0x7daf20dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st36 : Vr2 10 (extend rw5 14 7754) 15 sc36 = true := by decide +kernel
private def sc37 : Cert := .A 4 [1779,1533,1953,1954,1483,1518,1780,1471,1524,1622,1475,1687,1748,1955,1956,1957,1680,1479,1519,1635,1958,1611,1525,1915,36,1682,1485,1486,38,67,1487,1488,1489,1522,1544,1545,1546,1560,1561,1547,1649,1493,1494,1495,1591,1496,1497,1562,1498,1499,1500,1563,1959] [.M 0x7d241b820,.A 15 [1503,1501,1882,1504,1960,47,1788] [.M 0xa41c020],.M 0x7d241b820,.M 0x7d241b820,.M 0x7d241b820,.M 0x7d241b820,.A 15 [1501,1504,1468,1801,1961,1803,1657] [],.A 3 [1657,1658,1593,1634,1484,1962,1963,1540,1964,1840,1480,1965,1966,1967,1559,1816,1968,1969,1472,36,1641,1485,1486,38,67,1487,1482,1544,1545,1546,1560,1561,1547,1492,1525,1494,1496,1497,1562,1498,1500,1563,1970,1971,1892] [.M 0x7ce418820,.M 0x7c3053c83,.M 0x7c3043c83,.M 0x7c3043c83,.M 0x7c3043c83,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7d241b820,.M 0x7d241b820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0xaf20c41,.M 0x7d241b820,.A 4 [1894,1654,1530,1972,1478,1681,1958,1524,1554,1622,1501,59,1748,1956,36,1678,1626,1486,38,1487,1522,1544,1545,1546,1560,1561,1547,1897,1611,1496,1497,1498,1500,1563] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d241b820,.M 0x7d241b820,.M 0x7d0f20c41,.M 0x7d241b820,.A 3 [1657,1658,1963,1484,1973,1901,1818,1974,1975,1816,1976,1580,1977,1724,1507,1492,1978,1979,1468,1680,1480,1557,1968,1980,1981,1982,47,36,1559,58,1540,59,1485,1486,38,67,1487,1482,1544,1581,1582,1767,1545,1546,1560,1561,1547,1483,1583,1584,1585,1586,1587,1588,1494,1496,1497,1562,1498,1500,1563,1983,1984,1970,1971,1964] [.M 0x7ce418820,.M 0x7ce418820,.M 0x7d9043c83,.M 0x7d9043c83,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7d90191e1,.M 0x7d90191e1,.M 0x7d90191e1,.M 0x7ce418820,.M 0x7ce418820],.M 0x7daf20dc1,.M 0x7d241b820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st37 : Vr2 10 (extend rw5 14 7498) 15 sc37 = true := by decide +kernel
private def sc38 : Cert := .A 4 [1985,1986,1604,1987,1842,1691,1988,1989,1990,1479,1518,1579,1765,1991,1489,1696,1688,1573,1992,1993,1694,1757,1519,1525,241,1994,1995,1931,36,58,1485,1486,38,67,1487,1488,1522,1766,1944,1695,1582,1801,1611,1583,1584,1585,1586,1587,1588,1608,1494,1495,1591,1496,1497,1562,1498,1499,1500,1563,1996,1674,1997] [.M 0x7d0979062,.A 15 [1501,1503,1882,1504,1998,47,1788] [.M 0xa41c020],.M 0x7dae43c83,.A 15 [1503,1504,1634,1989,1596,1795] [.M 0xa41c020],.M 0x7dae43c83,.A 4 [1798,1788,1986,1604,1842,1549,1691,1994,1571,1532,1995,1522,1573,1688,1556,1999,1471,1577,1519,1990,1913,1931,36,58,1485,1486,38,67,1487,1479,1695,1582,1611,1583,1584,1585,1586,1587,1588,1525,1589,1608,1494,1495,1591,1496,1497,1562,1498,1500,1563,2000,1800] [.M 0x7dae44083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d1020c41,.M 0x7db020dc1,.M 0x7db020dc1,.M 0x7d9020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7dae43c83,.M 0x7dae43c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0xaf20c41,.M 0xcaf20c41,.A 4 [1707,1655,1986,1549,1992,1571,1691,1995,2001,1766,1608,1994,1988,1842,1573,1471,1931,1765,1748,1990,1913,1993,36,58,1485,1486,38,67,1487,1522,1695,1582,1767,1688,1524,1519,1611,1583,1584,1585,1586,1587,1588,1525,1494,1495,1591,1496,1497,1562,1498,1500,1563,2000] [.M 0x7dae44083,.M 0x7dae44083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d1020c41,.M 0x7db020dc1,.M 0x7db020dc1,.M 0x7d9020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1549,1634,1674,1991,2002,1757,1571,1990,1752,1519,2003,1989,1522,1862,1688,2004,1554,2005,2006,1761,2007,2008,1471,1694,1791,1520,2009,1915,2010,1988,2011,2012,36,58,45,1485,1486,38,67,1487,2013,2014,1696,1766,1695,1582,1611,1583,1584,1585,1586,1587,1588,1589,1868,1869,1870,1871,1872,1494,1495,1591,1496,1497,1562,1498,1500,1563,2015] [.M 0x7dae44083,.M 0x7dae44083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d1020c41,.M 0x7db020dc1,.M 0x7db020dc1,.M 0x7db020dc1,.M 0x7d9020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7daf20dc1,.M 0x7d0f20c41,.M 0x7daf20dc1,.M 0x7daf20dc1,.M 0x7d8f20dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st38 : Vr2 10 (extend rw5 14 3914) 15 sc38 = true := by decide +kernel
private def sc39 : Cert := .A 4 [1474,1700,1470,1532,2016,2017,1780,1622,2018,1621,1573,1589,1471,1519,1481,2019,2020,1687,1702,2021,36,1641,1624,1485,1486,38,1487,1522,1544,1545,1546,1560,1547,1611,1525,1494,1495,1496,1497,1498,1499,1500,2022] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d241b820,.A 4 [1707,1655,1478,1708,1532,1471,2023,1624,1519,2016,2024,1543,2025,1621,1680,1681,36,1555,1678,1485,1486,38,1487,1522,1544,1545,1546,1560,1547,1491,1611,1525,1494,1496,1497,1498,1500,1702] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d241b820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st39 : Vr2 10 (extend rw5 14 7370) 15 sc39 = true := by decide +kernel
private def sc17 : Cert := .A 3 [1474,1475,1476,1477,1478,1479,1472,1480,1481,1482,1483,1484,36,1485,1486,38,1487,1488,1489,1490,1491,1492,1493,1494,1495,1496,1497,1498,1499,1500] [sc18,sc19,sc20,sc21,sc22,sc23,sc24,sc25,sc26,sc27,sc28,sc29,sc30,sc31,sc32,.M 0xa41b820,sc33,.M 0x8a41b820,sc34,sc35,sc36,sc37,sc38,sc39]
set_option maxHeartbeats 16000000 in
private theorem st17 : Vr2 11 rw5 14 sc17 = true := by
  refine verify_ask_split (surv := [15880,15624,3848,7944,16136,7240,15432,7752,15944,7496,15688,3912,8008,7368,15560,10,15882,15626,7946,15434,7754,7498,3914,7370]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨st18,st19,st20,st21,st22,st23,st24,st25,st26,st27,st28,st29,st30,st31,st32,(by decide +kernel : Vr2 10 (extend rw5 14 10) 15 (.M 0xa41b820) = true),st33,(by decide +kernel : Vr2 10 (extend rw5 14 15626) 15 (.M 0x8a41b820) = true),st34,st35,st36,st37,st38,st39⟩
private def r2c0 : Cert := .A 0 [1468,1469,1470,1471,1472,1473] [sc17]
set_option maxHeartbeats 16000000 in
private theorem r2t0 : Vr2 12 rw4 13 r2c0 = true := by
  refine verify_ask_split (surv := [37]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  exact st17
private def rw6 : Rows := seedRowsMissed [0,0,1,5,5,5,5]
private def rw7 : Rows := extend rw6 13 36
private def sc41 : Cert := .A 14 [10,1502,1503,1504,1505,2032] [.M 0xaf20c41]
private theorem st41 : Vr2 10 (extend rw7 14 15880) 15 sc41 = true := by decide +kernel
private def sc42 : Cert := .A 14 [10,1752,2033,1472,2034,1508,93,257,2035,2036] []
private theorem st42 : Vr2 10 (extend rw7 14 9992) 15 sc42 = true := by decide +kernel
private def sc43 : Cert := .A 14 [10,1510,1504,47,2037,1513] [.M 0x7c4873c80]
private theorem st43 : Vr2 10 (extend rw7 14 12040) 15 sc43 = true := by decide +kernel
private def sc44 : Cert := .A 14 [10,1503,47,1504,1508,1513] [.M 0x7c4873c80]
private theorem st44 : Vr2 10 (extend rw7 14 7944) 15 sc44 = true := by decide +kernel
private def sc45 : Cert := .A 4 [1478,1470,2038,2029,1748,128,1626,1483,1477,1508,1521,2039,36,59,1486,38,1487,1544,1546,1560,1547,1897,2030,1497,1498,1499,1500,1526,2040,1528] [.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7d0979062,.M 0x7d0979062,.M 0x7d0979062,.M 0x7d0979062,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7d0979062,.M 0x7d0979062,.M 0xcaf20c41,.A 3 [1826,2041,2027,1508,1531,2042,1901,1580,1672,1483,2028,1590,1827,1512,2043,36,58,1543,1486,1487,1544,2044,1546,1547,1897,1583,1585,1588,1498] [.M 0x7da980c80],.A 4 [2045,2046,1531,2047,1533,2048,3,2049,1521,36,1486,10,1487,1544,1546,1547,2039,1897,1498] [.M 0x7d0981062,.M 0x7d0981062],.M 0x7d0f20c41,.M 0x7d0f20c41,.A 3 [1508,2040,2050,1470,1520,1549,2027,2051,2052,2053,1850,1897,1851,1543,1556,2054,2055,1472,1865,1780,2056,2028,257,36,1866,45,1786,1486,38,67,1487,1544,1867,1546,1560,1561,1547,2057,1525,1868,1590,1869,1870,1871,1872,1497,1562,1498,1500,1563,2043,2058] [.M 0x7d9043c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d90191e1,.M 0x7d90191e1,.M 0x7d70191e1,.M 0x7da41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [2059,1508,148,1549,2027,2060,1834,2061,1576,2044,1913,1780,2028,1507,2062,2063,2064,36,58,1486,1487,1544,2065,1546,1560,1561,1547,1897,1583,1585,1586,1587,1588,1590,1497,1562,1498,1500,1563,2066,2043,2067,2068] [.M 0x7d9043c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d90191e1,.M 0x7d90191e1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]]
private theorem st45 : Vr2 10 (extend rw7 14 16136) 15 sc45 = true := by decide +kernel
private def sc46 : Cert := .A 14 [10,1901,2069,2070,2071,1472,1598,2072,2073,1600,2074] []
private theorem st46 : Vr2 10 (extend rw7 14 3656) 15 sc46 = true := by decide +kernel
private def sc47 : Cert := .A 14 [2069,1504,2072,2075,1472,257,1600] [.M 0xaf20c41]
private theorem st47 : Vr2 10 (extend rw7 14 11848) 15 sc47 = true := by decide +kernel
private def sc48 : Cert := .A 14 [10,1901,1503,2076,1504,1600] [.M 0xaf20c41]
private theorem st48 : Vr2 10 (extend rw7 14 7752) 15 sc48 = true := by decide +kernel
private def sc49 : Cert := .A 4 [2001,1901,2077,128,1748,2029,1780,2078,2030,1600,2049,1483,1554,1493,1618,36,1665,1486,38,67,1487,1544,1546,1560,1561,1547,2039,1897,2079,1497,1562,1498,1499,1500,1563,1613,2080,1614] [.M 0x7c2e4bc83,.M 0x7c2e4bc83,.M 0x7c2e4bc83,.M 0x7c2e4bc83,.M 0x7c2e4bc83,.M 0x7c2e4bc83,.M 0x7c2e4bc83,.M 0x7c2e4bc83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0xcaf20c41,.A 4 [1615,1616,1617,1600,2047,2078,1834,2023,2081,1608,1664,2082,1694,1931,1555,1618,2083,36,58,2026,1486,10,38,67,1487,1544,2084,1546,1560,1561,1547,2039,1583,1585,1586,1587,1588,2079,1498,2077,2085] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1615,1616,1617,2047,1600,1507,1502,2082,1608,2069,2039,1554,36,59,1486,38,67,1487,1544,1546,1560,1561,1547,2079,1498,2077,2086] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1628,1629,1617,1634,2087,2078,2088,2084,1949,1598,1608,2082,2089,2090,1931,2081,1618,1941,36,58,59,1486,10,38,67,1487,1544,2003,1546,1560,1561,1547,2039,1583,1585,1586,1587,1588,2079,1498,1500,1563,2077,1950,1952] [.M 0x7c2e4c083,.M 0x7c2e4c083,.M 0x7c2e4c083,.M 0x7c2e4c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1628,2001,1629,2047,2091,2092,148,1637,1626,2079,1618,2093,36,1486,10,38,67,1487,1544,1546,1560,1561,1547,2039,1897,1498,1500,1563,2077,1642] [.M 0x7c2e4c083,.M 0x7c2e4c083,.M 0x7c2e4c083],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st49 : Vr2 10 (extend rw7 14 15944) 15 sc49 = true := by decide +kernel
private def sc50 : Cert := .A 14 [2031,1504,2094,2095,43,2096] [.M 0x7c4873c80]
private theorem st50 : Vr2 10 (extend rw7 14 10056) 15 sc50 = true := by decide +kernel
private def sc51 : Cert := .A 14 [10,1901,1504,1472,2071,2097] [.M 0x7c4873c80]
private theorem st51 : Vr2 10 (extend rw7 14 3912) 15 sc51 = true := by decide +kernel
private def sc52 : Cert := .A 4 [2001,1901,2098,1579,1748,2099,1493,2100,1780,1626,2031,2101,1483,1555,1582,1688,1554,2102,1512,59,1608,2077,2095,1913,2103,2104,1931,36,1672,58,1486,38,67,1487,1544,2105,2081,1801,1546,1560,1561,1547,2029,2039,1583,1585,1586,1587,1588,2030,2079,1497,1562,1498,1499,1500,1563,1683,2106] [.M 0x7d0979062,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7d0979062,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0xcaf20c41,.A 4 [1615,1549,1834,2047,2107,1853,2072,2108,1861,2109,2110,1626,1842,2100,2111,2112,1554,1660,2102,1580,1819,1520,1608,2113,36,58,45,1486,10,38,67,1487,1544,2081,1867,1546,1560,1561,1547,2039,1483,1583,2114,1585,1586,1587,1588,2079,1868,1869,1870,1871,1872,1497,1562,1498,2115,2106,2116] [.M 0x7cc418820,.M 0x7d1020c41,.M 0x7d8e44083,.M 0x7d8e44083,.M 0x7d8e44083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8e43c83,.A 4 [1615,2117,1617,1549,2047,15,2099,1507,2118,1780,2081,1608,1502,1688,1568,1525,2102,36,58,1486,38,67,1487,1544,1546,1560,1561,1547,2039,1583,1585,1586,1587,1588,1556,2079,1497,1562,1498,2106,2077] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7d1020c41,.M 0x7d8e44083,.M 0x7d8e44083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0f20c41,.M 0x7d8e43c83,.M 0x7d8e43c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st52 : Vr2 10 (extend rw7 14 12104) 15 sc52 = true := by decide +kernel
private def sc53 : Cert := .A 4 [2001,148,1675,128,1543,2029,1676,1554,2030,1608,1493,1748,1665,1483,2097,36,1672,59,1486,38,67,1487,1544,1546,1560,1561,1547,2039,1525,1497,1562,1498,1499,1500,1563,1683,1684,2119] [.M 0x7da870c80,.M 0x7da870c80,.M 0x7da870c80,.M 0x7da870c80,.M 0x7da870c80,.M 0x7da870c80,.M 0x7da870c80,.M 0x7c2e43c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da870c80,.M 0x7da870c80,.A 4 [2120,1615,2121,1634,2046,59,2122,2117,1608,2123,2039,1676,36,128,1544,1546,1560,1561,1547,1497,1498] [.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0f20c41,.A 3 [2124,2125,1901,2119,2126,1634,2127,2044,1910,2128,2028,2063,2129,2130,1780,2065,1834,2131,1472,2104,36,58,1486,1487,1544,1546,1560,1561,1547,1897,1583,1585,1586,1587,1588,1590,1497,1562,1498,1500,1563,2132,2133,1697,2134] [.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7d9043c83,.M 0x7d90191e1,.M 0x7d90191e1,.M 0x7ce418820,.M 0x7ce418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st53 : Vr2 10 (extend rw7 14 8008) 15 sc53 = true := by decide +kernel
private def sc54 : Cert := .A 14 [2069,1504,2072,1472,2135,2136] []
private theorem st54 : Vr2 10 (extend rw7 14 3784) 15 sc54 = true := by decide +kernel
private def sc55 : Cert := .A 4 [1478,2137,1617,2122,2138,128,2031,1608,2139,1554,2140,2141,2039,2142,36,1786,1486,38,1487,1544,1546,1560,1547,2079,1497,1498,1499,1500,2143] [.M 0x7da970c80,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da970c80,.A 4 [2144,1478,2117,2047,1780,2145,2031,1786,1626,2039,1608,2138,2142,36,1486,1487,1544,1546,1560,1547,1556,2079,1497,1498,1500,2146] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st55 : Vr2 10 (extend rw7 14 7880) 15 sc55 = true := by decide +kernel
private def sc56 : Cert := .A 3 [1710,1478,2147,2027,1664,2031,2148,2028,128,1543,1897,36,1555,1486,38,1487,1544,1546,1560,1547,1589,1556,1590,1497,1498,1499,1500] [.A 15 [10,1712,2062,2031,2095,1812] [],.A 15 [10,1712,1555,2031,1472,2149] [],.A 3 [1714,2150,1715,1716,2151,2152,1710,2153,2044,1725,2049,2154,36,1580,58,1487,1544,2065,1546,1547,1897,1583,1585,1588,1590] [],.A 3 [1714,1715,2149,2027,1716,2155,2156,1543,2049,36,1487,1544,1547,1897,1590] [],.A 15 [2069,1712,1555,10,1472,2157] [],.A 3 [1729,2158,1769,2027,1672,1543,2159,2049,36,1487,1544,1546,1547,1897,2028,1590,1499,1710] [],.A 4 [2160,1735,1502,1712,143,2161,2162,1626,10,2163,1608,2164,1580,36,1555,58,1487,1544,1547,1583,1585,1588,1498] [],.A 4 [1738,2001,1712,2047,2165,2166,148,2167,2084,1626,2168,2169,1913,10,1664,1748,1761,1608,1660,2170,36,58,38,67,1487,1544,2081,1560,1561,1547,1583,1585,1586,1587,1588,1498,1500,1563,2171] [.M 0x7d8f4c083,.M 0x7d8f4c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d9020de1,.M 0x7d9020de1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1716,1610,2172,2173,2174,2112,2175,1780,2031,2009,2176,2052,1626,2177,2178,1861,2179,1853,2180,1748,2181,2182,2183,36,2184,2185,45,1486,38,67,1487,2186,2187,1544,1867,1546,1560,1561,1547,2039,2114,1525,1608,2079,1868,1869,1870,1871,1872,1497,1562,1498,1500,1563,2188,2189] [.M 0x7d8f44083,.M 0x7d8f44083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d9020de1,.M 0x7d7020de1,.M 0x7d9020de1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [2190,1716,148,1901,2047,2191,2156,1931,1780,10,1608,2103,1834,3,1915,1758,1913,36,58,59,1786,1665,1486,1487,1544,2101,1546,1560,1561,1547,2039,1583,1585,1586,1587,1588,2030,2079,1497,1498,1500,1563,1756] [.M 0x7da41bc20,.M 0x7da41bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41bc20,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 3 [2158,2192,2159,1712,2027,1580,2153,1710,2065,2039,1543,2028,2147,36,58,1487,1544,2044,1546,1547,1897,1583,1585,1588,1590,1498,1499] [.A 9 [1770,1771,2193,2194,2195,2196,2197,1626,2198,2081,1583,2199,1544,2084,1547,1585,1588,1498] []]]
set_option maxHeartbeats 16000000 in
private theorem st56 : Vr2 10 (extend rw7 14 15882) 15 sc56 = true := by decide +kernel
private def sc57 : Cert := .A 4 [1478,1555,2047,128,2200,2105,1694,1470,1677,2201,1554,1608,2079,1748,2202,1580,1672,59,2203,2095,36,58,1626,1486,38,1487,2031,1544,1582,2084,1546,1560,1547,2029,2039,1483,1583,1585,1586,1588,2030,1497,1498,1499,1500,2204] [.M 0x7d0979062,.A 15 [1503,2205,2041,1491,2031,2206,2207,2208] [],.A 15 [1503,2209,2173,2041,1795] [],.M 0x7d8e43c83,.A 15 [10,1503,2210,1504,2207,1788,2211] [.M 0xa41c020],.A 4 [1796,2212,2047,2213,1531,2200,1593,1543,2084,1672,1608,2202,2214,2039,2215,1931,36,58,1486,1487,1544,1546,1547,1583,1585,1588,1498,2216] [.M 0x7d0981062],.M 0x7d0979062,.M 0x7d0979062,.M 0x7d0979062,.M 0x7d0979062,.M 0x7d0979062,.A 15 [1472,1504,2217,2218,2219] [.M 0xa41c020],.M 0x7d8e43c83,.A 15 [1472,1504,2220,10,2221,2222,2059] [],.A 3 [1804,1549,1834,2027,2223,1694,2224,2225,47,2220,2052,2226,2227,2153,2228,1568,1556,1554,2028,2229,59,2065,2230,2063,2231,1472,36,1830,58,45,1486,38,67,1487,1544,1867,2044,1546,1560,1561,1547,1897,1583,1585,1586,1587,1588,1868,1590,1869,1870,1871,1872,1497,1562,1498,2232,2233,2234] [.M 0x7cc418820,.M 0x7d704bc83,.M 0x7d7043c83,.M 0x7d7043c83,.M 0x7da41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8e43c83,.M 0x7d8e43c83,.A 3 [1804,2059,148,2222,2027,2235,1834,2199,2210,1780,2028,2236,1472,1580,2065,2228,2237,1913,36,58,1486,1487,1544,2044,1546,1560,1561,1547,1897,1583,1585,1586,1587,1588,1590,1497,1562,1498,2232,2238] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0979062,.M 0xaf20c41,.M 0xcaf20c41,.A 3 [2239,2041,1531,2027,1593,2240,2105,2241,2242,2243,2065,1696,1634,2028,1543,2225,2228,2244,1472,36,58,1866,45,1486,1487,1544,1867,2044,1546,1547,1583,1585,1588,1556,1868,1590,1869,1872,1498,2232,2245,1796] [],.M 0x8af20dc1,.A 4 [2045,2046,1531,2047,2200,2026,2023,2084,1608,2202,2118,2039,2144,36,58,1486,1487,1544,1546,1547,1583,1585,1588,1556,2079,1498] [.M 0x7d0981062,.M 0x7d1020c41],.M 0x7d0f20c41,.M 0x7d0f20c41,.M 0x7d0f20c41,.A 3 [1549,1634,2246,2247,2248,2249,1554,2250,2251,2072,2065,1474,2252,2232,2253,2254,1680,2255,2256,1641,2153,1568,2257,2258,2259,1472,1780,1581,2260,2242,1573,2154,2261,36,58,3,1786,1485,1486,38,67,1487,1544,2201,2262,1545,2044,1546,1560,1561,1547,1583,1492,1584,1585,1586,1587,1588,1589,1590,1494,1495,1591,1496,1497,1562,1498,1500,1563,2263,2224] [.M 0x7d7043c83,.M 0x7d7043c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d70191e1,.M 0x7d70191e1,.M 0x7d50191e1,.M 0x7d70191e1,.M 0x7da41c020,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f20dc1,.A 3 [2059,1549,2264,15,2126,2265,2266,2227,2267,1472,2268,1780,2153,2269,1507,1470,2270,1590,2063,1913,1853,2056,2260,2028,1834,2271,2272,36,2184,1865,58,45,1486,1487,1544,2065,1867,2044,1546,1560,1561,1547,1897,1583,2057,1585,1586,1587,1588,1868,1869,1870,1871,1872,1497,1562,1498,1500,1563,2228,2232,2273] [.M 0x7d7043c83,.M 0x7d7043c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d70191e1,.M 0x7d70191e1,.M 0x7d70191e1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f20dc1,.M 0x7d0f20c41]
set_option maxHeartbeats 16000000 in
private theorem st57 : Vr2 10 (extend rw7 14 12042) 15 sc57 = true := by decide +kernel
private def sc58 : Cert := .A 4 [2001,1901,2274,1748,1579,2275,1493,1694,2101,2031,1543,1483,2276,2077,59,1842,1801,1608,2079,2277,2278,1525,2279,2095,2103,1931,36,1672,58,128,1665,1486,38,67,1487,1544,2105,2081,2084,1546,1560,1561,1547,2029,2039,1583,1585,1586,1587,1588,2030,1497,1562,1498,1499,1500,1563,2280] [.A 15 [1503,10,1504,1910,2281,2282,1913] [],.M 0x7d8e4bc83,.A 15 [1503,1504,1634,2281,2071,1795] [.M 0xa41c020],.M 0x7d8e4bc83,.A 15 [10,1503,2283,1504,2281,47,1788] [.M 0xa41c020],.A 4 [1616,2213,1617,1549,2047,2275,1834,1677,2284,2084,1913,1608,1664,1555,2118,1660,2277,36,58,1486,38,67,1487,1544,2081,1546,1560,1561,1547,2039,1583,1585,1586,1587,1588,2079,1498,1500,1563,2077,2279,2285,2216] [.M 0x7d8e4c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d9020dc1,.M 0x7d9020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 15 [1503,1504,1617,2069,1917,1918,2286] [],.A 4 [1628,1629,1617,2287,2087,1634,2275,2084,1819,2288,2118,1608,2277,2289,2081,1556,2279,2103,36,58,59,1486,10,38,67,1487,1544,2003,1546,1560,1561,1547,2039,1583,1585,1586,1587,1588,2079,1498,1500,1563,2077,2290,1923,1925] [.M 0x7d8e4c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d9020dc1,.M 0x7d9020dc1,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8e4bc83,.M 0x7d8e4bc83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0xaf20c41,.M 0xcaf20c41,.A 4 [1616,1549,1926,1927,1748,2275,2077,2109,1942,1555,2291,1626,1664,2292,15,1677,2180,1660,2279,1830,2293,2081,1568,1608,1834,2294,1512,36,58,45,1486,10,38,67,1487,2187,1544,1867,2084,1546,1560,1561,1547,2039,1583,2114,1585,1586,1587,1588,2079,1868,1869,1870,1871,1872,1498,1500,1563,2295,2111,2116,2296] [.M 0x7d8e4c083,.M 0x7d8e4c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d9020dc1,.M 0x7d9020dc1,.M 0x7d9020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f20dc1,.A 4 [1616,2144,1617,1549,2047,2275,1834,1677,1901,2081,1608,1664,2277,1694,2118,1660,2077,36,58,1665,1486,38,67,1487,1544,2084,1546,1560,1561,1547,2039,1583,1585,1586,1587,1588,2079,1498,1500,1563,2279] [.M 0x7d8e4c083,.M 0x7d8e4c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d9020dc1,.M 0x7d9020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [1628,1629,2297,2087,2275,148,2298,2299,2109,2108,1942,1819,2294,1626,15,2295,2300,2301,1555,1910,2081,2112,2077,2279,2302,93,2103,36,58,45,1486,10,38,67,1487,1791,2303,2187,1544,1867,2084,1546,1560,1561,1547,2039,1583,2114,1585,1586,1587,1588,1525,1608,2079,1868,1869,1870,1871,1872,1498,1500,1563,2304,2305,2306,2307] [.M 0x7d8e4c083,.M 0x7d8e4c083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d9020dc1,.M 0x7d9020dc1,.M 0x7d9020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f20dc1,.A 4 [1628,1629,2308,2087,148,2275,2084,2309,1665,2093,1626,1660,2277,2310,2081,1608,2279,2311,2091,1931,36,58,1486,38,67,1487,1544,1546,1560,1561,1547,2039,1583,1585,1586,1587,1588,2079,1498,1500,1563,2077,1642,1637] [.M 0x7d8e4c083,.M 0x7d8e4c083,.M 0x7d9020dc1,.M 0x7d9020dc1],.M 0x7d8f20dc1,.M 0x7d8f20dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st58 : Vr2 10 (extend rw7 14 11850) 15 sc58 = true := by decide +kernel
private def sc59 : Cert := .A 4 [2001,1901,128,2047,2029,1470,1928,2312,2313,1483,1608,2079,1525,1518,1478,2314,1909,36,1672,59,1626,1486,38,67,1487,1544,1546,1560,1561,1547,2039,2030,1556,2315,1497,1562,1498,1499,1500,1563,2316,2317] [.M 0x7da41b820,.M 0x7da41b820,.A 15 [1503,10,2283,1504,1911,2318,47] [],.M 0x7da41b820,.M 0x7da41b820,.M 0x7da41b820,.A 15 [10,2314,1504,2319,2320,2124] [],.A 3 [2124,1470,2125,2027,2321,2322,1533,2323,1543,2028,1897,2119,2324,1472,36,1486,1487,1544,1546,1560,1561,1547,1590,1497,1562,1498,1500,1563,2325,2326] [.M 0x7c304bc83,.M 0x7c3043c83,.M 0x7c3043c83],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41b820,.M 0x7da41b820,.A 4 [2327,1616,2328,148,2329,2314,2122,2330,2039,2049,59,1786,10,1544,1546,1560,1547,2079,1498,1500] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7da41b820,.A 3 [2124,2125,2331,2126,1533,2127,2044,2332,1473,2119,1780,2028,2314,2130,1580,2065,2333,2321,2131,36,58,1543,1486,1487,1544,1546,1560,1561,1547,1897,1583,1585,1586,1587,1588,1590,1497,1562,1498,1500,1563,2325,2323,2134] [.M 0x7d9043c83,.M 0x7d9043c83,.M 0x7d90191e1,.M 0x7d90191e1],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st59 : Vr2 10 (extend rw7 14 7754) 15 sc59 = true := by decide +kernel
private def sc60 : Cert := .A 4 [2334,2335,2001,2336,1853,2112,2337,2338,2339,2340,1748,1483,2184,2341,1830,2108,1780,2029,2052,2342,2220,1626,2186,2009,1525,2343,2344,2098,2345,36,1672,45,1486,38,67,1487,2303,1544,1867,1546,1560,1561,1547,2039,2177,2114,1556,1608,2079,1868,1869,1870,1871,1872,1497,1562,1498,1499,1500,1563,2346] [.M 0x7d0979062,.M 0x7d8e43c83,.A 15 [1503,1504,1634,2338,2071,1795] [.M 0xa41c020],.M 0x7d8e43c83,.A 15 [10,1503,2283,1504,2338,47,1788] [.M 0xa41c020],.A 4 [2213,1788,2335,2001,1853,1549,2112,2341,2052,2047,2345,1780,2039,2108,1556,2347,1472,1865,1861,1626,2339,36,45,1786,1486,38,67,1487,2186,2303,1544,1867,1546,1560,1561,1547,2114,1525,1608,2079,1868,1869,1870,1871,1872,1497,1562,1498,1500,1563,2348,2216] [.M 0x7d8e44083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d1020c41,.M 0x7d9020dc1,.M 0x7d7020dc1,.M 0x7d9020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8e43c83,.M 0x7d8e43c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0xaf20c41,.M 0xcaf20c41,.A 4 [1549,1634,2098,2349,2350,2009,2052,2345,1677,1779,2039,1573,2180,2351,1610,2352,2338,2353,2354,1853,1622,1780,2112,2355,2356,10,1851,1477,1915,2337,2357,2358,36,2184,45,1485,1486,38,67,1487,2186,2187,1544,1867,1545,1546,1560,1561,1547,2359,2360,2177,2114,1589,2079,1868,1869,1870,1871,1872,1494,1495,1591,1496,1497,1562,1498,1500,1563,2361] [.M 0x7d8e44083,.M 0x7d8e44083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d1020c41,.M 0x7d9020dc1,.M 0x7d9020dc1,.M 0x7d7020dc1,.M 0x7d9020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d8f20dc1,.A 4 [2144,2117,2335,1549,2362,2052,2112,2345,1597,1626,2177,2341,2337,1853,1554,1472,2184,2108,1677,2339,36,1830,2185,45,59,1486,38,67,1487,2186,2363,2303,1544,1867,1546,1560,1561,1547,2039,2114,2030,1608,2079,1868,1869,1870,1871,1872,1497,1562,1498,1500,1563,2348] [.M 0x7d8e44083,.M 0x7d8e44083,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d1020c41,.M 0x7d9020dc1,.M 0x7d7020dc1,.M 0x7d9020dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7d0f20c41,.M 0x7d8f20dc1,.M 0x7d6f20dc1,.M 0x7d8f20dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st60 : Vr2 10 (extend rw7 14 10058) 15 sc60 = true := by decide +kernel
private def sc61 : Cert := .A 4 [1470,1533,1992,2364,2201,1748,1694,2105,1931,2079,1493,2365,59,1608,1988,1994,1555,1483,1677,1598,1582,1554,1915,1990,1512,36,1672,58,1486,38,67,1487,2031,1544,2003,1801,1546,1560,1561,1547,2029,2039,1583,1585,1586,1587,1588,2030,1497,1562,1498,1499,1500,1563,1989] [.M 0x7da41b820,.M 0x7da41b820,.M 0x7da41b820,.M 0x7da41b820,.A 15 [1503,10,2283,1504,1998,47,1788] [.M 0xa41c020],.M 0x7da41b820,.M 0x7da41b820,.A 15 [10,1504,1472,2220,2366,2222,2124] [],.M 0x7da41b820,.A 3 [2124,2125,1901,1634,2126,2367,2368,2044,2369,2260,2028,2370,2371,2372,2065,2225,2373,2324,1472,36,58,59,1486,1487,1544,2003,1546,1560,1561,1547,1897,1583,1585,1586,1587,1588,1590,1497,1562,1498,1500,1563,2374,2375,2326] [.M 0x7ce418820,.M 0x7c304bc83,.M 0x7c3043c83,.M 0x7c3043c83,.M 0x7c3043c83,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0xaf20c41,.M 0x7da41b820,.M 0x7da41b820,.M 0x7da41b820,.A 4 [2327,2121,2046,2376,148,1915,1990,1780,10,1626,2081,1913,1677,1931,58,1487,1544,2065,2101,1546,1560,1547,2039,1583,1585,1586,1587,1588,2030,2079,1497,1498,1500,1563,2374] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7da41b820,.M 0x7d0f20c41,.M 0x7da41b820,.A 3 [2124,2125,2368,2126,2377,1901,1634,2227,2378,2225,1780,2379,2380,47,2270,2153,1590,2381,2382,1910,2241,2028,2063,2373,2383,1472,93,1913,2103,36,2185,58,45,1486,1487,1544,2065,1867,2044,1546,1560,1561,1547,1897,1583,2057,1585,1586,1587,1588,1868,1869,1870,1871,1872,1497,1562,1498,1500,1563,2384,2385,2374,2375,2369,2386] [.M 0x7ce418820,.M 0x7ce418820,.M 0x7d7043c83,.M 0x7d7043c83,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7d70191e1,.M 0x7d70191e1,.M 0x7d70191e1,.M 0x7ce418820,.M 0x7ce418820],.M 0x7d8f20dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st61 : Vr2 10 (extend rw7 14 3914) 15 sc61 = true := by decide +kernel
private def sc62 : Cert := .A 4 [1478,2136,1555,2047,2387,2388,1694,1931,2389,2390,1554,1608,1786,2031,2081,2391,1780,1582,1915,2138,36,58,1486,38,1487,1544,2003,2084,1546,1560,1547,2039,1583,1585,1586,1588,2079,1497,1498,1499,1500,2392,2393] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7da41b820,.M 0x7da41b820,.A 4 [2144,2117,148,2145,2047,2031,2394,1780,1626,2395,1555,2081,1608,1580,2084,1834,2138,36,58,1786,1486,1487,1544,2101,1688,1546,1560,1547,2039,1583,1585,1586,1588,2079,1497,1498,1500,2396] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st62 : Vr2 10 (extend rw7 14 3786) 15 sc62 = true := by decide +kernel
private def sc40 : Cert := .A 3 [1478,1470,2027,1554,1672,1543,148,1483,2028,59,2029,1897,2030,36,1786,1486,38,1487,2031,1544,1546,1560,1547,1589,1590,1497,1498,1499,1500] [sc41,sc42,sc43,sc44,sc45,sc46,sc47,sc48,sc49,sc50,sc51,sc52,sc53,sc54,sc55,.M 0xa41b820,sc56,sc57,.M 0x8a41b820,sc58,sc59,sc60,sc61,sc62]
set_option maxHeartbeats 16000000 in
private theorem st40 : Vr2 11 rw7 14 sc40 = true := by
  refine verify_ask_split (surv := [15880,9992,12040,7944,16136,3656,11848,7752,15944,10056,3912,12104,8008,3784,7880,10,15882,12042,7946,11850,7754,10058,3914,3786]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨st41,st42,st43,st44,st45,st46,st47,st48,st49,st50,st51,st52,st53,st54,st55,(by decide +kernel : Vr2 10 (extend rw7 14 10) 15 (.M 0xa41b820) = true),st56,st57,(by decide +kernel : Vr2 10 (extend rw7 14 7946) 15 (.M 0x8a41b820) = true),st58,st59,st60,st61,st62⟩
private def r2c1 : Cert := .A 2 [10,2026,1515,1472,1555] [sc40]
set_option maxHeartbeats 16000000 in
private theorem r2t1 : Vr2 12 rw6 13 r2c1 = true := by
  refine verify_ask_split (surv := [36]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  exact st40
private def rw8 : Rows := seedRowsMissed [0,0,5,5,5,5,5]
private def sc63 : Cert := .A 13 [10,2398,1694,1555,2399,2397,2400,93,2401,2402,2403,2404] [.M 0x7dc418820,.M 0x7cc868c80,.M 0x8a418820,.M 0x7cc868c80]
private theorem st63 : Vr2 11 (extend rw8 13 1800) 14 sc63 = true := by decide +kernel
private def sc64 : Cert := .A 13 [10,2405,47,2220,2397,2401,2406,2407] [.M 0x7cc868c80,.M 0x8a418820,.M 0x7cae20c41]
private theorem st64 : Vr2 11 (extend rw8 13 3848) 14 sc64 = true := by decide +kernel
private def sc65 : Cert := .A 13 [10,2397,47,2408] [.A 4 [1901,2409,23,2410,2411,91,2412,2413,36,1487,2414,2415,2416,2417,2418,2419,2420,2421] [.M 0x7dc418820,.M 0x7c2d43c83,.M 0x7c2d43c83,.A 1 [2422,2423,1910,2424,506,2425,2412,2426,2414,2419,10,2427] []],.M 0x8a418820,.M 0x7cae20c41]
private theorem st65 : Vr2 11 (extend rw8 13 7944) 14 sc65 = true := by decide +kernel
private def sc66 : Cert := .A 13 [10,2220,2428,2429,21,2430,2431,2401,2432,2433] [.M 0x7dc418820,.M 0x7cca71062,.M 0x7ce868c80]
private theorem st66 : Vr2 11 (extend rw8 13 840) 14 sc66 = true := by decide +kernel
private def sc67 : Cert := .A 13 [10,1555,2434,2435,257,2397,2436,2437,2438] [.A 13 [10,2439,2440,1555,2441,2437,2442] [],.M 0x8a418820,.M 0x7cae20c41]
private theorem st67 : Vr2 11 (extend rw8 13 1864) 14 sc67 = true := by decide +kernel
private def sc68 : Cert := .A 13 [10,1901,2397,2071,2401,2443] [.A 4 [1597,2444,1901,2445,2023,2446,2447,2448,2449,1819,2450,2451,2452,2453,36,58,10,38,67,1487,2414,2415,2454,2416,2455,2456,2457,2458,2459,2419,2460,2461,2462,2463,2464] [.M 0x7dc418820,.M 0x7dc418820,.M 0x7dc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7d8d43c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x8a418820,.M 0x7cae20c41]
private theorem st68 : Vr2 11 (extend rw8 13 3912) 14 sc68 = true := by decide +kernel
private def sc69 : Cert := .A 4 [1597,10,59,2465,1555,36,1910,38,67,1487,2466,2467] [.M 0x7c2d43883,.M 0x7c2d43883,.M 0x7c2d43883,.M 0x7c2d43883,.M 0x7c2d43883,.M 0x7c2d43883,.M 0x7c2d43883,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 14 [2397,2468,2123,10,148,2469,2470] [.M 0x8a418820],.A 4 [1597,2471,2472,2473,59,36,91,10,38,67,1487,2467] [.M 0x7cc418820,.M 0x7cc418820,.A 15 [2397,10,2471,2474,2475,2468] [],.A 12 [2476,2477,2478,2479,2480,58,148,89,1487] [.M 0x7ce418820,.M 0x7ce418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 14 [2397,2468,2481,2482,148] [],.A 4 [1597,1901,2483,1913,2023,59,2484,2485,36,58,38,67,1487,2466,2467] [.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 15 [2397,2468,2483,2486,10,1901,2487] [],.A 15 [2397,2483,2468,2488,10,2487] [],.A 12 [2476,2477,2212,2479,2480,58,148,89,1487] [.M 0x7ce418820,.M 0x7ce418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce418820,.M 0x7ce418820],.A 15 [2397,2468,2489,2490,148] [],.A 15 [2397,2483,2468,148,2491,2492] [],.A 4 [2479,2477,148,1819,257,10,15,36,58,45,38,2467] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 4 [2479,2493,2477,148,1694,2142,36,58,1910,38,2467] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st69 : Vr2 11 (extend rw8 13 8008) 14 sc69 = true := by decide +kernel
private def sc70 : Cert := .A 13 [10,1555,267,2494] [.M 0x7cae20c41]
private theorem st70 : Vr2 11 (extend rw8 13 1992) 14 sc70 = true := by decide +kernel
private def sc71 : Cert := .A 4 [1597,148,2023,10,59,1694,89,36,58,38,1487,2495,2496] [.M 0x7c2d43883,.M 0x7c2d43883,.M 0x7c2d43883,.M 0x7c2d43883,.M 0x7c2d43883,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 14 [2397,10,2497,2486,2498,1555,2499] [],.M 0x7d8d43883,.A 4 [1597,148,2023,10,59,1694,89,36,58,38,1487,2495,2496] [.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7c2d43c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 15 [2397,10,2497,2486,2500,1555,2501] [],.M 0x7d8d43c83,.A 4 [2476,2502,1901,15,36,58,10,2496] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st71 : Vr2 11 (extend rw8 13 4040) 14 sc71 = true := by decide +kernel
private def sc72 : Cert := .A 13 [10,2405,2397,2503,2220,2504] [.M 0x8a418820]
private theorem st72 : Vr2 11 (extend rw8 13 3850) 14 sc72 = true := by decide +kernel
private def sc73 : Cert := .A 3 [1901,1597,91,59,2397,36,1910,38,1487] [.A 14 [10,2398,2505,1861,2506,2397,2507,93,1555,2508,2509] [],.A 14 [10,2405,47,2505,2397,2220,1513,2037] [],.A 14 [10,2397,47,2510,2511,2507] [.M 0x7caf20c41],.A 14 [10,2512,2220,2513,2514,2430,43,2515,2516,2517] [.M 0x7ce870c80],.A 14 [10,1555,2397,2518,2339,2220,2513,2519] [.M 0x8a418820,.M 0x7caf20c41],.A 14 [10,2397,1901,2071,2513,2520] [.M 0x8a418820,.M 0x7caf20c41],.A 4 [1597,2513,2517,10,2465,59,36,1910,38,67,1487,1684] [.M 0x7cc418820,.M 0x7cc418820,.A 15 [2397,2513,10,2474,2521,2522] [],.A 12 [2523,2524,2525,89,47,58,148,1487] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.A 14 [10,2526,1555,2527] [.M 0x7caf20c41],.A 4 [1597,10,1819,89,1555,59,47,36,58,91,38,1487,2528,2529] [.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7c2e43c83,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.A 15 [2397,10,2530,2486,2531,1555,2501] [],.M 0x7d8e43c83,.A 4 [2523,10,1910,89,47,36,58,2220,91,1487,2529] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7ca41b820,.A 14 [10,2397,2142,2532,2220,2533,2534] [],.A 3 [2507,2511,2535,2397,36,91,1487] [.A 15 [10,2536,2537,1555,2401] [],.A 1 [2538,2539,2507,47,36,58,1910,10,2401] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7ca41bc20,.M 0x7ca41bc20,.A 4 [2538,10,744,1555,2023,36,45,1487] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]],.A 14 [10,2397,2344,1901,2540,2346] [.M 0x8a418820],.A 4 [1597,2513,10,2365,1819,2484,1555,36,58,91,59,38,67,1487,2541] [.M 0x7d8e43c83,.M 0x7d8e43c83,.A 15 [2397,2542,10,2543,2544,1998] [],.M 0x7d8e43c83,.A 12 [2524,2523,2542,2545,2480,58,1901,89,1487] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20dc1,.M 0x7d8f20dc1,.A 1 [2524,2523,2543,15,47,36,58,45] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7d8f20dc1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7ca41b820,.A 4 [2220,10,1597,744,2546,59,2023,1853,36,45,38,1487,2547] [.M 0x7d8e43c83,.M 0x7d6e43c83,.M 0x7d8e43c83,.A 15 [2397,10,47,2548,2549,2211] [.M 0x7ca41c020],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20dc1,.M 0x7d8f20dc1,.A 4 [2523,10,744,1555,2023,36,45,1487] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]]
set_option maxHeartbeats 16000000 in
private theorem st73 : Vr2 11 (extend rw8 13 7946) 14 sc73 = true := by decide +kernel
private def sc74 : Cert := .A 13 [10,2550,2397,1901,2551,2552] [.M 0x8a418820]
private theorem st74 : Vr2 11 (extend rw8 13 1866) 14 sc74 = true := by decide +kernel
private def sc75 : Cert := .A 4 [1597,1901,1913,2023,10,59,2484,2553,2142,36,58,38,67,1487] [.A 14 [2397,2554,1779,2430,2555,2556,1861,2205,1680,2557,2543,2401,2558] [.M 0x7ce871062,.M 0x7cc871062],.M 0x7d8d43883,.A 14 [2397,2554,2220,2559,1901,10,2560,1861,2561,2562] [.M 0x8a418820,.M 0x7ca41bc20],.M 0x7d8d43883,.A 14 [2397,2554,257,10,47,2563,2543] [.M 0x8a418820,.M 0x7ca41bc20],.M 0x7d8d43883,.M 0x7d8d43883,.A 14 [2397,2554,148,2564,2565,2401] [.M 0x7ca41bc20],.M 0x7d8d43883,.A 3 [1597,1901,1913,2152,2397,59,2566,2553,2142,36,58,38,67,1487,2567,2568] [.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7c2f43883,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.A 15 [10,2554,2569,2486,2397,1901,2570] [],.A 15 [10,2554,2569,2571,2397,2570] [],.A 12 [2572,2573,2574,2575,2480,58,1901,89,1487] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.A 15 [10,2569,2576,2577,1901] [],.A 15 [10,2554,2569,1901,2578,2579] [],.A 3 [2580,2573,1901,1910,257,2397,15,36,58,45,67,2568] [.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820],.A 3 [2580,2581,2573,1901,47,2582,36,58,1910,67,2568] [.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cae20c41,.A 14 [2397,2554,2559,10,148,2583,2584] [.M 0x8a418820],.M 0x7d8e20da1,.A 4 [1597,2473,2023,1555,10,2585,59,89,1913,36,58,38,67,1487,2553] [.M 0x7d8d43c83,.M 0x7d8d43c83,.A 15 [2397,10,2473,2220,2586,2554] [],.M 0x7d8d43c83,.A 12 [2477,2476,2587,89,47,58,1901,1487] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20da1,.M 0x7d8f20da1,.A 1 [2477,2476,2475,15,47,36,58,45] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7d8f20da1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cae20da1,.M 0x7d8e20da1,.A 3 [1597,148,1913,2152,2554,2588,59,47,2589,2566,2220,2590,36,1830,58,45,38,67,1487,2553] [.A 8 [2572,2573,2591,2592,2593,2594,2595,2596,2597,36,45,1487,2598,2599,2600,2601] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7d6f43883,.A 8 [2572,2573,2602,2598,2599,2603,2604,2605,2593,2606,2607,36,58,45,1485,1487,2608,2609] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820],.A 15 [10,2554,1779,2610,2611,47,2397,2602,2612] [.M 0x7dac7c080],.M 0x7d6f43883,.M 0x7d6f43883,.A 15 [10,2554,1555,2613,2614,2142,1901,47,2615] [],.A 15 [10,2554,2613,257,2397,2616,47] [.M 0x7dac7c080],.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7d6f43883,.M 0x7d6f43883,.M 0x7d6f43883,.A 15 [10,2613,2617,1901,2071,2401] [.M 0x7dac7c080],.M 0x7d6f43883,.M 0x7d6f43883,.A 15 [10,2554,2613,1901,2618,257] [.M 0x7cb020c41],.A 3 [2573,2619,1901,2152,47,2620,2621,1910,36,58,45,67,1487] [.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ca41bc20,.A 15 [10,2554,2613,2205,2397,1901,2616] [],.M 0x7d6f191c1,.A 15 [10,2554,2613,2571,2397,2616] [],.A 1 [2572,2573,2622,15,47,36,58,45] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7caf191c1,.M 0x7d6f191c1,.M 0x7caf191c1,.A 3 [2573,1901,2152,2397,47,2620,1641,2623,2624,1830,2589,248,36,2486,58,45,59,1485,67,1487,2625,2553,2626] [.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7d6f191c1,.M 0x7d6f191c1,.A 3 [2573,2581,1901,2152,47,2620,2589,2397,36,58,45,67,1487,2553] [.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820,.M 0x7ce418820],.M 0x7d8e20da1,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
set_option maxHeartbeats 16000000 in
private theorem st75 : Vr2 11 (extend rw8 13 3914) 14 sc75 = true := by decide +kernel
private def sc76 : Cert := .A 4 [2220,148,1830,744,10,2023,2627,59,2628,36,45,1470,38,1487] [.M 0x7d8d43883,.M 0x7d6d43883,.M 0x7d8d43883,.A 14 [2397,10,47,2629,2630,1513] [.M 0x7ca41bc20],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cae20c41,.M 0x7cae20da1,.M 0x7d8e20da1,.A 4 [2220,148,1830,744,10,2023,2627,59,2628,36,45,1470,38,1487] [.M 0x7d8d43c83,.M 0x7d6d43c83,.M 0x7d8d43c83,.A 15 [2397,10,47,2629,2631,2211] [.M 0x7ca41c020],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7caf20c41,.M 0x7caf20da1,.M 0x7d8f20da1,.A 4 [2476,10,744,1555,2023,36,45,1487] [.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820],.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820,.M 0x7cc418820]
private theorem st76 : Vr2 11 (extend rw8 13 1994) 14 sc76 = true := by decide +kernel
private def r2c2 : Cert := .A 3 [1901,1597,91,59,2397,36,1910,38,1487] [sc63,sc64,sc65,sc66,sc67,sc68,sc69,sc70,sc71,.M 0x7ca41b420,sc72,sc73,sc74,sc75,.M 0x7ca41b420,sc76]
set_option maxHeartbeats 16000000 in
private theorem r2t2 : Vr2 12 rw8 13 r2c2 = true := by
  refine verify_ask_split (surv := [1800,3848,7944,840,1864,3912,8008,1992,4040,10,3850,7946,1866,3914,970,1994]) (by decide +kernel) (by decide +kernel) ?_
  simp only [covered, Bool.and_eq_true]
  refine ⟨st63,st64,st65,st66,st67,st68,st69,st70,st71,(by decide +kernel : Vr2 11 (extend rw8 13 10) 14 (.M 0x7ca41b420) = true),st72,st73,st74,st75,(by decide +kernel : Vr2 11 (extend rw8 13 970) 14 (.M 0x7ca41b420) = true),st76⟩
private def roundCerts2 : List (List ℕ × Cert) := [
  ([0,0,1,4,5,5,5], r2c0),
  ([0,0,1,5,5,5,5], r2c1),
  ([0,0,5,5,5,5,5], r2c2)
]
private theorem round2_ok : checkRound fTab liveSeeds 2 roundCerts2 = true := by
  unfold checkRound; rw [Bool.and_eq_true]; refine ⟨by decide +kernel, ?_⟩
  simp only [roundCerts2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨r2t0, r2t1, r2t2⟩


private theorem solve_target : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro V _ _ G _ hdeg ht htf hsc
  have hcan : ∀ s ∈ liveSeeds 0, s.length = 7 ∧ canon6 s = s ∧ ∀ m ∈ s, m < 32 := by decide +kernel
  have r0 : RoundInv G (liveSeeds 0) := roundInv_of_seedClause htf hcan hsc
  have r1 := round_step hdeg htf ht round0_ok r0
  have r2 := round_step hdeg htf ht round1_ok r1
  have r3 := round_step hdeg htf ht round2_ok r2
  exact seedClause_of_roundInv htf r3

end

end OMA

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact OMA.solve_target
