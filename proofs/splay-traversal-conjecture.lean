import OMAStatements.S_splay_traversal_conjecture
import Mathlib

/-
Adapted from https://github.com/cslib-community/cslib-frontier
(CslibFrontier.DataStructure.SplayTree.PatternLinear and dependencies).
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Copyright (c) 2026 Anthropic, PBC, Erik Demaine, Renfei Zhou. All rights reserved.
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Copyright (c) 2026 Karn Seth. All rights reserved.
Licensed under Apache 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for a single Mathlib file, with the preorder argument specialized to OMA.
-/

-- CslibFrontier.DataStructure.OrderedSet.Basic
section
namespace Cslib.DataStructure.OrderedSet
variable {α : Type*} [LinearOrder α]
def LeastResult (s : Finset α) : Option α → Prop
  | none => s = ∅
  | some a => a ∈ s ∧ ∀ b ∈ s, a ≤ b
def least (s : Finset α) : Option α :=
  if h : s.Nonempty then some (s.min' h) else none
theorem least_spec (s : Finset α) : LeastResult s (least s) := by
  unfold least
  split_ifs with h
  · exact ⟨Finset.min'_mem s h, fun b hb => Finset.min'_le s b hb⟩
  · exact Finset.not_nonempty_iff_eq_empty.mp h
theorem LeastResult.eq_least {s : Finset α} {a : Option α} (h : LeastResult s a) :
    a = least s := by
  cases a with
  | none => exact h.symm ▸ rfl
  | some a =>
    rw [least, dif_pos ⟨a, h.1⟩]
    exact congrArg some
      (le_antisymm (h.2 _ (Finset.min'_mem s ⟨a, h.1⟩)) (Finset.min'_le s a h.1))
theorem least_eq_iff {s : Finset α} {a : Option α} : least s = a ↔ LeastResult s a :=
  ⟨fun h => h ▸ least_spec s, fun h => h.eq_least.symm⟩
@[simp] theorem least_eq_min (s : Finset α) : (least s : WithTop α) = s.min := by
  unfold least
  split_ifs with h
  · exact Finset.coe_min' h
  · exact (Finset.min_eq_top.mpr (Finset.not_nonempty_iff_eq_empty.mp h)).symm
def GreatestResult (s : Finset α) : Option α → Prop
  | none => s = ∅
  | some a => a ∈ s ∧ ∀ b ∈ s, b ≤ a
def greatest (s : Finset α) : Option α :=
  if h : s.Nonempty then some (s.max' h) else none
theorem greatest_spec (s : Finset α) : GreatestResult s (greatest s) := by
  unfold greatest
  split_ifs with h
  · exact ⟨Finset.max'_mem s h, fun b hb => Finset.le_max' s b hb⟩
  · exact Finset.not_nonempty_iff_eq_empty.mp h
theorem GreatestResult.eq_greatest {s : Finset α} {a : Option α} (h : GreatestResult s a) :
    a = greatest s := by
  cases a with
  | none => exact h.symm ▸ rfl
  | some a =>
    rw [greatest, dif_pos ⟨a, h.1⟩]
    exact congrArg some
      (le_antisymm (Finset.le_max' s a h.1) (h.2 _ (Finset.max'_mem s ⟨a, h.1⟩)))
theorem greatest_eq_iff {s : Finset α} {a : Option α} : greatest s = a ↔ GreatestResult s a :=
  ⟨fun h => h ▸ greatest_spec s, fun h => h.eq_greatest.symm⟩
@[simp] theorem greatest_eq_max (s : Finset α) : (greatest s : WithBot α) = s.max := by
  unfold greatest
  split_ifs with h
  · exact Finset.coe_max' h
  · exact (Finset.max_eq_bot.mpr (Finset.not_nonempty_iff_eq_empty.mp h)).symm
def predecessor (s : Finset α) (x : α) : Option α :=
  greatest (s.filter (· < x))
theorem predecessor_eq_none_iff {s : Finset α} {x : α} :
    predecessor s x = none ↔ ∀ b ∈ s, x ≤ b := by
  simp only [predecessor, greatest_eq_iff, GreatestResult, Finset.filter_eq_empty_iff, not_lt]
theorem predecessor_eq_some_iff {s : Finset α} {x a : α} :
    predecessor s x = some a ↔ a ∈ s ∧ a < x ∧ ∀ b ∈ s, b < x → b ≤ a := by
  simp only [predecessor, greatest_eq_iff, GreatestResult, Finset.mem_filter, and_imp, and_assoc]
def successor (s : Finset α) (x : α) : Option α :=
  least (s.filter (x < ·))
theorem successor_eq_none_iff {s : Finset α} {x : α} :
    successor s x = none ↔ ∀ b ∈ s, b ≤ x := by
  simp only [successor, least_eq_iff, LeastResult, Finset.filter_eq_empty_iff, not_lt]
theorem successor_eq_some_iff {s : Finset α} {x a : α} :
    successor s x = some a ↔ a ∈ s ∧ x < a ∧ ∀ b ∈ s, x < b → a ≤ b := by
  simp only [successor, least_eq_iff, LeastResult, Finset.mem_filter, and_imp, and_assoc]
end Cslib.DataStructure.OrderedSet
end

-- CslibFrontier.DataStructure.SearchTree.Basic
section
namespace Cslib.DataStructure.SearchTree
open Cslib.DataStructure.OrderedSet
variable {α : Type*} [LinearOrder α]
def elements : BinaryTree α → Finset α
  | .nil => ∅
  | .node a l r => insert a (elements l ∪ elements r)
def Ordered : BinaryTree α → Prop
  | .nil => True
  | .node a l r => Ordered l ∧ Ordered r ∧
      (∀ x ∈ elements l, x < a) ∧ (∀ x ∈ elements r, a < x)
def contains (x : α) : BinaryTree α → Bool
  | .nil => false
  | .node a l r => if x < a then contains x l else if a < x then contains x r else true
def insert (x : α) : BinaryTree α → BinaryTree α
  | .nil => .node x .nil .nil
  | .node a l r =>
      if x < a then .node a (insert x l) r
      else if a < x then .node a l (insert x r) else .node a l r
def minimum : BinaryTree α → Option α
  | .nil => none
  | .node a l _ => (minimum l).or (some a)
def successor (x : α) : BinaryTree α → Option α
  | .nil => none
  | .node a l r => if x < a then (successor x l).or (some a) else successor x r
@[simp] theorem mem_elements_node {x a : α} {l r : BinaryTree α} :
    x ∈ elements (.node a l r) ↔ x = a ∨ x ∈ elements l ∨ x ∈ elements r := by
  simp [elements]
theorem Ordered.disjoint_elements {a : α} {l r : BinaryTree α} (h : Ordered (.node a l r)) :
    Disjoint (elements l) (elements r) :=
  Finset.disjoint_left.mpr fun x hxl hxr => lt_asymm (h.2.2.1 x hxl) (h.2.2.2 x hxr)
theorem Ordered.notMem_elements_union {a : α} {l r : BinaryTree α} (h : Ordered (.node a l r)) :
    a ∉ elements l ∪ elements r := fun ha =>
  (Finset.mem_union.mp ha).elim (fun hl => lt_irrefl a (h.2.2.1 a hl))
    fun hr => lt_irrefl a (h.2.2.2 a hr)
private theorem mem_node_iff_left {a x : α} {l r : BinaryTree α} (ht : Ordered (.node a l r))
    (hx : x < a) : x ∈ elements (.node a l r) ↔ x ∈ elements l := by
  rw [mem_elements_node]
  exact ⟨fun h => h.elim (fun h => (ne_of_lt hx h).elim)
    (·.resolve_right fun h => lt_asymm hx (ht.2.2.2 x h)), fun h => Or.inr (Or.inl h)⟩
private theorem mem_node_iff_right {a x : α} {l r : BinaryTree α} (ht : Ordered (.node a l r))
    (hx : a < x) : x ∈ elements (.node a l r) ↔ x ∈ elements r := by
  rw [mem_elements_node]
  exact ⟨fun h => h.elim (fun h => (ne_of_gt hx h).elim)
    (·.resolve_left fun h => lt_asymm hx (ht.2.2.1 x h)), fun h => Or.inr (Or.inr h)⟩
theorem contains_eq_true {t : BinaryTree α} (ht : Ordered t) (x : α) :
    contains x t = true ↔ x ∈ elements t := by
  fun_induction contains x t with
  | case1 => simp [elements]
  | case2 a l r hx il => rw [il ht.1, mem_node_iff_left ht hx]
  | case3 a l r _ ha ir => rw [ir ht.2.1, mem_node_iff_right ht ha]
  | case4 a l r hx ha => simp [le_antisymm (le_of_not_gt ha) (le_of_not_gt hx)]
theorem elements_insert (x : α) (t : BinaryTree α) :
    elements (insert x t) = Insert.insert x (elements t) := by
  fun_induction insert x t with
  | case1 => simp [elements]
  | case2 _ _ _ _ ih | case3 _ _ _ _ _ ih =>
    ext y
    simp [elements, ih, or_left_comm]
  | case4 a l r hx ha => simp [elements, le_antisymm (le_of_not_gt ha) (le_of_not_gt hx)]
theorem ordered_insert {t : BinaryTree α} (ht : Ordered t) (x : α) :
    Ordered (insert x t) := by
  induction t with
  | nil => simp [insert, Ordered, elements]
  | node a l r il ir =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    simp only [insert]
    split <;> rename_i hx
    · refine ⟨il hl, hr, fun y hy => ?_, har⟩
      rw [elements_insert, Finset.mem_insert] at hy
      exact hy.elim (· ▸ hx) (hla y)
    · split <;> rename_i ha
      · refine ⟨hl, ir hr, hla, fun y hy => ?_⟩
        rw [elements_insert, Finset.mem_insert] at hy
        exact hy.elim (· ▸ ha) (har y)
      · exact ⟨hl, hr, hla, har⟩
theorem insert_eq_self {t : BinaryTree α} (ht : Ordered t) {x : α}
    (hx : x ∈ elements t) : insert x t = t := by
  fun_induction insert x t with
  | case1 => simp [elements] at hx
  | case2 a l r hxa il => rw [il ht.1 ((mem_node_iff_left ht hxa).mp hx)]
  | case3 a l r _ hax ir => rw [ir ht.2.1 ((mem_node_iff_right ht hax).mp hx)]
  | case4 => rfl
theorem card_elements {t : BinaryTree α} (ht : Ordered t) :
    (elements t).card = t.numNodes := by
  induction t with
  | nil => rfl
  | node a l r il ir =>
    simp only [elements, Finset.card_insert_of_notMem ht.notMem_elements_union,
      Finset.card_union_of_disjoint ht.disjoint_elements, il ht.1, ir ht.2.1, BinaryTree.numNodes]
theorem minimum_spec {t : BinaryTree α} (ht : Ordered t) :
    LeastResult (elements t) (minimum t) := by
  induction t with
  | nil => rfl
  | node a l r il _ =>
    obtain ⟨hl, _, hla, har⟩ := ht
    have ih := il hl
    cases he : minimum l with
    | none =>
      simp only [he, LeastResult] at ih
      simp only [minimum, he, Option.or, LeastResult]
      refine ⟨by simp, ?_⟩
      intro b hb
      rcases mem_elements_node.mp hb with rfl | hb | hb
      · exact le_rfl
      · simp [ih] at hb
      · exact (har b hb).le
    | some b =>
      simp only [he, LeastResult] at ih
      simp only [minimum, he, Option.or, LeastResult]
      refine ⟨by simp [ih.1], ?_⟩
      intro c hc
      rcases mem_elements_node.mp hc with rfl | hc | hc
      · exact (hla b ih.1).le
      · exact ih.2 c hc
      · exact (lt_trans (hla b ih.1) (har c hc)).le
theorem successor_spec {t : BinaryTree α} (ht : Ordered t) (x : α) :
    successor x t = OrderedSet.successor (elements t) x := by
  induction t with
  | nil => exact (OrderedSet.successor_eq_none_iff.mpr (by simp [elements])).symm
  | node a l r il ir =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    simp only [successor]
    split <;> rename_i hx
    · have ih := il hl
      cases he : successor x l with
      | none =>
        rw [he] at ih
        have hnone := OrderedSet.successor_eq_none_iff.mp ih.symm
        simp only [Option.or]
        refine (OrderedSet.successor_eq_some_iff.mpr ⟨by simp, hx, ?_⟩).symm
        intro b hb hxb
        rcases mem_elements_node.mp hb with rfl | hb | hb
        · exact le_rfl
        · exact absurd hxb (not_lt_of_ge (hnone b hb))
        · exact (har b hb).le
      | some b =>
        rw [he] at ih
        obtain ⟨hbl, hxb, hmin⟩ := OrderedSet.successor_eq_some_iff.mp ih.symm
        simp only [Option.or]
        refine (OrderedSet.successor_eq_some_iff.mpr ⟨by simp [hbl], hxb, ?_⟩).symm
        intro c hc hxc
        rcases mem_elements_node.mp hc with rfl | hc | hc
        · exact (hla b hbl).le
        · exact hmin c hc hxc
        · exact (lt_trans (hla b hbl) (har c hc)).le
    · rw [ir hr]
      cases hsr : OrderedSet.successor (elements r) x with
      | none =>
        have hnone := OrderedSet.successor_eq_none_iff.mp hsr
        refine (OrderedSet.successor_eq_none_iff.mpr fun b hb => ?_).symm
        rcases mem_elements_node.mp hb with rfl | hb | hb
        · exact not_lt.mp hx
        · exact (hla b hb).le.trans (not_lt.mp hx)
        · exact hnone b hb
      | some b =>
        obtain ⟨hbr, hxb, hmin⟩ := OrderedSet.successor_eq_some_iff.mp hsr
        refine (OrderedSet.successor_eq_some_iff.mpr ⟨by simp [hbr], hxb, fun c hc hxc => ?_⟩).symm
        have hcr : c ∈ elements r :=
          (mem_node_iff_right ⟨hl, hr, hla, har⟩ ((not_lt.mp hx).trans_lt hxc)).mp hc
        exact hmin c hcr hxc
end Cslib.DataStructure.SearchTree
end

-- CslibFrontier.DataStructure.SearchTree.Cost
section
namespace Cslib.DataStructure.SearchTree
variable {α : Type*} [LinearOrder α]
def searchVisits (x : α) : BinaryTree α → Nat
  | .nil => 0
  | .node a l r => 1 + if x < a then searchVisits x l else if a < x then searchVisits x r else 0
def minimumVisits : BinaryTree α → Nat
  | .nil => 0
  | .node _ l _ => 1 + minimumVisits l
def successorVisits (x : α) : BinaryTree α → Nat
  | .nil => 0
  | .node a l r => 1 + if x < a then successorVisits x l else successorVisits x r
theorem searchVisits_le_height (x : α) (t : BinaryTree α) :
    searchVisits x t ≤ t.height := by
  induction t with
  | nil => rfl
  | node a l r il ir =>
    simp only [searchVisits, BinaryTree.height]
    split
    · omega
    · split <;> omega
omit [LinearOrder α] in
theorem minimumVisits_le_height (t : BinaryTree α) : minimumVisits t ≤ t.height := by
  induction t with
  | nil => rfl
  | node a l r il _ =>
    simp only [minimumVisits, BinaryTree.height]
    omega
theorem successorVisits_le_height (x : α) (t : BinaryTree α) :
    successorVisits x t ≤ t.height := by
  induction t with
  | nil => rfl
  | node a l r il ir =>
    simp only [successorVisits, BinaryTree.height]
    split <;> omega
theorem height_insert_le (x : α) (t : BinaryTree α) :
    (insert x t).height ≤ t.height + 1 := by
  fun_induction insert x t <;> simp only [BinaryTree.height] <;> omega
end Cslib.DataStructure.SearchTree
end

-- CslibFrontier.DataStructure.SplayTree.Basic
section
namespace Cslib.DataStructure.SplayTree
open Cslib.DataStructure.OrderedSet
open Cslib.DataStructure.SearchTree (elements Ordered mem_elements_node
  searchVisits minimumVisits)
section Shape
variable {α β : Type*}
def rootKey : BinaryTree α → Option α
  | .nil => none
  | .node a _ _ => some a
@[simp] theorem rootKey_nil : rootKey (.nil : BinaryTree α) = none := rfl
@[simp] theorem rootKey_node (a : α) (l r : BinaryTree α) :
    rootKey (.node a l r) = some a := rfl
structure SplayResult (α : Type*) where
  tree : BinaryTree α
  rotations : ℕ
  deriving DecidableEq, Repr
def splayCost (res : SplayResult α) : ℕ :=
  max res.rotations 1
theorem rotations_le_splayCost (res : SplayResult α) : res.rotations ≤ splayCost res :=
  le_max_left _ _
theorem one_le_splayCost (res : SplayResult α) : 1 ≤ splayCost res :=
  le_max_right _ _
structure SplitResult (α : Type*) where
  left : BinaryTree α
  right : BinaryTree α
  rotations : ℕ
  deriving DecidableEq, Repr
structure QueryResult (α : Type*) (β : Type*) where
  answer : β
  tree : BinaryTree α
  rotations : ℕ
  deriving DecidableEq, Repr
inductive Frame (α : Type*) : Type _
  | left (key : α) (rightSub : BinaryTree α)
  | right (leftSub : BinaryTree α) (key : α)
  deriving DecidableEq, Repr
def plug (t : BinaryTree α) : List (Frame α) → BinaryTree α
  | [] => t
  | .left p r :: ctx => plug (.node p t r) ctx
  | .right l p :: ctx => plug (.node p l t) ctx
@[simp] theorem plug_nil (t : BinaryTree α) : plug t [] = t := rfl
@[simp] theorem plug_left (t : BinaryTree α) (p : α) (r : BinaryTree α) (ctx : List (Frame α)) :
    plug t (.left p r :: ctx) = plug (.node p t r) ctx := rfl
@[simp] theorem plug_right (t : BinaryTree α) (l : BinaryTree α) (p : α) (ctx : List (Frame α)) :
    plug t (.right l p :: ctx) = plug (.node p l t) ctx := rfl
@[simp] theorem plug_append (t : BinaryTree α) (ctx₁ ctx₂ : List (Frame α)) :
    plug t (ctx₁ ++ ctx₂) = plug (plug t ctx₁) ctx₂ := by
  fun_induction plug t ctx₁ <;> simp_all
theorem plug_ne_nil_of_ne_nil {t : BinaryTree α} (ht : t ≠ .nil) (ctx : List (Frame α)) :
    plug t ctx ≠ .nil := by
  fun_induction plug t ctx <;> simp_all
structure Focus (α : Type*) where
  key : α
  leftSub : BinaryTree α
  rightSub : BinaryTree α
  ctx : List (Frame α)
  deriving DecidableEq, Repr
def Focus.sub (f : Focus α) : BinaryTree α :=
  .node f.key f.leftSub f.rightSub
def Focus.toTree (f : Focus α) : BinaryTree α :=
  plug f.sub f.ctx
def splayUp (x : α) (l r : BinaryTree α) : List (Frame α) → SplayResult α
  | [] => ⟨.node x l r, 0⟩
  | [.left p c] => ⟨.node x l (.node p r c), 1⟩
  | [.right c p] => ⟨.node x (.node p c l) r, 1⟩
  | .left p c :: .left g d :: ctx =>
      let res := splayUp x l (.node p r (.node g c d)) ctx
      ⟨res.tree, res.rotations + 2⟩
  | .right c p :: .right d g :: ctx =>
      let res := splayUp x (.node p (.node g d c) l) r ctx
      ⟨res.tree, res.rotations + 2⟩
  | .right a p :: .left g d :: ctx =>
      let res := splayUp x (.node p a l) (.node g r d) ctx
      ⟨res.tree, res.rotations + 2⟩
  | .left p c :: .right d g :: ctx =>
      let res := splayUp x (.node g d l) (.node p r c) ctx
      ⟨res.tree, res.rotations + 2⟩
@[simp] theorem rotations_splayUp (x : α) (l r : BinaryTree α) (ctx : List (Frame α)) :
    (splayUp x l r ctx).rotations = ctx.length := by
  fun_induction splayUp x l r ctx <;> simp_all +zetaDelta
theorem exists_node_splayUp (x : α) (l r : BinaryTree α) (ctx : List (Frame α)) :
    ∃ l' r', (splayUp x l r ctx).tree = .node x l' r' := by
  fun_induction splayUp x l r ctx with
  | case1 | case2 | case3 => exact ⟨_, _, rfl⟩
  | case4 | case5 | case6 | case7 => assumption
@[simp] theorem rootKey_splayUp (x : α) (l r : BinaryTree α) (ctx : List (Frame α)) :
    rootKey (splayUp x l r ctx).tree = some x := by
  obtain ⟨l', r', h⟩ := exists_node_splayUp x l r ctx
  simp [h]
theorem tree_splayUp_ne_nil (x : α) (l r : BinaryTree α) (ctx : List (Frame α)) :
    (splayUp x l r ctx).tree ≠ .nil := by
  obtain ⟨l', r', h⟩ := exists_node_splayUp x l r ctx
  simp [h]
def focusMin : BinaryTree α → List (Frame α) → Option (Focus α)
  | .nil, _ => none
  | .node a l r, ctx => (focusMin l (.left a r :: ctx)).or (some ⟨a, l, r, ctx⟩)
def focusMax : BinaryTree α → List (Frame α) → Option (Focus α)
  | .nil, _ => none
  | .node a l r, ctx => (focusMax r (.right l a :: ctx)).or (some ⟨a, l, r, ctx⟩)
@[simp] theorem focusMin_eq_none_iff (t : BinaryTree α) (ctx : List (Frame α)) :
    focusMin t ctx = none ↔ t = .nil := by
  cases t <;> simp [focusMin]
@[simp] theorem focusMax_eq_none_iff (t : BinaryTree α) (ctx : List (Frame α)) :
    focusMax t ctx = none ↔ t = .nil := by
  cases t <;> simp [focusMax]
theorem focusMin_spec {t : BinaryTree α} {ctx : List (Frame α)} {f : Focus α}
    (hf : focusMin t ctx = some f) :
    f.toTree = plug t ctx ∧ f.leftSub = .nil := by
  fun_induction focusMin t ctx with
  | case1 => cases hf
  | case2 a l r ctx ih =>
    rcases Option.or_eq_some_iff.mp hf with hl | ⟨hl, ⟨⟩⟩
    · exact ih hl
    · exact ⟨rfl, (focusMin_eq_none_iff l _).mp hl⟩
theorem focusMax_spec {t : BinaryTree α} {ctx : List (Frame α)} {f : Focus α}
    (hf : focusMax t ctx = some f) :
    f.toTree = plug t ctx ∧ f.rightSub = .nil := by
  fun_induction focusMax t ctx with
  | case1 => cases hf
  | case2 a l r ctx ih =>
    rcases Option.or_eq_some_iff.mp hf with hr | ⟨hr, ⟨⟩⟩
    · exact ih hr
    · exact ⟨rfl, (focusMax_eq_none_iff r _).mp hr⟩
def splayMin (t : BinaryTree α) : SplayResult α :=
  match focusMin t [] with
  | none => ⟨.nil, 0⟩
  | some f => splayUp f.key f.leftSub f.rightSub f.ctx
def splayMax (t : BinaryTree α) : SplayResult α :=
  match focusMax t [] with
  | none => ⟨.nil, 0⟩
  | some f => splayUp f.key f.leftSub f.rightSub f.ctx
@[simp] theorem splayMin_nil : splayMin (.nil : BinaryTree α) = ⟨.nil, 0⟩ := rfl
@[simp] theorem splayMax_nil : splayMax (.nil : BinaryTree α) = ⟨.nil, 0⟩ := rfl
private theorem splayFocus_tree_eq_nil_iff {t : BinaryTree α} {opt : Option (Focus α)}
    (hnone : opt = none ↔ t = .nil) :
    (match opt with
      | none => (⟨.nil, 0⟩ : SplayResult α)
      | some f => splayUp f.key f.leftSub f.rightSub f.ctx).tree = .nil ↔ t = .nil := by
  cases hopt : opt with
  | none => simp [hnone.mp hopt]
  | some f =>
    have hne : t ≠ .nil := fun h => by simp [hnone.mpr h] at hopt
    simp [tree_splayUp_ne_nil, hne]
@[simp] theorem tree_splayMin_eq_nil_iff (t : BinaryTree α) :
    (splayMin t).tree = .nil ↔ t = .nil :=
  splayFocus_tree_eq_nil_iff (focusMin_eq_none_iff t [])
@[simp] theorem tree_splayMax_eq_nil_iff (t : BinaryTree α) :
    (splayMax t).tree = .nil ↔ t = .nil :=
  splayFocus_tree_eq_nil_iff (focusMax_eq_none_iff t [])
private def AllLeft : List (Frame α) → Prop
  | [] => True
  | .left _ _ :: ctx => AllLeft ctx
  | .right _ _ :: _ => False
private theorem allLeft_focusMin {t : BinaryTree α} {ctx : List (Frame α)} {f : Focus α}
    (hctx : AllLeft ctx) (hf : focusMin t ctx = some f) : AllLeft f.ctx := by
  fun_induction focusMin t ctx with
  | case1 => cases hf
  | case2 a l r ctx ih =>
    rcases Option.or_eq_some_iff.mp hf with hl | ⟨_, ⟨⟩⟩
    · exact ih hctx hl
    · exact hctx
private theorem left_nil_splayUp (x : α) (r : BinaryTree α) :
    ∀ ctx : List (Frame α), AllLeft ctx →
      ∃ r', (splayUp x .nil r ctx).tree = .node x .nil r'
  | [], _ => ⟨r, rfl⟩
  | [.left p c], _ => ⟨.node p r c, rfl⟩
  | [.right _ _], h => h.elim
  | .right _ _ :: _ :: _, h => h.elim
  | .left _ _ :: .right _ _ :: _, h => h.elim
  | .left p c :: .left g d :: ctx, h =>
      left_nil_splayUp x (.node p r (.node g c d)) ctx h
theorem exists_node_nil_left_splayMin {t : BinaryTree α} (ht : t ≠ .nil) :
    ∃ m r, (splayMin t).tree = .node m .nil r := by
  simp only [splayMin]
  cases hf : focusMin t [] with
  | none => exact (ht ((focusMin_eq_none_iff t []).mp hf)).elim
  | some f =>
    simp only [(focusMin_spec hf).2]
    exact ⟨f.key, left_nil_splayUp f.key f.rightSub f.ctx (allLeft_focusMin (ctx := []) trivial hf)⟩
private def AllRight : List (Frame α) → Prop
  | [] => True
  | .left _ _ :: _ => False
  | .right _ _ :: ctx => AllRight ctx
private theorem allRight_focusMax {t : BinaryTree α} {ctx : List (Frame α)} {f : Focus α}
    (hctx : AllRight ctx) (hf : focusMax t ctx = some f) : AllRight f.ctx := by
  fun_induction focusMax t ctx with
  | case1 => cases hf
  | case2 a l r ctx ih =>
    rcases Option.or_eq_some_iff.mp hf with hr | ⟨_, ⟨⟩⟩
    · exact ih hctx hr
    · exact hctx
private theorem right_nil_splayUp (x : α) (l : BinaryTree α) :
    ∀ ctx : List (Frame α), AllRight ctx →
      ∃ l', (splayUp x l .nil ctx).tree = .node x l' .nil
  | [], _ => ⟨l, rfl⟩
  | [.right c p], _ => ⟨.node p c l, rfl⟩
  | [.left _ _], h => h.elim
  | .left _ _ :: _ :: _, h => h.elim
  | .right _ _ :: .left _ _ :: _, h => h.elim
  | .right c p :: .right d g :: ctx, h =>
      right_nil_splayUp x (.node p (.node g d c) l) ctx h
theorem exists_node_nil_right_splayMax {t : BinaryTree α} (ht : t ≠ .nil) :
    ∃ m l, (splayMax t).tree = .node m l .nil := by
  simp only [splayMax]
  cases hf : focusMax t [] with
  | none => exact (ht ((focusMax_eq_none_iff t []).mp hf)).elim
  | some f =>
    simp only [(focusMax_spec hf).2]
    exact ⟨f.key,
      right_nil_splayUp f.key f.leftSub f.ctx (allRight_focusMax (ctx := []) trivial hf)⟩
end Shape
section Ordered
variable {α : Type*} [LinearOrder α]
@[simp] private theorem elements_nil_eq : elements (.nil : BinaryTree α) = ∅ := rfl
omit [LinearOrder α] in
theorem focusMin_ctx_length {t : BinaryTree α} {ctx : List (Frame α)} {f : Focus α}
    (hf : focusMin t ctx = some f) :
    f.ctx.length + 1 = ctx.length + minimumVisits t := by
  fun_induction focusMin t ctx with
  | case1 => cases hf
  | case2 a l r ctx ih =>
    rcases Option.or_eq_some_iff.mp hf with hl | ⟨hl, ⟨⟩⟩
    · simpa only [List.length_cons, minimumVisits, Nat.add_assoc, Nat.add_comm 1] using ih hl
    · simp [(focusMin_eq_none_iff l _).mp hl, minimumVisits]
theorem elements_plug_congr {t₁ t₂ : BinaryTree α} (ctx : List (Frame α))
    (he : elements t₁ = elements t₂) :
    elements (plug t₁ ctx) = elements (plug t₂ ctx) := by
  fun_induction plug t₁ ctx generalizing t₂ with
  | case1 => exact he
  | case2 _ _ _ _ ih | case3 _ _ _ _ ih => exact ih (by simp [elements, he])
theorem ordered_of_ordered_plug {t : BinaryTree α} {ctx : List (Frame α)}
    (h : Ordered (plug t ctx)) : Ordered t := by
  fun_induction plug t ctx with
  | case1 => exact h
  | case2 _ _ _ _ ih => exact (ih h).1
  | case3 _ _ _ _ ih => exact (ih h).2.1
theorem ordered_plug_congr {t₁ t₂ : BinaryTree α} (ctx : List (Frame α))
    (he : elements t₁ = elements t₂) (ho : Ordered t₁ → Ordered t₂)
    (h : Ordered (plug t₁ ctx)) : Ordered (plug t₂ ctx) := by
  fun_induction plug t₁ ctx generalizing t₂ with
  | case1 => exact ho h
  | case2 _ p r _ ih =>
    exact ih (t₂ := .node p t₂ r) (by simp [elements, he])
      (fun ⟨h1, hr, hlt, hgt⟩ => ⟨ho h1, hr, he ▸ hlt, hgt⟩) h
  | case3 _ l p _ ih =>
    exact ih (t₂ := .node p l t₂) (by simp [elements, he])
      (fun ⟨hl, h1, hlt, hgt⟩ => ⟨hl, ho h1, hlt, he ▸ hgt⟩) h
private theorem elements_zig_left {x p : α} {a b c : BinaryTree α} :
    elements (.node x a (.node p b c)) = elements (.node p (.node x a b) c) := by
  simp only [elements, Finset.union_insert, Finset.insert_union, Finset.union_assoc,
    Finset.insert_comm x p]
private theorem elements_zig_zag_lr {x p g : α} {a b c d : BinaryTree α} :
    elements (.node x (.node p a b) (.node g c d)) =
      elements (.node g (.node p a (.node x b c)) d) :=
  elements_zig_left.trans (elements_plug_congr [.left g d] elements_zig_left.symm)
private theorem elements_zig_zag_rl {x p g : α} {a b c d : BinaryTree α} :
    elements (.node x (.node g d a) (.node p b c)) =
      elements (.node g d (.node p (.node x a b) c)) :=
  elements_zig_left.symm.trans (elements_plug_congr [.right d g] elements_zig_left)
theorem elements_splayUp (x : α) (l r : BinaryTree α) (ctx : List (Frame α)) :
    elements (splayUp x l r ctx).tree = elements (plug (.node x l r) ctx) := by
  fun_induction splayUp x l r ctx with
  | case1 => rfl
  | case2 => exact elements_zig_left
  | case3 => exact elements_zig_left.symm
  | case4 _ _ _ _ _ _ _ _ ih =>
    exact ih.trans (elements_plug_congr _ (elements_zig_left.trans elements_zig_left))
  | case5 _ _ _ _ _ _ _ _ ih =>
    exact ih.trans (elements_plug_congr _ (elements_zig_left.symm.trans elements_zig_left.symm))
  | case6 _ _ _ _ _ _ _ _ ih =>
    exact ih.trans (elements_plug_congr _ elements_zig_zag_lr)
  | case7 _ _ _ _ _ _ _ _ ih =>
    exact ih.trans (elements_plug_congr _ elements_zig_zag_rl)
private theorem ordered_zig_left {x p : α} {a b c : BinaryTree α}
    (h : Ordered (.node p (.node x a b) c)) :
    Ordered (.node x a (.node p b c)) := by
  obtain ⟨⟨ha, hb, hax, hxb⟩, hc, hxp, hpc⟩ := h
  have hxp' : x < p := hxp x (by simp)
  refine ⟨ha, ⟨hb, hc, fun y hy => hxp y (by simp [hy]), hpc⟩, hax, fun y hy => ?_⟩
  rcases mem_elements_node.mp hy with rfl | hy | hy
  exacts [hxp', hxb y hy, lt_trans hxp' (hpc y hy)]
private theorem ordered_zig_right {x p : α} {a b c : BinaryTree α}
    (h : Ordered (.node p a (.node x b c))) :
    Ordered (.node x (.node p a b) c) := by
  obtain ⟨ha, ⟨hb, hc, hbx, hxc⟩, hap, hpx⟩ := h
  have hpx' : p < x := hpx x (by simp)
  refine ⟨⟨ha, hb, hap, fun y hy => hpx y (by simp [hy])⟩, hc, fun y hy => ?_, hxc⟩
  rcases mem_elements_node.mp hy with rfl | hy | hy
  exacts [hpx', lt_trans (hap y hy) hpx', hbx y hy]
private theorem ordered_zig_zag_lr {x p g : α} {a b c d : BinaryTree α}
    (h : Ordered (.node g (.node p a (.node x b c)) d)) :
    Ordered (.node x (.node p a b) (.node g c d)) :=
  ordered_zig_left ⟨ordered_zig_right h.1, h.2.1,
    (elements_zig_left (α := α)).symm ▸ h.2.2.1, h.2.2.2⟩
private theorem ordered_zig_zag_rl {x p g : α} {a b c d : BinaryTree α}
    (h : Ordered (.node g d (.node p (.node x a b) c))) :
    Ordered (.node x (.node g d a) (.node p b c)) :=
  ordered_zig_right ⟨h.1, ordered_zig_left h.2.1, h.2.2.1,
    elements_zig_left (α := α) ▸ h.2.2.2⟩
theorem ordered_splayUp {x : α} {l r : BinaryTree α} {ctx : List (Frame α)}
    (h : Ordered (plug (.node x l r) ctx)) :
    Ordered (splayUp x l r ctx).tree := by
  fun_induction splayUp x l r ctx with
  | case1 => exact h
  | case2 => exact ordered_zig_left h
  | case3 => exact ordered_zig_right h
  | case4 _ _ _ _ _ _ _ _ ih =>
    exact ih (ordered_plug_congr _ (elements_zig_left.trans elements_zig_left).symm
      (fun h => ordered_zig_left (ordered_zig_left h)) h)
  | case5 _ _ _ _ _ _ _ _ ih =>
    exact ih (ordered_plug_congr _ (elements_zig_left.symm.trans elements_zig_left.symm).symm
      (fun h => ordered_zig_right (ordered_zig_right h)) h)
  | case6 _ _ _ _ _ _ _ _ ih =>
    exact ih (ordered_plug_congr _ elements_zig_zag_lr.symm ordered_zig_zag_lr h)
  | case7 _ _ _ _ _ _ _ _ ih =>
    exact ih (ordered_plug_congr _ elements_zig_zag_rl.symm ordered_zig_zag_rl h)
def focusSearch (x : α) : BinaryTree α → List (Frame α) → Option (Focus α)
  | .nil, _ => none
  | .node a l r, ctx =>
      if x < a then
        (focusSearch x l (.left a r :: ctx)).or (some ⟨a, l, r, ctx⟩)
      else if a < x then
        (focusSearch x r (.right l a :: ctx)).or (some ⟨a, l, r, ctx⟩)
      else
        some ⟨a, l, r, ctx⟩
@[simp] theorem focusSearch_eq_none_iff (x : α) (t : BinaryTree α) (ctx : List (Frame α)) :
    focusSearch x t ctx = none ↔ t = .nil := by
  fun_cases focusSearch x t ctx <;> simp
private theorem focusSearch_node_eq_some {x a : α} {l r : BinaryTree α} {ctx : List (Frame α)}
    {f : Focus α} (hf : focusSearch x (.node a l r) ctx = some f) :
    x < a ∧ (focusSearch x l (.left a r :: ctx) = some f ∨ l = .nil ∧ f = ⟨a, l, r, ctx⟩) ∨
      a < x ∧ (focusSearch x r (.right l a :: ctx) = some f ∨ r = .nil ∧ f = ⟨a, l, r, ctx⟩) ∨
      x = a ∧ f = ⟨a, l, r, ctx⟩ := by
  simp only [focusSearch] at hf
  split_ifs at hf with hxa hax
  · exact .inl ⟨hxa, (Option.or_eq_some_iff.mp hf).imp_right fun ⟨hl, hf⟩ =>
      ⟨(focusSearch_eq_none_iff x l _).mp hl, (Option.some.inj hf).symm⟩⟩
  · exact .inr (.inl ⟨hax, (Option.or_eq_some_iff.mp hf).imp_right fun ⟨hr, hf⟩ =>
      ⟨(focusSearch_eq_none_iff x r _).mp hr, (Option.some.inj hf).symm⟩⟩)
  · exact .inr (.inr ⟨le_antisymm (le_of_not_gt hax) (le_of_not_gt hxa), (Option.some.inj hf).symm⟩)
theorem focusSearch_toTree_and_length {x : α} {t : BinaryTree α} {ctx : List (Frame α)}
    {f : Focus α} (hf : focusSearch x t ctx = some f) :
    f.toTree = plug t ctx ∧ f.ctx.length + 1 = ctx.length + searchVisits x t := by
  induction t generalizing ctx with
  | nil => simp [focusSearch] at hf
  | node a l r ihl ihr =>
    rcases focusSearch_node_eq_some hf with
      ⟨hxa, hl | ⟨rfl, rfl⟩⟩ | ⟨hax, hr | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩
    · refine (ihl hl).imp_right fun hlen => ?_
      simp only [List.length_cons, searchVisits, hxa, ↓reduceIte] at hlen ⊢; omega
    · simp [Focus.toTree, Focus.sub, searchVisits, hxa]
    · refine (ihr hr).imp_right fun hlen => ?_
      simp only [List.length_cons, searchVisits, lt_asymm hax, hax, ↓reduceIte] at hlen ⊢; omega
    · simp [Focus.toTree, Focus.sub, searchVisits, lt_asymm hax, hax]
    · simp [Focus.toTree, Focus.sub, searchVisits]
private theorem focusSearch_spec_left {x a k : α} {l r : BinaryTree α}
    (hxa : x < a) (har : ∀ y ∈ elements r, a < y) (hka : k ≤ a) (hk : k = a ∨ k ∈ elements l)
    (hxeq : x ∈ elements l → k = x)
    (hbet : ∀ y ∈ elements l, ¬ (x < y ∧ y < k) ∧ ¬ (k < y ∧ y < x)) :
    k ∈ elements (.node a l r) ∧ (x ∈ elements (.node a l r) → k = x) ∧
      (∀ y ∈ elements (.node a l r), ¬ (x < y ∧ y < k) ∧ ¬ (k < y ∧ y < x)) := by
  refine ⟨mem_elements_node.mpr (hk.imp_right .inl), fun hx => ?_, fun y hy => ?_⟩
  · rcases mem_elements_node.mp hx with rfl | hx | hx
    exacts [(lt_irrefl x hxa).elim, hxeq hx, (lt_asymm hxa (har x hx)).elim]
  · rcases mem_elements_node.mp hy with rfl | hy | hy
    · exact ⟨fun h => not_le_of_gt h.2 hka, fun h => lt_asymm hxa h.2⟩
    · exact hbet y hy
    · have hay := har y hy
      exact ⟨fun h => not_le_of_gt (lt_of_le_of_lt hka hay) h.2.le,
        fun h => lt_asymm hxa (lt_trans hay h.2)⟩
private theorem focusSearch_spec_right {x a k : α} {l r : BinaryTree α}
    (hax : a < x) (hla : ∀ y ∈ elements l, y < a) (hak : a ≤ k) (hk : k = a ∨ k ∈ elements r)
    (hxeq : x ∈ elements r → k = x)
    (hbet : ∀ y ∈ elements r, ¬ (x < y ∧ y < k) ∧ ¬ (k < y ∧ y < x)) :
    k ∈ elements (.node a l r) ∧ (x ∈ elements (.node a l r) → k = x) ∧
      (∀ y ∈ elements (.node a l r), ¬ (x < y ∧ y < k) ∧ ¬ (k < y ∧ y < x)) := by
  refine ⟨mem_elements_node.mpr (hk.imp_right .inr), fun hx => ?_, fun y hy => ?_⟩
  · rcases mem_elements_node.mp hx with rfl | hx | hx
    exacts [(lt_irrefl x hax).elim, (lt_asymm hax (hla x hx)).elim, hxeq hx]
  · rcases mem_elements_node.mp hy with rfl | hy | hy
    · exact ⟨fun h => lt_asymm hax h.1, fun h => not_le_of_gt h.1 hak⟩
    · have hya := hla y hy
      exact ⟨fun h => lt_asymm hax (lt_trans h.1 hya),
        fun h => not_le_of_gt (lt_of_lt_of_le hya hak) h.1.le⟩
    · exact hbet y hy
theorem focusSearch_ordered_spec {x : α} {t : BinaryTree α} {ctx : List (Frame α)} {f : Focus α}
    (ht : Ordered t) (hf : focusSearch x t ctx = some f) :
    f.key ∈ elements t ∧
      (x ∈ elements t → f.key = x) ∧
      (∀ y ∈ elements t, ¬ (x < y ∧ y < f.key) ∧ ¬ (f.key < y ∧ y < x)) := by
  induction t generalizing ctx with
  | nil => simp [focusSearch] at hf
  | node a l r ihl ihr =>
    obtain ⟨hl, hr, hla, har⟩ := ht
    rcases focusSearch_node_eq_some hf with
      ⟨hxa, hfl | ⟨rfl, rfl⟩⟩ | ⟨hax, hfr | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hmem, hxeq, hbet⟩ := ihl hl hfl
      exact focusSearch_spec_left hxa har (hla _ hmem).le (.inr hmem) hxeq hbet
    · exact focusSearch_spec_left hxa har le_rfl (.inl rfl) (by simp) (by simp)
    · obtain ⟨hmem, hxeq, hbet⟩ := ihr hr hfr
      exact focusSearch_spec_right hax hla (har _ hmem).le (.inr hmem) hxeq hbet
    · exact focusSearch_spec_right hax hla le_rfl (.inl rfl) (by simp) (by simp)
    · exact ⟨by simp, fun _ => rfl, fun _ _ => and_self_iff.mpr fun h => lt_asymm h.1 h.2⟩
def splay (x : α) (t : BinaryTree α) : SplayResult α :=
  match focusSearch x t [] with
  | none => ⟨.nil, 0⟩
  | some f => splayUp f.key f.leftSub f.rightSub f.ctx
@[simp] theorem splay_nil (x : α) : splay x (.nil : BinaryTree α) = ⟨.nil, 0⟩ := rfl
private theorem elements_splayFocus {t : BinaryTree α} {opt : Option (Focus α)}
    (hnone : opt = none ↔ t = .nil) (hsome : ∀ f, opt = some f → f.toTree = plug t []) :
    elements (match opt with
      | none => (⟨.nil, 0⟩ : SplayResult α)
      | some f => splayUp f.key f.leftSub f.rightSub f.ctx).tree = elements t := by
  cases hopt : opt with
  | none => simp [hnone.mp hopt]
  | some f =>
    rw [elements_splayUp]
    simpa only [Focus.toTree, Focus.sub, plug_nil] using congrArg elements (hsome f hopt)
private theorem ordered_splayFocus {t : BinaryTree α} (ht : Ordered t) {opt : Option (Focus α)}
    (hsome : ∀ f, opt = some f → f.toTree = plug t []) :
    Ordered (match opt with
      | none => (⟨.nil, 0⟩ : SplayResult α)
      | some f => splayUp f.key f.leftSub f.rightSub f.ctx).tree := by
  cases hopt : opt with
  | none => trivial
  | some f =>
    rw [← plug_nil t, ← hsome f hopt] at ht
    exact ordered_splayUp ht
@[simp] theorem tree_splay_eq_nil_iff (x : α) (t : BinaryTree α) :
    (splay x t).tree = .nil ↔ t = .nil :=
  splayFocus_tree_eq_nil_iff (focusSearch_eq_none_iff x t [])
@[simp] theorem elements_splay (x : α) (t : BinaryTree α) :
    elements (splay x t).tree = elements t :=
  elements_splayFocus (focusSearch_eq_none_iff x t []) fun _ hf =>
    (focusSearch_toTree_and_length hf).1
theorem ordered_splay {t : BinaryTree α} (ht : Ordered t) (x : α) :
    Ordered (splay x t).tree :=
  ordered_splayFocus ht fun _ hf => (focusSearch_toTree_and_length hf).1
theorem rotations_splay_add_one_eq_searchVisits {t : BinaryTree α} (ht : t ≠ .nil) (x : α) :
    (splay x t).rotations + 1 = searchVisits x t := by
  simp only [splay]
  cases hf : focusSearch x t [] with
  | none => exact (ht ((focusSearch_eq_none_iff x t []).mp hf)).elim
  | some f =>
    simpa only [rotations_splayUp, List.length_nil, zero_add] using
      (focusSearch_toTree_and_length hf).2
def splaySeq : List α → BinaryTree α → BinaryTree α × List (SplayResult α)
  | [], t => (t, [])
  | x :: xs, t =>
      let res := splay x t
      let rest := splaySeq xs res.tree
      (rest.1, res :: rest.2)
def splaySeqCost (xs : List α) (t : BinaryTree α) : ℕ :=
  ((splaySeq xs t).2.map splayCost).sum
def splaySeqRotations (xs : List α) (t : BinaryTree α) : ℕ :=
  ((splaySeq xs t).2.map SplayResult.rotations).sum
@[simp] theorem splaySeq_nil (t : BinaryTree α) : splaySeq [] t = (t, []) := rfl
@[simp] theorem splaySeqCost_nil (t : BinaryTree α) : splaySeqCost [] t = 0 := rfl
@[simp] theorem splaySeqCost_cons (x : α) (xs : List α) (t : BinaryTree α) :
    splaySeqCost (x :: xs) t = splayCost (splay x t) + splaySeqCost xs (splay x t).tree := rfl
theorem splaySeqRotations_le_splaySeqCost (xs : List α) (t : BinaryTree α) :
    splaySeqRotations xs t ≤ splaySeqCost xs t := by
  induction xs generalizing t with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [splaySeqRotations, splaySeqCost, splaySeq, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (rotations_le_splayCost _) (ih _)
theorem splaySeq_ordered_and_elements (xs : List α) {t : BinaryTree α} (ht : Ordered t) :
    Ordered (splaySeq xs t).1 ∧ elements (splaySeq xs t).1 = elements t := by
  fun_induction splaySeq xs t with
  | case1 => exact ⟨ht, rfl⟩
  | case2 x xs t _ _ ih =>
    obtain ⟨ho, he⟩ := ih (ordered_splay ht x)
    exact ⟨ho, he.trans (elements_splay x t)⟩
end Ordered
end Cslib.DataStructure.SplayTree
end

-- CslibFrontier.Foundations.Combinatorics.PermutationPattern.Basic
section
namespace Cslib.PermutationPattern
def ContainsPermutation {α β : Type*} [Preorder α] [Preorder β]
    {k : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (α × β)) : Prop :=
  ∃ (r : Fin k → β) (c : Fin k → α),
    StrictMono r ∧ StrictMono c ∧ ∀ i, (c (p i), r i) ∈ S
def AvoidsPermutation {α β : Type*} [Preorder α] [Preorder β]
    {k : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (α × β)) : Prop :=
  ¬ ContainsPermutation p S
theorem containsPermutation_zero {α β : Type*} [Preorder α] [Preorder β]
    (p : Equiv.Perm (Fin 0)) (S : Finset (α × β)) : ContainsPermutation p S :=
  ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
private theorem eq_empty_of_avoidsPermutation_one {α β : Type*} [Preorder α] [Preorder β]
    {p : Equiv.Perm (Fin 1)} {S : Finset (α × β)} (h : AvoidsPermutation p S) : S = ∅ := by
  by_contra hne
  obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  exact h ⟨fun _ => q.2, fun _ => q.1,
    fun i j hij => (lt_irrefl i (Subsingleton.elim j i ▸ hij)).elim,
    fun i j hij => (lt_irrefl i (Subsingleton.elim j i ▸ hij)).elim,
    fun _ => hq⟩
theorem eq_empty_of_avoidsPermutation_of_le_one {α β : Type*} [Preorder α] [Preorder β]
    {k : ℕ} (hk : k ≤ 1) {p : Equiv.Perm (Fin k)} {S : Finset (α × β)}
    (h : AvoidsPermutation p S) : S = ∅ := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · exact (h (containsPermutation_zero p S)).elim
  · exact eq_empty_of_avoidsPermutation_one h
theorem containsPermutation_image {α β γ δ : Type*}
    [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]
    [DecidableEq γ] [DecidableEq δ]
    {k : ℕ} {p : Equiv.Perm (Fin k)} {S : Finset (α × β)}
    {f : α → γ} {g : β → δ} (hf : StrictMono f) (hg : StrictMono g)
    (h : ContainsPermutation p S) :
    ContainsPermutation p (S.image fun q => (f q.1, g q.2)) := by
  obtain ⟨r, c, hr, hc, hmem⟩ := h
  exact ⟨g ∘ r, f ∘ c, hg.comp hr, hf.comp hc,
    fun i => Finset.mem_image.mpr ⟨(c (p i), r i), hmem i, rfl⟩⟩
private theorem containsPermutation_of_image_monotone {α β γ δ : Type*}
    [LinearOrder α] [LinearOrder β] [Preorder γ] [Preorder δ]
    [DecidableEq γ] [DecidableEq δ]
    {k : ℕ} {p : Equiv.Perm (Fin k)} {S : Finset (α × β)}
    {f : α → γ} {g : β → δ} (hf : Monotone f) (hg : Monotone g)
    (h : ContainsPermutation p (S.image fun q => (f q.1, g q.2))) :
    ContainsPermutation p S := by
  obtain ⟨r, c, hr, hc, hmem⟩ := h
  have hchoices : ∀ i : Fin k, ∃ q : α × β, q ∈ S ∧ f q.1 = c (p i) ∧ g q.2 = r i := by
    intro i
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp (hmem i)
    exact ⟨q, hq, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  choose q hq hcq hrq using hchoices
  refine ⟨fun i => (q i).2, fun j => (q (p.symm j)).1, ?_, ?_, ?_⟩
  · intro i j hij
    have hlt : g (q i).2 < g (q j).2 := by rw [hrq i, hrq j]; exact hr hij
    exact lt_of_not_ge fun hji => (not_le_of_gt hlt) (hg hji)
  · intro i j hij
    have hlt : f (q (p.symm i)).1 < f (q (p.symm j)).1 := by
      rw [hcq (p.symm i), hcq (p.symm j), p.apply_symm_apply, p.apply_symm_apply]
      exact hc hij
    exact lt_of_not_ge fun hji => (not_le_of_gt hlt) (hf hji)
  · intro i
    simpa only [p.symm_apply_apply, Prod.eta] using hq i
theorem avoidsPermutation_image_monotone {α β γ δ : Type*}
    [LinearOrder α] [LinearOrder β] [Preorder γ] [Preorder δ]
    [DecidableEq γ] [DecidableEq δ]
    {k : ℕ} {p : Equiv.Perm (Fin k)} {S : Finset (α × β)}
    {f : α → γ} {g : β → δ} (hf : Monotone f) (hg : Monotone g)
    (havoid : AvoidsPermutation p S) :
    AvoidsPermutation p (S.image fun q => (f q.1, g q.2)) :=
  fun h => havoid (containsPermutation_of_image_monotone hf hg h)
theorem avoidsPermutation_swap_symm {α β : Type*} [Preorder α] [Preorder β]
    [DecidableEq α] [DecidableEq β]
    {k : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (α × β))
    (havoid : AvoidsPermutation p S) :
    AvoidsPermutation p.symm (S.image Prod.swap) := by
  rintro ⟨r, c, hr, hc, hmem⟩
  apply havoid
  refine ⟨c, r, hc, hr, fun i => ?_⟩
  obtain ⟨q, hq, hswap⟩ := Finset.mem_image.mp (hmem (p i))
  have hqeq : q = (r (p i), c i) := by
    simpa only [Prod.swap_swap, Prod.swap_prod_mk, p.symm_apply_apply] using
      congrArg Prod.swap hswap
  rwa [hqeq] at hq
theorem containsPermutation_image_iff_of_orderEmbedding {α β γ δ : Type*}
    [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]
    [DecidableEq γ] [DecidableEq δ]
    {k : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (α × β))
    (f : α ↪o γ) (g : β ↪o δ) :
    ContainsPermutation p (S.image fun q => (f q.1, g q.2)) ↔ ContainsPermutation p S := by
  constructor
  · rintro ⟨r, c, hr, hc, hmem⟩
    choose q hq hmap using fun i => Finset.mem_image.mp (hmem i)
    let r₀ : Fin k → β := fun i => (q i).2
    let c₀ : Fin k → α := fun j => (q (p.symm j)).1
    have hr₀ : ∀ i, g (r₀ i) = r i := fun i => congrArg Prod.snd (hmap i)
    have hc₀ : ∀ j, f (c₀ j) = c j := fun j => by
      simpa only [c₀, p.apply_symm_apply] using congrArg Prod.fst (hmap (p.symm j))
    refine ⟨r₀, c₀, ?_, ?_, fun i => ?_⟩
    · intro i j hij
      exact g.lt_iff_lt.mp (by rw [hr₀, hr₀]; exact hr hij)
    · intro i j hij
      exact f.lt_iff_lt.mp (by rw [hc₀, hc₀]; exact hc hij)
    · simpa only [r₀, c₀, p.symm_apply_apply, Prod.eta] using hq i
  · exact containsPermutation_image f.strictMono g.strictMono
theorem exists_fin_compression {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (m : ℕ)
    (hc : (S.image Prod.fst).card ≤ m) (hr : (S.image Prod.snd).card ≤ m) :
    ∃ T : Finset (Fin m × Fin m),
      T.card = S.card ∧
      ∀ (k : ℕ) (p : Equiv.Perm (Fin k)),
        ContainsPermutation p T ↔ ContainsPermutation p S := by
  let C := S.image Prod.fst
  let R := S.image Prod.snd
  let e : S ↪ C × R :=
    { toFun := fun q =>
        (⟨q.val.1, Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩⟩,
         ⟨q.val.2, Finset.mem_image.mpr ⟨q.val, q.property, rfl⟩⟩)
      inj' := fun a b hab => Subtype.ext <| Prod.ext
        (congrArg (fun q : C × R => q.1.val) hab)
        (congrArg (fun q : C × R => q.2.val) hab) }
  let U : Finset (C × R) := S.attach.map e
  have hforget : U.image (fun q => (q.1.val, q.2.val)) = S := by
    ext q
    constructor
    · intro hq
      obtain ⟨u, hu, huq⟩ := Finset.mem_image.mp hq
      obtain ⟨v, _, hvu⟩ := Finset.mem_map.mp hu
      have hvq : v.val = q := (congrArg (fun w : C × R => (w.1.val, w.2.val)) hvu).trans huq
      exact hvq ▸ v.property
    · intro hq
      exact Finset.mem_image.mpr ⟨e ⟨q, hq⟩,
        Finset.mem_map.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  let f : C ↪o Fin m :=
    (C.orderIsoOfFin rfl).symm.toOrderEmbedding.trans (Fin.castLEOrderEmb hc)
  let g : R ↪o Fin m :=
    (R.orderIsoOfFin rfl).symm.toOrderEmbedding.trans (Fin.castLEOrderEmb hr)
  let T : Finset (Fin m × Fin m) := U.image fun q => (f q.1, g q.2)
  have hinj : Function.Injective fun q : C × R => (f q.1, g q.2) := fun a b hab =>
    Prod.ext (f.injective (congrArg Prod.fst hab)) (g.injective (congrArg Prod.snd hab))
  refine ⟨T, by rw [Finset.card_image_of_injective U hinj, Finset.card_map, Finset.card_attach],
    fun k p => ?_⟩
  have hT := containsPermutation_image_iff_of_orderEmbedding p U f g
  have hS : ContainsPermutation p S ↔ ContainsPermutation p U := by
    rw [← hforget]
    exact containsPermutation_image_iff_of_orderEmbedding p U
      (OrderEmbedding.subtype (· ∈ C)) (OrderEmbedding.subtype (· ∈ R))
  exact hT.trans hS.symm
private theorem containsPermutation_rev_col {n : ℕ} {β : Type*} [Preorder β] [DecidableEq β]
    {k : ℕ} {p : Equiv.Perm (Fin k)} {S : Finset (Fin n × β)}
    (h : ContainsPermutation p S) :
    ContainsPermutation (p.trans Fin.revPerm) (S.image fun q => (q.1.rev, q.2)) := by
  obtain ⟨r, c, hr, hc, hmem⟩ := h
  refine ⟨r, fun i => (c i.rev).rev, hr, fun _ _ hij =>
    Fin.rev_lt_rev.mpr (hc (Fin.rev_lt_rev.mpr hij)), fun i => ?_⟩
  simpa only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] using
    Finset.mem_image.mpr ⟨(c (p i), r i), hmem i, rfl⟩
theorem avoidsPermutation_rev_col_iff {n : ℕ} {β : Type*} [Preorder β] [DecidableEq β]
    {k : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (Fin n × β)) :
    AvoidsPermutation (p.trans Fin.revPerm) (S.image fun q => (q.1.rev, q.2)) ↔
      AvoidsPermutation p S := by
  constructor
  · intro h hp
    exact h (containsPermutation_rev_col hp)
  · intro h hp
    have hπ : (p.trans Fin.revPerm).trans Fin.revPerm = p := by ext i; simp
    have himg : (S.image fun q => (q.1.rev, q.2)).image (fun q => (q.1.rev, q.2)) = S := by
      simp only [Finset.image_image, Function.comp_def, Fin.rev_rev, Prod.eta, Finset.image_id']
    exact h (by simpa only [hπ, himg] using containsPermutation_rev_col hp)
def ContainsListPattern {α : Type*} [Preorder α] {s : ℕ} (π : Equiv.Perm (Fin s))
    (X : List α) : Prop :=
  ∃ (time : Fin s → ℕ) (key : Fin s → α),
    StrictMono time ∧ StrictMono key ∧ ∀ i, X[time i]? = some (key (π i))
def AvoidsListPattern {α : Type*} [Preorder α] {s : ℕ} (π : Equiv.Perm (Fin s))
    (X : List α) : Prop :=
  ¬ ContainsListPattern π X
def pattern231 : Equiv.Perm (Fin 3) :=
  (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2)
end Cslib.PermutationPattern
end

-- CslibFrontier.DataStructure.SearchTree.Traversal
section
namespace Cslib.DataStructure.SearchTree
section Traversals
variable {α : Type*}
def inorder : BinaryTree α → List α
  | .nil => []
  | .node key left right => inorder left ++ key :: inorder right
@[simp] theorem inorder_nil : inorder (.nil : BinaryTree α) = [] := rfl
@[simp] theorem inorder_node (key : α) (left right : BinaryTree α) :
    inorder (.node key left right) = inorder left ++ key :: inorder right := rfl
@[simp] theorem length_inorder (t : BinaryTree α) : (inorder t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node _ left right ihL ihR =>
    simp only [inorder, List.length_append, List.length_cons, ihL, ihR, BinaryTree.numNodes]
    omega
def preorder : BinaryTree α → List α
  | .nil => []
  | .node key left right => key :: (preorder left ++ preorder right)
@[simp] theorem preorder_nil : preorder (.nil : BinaryTree α) = [] := rfl
@[simp] theorem preorder_node (key : α) (left right : BinaryTree α) :
    preorder (.node key left right) = key :: (preorder left ++ preorder right) := rfl
theorem preorder_perm_inorder (t : BinaryTree α) : (preorder t).Perm (inorder t) := by
  induction t with
  | nil => simp
  | node key left right ihL ihR =>
    exact (List.Perm.cons key (ihL.append ihR)).trans List.perm_middle.symm
theorem mem_preorder_iff {x : α} {t : BinaryTree α} : x ∈ preorder t ↔ x ∈ inorder t :=
  (preorder_perm_inorder t).mem_iff
@[simp] theorem inorder_map {β : Type*} (f : α → β) (t : BinaryTree α) :
    inorder (t.map f) = (inorder t).map f := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [BinaryTree.map, hl, hr]
theorem mem_inorder_node {e a : α} {l r : BinaryTree α} :
    e ∈ inorder (.node a l r) ↔ e ∈ inorder l ∨ e = a ∨ e ∈ inorder r := by
  simp [inorder]
@[simp] theorem length_preorder (t : BinaryTree α) : (preorder t).length = t.numNodes := by
  rw [(preorder_perm_inorder t).length_eq, length_inorder]
end Traversals
section OrderedTree
variable {α : Type*} [LinearOrder α]
@[simp] theorem mem_inorder_iff_mem_elements {x : α} {t : BinaryTree α} :
    x ∈ inorder t ↔ x ∈ elements t := by
  induction t with
  | nil => simp [elements]
  | node a l r ihL ihR =>
    simp only [inorder, List.mem_append, List.mem_cons, mem_elements_node, ihL, ihR]
    tauto
@[simp] theorem mem_preorder_iff_mem_elements {x : α} {t : BinaryTree α} :
    x ∈ preorder t ↔ x ∈ elements t :=
  mem_preorder_iff.trans mem_inorder_iff_mem_elements
theorem ordered_iff_pairwise_inorder {t : BinaryTree α} :
    Ordered t ↔ (inorder t).Pairwise (· < ·) := by
  induction t with
  | nil => simp [Ordered]
  | node a l r ihL ihR =>
    simp only [Ordered, inorder, List.pairwise_append, List.pairwise_cons, List.mem_cons,
      ihL, ihR, mem_inorder_iff_mem_elements]
    constructor
    · rintro ⟨hl, hr, hla, har⟩
      refine ⟨hl, ⟨har, hr⟩, fun x hxl y hy => ?_⟩
      rcases hy with rfl | hyr
      · exact hla x hxl
      · exact lt_trans (hla x hxl) (har y hyr)
    · rintro ⟨hl, ⟨har, hr⟩, hcross⟩
      exact ⟨hl, hr, fun x hxl => hcross x hxl a (.inl rfl), har⟩
theorem Ordered.nodup_inorder {t : BinaryTree α} (ht : Ordered t) : (inorder t).Nodup :=
  (ordered_iff_pairwise_inorder.mp ht).imp ne_of_lt
theorem Ordered.nodup_preorder {t : BinaryTree α} (ht : Ordered t) : (preorder t).Nodup :=
  (preorder_perm_inorder t).nodup_iff.mpr ht.nodup_inorder
def depth (t : BinaryTree α) (x : α) : ℕ :=
  searchVisits x t - 1
@[simp] theorem depth_nil (x : α) : depth (.nil : BinaryTree α) x = 0 := rfl
@[simp] theorem depth_node_self (a : α) (l r : BinaryTree α) :
    depth (.node a l r) a = 0 := by
  simp [depth, searchVisits]
theorem searchVisits_pos_of_ne_nil {t : BinaryTree α} (ht : t ≠ .nil) (x : α) :
    0 < searchVisits x t := by
  cases t with
  | nil => exact (ht rfl).elim
  | node a l r => simp only [searchVisits]; omega
theorem depth_add_one_eq_searchVisits {t : BinaryTree α} (ht : t ≠ .nil) (x : α) :
    depth t x + 1 = searchVisits x t := by
  have hpos := searchVisits_pos_of_ne_nil ht x
  simp only [depth]
  omega
theorem depth_add_one_eq_searchVisits_of_mem {t : BinaryTree α} {x : α} (hx : x ∈ elements t) :
    depth t x + 1 = searchVisits x t :=
  depth_add_one_eq_searchVisits (by rintro rfl; simp [elements] at hx) x
end OrderedTree
open Cslib.PermutationPattern
private theorem avoidsListPattern231_iff {α : Type*} [Preorder α] {xs : List α} :
    AvoidsListPattern pattern231 xs ↔
      ∀ ⦃i j k : ℕ⦄ (hi : i < xs.length) (hj : j < xs.length) (hk : k < xs.length),
        i < j → j < k → ¬ (xs[k]'hk < xs[i]'hi ∧ xs[i]'hi < xs[j]'hj) := by
  constructor
  · intro h i j k hi hj hk hij hjk ⟨hki, hij_val⟩
    refine h ⟨fun | 0 => i | 1 => j | 2 => k,
      fun | 0 => xs[k]'hk | 1 => xs[i]'hi | 2 => xs[j]'hj, ?_, ?_, ?_⟩
    · exact Fin.strictMono_iff_lt_succ.mpr fun | 0 => hij | 1 => hjk
    · exact Fin.strictMono_iff_lt_succ.mpr fun | 0 => hki | 1 => hij_val
    · intro a; match a with
      | 0 => exact List.getElem?_eq_getElem hi
      | 1 => exact List.getElem?_eq_getElem hj
      | 2 => exact List.getElem?_eq_getElem hk
  · rintro h ⟨t, key, htime, hkey, hmem⟩
    obtain ⟨h0, hk0⟩ := List.getElem?_eq_some_iff.mp (hmem 0)
    obtain ⟨h1, hk1⟩ := List.getElem?_eq_some_iff.mp (hmem 1)
    obtain ⟨h2, hk2⟩ := List.getElem?_eq_some_iff.mp (hmem 2)
    refine h h0 h1 h2 (htime (by decide)) (htime (by decide)) ⟨?_, ?_⟩
    · simpa only [hk2, hk0] using hkey (by decide : pattern231 2 < pattern231 0)
    · simpa only [hk0, hk1] using hkey (by decide : pattern231 0 < pattern231 1)
private theorem avoids231_append {α : Type*} [Preorder α] {xs ys : List α}
    (hxs : AvoidsListPattern pattern231 xs) (hys : AvoidsListPattern pattern231 ys)
    (hsplit : ∀ x ∈ xs, ∀ y ∈ ys, x < y) :
    AvoidsListPattern pattern231 (xs ++ ys) := by
  rw [avoidsListPattern231_iff] at hxs hys ⊢
  intro i j k hi hj hk hij hjk ⟨hki, hij_val⟩
  rw [List.length_append] at hi hj hk
  by_cases hi_xs : i < xs.length
  · have hxi : (xs ++ ys)[i] = xs[i]'hi_xs := List.getElem_append_left hi_xs
    by_cases hk_xs : k < xs.length
    · have hj_xs : j < xs.length := lt_trans hjk hk_xs
      rw [hxi, List.getElem_append_left hj_xs] at hij_val
      rw [hxi, List.getElem_append_left hk_xs] at hki
      exact hxs hi_xs hj_xs hk_xs hij hjk ⟨hki, hij_val⟩
    · have hk_ge : xs.length ≤ k := le_of_not_gt hk_xs
      have hk_ys : k - xs.length < ys.length := by omega
      have hlt := hsplit _ (List.getElem_mem hi_xs) _ (List.getElem_mem hk_ys)
      rw [hxi, List.getElem_append_right hk_ge] at hki
      exact lt_asymm hlt hki
  · have hi_ge : xs.length ≤ i := le_of_not_gt hi_xs
    have hj_ge : xs.length ≤ j := le_trans hi_ge hij.le
    have hk_ge : xs.length ≤ k := le_trans hj_ge hjk.le
    rw [List.getElem_append_right hi_ge, List.getElem_append_right hj_ge] at hij_val
    rw [List.getElem_append_right hi_ge, List.getElem_append_right hk_ge] at hki
    exact hys (by omega) (by omega) (by omega) (by omega) (by omega) ⟨hki, hij_val⟩
private theorem avoids231_cons {α : Type*} [Preorder α] {r : α} {xs : List α}
    (hxs : AvoidsListPattern pattern231 xs)
    (hpart : ∀ j k (hj : j < xs.length) (hk : k < xs.length),
      j < k → r < xs[j]'hj → r < xs[k]'hk) :
    AvoidsListPattern pattern231 (r :: xs) := by
  rw [avoidsListPattern231_iff] at hxs ⊢
  intro i j k hi hj hk hij hjk ⟨hki, hij_val⟩
  simp only [List.length_cons] at hi hj hk
  cases i with
  | zero =>
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hij_val hki
    exact lt_asymm (hpart j' k' (by omega) (by omega) (by omega) hij_val) hki
  | succ i' =>
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [List.getElem_cons_succ] at hij_val hki
    exact hxs (by omega) (by omega) (by omega) (by omega) (by omega) ⟨hki, hij_val⟩
theorem Ordered.avoids231_preorder {α : Type*} [LinearOrder α] {t : BinaryTree α}
    (ht : Ordered t) : AvoidsListPattern pattern231 (preorder t) := by
  induction t with
  | nil =>
    rw [avoidsListPattern231_iff]
    intro _ _ _ hi
    simp at hi
  | node root left right ihL ihR =>
    rw [preorder_node]
    have hL : ∀ x ∈ preorder left, x < root := fun x hx =>
      ht.2.2.1 x (mem_preorder_iff_mem_elements.mp hx)
    have hR : ∀ y ∈ preorder right, root < y := fun y hy =>
      ht.2.2.2 y (mem_preorder_iff_mem_elements.mp hy)
    refine avoids231_cons
      (avoids231_append (ihL ht.1) (ihR ht.2.1) fun x hx y hy => lt_trans (hL x hx) (hR y hy)) ?_
    intro j k hj hk hjk hrj
    rw [List.length_append] at hj hk
    by_cases hjl : j < (preorder left).length
    · rw [List.getElem_append_left hjl] at hrj
      exact (lt_asymm hrj (hL _ (List.getElem_mem hjl))).elim
    · have hjg : (preorder left).length ≤ j := le_of_not_gt hjl
      have hkg : (preorder left).length ≤ k := le_trans hjg hjk.le
      rw [List.getElem_append_right hkg]
      exact hR _ (List.getElem_mem (by omega))
end Cslib.DataStructure.SearchTree
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.Greedy
section
namespace Cslib.DataStructure.SplayTree.Geometry
def keyBetween {n : ℕ} (a x z : Fin n) : Prop :=
  min a x ≤ z ∧ z ≤ max a x
theorem keyBetween_comm {n : ℕ} (a x z : Fin n) :
    keyBetween a x z ↔ keyBetween x a z := by
  simp only [keyBetween, min_comm, max_comm]
theorem keyBetween_iff_of_le {n : ℕ} {a x z : Fin n} (h : a ≤ x) :
    keyBetween a x z ↔ a ≤ z ∧ z ≤ x := by
  simp only [keyBetween, min_eq_left h, max_eq_right h]
instance instDecidableKeyBetween {n : ℕ} (a x z : Fin n) : Decidable (keyBetween a x z) :=
  inferInstanceAs (Decidable (min a x ≤ z ∧ z ≤ max a x))
abbrev Height := WithBot ℤ
abbrev HeightState (n : ℕ) := Fin n → Height
def emptyHeights (n : ℕ) : HeightState n := fun _ => ⊥
def rowHeight (t : ℕ) : Height := ((t : ℤ) : Height)
def FreshAt {n : ℕ} (h : HeightState n) (t : ℕ) : Prop :=
  ∀ x, h x < rowHeight t
def recordVisible {n : ℕ} (h : HeightState n) (a x : Fin n) : Prop :=
  x ≠ a ∧ h x ≠ ⊥ ∧ ∀ z, keyBetween a x z → z ≠ x → h z < h x
instance instDecidableRecordVisible {n : ℕ} (h : HeightState n) (a x : Fin n) :
    Decidable (recordVisible h a x) :=
  inferInstanceAs (Decidable (x ≠ a ∧ h x ≠ ⊥ ∧ ∀ z, keyBetween a x z → z ≠ x → h z < h x))
def touchSet {n : ℕ} (h : HeightState n) (a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => x = a ∨ recordVisible h a x
@[simp] theorem mem_touchSet {n : ℕ} {h : HeightState n} {a x : Fin n} :
    x ∈ touchSet h a ↔ x = a ∨ recordVisible h a x := by
  simp [touchSet]
theorem self_mem_touchSet {n : ℕ} (h : HeightState n) (a : Fin n) : a ∈ touchSet h a :=
  mem_touchSet.mpr (.inl rfl)
def updateHeights {n : ℕ} (h : HeightState n) (touched : Finset (Fin n)) (t : ℕ) :
    HeightState n :=
  fun x => if x ∈ touched then rowHeight t else h x
structure GreedyStepResult (n : ℕ) where
  touched : Finset (Fin n)
  heights : HeightState n
def greedyStep {n : ℕ} (h : HeightState n) (a : Fin n) (t : ℕ) : GreedyStepResult n :=
  let touched := touchSet h a
  { touched := touched, heights := updateHeights h touched t }
@[simp] theorem greedyStep_touched {n : ℕ} (h : HeightState n) (a : Fin n) (t : ℕ) :
    (greedyStep h a t).touched = touchSet h a := rfl
theorem rowHeight_lt_succ (t : ℕ) : rowHeight t < rowHeight (t + 1) :=
  WithBot.coe_lt_coe.mpr (by omega)
theorem updateHeights_freshAt_succ {n : ℕ} {h : HeightState n} {t : ℕ}
    (touched : Finset (Fin n)) (fresh : FreshAt h t) :
    FreshAt (updateHeights h touched t) (t + 1) := fun x => by
  dsimp only [updateHeights]
  split_ifs
  · exact rowHeight_lt_succ t
  · exact (fresh x).trans (rowHeight_lt_succ t)
structure GreedyRunResult (n : ℕ) where
  trace : List (Finset (Fin n))
  heights : HeightState n
def runFrom {n : ℕ} (h : HeightState n) (t : ℕ) : List (Fin n) → GreedyRunResult n
  | [] => { trace := [], heights := h }
  | a :: accesses =>
      let step := greedyStep h a t
      let tail := runFrom step.heights (t + 1) accesses
      { trace := step.touched :: tail.trace, heights := tail.heights }
def traceCost {n : ℕ} (trace : List (Finset (Fin n))) : ℕ :=
  (trace.map Finset.card).sum
@[simp] theorem traceCost_nil {n : ℕ} : traceCost ([] : List (Finset (Fin n))) = 0 := rfl
@[simp] theorem traceCost_cons {n : ℕ} (touched : Finset (Fin n)) (trace : List (Finset (Fin n))) :
    traceCost (touched :: trace) = touched.card + traceCost trace := by
  simp [traceCost]
def positiveRowCostFrom {n : ℕ} (initial : HeightState n) (accesses : List (Fin n)) : ℕ :=
  traceCost (runFrom initial 1 accesses).trace
def positiveRowCost {n : ℕ} (accesses : List (Fin n)) : ℕ :=
  positiveRowCostFrom (emptyHeights n) accesses
theorem length_le_positiveRowCostFrom {n : ℕ} (initial : HeightState n)
    (accesses : List (Fin n)) : accesses.length ≤ positiveRowCostFrom initial accesses := by
  suffices ∀ h t (xs : List (Fin n)), xs.length ≤ traceCost (runFrom h t xs).trace from
    this initial 1 accesses
  intro h t xs
  induction xs generalizing h t with
  | nil => simp [runFrom]
  | cons a xs ih =>
    simp only [List.length_cons, runFrom, traceCost_cons, greedyStep_touched]
    have := Finset.card_pos.mpr ⟨a, self_mem_touchSet h a⟩
    have := ih (greedyStep h a t).heights (t + 1)
    omega
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.Foundations.Data.Finset.CardFilter
section
namespace Finset
variable {α : Type*}
theorem card_filter_not (s : Finset α) (p : α → Prop) [DecidablePred p] :
    #{x ∈ s | ¬p x} = #s - #(s.filter p) :=
  Nat.eq_sub_of_add_eq' (card_filter_add_card_filter_not p)
theorem card_filter_eq_sub (s : Finset α) (p : α → Prop) [DecidablePred p] :
    #(s.filter p) = #s - #{x ∈ s | ¬p x} :=
  Nat.eq_sub_of_add_eq (card_filter_add_card_filter_not p)
theorem card_filter_le_add (s : Finset α) {r p q : α → Prop}
    [DecidablePred r] [DecidablePred p] [DecidablePred q]
    (h : ∀ x ∈ s, r x → p x ∨ q x) :
    #(s.filter r) ≤ #(s.filter p) + #(s.filter q) := by
  classical
  exact (card_le_card (t := {x ∈ s | p x ∨ q x}) fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, h x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩).trans
    ((filter_or p q s).symm ▸ card_union_le _ _)
theorem card_filter_eq_add (s : Finset α) {r p q : α → Prop}
    [DecidablePred r] [DecidablePred p] [DecidablePred q]
    (hr : ∀ x ∈ s, r x ↔ p x ∨ q x) (hdisj : ∀ x ∈ s, p x → ¬q x) :
    #(s.filter r) = #(s.filter p) + #(s.filter q) := by
  classical
  rw [filter_congr hr, filter_or, card_union_of_disjoint (disjoint_filter.mpr hdisj)]
end Finset
namespace Cslib.ForMathlib.Finset
variable {α : Type*}
theorem card_filter_insert_of_off (s : Finset α) {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] {a : α} (ha : a ∈ s)
    (hpa : ¬ p a) (hqa : q a) (hother : ∀ i ∈ s, i ≠ a → (q i ↔ p i)) :
    (s.filter q).card = (s.filter p).card + 1 := by
  classical
  have hset : s.filter q = insert a (s.filter p) := _root_.Finset.ext fun i => by
    simp only [_root_.Finset.mem_filter, _root_.Finset.mem_insert]
    by_cases hi : i = a
    · subst hi
      exact ⟨fun _ => Or.inl rfl, fun _ => ⟨ha, hqa⟩⟩
    · exact ⟨fun ⟨his, hqi⟩ => Or.inr ⟨his, (hother i his hi).mp hqi⟩,
        fun h => h.elim (fun h' => absurd h' hi) fun ⟨his, hpi⟩ =>
          ⟨his, (hother i his hi).mpr hpi⟩⟩
  rw [hset, _root_.Finset.card_insert_of_notMem fun h => hpa (_root_.Finset.mem_filter.mp h).2]
end Cslib.ForMathlib.Finset
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.History
section
namespace Cslib.DataStructure.SplayTree.Geometry
abbrev Point (n : ℕ) := Fin n × ℤ
abbrev History (n : ℕ) := Finset (Point n)
def columnRows {n : ℕ} (points : History n) (x : Fin n) : Finset ℤ :=
  (points.filter fun p => p.1 = x).image Prod.snd
def heightsOf {n : ℕ} (points : History n) : HeightState n :=
  fun x => (columnRows points x).max
def HistoryBelow {n : ℕ} (points : History n) (t : ℕ) : Prop :=
  ∀ p ∈ points, p.2 < (t : ℤ)
def Represents {n : ℕ} (points : History n) (h : HeightState n) : Prop :=
  (∀ p ∈ points, (p.2 : Height) ≤ h p.1) ∧
    ∀ x, h x ≠ ⊥ → ∃ y : ℤ, (x, y) ∈ points ∧ h x = (y : Height)
theorem historyBelow_empty (n startRow : ℕ) : HistoryBelow (∅ : History n) startRow := by
  simp [HistoryBelow]
theorem represents_emptyHeights (n : ℕ) : Represents (∅ : History n) (emptyHeights n) := by
  simp [Represents, emptyHeights]
theorem represents_heightsOf {n : ℕ} (points : History n) :
    Represents points (heightsOf points) :=
  ⟨fun p hp => Finset.le_max (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩),
    fun x hx => by
      obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.mp hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_max hy.symm)
      exact ⟨p.2, (Finset.mem_filter.mp hp).2 ▸ (Finset.mem_filter.mp hp).1, hy.symm⟩⟩
theorem Represents.freshAt {n : ℕ} {points : History n} {h : HeightState n} {t : ℕ}
    (rep : Represents points h) (below : HistoryBelow points t) : FreshAt h t := fun x => by
  by_cases hx : h x = ⊥
  · simp [hx, rowHeight]
  · obtain ⟨y, hy, hxy⟩ := rep.2 x hx
    exact hxy ▸ WithBot.coe_lt_coe.mpr (below (x, y) hy)
def inSweepRectangle {n : ℕ} (t : ℕ) (a x : Fin n) (bottom : ℤ) (p : Point n) : Prop :=
  keyBetween a x p.1 ∧ bottom ≤ p.2 ∧ p.2 ≤ (t : ℤ)
instance instDecidableInSweepRectangle {n : ℕ} (t : ℕ) (a x : Fin n) (bottom : ℤ)
    (p : Point n) : Decidable (inSweepRectangle t a x bottom p) :=
  inferInstanceAs (Decidable (keyBetween a x p.1 ∧ bottom ≤ p.2 ∧ p.2 ≤ (t : ℤ)))
def historyRectangleEmpty {n : ℕ} (points : History n) (t : ℕ)
    (a x : Fin n) (bottom : ℤ) : Prop :=
  (x, bottom) ∈ points ∧ bottom < (t : ℤ) ∧
    ∀ p ∈ points, inSweepRectangle t a x bottom p → p = (x, bottom)
instance instDecidableHistoryRectangleEmpty {n : ℕ} (G : History n) (t : ℕ)
    (a x : Fin n) (bottom : ℤ) : Decidable (historyRectangleEmpty G t a x bottom) :=
  inferInstanceAs (Decidable ((x, bottom) ∈ G ∧ bottom < (t : ℤ) ∧
    ∀ p ∈ G, inSweepRectangle t a x bottom p → p = (x, bottom)))
theorem empty_witness_is_top {n : ℕ} {points : History n} {h : HeightState n}
    {t : ℕ} {a x : Fin n} {bottom : ℤ}
    (rep : Represents points h) (below : HistoryBelow points t)
    (empty : historyRectangleEmpty points t a x bottom) : h x = (bottom : Height) := by
  have hble := rep.1 (x, bottom) empty.1
  obtain ⟨top, htop_mem, htop⟩ := rep.2 x (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hble)
  exact htop.trans <| congrArg _ <| congrArg Prod.snd <| empty.2.2 (x, top) htop_mem
    ⟨⟨min_le_right _ _, le_max_right _ _⟩, WithBot.coe_le_coe.mp (htop ▸ hble),
      (below (x, top) htop_mem).le⟩
theorem exists_historyRectangleEmpty_iff_recordVisible {n : ℕ}
    {points : History n} {h : HeightState n} {t : ℕ} {a x : Fin n}
    (rep : Represents points h) (below : HistoryBelow points t) (hxa : x ≠ a) :
    (∃ bottom : ℤ, historyRectangleEmpty points t a x bottom) ↔ recordVisible h a x := by
  constructor
  · rintro ⟨bottom, empty⟩
    have htop := empty_witness_is_top rep below empty
    refine ⟨hxa, htop ▸ WithBot.coe_ne_bot, fun z hbet hzx => lt_of_not_ge fun hxle => ?_⟩
    obtain ⟨row, hrow_mem, hrow⟩ :=
      rep.2 z (ne_bot_of_le_ne_bot (htop ▸ WithBot.coe_ne_bot) hxle)
    exact hzx (congrArg Prod.fst (empty.2.2 (z, row) hrow_mem
      ⟨hbet, WithBot.coe_le_coe.mp (htop ▸ hrow ▸ hxle), (below _ hrow_mem).le⟩))
  · rintro ⟨_, hx, hrec⟩
    obtain ⟨bottom, hbot_mem, htop⟩ := rep.2 x hx
    refine ⟨bottom, hbot_mem, below (x, bottom) hbot_mem, fun ⟨z, row⟩ hrow_mem hrect => ?_⟩
    have hzx : z = x := by_contra fun hne =>
      not_lt_of_ge ((htop ▸ WithBot.coe_le_coe.mpr hrect.2.1).trans (rep.1 _ hrow_mem))
        (hrec z hrect.1 hne)
    exact Prod.ext hzx
      (le_antisymm (WithBot.coe_le_coe.mp (htop ▸ hzx ▸ rep.1 _ hrow_mem)) hrect.2.1)
def historyGeometricTouched {n : ℕ} (points : History n) (t : ℕ) (a x : Fin n) : Prop :=
  x = a ∨ (x ≠ a ∧ ∃ bottom : ℤ, historyRectangleEmpty points t a x bottom)
theorem mem_touchSet_iff_historyGeometricTouched {n : ℕ}
    {points : History n} {h : HeightState n} {t : ℕ} {a x : Fin n}
    (rep : Represents points h) (below : HistoryBelow points t) :
    x ∈ touchSet h a ↔ historyGeometricTouched points t a x := by
  by_cases hxa : x = a
  · simp [historyGeometricTouched, hxa]
  · simpa only [mem_touchSet, historyGeometricTouched, hxa, false_or, ne_eq, not_false_eq_true,
      true_and] using (exists_historyRectangleEmpty_iff_recordVisible rep below hxa).symm
def rowPoints {n : ℕ} (touched : Finset (Fin n)) (t : ℕ) : History n :=
  touched.image fun x => (x, (t : ℤ))
def addRow {n : ℕ} (points : History n) (touched : Finset (Fin n)) (t : ℕ) : History n :=
  points ∪ rowPoints touched t
@[simp] theorem mem_rowPoints {n : ℕ} {touched : Finset (Fin n)} {t : ℕ} {p : Point n} :
    p ∈ rowPoints touched t ↔ p.1 ∈ touched ∧ p.2 = (t : ℤ) := by
  simp only [rowPoints, Finset.mem_image]
  grind
@[simp] theorem mem_addRow {n : ℕ} {points : History n} {touched : Finset (Fin n)} {t : ℕ}
    {p : Point n} : p ∈ addRow points touched t ↔ p ∈ points ∨ (p.1 ∈ touched ∧ p.2 = (t : ℤ)) := by
  simp [addRow]
@[simp] theorem card_rowPoints {n : ℕ} (touched : Finset (Fin n)) (t : ℕ) :
    (rowPoints touched t).card = touched.card :=
  Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h
theorem card_addRow {n : ℕ} {points : History n} (touched : Finset (Fin n)) {t : ℕ}
    (below : HistoryBelow points t) :
    (addRow points touched t).card = points.card + touched.card := by
  rw [addRow, Finset.card_union_of_disjoint, card_rowPoints]
  exact Finset.disjoint_left.mpr fun p hp hr => ne_of_lt (below p hp) (mem_rowPoints.mp hr).2
theorem Represents.addRow_updateHeights {n : ℕ} {points : History n} {h : HeightState n}
    {touched : Finset (Fin n)} {t : ℕ} (rep : Represents points h) (fresh : FreshAt h t) :
    Represents (addRow points touched t) (updateHeights h touched t) := by
  refine ⟨fun p hp => ?_, fun x hx => ?_⟩
  · simp only [mem_addRow, updateHeights] at hp ⊢
    split_ifs with hpx
    · exact hp.elim (fun h => ((rep.1 p h).trans_lt (fresh p.1)).le) fun h => h.2 ▸ le_rfl
    · exact rep.1 p (hp.resolve_right fun h => hpx h.1)
  · simp only [updateHeights] at hx ⊢
    split_ifs at hx ⊢ with hxt
    · exact ⟨(t : ℤ), mem_addRow.mpr (.inr ⟨hxt, rfl⟩), rfl⟩
    · obtain ⟨y, hym, hy⟩ := rep.2 x hx
      exact ⟨y, mem_addRow.mpr (.inl hym), hy⟩
theorem addRow_historyBelow_succ {n : ℕ} {points : History n} {touched : Finset (Fin n)} {t : ℕ}
    (below : HistoryBelow points t) : HistoryBelow (addRow points touched t) (t + 1) := by
  intro p hp
  simp only [mem_addRow] at hp
  grind [HistoryBelow]
def historyFromTrace {n : ℕ} (initPoints : History n) (startRow : ℕ) :
    List (Finset (Fin n)) → History n
  | [] => initPoints
  | r :: rows => historyFromTrace (addRow initPoints r startRow) (startRow + 1) rows
theorem mem_historyFromTrace {n : ℕ} (initPoints : History n) (startRow : ℕ)
    (rows : List (Finset (Fin n))) (p : Point n) :
    p ∈ historyFromTrace initPoints startRow rows ↔
      p ∈ initPoints ∨
        ∃ (k : ℕ) (hk : k < rows.length),
          p.1 ∈ rows[k]'hk ∧ p.2 = ((startRow + k : ℕ) : ℤ) := by
  induction rows generalizing initPoints startRow with
  | nil => simp [historyFromTrace]
  | cons r rows ih =>
    rw [historyFromTrace, ih]
    simp only [mem_addRow, List.length_cons]
    refine ⟨?_, ?_⟩
    · rintro ((hp | ⟨hp1, hp2⟩) | ⟨k, hk, hp1, hp2⟩)
      · exact .inl hp
      · exact .inr ⟨0, Nat.zero_lt_succ _, hp1, by omega⟩
      · exact .inr ⟨k + 1, Nat.succ_lt_succ hk, hp1, by omega⟩
    · rintro (hp | ⟨_ | k', hk, hp1, hp2⟩)
      · exact .inl (.inl hp)
      · exact .inl (.inr ⟨hp1, by omega⟩)
      · exact .inr ⟨k', Nat.lt_of_succ_lt_succ hk, hp1, by omega⟩
theorem card_historyFromTrace {n : ℕ} {points : History n} {startRow : ℕ}
    (below : HistoryBelow points startRow) (rows : List (Finset (Fin n))) :
    (historyFromTrace points startRow rows).card = points.card + traceCost rows := by
  induction rows generalizing points startRow with
  | nil => simp [historyFromTrace]
  | cons r rows ih =>
    rw [historyFromTrace, ih (addRow_historyBelow_succ below), card_addRow r below, traceCost_cons]
    omega
def accumulatedHistoryFrom {n : ℕ} (points : History n) (heights : HeightState n)
    (startRow : ℕ) (accesses : List (Fin n)) : History n :=
  historyFromTrace points startRow (runFrom heights startRow accesses).trace
@[simp] theorem accumulatedHistoryFrom_nil {n : ℕ} (points : History n) (heights : HeightState n)
    (startRow : ℕ) : accumulatedHistoryFrom points heights startRow [] = points := rfl
@[simp] theorem accumulatedHistoryFrom_cons {n : ℕ} (points : History n) (heights : HeightState n)
    (startRow : ℕ) (a : Fin n) (accesses : List (Fin n)) :
    accumulatedHistoryFrom points heights startRow (a :: accesses) =
      accumulatedHistoryFrom (addRow points (touchSet heights a) startRow)
        (greedyStep heights a startRow).heights (startRow + 1) accesses := rfl
theorem subset_accumulatedHistoryFrom {n : ℕ} (points : History n) (heights : HeightState n)
    (startRow : ℕ) (accesses : List (Fin n)) :
    points ⊆ accumulatedHistoryFrom points heights startRow accesses :=
  fun _ hp => (mem_historyFromTrace _ _ _ _).mpr (.inl hp)
theorem accumulatedHistoryFrom_historyBelow {n : ℕ} {points : History n} {heights : HeightState n}
    {startRow : ℕ} (accesses : List (Fin n)) (below : HistoryBelow points startRow) :
    HistoryBelow (accumulatedHistoryFrom points heights startRow accesses)
      (startRow + accesses.length) := by
  have hlen : ∀ h t (xs : List (Fin n)), (runFrom h t xs).trace.length = xs.length := by
    intro h t xs
    induction xs generalizing h t with
    | nil => rfl
    | cons a xs ih => simp [runFrom, ih]
  intro p hp
  rcases (mem_historyFromTrace _ _ _ _).mp hp with hp | ⟨k, hk, _, hrow⟩
  · have := below p hp
    omega
  · rw [hlen] at hk
    omega
theorem card_accumulatedHistoryFrom {n : ℕ} {points : History n} {heights : HeightState n}
    {startRow : ℕ} (accesses : List (Fin n)) (below : HistoryBelow points startRow) :
    (accumulatedHistoryFrom points heights startRow accesses).card =
      points.card + traceCost (runFrom heights startRow accesses).trace :=
  card_historyFromTrace below _
theorem filter_nonpositive_accumulatedHistoryFrom_one {n : ℕ} {points : History n}
    (heights : HeightState n) (accesses : List (Fin n)) (below : HistoryBelow points 1) :
    (accumulatedHistoryFrom points heights 1 accesses).filter (fun p => p.2 ≤ 0) = points := by
  ext p
  simp only [Finset.mem_filter, accumulatedHistoryFrom, mem_historyFromTrace]
  grind [HistoryBelow]
theorem card_positive_accumulatedHistoryFrom_one {n : ℕ} {points : History n}
    {heights : HeightState n} (accesses : List (Fin n)) (below : HistoryBelow points 1) :
    ((accumulatedHistoryFrom points heights 1 accesses).filter (fun p => 0 < p.2)).card =
      positiveRowCostFrom heights accesses := by
  rw [Finset.card_filter_eq_sub,
    show (accumulatedHistoryFrom points heights 1 accesses).filter (fun p => ¬ 0 < p.2) = points by
      simpa only [not_lt] using
        filter_nonpositive_accumulatedHistoryFrom_one heights accesses below,
    card_accumulatedHistoryFrom accesses below, positiveRowCostFrom, Nat.add_sub_cancel_left]
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.Grid
section
namespace Cslib.DataStructure.SplayTree.Geometry
def reflectPoint {n : ℕ} (p : Point n) : Point n := (p.1.rev, p.2)
@[simp] theorem reflectPoint_reflectPoint {n : ℕ} (p : Point n) :
    reflectPoint (reflectPoint p) = p := by
  simp [reflectPoint]
theorem reflectPoint_injective (n : ℕ) : Function.Injective (reflectPoint : Point n → Point n) :=
  Function.Involutive.injective reflectPoint_reflectPoint
@[simp] theorem reflectPoint_inj {n : ℕ} {a b : Point n} :
    reflectPoint a = reflectPoint b ↔ a = b :=
  (reflectPoint_injective n).eq_iff
def reflectHistory {n : ℕ} (P : History n) : History n :=
  P.image reflectPoint
@[simp] theorem mem_reflectHistory {n : ℕ} {P : History n} {p : Point n} :
    reflectPoint p ∈ reflectHistory P ↔ p ∈ P := by
  simp [reflectHistory]
@[simp] theorem reflectHistory_reflectHistory {n : ℕ} (P : History n) :
    reflectHistory (reflectHistory P) = P := by
  simp [reflectHistory, Finset.image_image, Function.comp_def]
@[simp] theorem card_reflectHistory {n : ℕ} (P : History n) :
    (reflectHistory P).card = P.card :=
  Finset.card_image_of_injective _ (reflectPoint_injective n)
@[simp] theorem keyBetween_rev {n : ℕ} (a b p : Fin n) :
    keyBetween a.rev b.rev p.rev ↔ keyBetween a b p := by
  simp only [keyBetween, min_le_iff, le_max_iff, Fin.rev_le_rev]
  tauto
def initialGrid {n : ℕ} (X : List (Fin n)) : History n :=
  Finset.univ.image fun i : Fin X.length => (X[i], ((i.val + 1 : ℕ) : ℤ))
theorem mem_initialGrid_iff {n : ℕ} {X : List (Fin n)} {p : Point n} :
    p ∈ initialGrid X ↔
      ∃ (i : ℕ) (hi : i < X.length), p = (X[i]'hi, ((i + 1 : ℕ) : ℤ)) := by
  simp only [initialGrid, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
@[simp] theorem card_initialGrid {n : ℕ} (X : List (Fin n)) : (initialGrid X).card = X.length := by
  have hinj : Function.Injective fun i : Fin X.length => (X[i], ((i.val + 1 : ℕ) : ℤ)) := by
    intro i j h
    have hrow : ((i.val + 1 : ℕ) : ℤ) = ((j.val + 1 : ℕ) : ℤ) := congrArg Prod.snd h
    exact Fin.ext (by omega)
  rw [initialGrid, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
theorem row_bounds_of_mem_initialGrid {n : ℕ} {X : List (Fin n)} {p : Point n}
    (hp : p ∈ initialGrid X) : 1 ≤ p.2 ∧ p.2 ≤ X.length := by
  obtain ⟨_, hi, rfl⟩ := mem_initialGrid_iff.mp hp
  omega
theorem initialGrid_reflect {n : ℕ} (X : List (Fin n)) :
    initialGrid (X.map Fin.rev) = reflectHistory (initialGrid X) := by
  ext p
  obtain ⟨q, rfl⟩ := Function.Involutive.surjective reflectPoint_reflectPoint p
  rw [mem_reflectHistory, mem_initialGrid_iff, mem_initialGrid_iff]
  simp only [List.length_map, List.getElem_map]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, reflectPoint_injective n h⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
def colRowsBelow {n : ℕ} (G : History n) (u : Fin n) (y : ℤ) : Finset ℤ :=
  (G.filter fun p => p.1 = u ∧ p.2 < y).image Prod.snd
@[simp] theorem mem_colRowsBelow {n : ℕ} {G : History n} {u : Fin n} {y r : ℤ} :
    r ∈ colRowsBelow G u y ↔ (u, r) ∈ G ∧ r < y := by
  simp only [colRowsBelow, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨hmem, rfl, hlt⟩, rfl⟩; exact ⟨hmem, hlt⟩
  · rintro ⟨hmem, hlt⟩; exact ⟨u, r, ⟨hmem, rfl, hlt⟩, rfl⟩
def colHeightBelow {n : ℕ} (G : History n) (u : Fin n) (y : ℤ) : ℤ :=
  (colRowsBelow G u y).fold max 0 id
theorem le_colHeightBelow_of_mem {n : ℕ} {G : History n} {u : Fin n} {y r : ℤ}
    (hmem : (u, r) ∈ G) (hlt : r < y) : r ≤ colHeightBelow G u y := by
  rw [colHeightBelow, Finset.le_fold_max]
  exact .inr ⟨r, mem_colRowsBelow.mpr ⟨hmem, hlt⟩, le_rfl⟩
theorem colHeightBelow_nonneg {n : ℕ} (G : History n) (u : Fin n) (y : ℤ) :
    0 ≤ colHeightBelow G u y := by
  rw [colHeightBelow, Finset.le_fold_max]
  exact .inl le_rfl
theorem colHeightBelow_lt_of_all_lt {n : ℕ} {G : History n} {u : Fin n} {y : ℤ} (hy : 0 < y) :
    colHeightBelow G u y < y := by
  rw [colHeightBelow, Finset.fold_max_lt]
  exact ⟨hy, fun _ hr => (mem_colRowsBelow.mp hr).2⟩
theorem colHeightBelow_mem_of_pos {n : ℕ} {G : History n} {u : Fin n} {y : ℤ}
    (hpos : 0 < colHeightBelow G u y) :
    (u, colHeightBelow G u y) ∈ G ∧ colHeightBelow G u y < y := by
  have hle : colHeightBelow G u y ≤ (colRowsBelow G u y).fold max 0 id := le_rfl
  rw [Finset.le_fold_max] at hle
  rcases hle with h0 | ⟨r, hr, hrm⟩
  · exact (not_le_of_gt hpos h0).elim
  · obtain ⟨hmem, hlt⟩ := mem_colRowsBelow.mp hr
    obtain rfl : r = colHeightBelow G u y := le_antisymm (le_colHeightBelow_of_mem hmem hlt) hrm
    exact ⟨hmem, hlt⟩
theorem colHeightBelow_lt_colHeightBelow_of_mem {n : ℕ} {G : History n}
    {u : Fin n} {r₁ r₂ : ℤ} (hmem₁ : (u, r₁) ∈ G) (hr₁_pos : 0 < r₁) (hlt : r₁ < r₂) :
    colHeightBelow G u r₁ < colHeightBelow G u r₂ :=
  lt_of_lt_of_le (colHeightBelow_lt_of_all_lt hr₁_pos) (le_colHeightBelow_of_mem hmem₁ hlt)
@[simp] theorem colHeightBelow_reflectHistory {n : ℕ} (G : History n) (u : Fin n) (y : ℤ) :
    colHeightBelow (reflectHistory G) u.rev y = colHeightBelow G u y := by
  unfold colHeightBelow
  congr 1
  ext r
  simp only [mem_colRowsBelow]
  exact and_congr_left fun _ => mem_reflectHistory (p := (u, r))
def colPred {n : ℕ} (G : History n) (p : Point n) : Point n :=
  (p.1, colHeightBelow G p.1 p.2)
theorem colPred_injOn {n : ℕ} (G : History n) :
    Set.InjOn (colPred G) {p : Point n | p ∈ G ∧ 0 < p.2} := by
  rintro ⟨u₁, r₁⟩ ⟨hmem₁, hpos₁⟩ ⟨u₂, r₂⟩ ⟨hmem₂, hpos₂⟩ heq
  injection heq with hu hr
  subst hu
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (ne_of_lt (colHeightBelow_lt_colHeightBelow_of_mem hmem₁ hpos₁ hlt) hr).elim
  · rfl
  · exact (ne_of_gt (colHeightBelow_lt_colHeightBelow_of_mem hmem₂ hpos₂ hgt) hr).elim
def accessColAt {n : ℕ} (X : List (Fin n)) (p : Point n) : Fin n :=
  if h : 1 ≤ p.2 ∧ (p.2 - 1).toNat < X.length then X[(p.2 - 1).toNat]'h.2 else p.1
theorem accessColAt_eq_getElem {n : ℕ} (X : List (Fin n)) {p : Point n} {k : ℕ}
    (hk : k < X.length) (hrow : p.2 = ((k + 1 : ℕ) : ℤ)) :
    accessColAt X p = X[k]'hk := by
  unfold accessColAt
  have hpos : 1 ≤ p.2 := by omega
  have hidx : (p.2 - 1).toNat = k := by omega
  have hlt : 1 ≤ p.2 ∧ (p.2 - 1).toNat < X.length := ⟨hpos, hidx ▸ hk⟩
  rw [dif_pos hlt]
  congr 1
@[simp] theorem accessColAt_reflect {n : ℕ} (X : List (Fin n)) (p : Point n) :
    accessColAt (X.map Fin.rev) (reflectPoint p) = (accessColAt X p).rev := by
  unfold accessColAt reflectPoint
  by_cases h : 1 ≤ p.2 ∧ (p.2 - 1).toNat < X.length
  · have h' : 1 ≤ p.2 ∧ (p.2 - 1).toNat < (X.map Fin.rev).length := ⟨h.1, by simpa using h.2⟩
    rw [dif_pos h', dif_pos h, List.getElem_map]
  · have h' : ¬ (1 ≤ p.2 ∧ (p.2 - 1).toNat < (X.map Fin.rev).length) := by simpa using h
    rw [dif_neg h', dif_neg h]
theorem accessColAt_eq_fst_of_mem_initialGrid {n : ℕ} {X : List (Fin n)} {p : Point n}
    (hp : p ∈ initialGrid X) : accessColAt X p = p.1 := by
  obtain ⟨i, hi, rfl⟩ := mem_initialGrid_iff.mp hp
  exact accessColAt_eq_getElem X hi rfl
theorem accessColAt_mem_initialGrid {n : ℕ} {X : List (Fin n)} {p : Point n}
    (hlo : 1 ≤ p.2) (hhi : (p.2 - 1).toNat < X.length) :
    (accessColAt X p, p.2) ∈ initialGrid X := by
  have hrow : p.2 = (((p.2 - 1).toNat + 1 : ℕ) : ℤ) := by omega
  rw [accessColAt_eq_getElem X hhi hrow]
  exact mem_initialGrid_iff.mpr ⟨(p.2 - 1).toNat, hhi, Prod.ext rfl hrow⟩
def WeakPreviousRecord {n : ℕ} (G : History n) (a x : Fin n) (t : ℤ) : Prop :=
  ∀ y, keyBetween a x y → colHeightBelow G y t ≤ colHeightBelow G x t
instance instDecidableWeakPreviousRecord {n : ℕ} (G : History n) (a x : Fin n) (t : ℤ) :
    Decidable (WeakPreviousRecord G a x t) :=
  inferInstanceAs (Decidable (∀ y, keyBetween a x y → colHeightBelow G y t ≤ colHeightBelow G x t))
def StrictPreviousRecord {n : ℕ} (G : History n) (a x : Fin n) (t : ℤ) : Prop :=
  x ≠ a ∧ 0 < colHeightBelow G x t ∧
    ∀ y, keyBetween a x y → y ≠ x → colHeightBelow G y t < colHeightBelow G x t
instance instDecidableStrictPreviousRecord {n : ℕ} (G : History n) (a x : Fin n) (t : ℤ) :
    Decidable (StrictPreviousRecord G a x t) :=
  inferInstanceAs (Decidable (x ≠ a ∧ 0 < colHeightBelow G x t ∧
    ∀ y, keyBetween a x y → y ≠ x → colHeightBelow G y t < colHeightBelow G x t))
def WeaklyVisible {n : ℕ} (X : List (Fin n)) (G : History n) : Prop :=
  ∀ p ∈ G, ∃ (i : ℕ) (hi : i < X.length), p.2 = ((i + 1 : ℕ) : ℤ) ∧
    (p.1 ≠ X[i] → WeakPreviousRecord G X[i] p.1 p.2)
theorem WeaklyVisible.row_bounds {n : ℕ} {X : List (Fin n)} {G : History n}
    (h : WeaklyVisible X G) {p : Point n} (hp : p ∈ G) :
    1 ≤ p.2 ∧ p.2 ≤ X.length := by
  obtain ⟨i, hi, hrow, _⟩ := h p hp
  omega
def IsStrictlyVisible {n : ℕ} (X : List (Fin n)) (G : History n) (p : Point n) : Prop :=
  ∃ (i : ℕ) (hi : i < X.length), p.2 = ((i + 1 : ℕ) : ℤ) ∧
    StrictPreviousRecord G X[i] p.1 p.2
open scoped Classical in
noncomputable def strictlyVisible {n : ℕ} (X : List (Fin n)) (G : History n) : History n :=
  G.filter (IsStrictlyVisible X G)
theorem mem_strictlyVisible {n : ℕ} {X : List (Fin n)} {G : History n} {p : Point n} :
    p ∈ strictlyVisible X G ↔ p ∈ G ∧ IsStrictlyVisible X G p := by
  classical
  simp [strictlyVisible]
theorem strictlyVisible_subset {n : ℕ} (X : List (Fin n)) (G : History n) :
    strictlyVisible X G ⊆ G :=
  fun _ hp => (mem_strictlyVisible.mp hp).1
theorem strictlyVisible_row_pos {n : ℕ} {X : List (Fin n)} {G : History n}
    {p : Point n} (hp : p ∈ strictlyVisible X G) : 0 < p.2 := by
  obtain ⟨_, _, _, hrow, _⟩ := mem_strictlyVisible.mp hp
  omega
theorem strictlyVisible_strictRecord {n : ℕ} {X : List (Fin n)} {G : History n}
    {p : Point n} (hp : p ∈ strictlyVisible X G) :
    StrictPreviousRecord G (accessColAt X p) p.1 p.2 := by
  obtain ⟨_, i, hi, hrow, hrec⟩ := mem_strictlyVisible.mp hp
  rwa [accessColAt_eq_getElem X hi hrow]
theorem weaklyVisible_initialGrid {n : ℕ} (X : List (Fin n)) :
    WeaklyVisible X (initialGrid X) := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := mem_initialGrid_iff.mp hp
  exact ⟨i, hi, rfl, fun hne => (hne rfl).elim⟩
theorem strictlyVisible_initialGrid {n : ℕ} (X : List (Fin n)) :
    strictlyVisible X (initialGrid X) = ∅ := by
  ext p
  simp only [mem_strictlyVisible, Finset.notMem_empty, iff_false, not_and]
  intro hp ⟨j, _, hrow, hne, _⟩
  obtain ⟨i, _, rfl⟩ := mem_initialGrid_iff.mp hp
  have hij : i = j := by omega
  subst hij
  exact hne rfl
theorem weaklyVisible_reflectHistory {n : ℕ} {X : List (Fin n)} {G : History n}
    (h : WeaklyVisible X G) : WeaklyVisible (X.map Fin.rev) (reflectHistory G) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨i, hi, hrow, hdom⟩ := h p hp
  refine ⟨i, by simpa using hi, hrow, fun hne y hbet => ?_⟩
  have hne' : p.1 ≠ X[i] := fun heq => hne (by simp [reflectPoint, heq])
  have hbet' : keyBetween X[i] p.1 y.rev := by
    have h1 : keyBetween (X[i]).rev p.1.rev y.rev.rev := by
      simpa [reflectPoint] using hbet
    exact (keyBetween_rev X[i] p.1 y.rev).mp h1
  have hle := hdom hne' y.rev hbet'
  rw [← colHeightBelow_reflectHistory G y.rev p.2, Fin.rev_rev,
    ← colHeightBelow_reflectHistory G p.1 p.2] at hle
  exact hle
private theorem strictPreviousRecord_reflect_iff {n : ℕ} (G : History n)
    (a x : Fin n) (t : ℤ) :
    StrictPreviousRecord (reflectHistory G) a.rev x.rev t ↔ StrictPreviousRecord G a x t := by
  simp only [StrictPreviousRecord, colHeightBelow_reflectHistory]
  refine and_congr Fin.rev_injective.ne_iff (and_congr Iff.rfl ?_)
  constructor
  · intro h y hy hne
    simpa only [Fin.rev_rev, colHeightBelow_reflectHistory] using
      h y.rev ((keyBetween_rev a x y).mpr hy) (by simpa only [ne_eq, Fin.rev_inj] using hne)
  · intro h y hy hne
    obtain ⟨z, rfl⟩ := Fin.rev_surjective y
    simpa only [Fin.rev_rev, colHeightBelow_reflectHistory] using
      h z ((keyBetween_rev a x z).mp hy) (by simpa only [ne_eq, Fin.rev_inj] using hne)
@[simp] theorem strictlyVisible_reflectHistory {n : ℕ} (X : List (Fin n)) (G : History n) :
    strictlyVisible (X.map Fin.rev) (reflectHistory G) =
      reflectHistory (strictlyVisible X G) := by
  ext q
  obtain ⟨p, rfl⟩ := Function.Involutive.surjective reflectPoint_reflectPoint q
  simp only [mem_reflectHistory, mem_strictlyVisible, IsStrictlyVisible, List.length_map]
  refine and_congr Iff.rfl (exists_congr fun i => exists_congr fun hi => ?_)
  simp only [reflectPoint, List.getElem_map]
  exact and_congr Iff.rfl (strictPreviousRecord_reflect_iff G X[i] p.1 p.2)
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.Foundations.Data.Nat.CeilDiv.Mul
section
namespace Nat
theorem ceilDiv_ceilDiv {a b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    (a ⌈/⌉ b) ⌈/⌉ c = a ⌈/⌉ (b * c) :=
  eq_of_forall_ge_iff fun k => by
    rw [ceilDiv_le_iff_le_mul hc, ceilDiv_le_iff_le_mul hb,
      ceilDiv_le_iff_le_mul (Nat.mul_pos hb hc), mul_assoc]
end Nat
end

-- CslibFrontier.Foundations.Data.Nat.CeilDiv
section
namespace Nat
theorem ceilDiv_le_iff {a b k : ℕ} (hb : 0 < b) : a ⌈/⌉ b ≤ k ↔ a ≤ k * b := by
  rw [ceilDiv_le_iff_le_mul hb, Nat.mul_comm]
theorem le_ceilDiv_mul {a b : ℕ} (hb : 0 < b) : a ≤ a ⌈/⌉ b * b :=
  (ceilDiv_le_iff hb).1 le_rfl
theorem ceilDiv_mul_lt {a b : ℕ} (hb : 0 < b) : a ⌈/⌉ b * b < a + b := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self (a + b - 1) b)
    (Nat.sub_lt (Nat.add_pos_right a hb) Nat.one_pos)
theorem ceil_div_eq_ceilDiv (a : ℕ) {b : ℕ} (hb : 0 < b) : ⌈(a : ℝ) / (b : ℝ)⌉₊ = a ⌈/⌉ b := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.2 hb), ceilDiv_le_iff hb, ← Nat.cast_mul, Nat.cast_le]
theorem mul_ceilDiv_mul_le_two_mul_ceilDiv {m D d : ℕ} (hD : 0 < D) (hd : 0 < d)
    (hfactor : d ≤ m ⌈/⌉ D) :
    d * (m ⌈/⌉ (D * d)) ≤ 2 * (m ⌈/⌉ D) := by
  rw [← Nat.ceilDiv_ceilDiv hD hd, Nat.mul_comm, Nat.two_mul]
  exact Nat.le_of_lt ((Nat.ceilDiv_mul_lt hd).trans_le (Nat.add_le_add_left hfactor _))
end Nat
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.MultiscaleSchedule
section
namespace Cslib.DataStructure.SplayTree.Geometry.Multiscale
def logFactor (a d : ℕ) : ℕ := (1 + Nat.log 2 (2 * d)) ^ a
private def width (L i : ℕ) : ℕ := 2 ^ (L * 2 ^ i)
private def activeBands (m D : ℕ) : ℕ := if D < m then m ⌈/⌉ D else 0
private theorem weighted_contraction_sum_bound (E W loss error : ℕ → ℝ) (L : ℕ)
    (hW : ∀ i, 0 ≤ W i)
    (hstep : ∀ i < L, E i ≤ loss i * E (i + 1) + error i)
    (hweight : ∀ i < L, W (i + 1) = W i * loss i) :
    W 0 * E 0 ≤ W L * E L + ∑ i ∈ Finset.range L, W i * error i := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hprefix := ih (fun i hi => hstep i (by omega)) (fun i hi => hweight i (by omega))
    have hlast := mul_le_mul_of_nonneg_left (hstep L (by omega)) (hW L)
    rw [mul_add, ← mul_assoc, ← hweight L (by omega)] at hlast
    rw [Finset.sum_range_succ]
    linarith
private def weightExponent (c b w : ℕ) : ℕ → ℕ
  | 0 => w
  | i + 1 => 2 * weightExponent c b w i + i + c + b
private def weight (c b w i : ℕ) : ℕ := 2 ^ weightExponent c b w i
private def threshold (c b w i : ℕ) : ℕ := 2 ^ (b + i + weightExponent c b w i)
private def growthExponent (c b w : ℕ) : ℕ := w + c + b + 1
private def widthAux (K a : ℕ) : ℕ := 8 * (a + K + 3)
private def widthExponent (K a : ℕ) : ℕ := 2 ^ widthAux K a
private theorem weightExponent_identity (c b w i : ℕ) :
    weightExponent c b w i + c + b + i + 1 = growthExponent c b w * 2 ^ i := by
  induction i with
  | zero => simp [weightExponent, growthExponent]
  | succ i ih =>
    simp only [weightExponent, pow_succ]
    linarith
private theorem weight_succ (c b w i : ℕ) :
    weight c b w (i + 1) = 2 ^ c * threshold c b w i * weight c b w i := by
  simp only [weight, threshold, weightExponent, ← pow_add]
  congr 1
  omega
private theorem width_succ (L i : ℕ) : width L (i + 1) = width L i * width L i := by
  simp only [width, pow_succ, ← pow_add]
  congr 1
  ring
private theorem widthExponent_large (K a : ℕ) :
    3 * K + a * (widthAux K a + 3) + 2 ≤ widthExponent K a := by
  have hsq : 2 * (4 * (a + K + 3)) ^ 2 + 1 ≤ 2 ^ (8 * (a + K + 3)) := by
    simpa only [show 2 * (4 * (a + K + 3)) = 8 * (a + K + 3) by omega] using
      Nat.two_mul_sq_add_one_le_two_pow_two_mul (4 * (a + K + 3))
  unfold widthExponent widthAux
  exact (show 3 * K + a * (8 * (a + K + 3) + 3) + 2 ≤ 2 * (4 * (a + K + 3)) ^ 2 + 1 by
    nlinarith).trans hsq
private theorem logFactor_le (K a i : ℕ) :
    logFactor a (width (widthExponent K a) i) ≤ 2 ^ (a * (widthAux K a + i + 2)) := by
  let M := widthAux K a
  let L := widthExponent K a
  have hlog : 1 + Nat.log 2 (2 * width L i) = L * 2 ^ i + 2 := by
    rw [show 2 * width L i = 2 ^ (L * 2 ^ i + 1) by simp only [width, pow_succ, Nat.mul_comm],
      Nat.log_pow (by decide : 1 < 2)]
    omega
  have hbase : L * 2 ^ i + 2 ≤ 2 ^ (M + i + 2) := by
    have hL : L = 2 ^ M := by
      unfold L widthExponent
      rfl
    rw [hL, pow_add, pow_add]
    have : 0 < 2 ^ M * 2 ^ i := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    omega
  rw [logFactor, hlog, Nat.mul_comm a, pow_mul]
  exact Nat.pow_le_pow_left hbase a
private theorem matrixNumerator_geometric_bound (c b w a i : ℕ) :
    2 ^ (i + 1) * (weight c b w i * threshold c b w i ^ 2 *
      logFactor a (width (widthExponent (growthExponent c b w) a) i)) ≤
        width (widthExponent (growthExponent c b w) a) i := by
  let K := growthExponent c b w
  let M := widthAux K a
  let L := widthExponent K a
  have hwid : weightExponent c b w i + c + b + i + 1 = K * 2 ^ i := weightExponent_identity c b w i
  have hW : weight c b w i ≤ 2 ^ (K * 2 ^ i) := Nat.pow_le_pow_right (by decide) (by omega)
  have hk : threshold c b w i ≤ 2 ^ (K * 2 ^ i) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlog := logFactor_le K a i
  have hi : i + 1 ≤ 2 ^ i := Nat.lt_two_pow_self
  have hL : 3 * K + a * (M + 3) + 2 ≤ L := widthExponent_large K a
  have hexp : i + 1 + (K * 2 ^ i + 2 * (K * 2 ^ i) + a * (M + i + 2)) ≤ L * 2 ^ i := by
    have : a * (M + i + 2) ≤ a * ((M + 3) * 2 ^ i) :=
      Nat.mul_le_mul_left a (by nlinarith [Nat.one_le_two_pow (n := i)])
    nlinarith
  refine (show _ ≤ 2 ^ (i + 1) * (2 ^ (K * 2 ^ i) * (2 ^ (K * 2 ^ i)) ^ 2 *
      2 ^ (a * (M + i + 2))) by gcongr).trans ?_
  rw [← pow_mul, Nat.mul_comm (K * 2 ^ i) 2, ← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) hexp
private theorem activeBands_mul_width_le (m D : ℕ) : activeBands m D * D ≤ 2 * m := by
  unfold activeBands
  split_ifs with hactive
  · rcases Nat.eq_zero_or_pos D with rfl | h0
    · simp
    · exact (Nat.ceilDiv_mul_lt h0).le.trans (by omega)
  · simp
private theorem sum_mul_inverse_two_pow_succ_le (C : ℝ) (hC : 0 ≤ C) (J : ℕ) :
    ∑ i ∈ Finset.range J, C * ((1 : ℝ) / 2 ^ (i + 1)) ≤ C := by
  have h : ∑ i ∈ Finset.range J, C * ((1 : ℝ) / 2 ^ (i + 1)) = C - C / 2 ^ J := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  exact h.trans_le (sub_le_self C (by positivity))
private noncomputable def stepError (m c b w a L : ℕ) (N : ℝ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ c *
    (N / threshold c b w i +
      (activeBands m (width L i) : ℝ) * (threshold c b w i : ℝ) ^ 2 *
        logFactor a (width L i) +
      (activeBands m (width L i) : ℝ) * width L i / threshold c b w i)
private theorem weight_mul_stepError_le (m c b w a i : ℕ) (N : ℝ) :
    (weight c b w i : ℝ) * stepError m c b w a (widthExponent (growthExponent c b w) a) N i ≤
      (2 : ℝ) ^ c * (2 * N / (2 : ℝ) ^ b + 2 * (m : ℝ) + 4 * (m : ℝ) / (2 : ℝ) ^ b) *
        ((1 : ℝ) / 2 ^ (i + 1)) := by
  let L := widthExponent (growthExponent c b w) a
  have hratio : (weight c b w i : ℝ) / threshold c b w i =
      2 / (2 : ℝ) ^ b * (1 / 2 ^ (i + 1)) := by
    unfold weight threshold
    push_cast
    rw [pow_add, pow_add, pow_succ]
    field_simp
  have hband : (activeBands m (width L i) : ℝ) * width L i ≤ 2 * (m : ℝ) := by
    exact_mod_cast activeBands_mul_width_le m (width L i)
  have hnum : (2 : ℝ) ^ (i + 1) * ((weight c b w i : ℝ) * (threshold c b w i : ℝ) ^ 2 *
      logFactor a (width L i)) ≤ width L i := by
    exact_mod_cast matrixNumerator_geometric_bound c b w a i
  have hmat : (weight c b w i : ℝ) * ((activeBands m (width L i) : ℝ) *
      (threshold c b w i : ℝ) ^ 2 * logFactor a (width L i)) ≤
      2 * (m : ℝ) * (1 / 2 ^ (i + 1)) := by
    have hmul := mul_le_mul hband hnum (by positivity) (by positivity)
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right (by linarith)
      (Nat.cast_pos.mpr (Nat.pow_pos (by decide)) : (0 : ℝ) < width L i)
  have hbdry : (weight c b w i : ℝ) * ((activeBands m (width L i) : ℝ) * width L i /
      threshold c b w i) ≤ 4 * (m : ℝ) / (2 : ℝ) ^ b * (1 / 2 ^ (i + 1)) := by
    rw [← mul_div_assoc, mul_div_right_comm]
    refine (show _ ≤ (weight c b w i : ℝ) / threshold c b w i * (2 * (m : ℝ)) by gcongr).trans_eq ?_
    rw [hratio]
    ring
  have h1 : (weight c b w i : ℝ) * (N / threshold c b w i) =
      2 * N / (2 : ℝ) ^ b * (1 / 2 ^ (i + 1)) := by
    rw [← mul_div_assoc, mul_div_right_comm, hratio]
    ring
  have hsum := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h1.le hmat) hbdry) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ c)
  have hlhs : (weight c b w i : ℝ) * stepError m c b w a L N i =
      (2 : ℝ) ^ c * ((weight c b w i : ℝ) * (N / threshold c b w i) +
        (weight c b w i : ℝ) * ((activeBands m (width L i) : ℝ) *
          (threshold c b w i : ℝ) ^ 2 * logFactor a (width L i)) +
        (weight c b w i : ℝ) * ((activeBands m (width L i) : ℝ) * width L i /
          threshold c b w i)) := by
    dsimp only [stepError]
    ring
  rw [hlhs]
  exact hsum.trans_eq (by ring)
private theorem scheduled_contraction_bound (m c b w a J : ℕ) (N : ℝ) (E : ℕ → ℝ)
    (hN : 0 ≤ N)
    (hstep : ∀ i < J, E i ≤
      (2 : ℝ) ^ c * (threshold c b w i : ℝ) * E (i + 1) +
        stepError m c b w a (widthExponent (growthExponent c b w) a) N i)
    (hterminal : E J = 0) :
    (2 : ℝ) ^ w * E 0 ≤ (2 : ℝ) ^ c *
      (2 * N / (2 : ℝ) ^ b + 2 * (m : ℝ) + 4 * (m : ℝ) / (2 : ℝ) ^ b) := by
  let L := widthExponent (growthExponent c b w) a
  have hunroll := weighted_contraction_sum_bound E (fun i => weight c b w i)
    (fun i => (2 : ℝ) ^ c * threshold c b w i) (stepError m c b w a L N) J
    (fun i => by positivity) hstep fun i _ => by
      rw [weight_succ]
      push_cast
      ring
  have hW0 : (weight c b w 0 : ℝ) = (2 : ℝ) ^ w := by
    simp only [weight, weightExponent, Nat.cast_pow, Nat.cast_ofNat]
  rw [hterminal, mul_zero, zero_add, hW0] at hunroll
  exact hunroll.trans ((Finset.sum_le_sum fun i _ => weight_mul_stepError_le m c b w a i N).trans
    (sum_mul_inverse_two_pow_succ_le _ (by positivity) J))
private theorem logFactor_mono (a : ℕ) {d e : ℕ} (hde : d ≤ e) :
    logFactor a d ≤ logFactor a e :=
  Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.log_mono_right (by omega)) 1) a
private theorem width_two_le (K a i : ℕ) : 2 ≤ width (widthExponent K a) i := by
  unfold width widthExponent
  exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))
private theorem profile_contraction_step (m c b w a : ℕ) (N : ℝ) (F : ℕ → ℝ)
    (hb : 1 ≤ b) (hN : 0 ≤ N) (hterminal : ∀ D, m ≤ D → F D = 0)
    (hgrid : ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ m ⌈/⌉ D → 2 ≤ k →
      F D ≤ (2 : ℝ) ^ c *
        ((k : ℝ) * F (D * d) + N / k +
          ((m ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
          ((m ⌈/⌉ D : ℕ) : ℝ) * d / k)) (i : ℕ) :
    F (width (widthExponent (growthExponent c b w) a) i) ≤
      (2 : ℝ) ^ c * (threshold c b w i : ℝ) *
          F (width (widthExponent (growthExponent c b w) a) (i + 1)) +
        stepError m c b w a (widthExponent (growthExponent c b w) a) N i := by
  let L := widthExponent (growthExponent c b w) a
  let D := width L i
  by_cases hDm : D < m
  · let n := m ⌈/⌉ D
    let k := threshold c b w i
    let d := min D n
    have hD : 0 < D := Nat.pow_pos (by decide)
    have hk2 : 2 ≤ k :=
      (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have := Nat.le_ceilDiv_mul (a := m) hD
      nlinarith
    have hFn : F (D * d) ≤ F (width L (i + 1)) := by
      by_cases hDn : D ≤ n
      · rw [show d = D from min_eq_left hDn, width_succ]
      · have hmDn : m ≤ D * n := Nat.mul_comm D n ▸ Nat.le_ceilDiv_mul hD
        rw [show d = n from min_eq_right (le_of_not_ge hDn), hterminal _ hmDn, hterminal _
          ((width_succ L i).symm ▸ hmDn.trans (Nat.mul_le_mul_left D (le_of_not_ge hDn)))]
    have hdD : d ≤ D := min_le_left _ _
    have hlog : (logFactor a d : ℝ) ≤ logFactor a D := by exact_mod_cast logFactor_mono a hdD
    have hstep := (hgrid D d k hD (le_min (width_two_le _ _ _) hn2) (min_le_right _ _) hk2).trans
      (show _ ≤ (2 : ℝ) ^ c * ((k : ℝ) * F (width L (i + 1)) + N / k +
        (n : ℝ) * (k : ℝ) ^ 2 * logFactor a D + (n : ℝ) * D / k) by gcongr)
    dsimp only [stepError, activeBands]
    rw [if_pos hDm]
    dsimp only [k, D] at hstep ⊢
    linarith
  · rw [hterminal D (le_of_not_gt hDm),
      hterminal _ ((le_of_not_gt hDm).trans
        ((width_succ L i).symm ▸ Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))]
    simp only [mul_zero, zero_add]
    unfold stepError
    positivity
private def scheduleB (c C₀ : ℕ) : ℕ := 16 * 2 ^ c * C₀
private def scheduleD0 (c a C₀ : ℕ) : ℕ :=
  let b := scheduleB c C₀
  width (widthExponent (growthExponent c b (c + b)) a) 0
private noncomputable def scheduleLinear (c a C₀ : ℕ) : ℝ :=
  let B : ℝ := ((2 ^ scheduleB c C₀ : ℕ) : ℝ)
  let D₀ := scheduleD0 c a C₀
  1 + (2 : ℝ) ^ c * (B ^ 2 * logFactor a D₀ + (D₀ : ℝ) / B + 2 + 4 / B)
private theorem linear_bound_from_step_coef {c C₀ : ℕ} (hC₀ : 0 < C₀)
    {m : ℕ} {N G linear : ℝ} (hN : 0 ≤ N)
    (hcount : N ≤ (C₀ : ℝ) * ((m : ℝ) + G))
    (hpre : G ≤ linear * (m : ℝ) + (3 * (2 : ℝ) ^ c / (2 ^ scheduleB c C₀ : ℕ)) * N) :
    N ≤ (4 * (C₀ : ℝ) * (linear + 1) / 3) * (m : ℝ) := by
  have hBlarge : 16 * (2 : ℝ) ^ c * C₀ ≤ (2 ^ scheduleB c C₀ : ℕ) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := scheduleB c C₀)).le
  have hcoef : 3 * (2 : ℝ) ^ c / (2 ^ scheduleB c C₀ : ℕ) ≤ 1 / (4 * (C₀ : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hBlarge, show (0 : ℝ) ≤ (2 : ℝ) ^ c * C₀ by positivity]
  have hmult := mul_le_mul_of_nonneg_left
    (hpre.trans (by gcongr : _ ≤ linear * (m : ℝ) + 1 / (4 * (C₀ : ℝ)) * N))
    (by positivity : 0 ≤ 4 * (C₀ : ℝ))
  rw [mul_add, one_div_mul_eq_div, mul_div_cancel₀ N (by positivity : (4 * (C₀ : ℝ)) ≠ 0)] at hmult
  nlinarith
private theorem scheduleLinear_ge_one (c a C₀ : ℕ) : 1 ≤ scheduleLinear c a C₀ := by
  have bound (D b : ℕ) : 1 ≤ 1 + (2 : ℝ) ^ c *
      (((2 ^ b : ℕ) : ℝ) ^ 2 * logFactor a D + (D : ℝ) / (2 ^ b : ℕ) + 2 +
        4 / (2 ^ b : ℕ)) := by
    apply le_add_of_nonneg_right
    positivity
  exact bound (scheduleD0 c a C₀) (scheduleB c C₀)

set_option maxHeartbeats 2000000 in
theorem exists_linear_constant_of_grid_step (c a C₀ : ℕ) :
    ∃ A : ℝ, ∀ (m : ℕ) (N G : ℝ) (F : ℕ → ℝ),
      N ≤ (C₀ : ℝ) * ((m : ℝ) + G) → G ≤ (m : ℝ) + F 1 →
      (∀ D, m ≤ D → F D = 0) →
      (∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ m ⌈/⌉ D → 2 ≤ k →
        F D ≤ (2 : ℝ) ^ c *
          ((k : ℝ) * F (D * d) + N / k +
            ((m ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
            ((m ⌈/⌉ D : ℕ) : ℝ) * d / k)) →
      N ≤ A * (m : ℝ) := by
  by_cases hC₀ : C₀ = 0
  · subst hC₀
    exact ⟨0, fun _ _ _ _ hcount _ _ _ => by simpa only [Nat.cast_zero, zero_mul] using hcount⟩
  have hC₀pos : 0 < C₀ := Nat.pos_of_ne_zero hC₀
  refine ⟨4 * (C₀ : ℝ) * (scheduleLinear c a C₀ + 1) / 3,
    fun m N G F hcount hG hterminal hgrid => ?_⟩
  by_cases hN : 0 ≤ N
  · rcases lt_trichotomy m 1 with hm0 | rfl | hm2
    · obtain rfl : m = 0 := by omega
      have hG0 : G ≤ 0 := by simpa only [Nat.cast_zero, hterminal 1 (by decide), add_zero] using hG
      simp only [Nat.cast_zero, zero_add, mul_zero] at hcount ⊢
      nlinarith [show (0 : ℝ) ≤ C₀ by positivity]
    · have hG1 : G ≤ 1 := by simpa only [Nat.cast_one, hterminal 1 le_rfl, add_zero] using hG
      have hlin : 0 ≤ scheduleLinear c a C₀ - 1 := by
        exact sub_nonneg.mpr (scheduleLinear_ge_one c a C₀)
      simp only [Nat.cast_one, mul_one] at hcount ⊢
      nlinarith [show (0 : ℝ) ≤ C₀ by positivity]
    · let b := scheduleB c C₀
      let B := 2 ^ b
      let D₀ := scheduleD0 c a C₀
      have hbpos : 0 < b := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hC₀pos
      have hB₂ : 2 ≤ B :=
        (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hFd : F (min m D₀) = F D₀ := by
        by_cases hmD₀ : m ≤ D₀
        · rw [min_eq_left hmD₀, hterminal m le_rfl, hterminal D₀ hmD₀]
        · rw [min_eq_right (le_of_not_ge hmD₀)]
      have hfirst := hgrid 1 (min m D₀) B (by decide) (le_min hm2 (width_two_le _ _ 0))
        (by simpa only [ceilDiv_one] using min_le_left m D₀) hB₂
      rw [one_mul, ceilDiv_one, hFd] at hfirst
      have hlog : (logFactor a (min m D₀) : ℝ) ≤ logFactor a D₀ := by
        exact_mod_cast logFactor_mono a (min_le_right m D₀)
      have hminD : ((min m D₀ : ℕ) : ℝ) ≤ D₀ := by exact_mod_cast min_le_right m D₀
      have hstep : F 1 ≤ (2 : ℝ) ^ c *
          ((B : ℝ) * F D₀ + N / B + (m : ℝ) * (B : ℝ) ^ 2 * logFactor a D₀ + (m : ℝ) * D₀ / B) :=
        hfirst.trans (by gcongr)
      have htermM : m ≤ width (widthExponent (growthExponent c b (c + b)) a) m :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
          (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by
            unfold widthExponent
            exact Nat.one_le_two_pow))))
      have htail := scheduled_contraction_bound m c b (c + b) a m N
        (fun i => F (width (widthExponent (growthExponent c b (c + b)) a) i)) hN
        (fun i _ => profile_contraction_step m c b (c + b) a N F hbpos hN hterminal hgrid i)
        (hterminal _ htermM)
      have hBcast : (2 : ℝ) ^ b = (B : ℝ) := by simp only [B, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_add, hBcast] at htail
      refine linear_bound_from_step_coef (c := c) hC₀pos hN hcount ?_
      dsimp only [scheduleLinear, scheduleD0, b, B, D₀] at hstep htail ⊢
      simp only [div_eq_mul_inv] at hstep htail ⊢
      nlinarith only [hG, hstep, htail]
  · have : 0 ≤ scheduleLinear c a C₀ := by
      exact zero_le_one.trans (scheduleLinear_ge_one c a C₀)
    exact (le_of_not_ge hN).trans (by positivity)
end Cslib.DataStructure.SplayTree.Geometry.Multiscale
end

-- CslibFrontier.Foundations.Data.Nat.BigOperators
section
namespace Nat
theorem sum_sub_one_le_prod_sub_one {ι : Type*} (t : Finset ι) {m : ι → ℕ}
    (hm : ∀ i ∈ t, 0 < m i) : ∑ i ∈ t, (m i - 1) ≤ ∏ i ∈ t, m i - 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ih := ih fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hP : 0 < ∏ i ∈ t, m i := Finset.prod_pos fun j hj => hm j (Finset.mem_insert_of_mem hj)
    have ha' := hm a (Finset.mem_insert_self a t)
    have key : m a + ∏ i ∈ t, m i ≤ m a * ∏ i ∈ t, m i + 1 := by nlinarith
    omega
theorem sum_div_le_sum_div {ι : Type*} (s : Finset ι) (f : ι → ℕ) (d : ℕ) :
    ∑ i ∈ s, f i / d ≤ (∑ i ∈ s, f i) / d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Nat.add_le_add_left ih _).trans Nat.div_add_div_le_add_div
theorem sum_fin_two_pow (n : ℕ) : (∑ i : Fin n, 2 ^ i.val) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
theorem sum_Ico_lt_of_four_pow_mul_le (k M : ℕ) (hM : 0 < M) (f : ℕ → ℕ)
    (hf : ∀ s ∈ Finset.Ico 1 (k + 1), 4 ^ s * f s ≤ M) :
    ∑ s ∈ Finset.Ico 1 (k + 1), f s < M := by
  have hscaled : ∀ n : ℕ, (∀ s ∈ Finset.Ico 1 (n + 1), 4 ^ s * f s ≤ M) →
      3 * 4 ^ n * ∑ s ∈ Finset.Ico 1 (n + 1), f s ≤ (4 ^ n - 1) * M := fun n => by
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hih := ih fun s hs =>
        hn s (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hs).1,
          by have := (Finset.mem_Ico.1 hs).2; omega⟩)
      have hlast : 4 ^ (n + 1) * f (n + 1) ≤ M :=
        hn (n + 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
      have hIco : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
        ext s
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.sum_insert (by simp)]
      have hpow_pos : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
      have hstep : 3 * 4 ^ (n + 1) * (f (n + 1) + ∑ s ∈ Finset.Ico 1 (n + 1), f s) =
          3 * (4 ^ (n + 1) * f (n + 1)) + 4 * (3 * 4 ^ n * ∑ s ∈ Finset.Ico 1 (n + 1), f s) := by
        rw [pow_succ]
        ring
      have hbound : 3 * M + 4 * ((4 ^ n - 1) * M) = (4 ^ (n + 1) - 1) * M := by
        have h1 : 3 + 4 * (4 ^ n - 1) = 4 ^ (n + 1) - 1 := by
          rw [pow_succ]
          omega
        rw [← h1]
        ring
      nlinarith
  have h4pos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  have hlt : 3 * 4 ^ k * ∑ s ∈ Finset.Ico 1 (k + 1), f s < 3 * 4 ^ k * M :=
    (hscaled k hf).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hM)
  exact Nat.lt_of_mul_lt_mul_left hlt
end Nat
end

-- CslibFrontier.Foundations.Data.Finset.Rank
section
namespace Finset
variable {α : Type*} [LinearOrder α]
def orderedRank (s : Finset α) (x : α) : ℕ :=
  (s.filter (· < x)).card
theorem orderedRank_mono (s : Finset α) : Monotone (orderedRank s) := fun _ _ hxy =>
  card_le_card fun _ hz =>
    let ⟨hzs, hzx⟩ := mem_filter.1 hz
    mem_filter.2 ⟨hzs, lt_of_lt_of_le hzx hxy⟩
theorem orderedRank_le_card (s : Finset α) (x : α) : orderedRank s x ≤ s.card :=
  card_filter_le _ _
theorem orderedRank_strictMonoOn (s : Finset α) : StrictMonoOn (orderedRank s) s := by
  intro x hx y _ hxy
  exact card_lt_card
    ⟨fun z hz => mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.trans hxy⟩,
     fun hsub => lt_irrefl x (mem_filter.1 (hsub (mem_filter.2 ⟨hx, hxy⟩))).2⟩
private theorem orderedRank_lt_card {s : Finset α} {x : α} (hx : x ∈ s) :
    orderedRank s x < s.card :=
  card_lt_card ⟨filter_subset _ _, fun hsub => lt_irrefl x (mem_filter.1 (hsub hx)).2⟩
theorem orderedRank_eq_iff_disjoint_Ico {s : Finset α} {x y : α} (hxy : x ≤ y) :
    orderedRank s x = orderedRank s y ↔ Disjoint (s : Set α) (Set.Ico x y) := by
  have hsub : s.filter (· < x) ⊆ s.filter (· < y) := fun z hz =>
    let ⟨hzs, hzx⟩ := mem_filter.1 hz
    mem_filter.2 ⟨hzs, lt_of_lt_of_le hzx hxy⟩
  rw [Set.disjoint_left]
  constructor
  · intro hcard z hzs hzx
    have heq : s.filter (· < x) = s.filter (· < y) := eq_of_subset_of_card_le hsub hcard.ge
    have hzleft : z ∈ s.filter (· < x) := heq ▸ mem_filter.2 ⟨hzs, hzx.2⟩
    exact (not_lt_of_ge hzx.1) (mem_filter.1 hzleft).2
  · intro hdisj
    apply congrArg Finset.card
    ext z
    simp only [mem_filter]
    exact ⟨fun ⟨hzs, hzx⟩ => ⟨hzs, lt_of_lt_of_le hzx hxy⟩, fun ⟨hzs, hzy⟩ =>
      ⟨hzs, by_contra fun hnot => hdisj hzs ⟨le_of_not_gt hnot, hzy⟩⟩⟩
theorem image_orderedRank (s : Finset α) : s.image (orderedRank s) = range s.card := by
  refine eq_of_subset_of_card_le (fun n hn => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hn
    exact mem_range.2 (orderedRank_lt_card hx)
  · rw [card_image_of_injOn (orderedRank_strictMonoOn s).injOn, card_range]
def orderedChunkIndex (W : Finset α) (k : ℕ) (x : α) : ℕ :=
  W.orderedRank x / k
def orderedChunk (W : Finset α) (k i : ℕ) : Finset α :=
  W.filter fun x => orderedChunkIndex W k x = i
@[simp] theorem mem_orderedChunk {W : Finset α} {k i : ℕ} {x : α} :
    x ∈ orderedChunk W k i ↔ x ∈ W ∧ orderedChunkIndex W k x = i := by
  simp [orderedChunk]
private theorem orderedChunkIndex_mono (W : Finset α) (k : ℕ) :
    Monotone (orderedChunkIndex W k) :=
  fun _ _ hxy => Nat.div_le_div_right (orderedRank_mono W hxy)
theorem mem_orderedChunk_self {W : Finset α} (k : ℕ) {x : α} (hx : x ∈ W) :
    x ∈ orderedChunk W k (orderedChunkIndex W k x) :=
  mem_orderedChunk.mpr ⟨hx, rfl⟩
theorem mem_orderedChunk_of_between {W : Finset α} {k i : ℕ} {x y z : α}
    (hx : x ∈ orderedChunk W k i) (hz : z ∈ orderedChunk W k i) (hyW : y ∈ W)
    (hxy : x ≤ y) (hyz : y ≤ z) :
    y ∈ orderedChunk W k i := by
  obtain ⟨_, hxid⟩ := mem_orderedChunk.mp hx
  obtain ⟨_, hzid⟩ := mem_orderedChunk.mp hz
  have hlow := orderedChunkIndex_mono W k hxy
  have hhigh := orderedChunkIndex_mono W k hyz
  exact mem_orderedChunk.mpr ⟨hyW, by omega⟩
theorem orderedChunk_lt_of_index_lt {W : Finset α} {k i j : ℕ} {x y : α}
    (hx : x ∈ orderedChunk W k i) (hy : y ∈ orderedChunk W k j) (hij : i < j) : x < y := by
  obtain ⟨_, hxid⟩ := mem_orderedChunk.mp hx
  obtain ⟨_, hyid⟩ := mem_orderedChunk.mp hy
  by_contra hnot
  have := orderedChunkIndex_mono W k (le_of_not_gt hnot)
  omega
theorem card_orderedChunk_le (W : Finset α) {k : ℕ} (hk : 0 < k) (i : ℕ) :
    (orderedChunk W k i).card ≤ k := by
  classical
  have hsub :
      (orderedChunk W k i).image (orderedRank W) ⊆ Ico (i * k) ((i + 1) * k) := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    have hid : orderedRank W x / k = i := (mem_orderedChunk.mp hx).2
    have hlo := Nat.div_mul_le_self (orderedRank W x) k
    have hhi := Nat.lt_mul_div_succ (orderedRank W x) hk
    rw [hid] at hlo hhi
    exact mem_Ico.mpr ⟨hlo, by simpa only [Nat.mul_comm] using hhi⟩
  have hinj : Set.InjOn (orderedRank W) (orderedChunk W k i) := fun x hx y hy hxy =>
    (orderedRank_strictMonoOn W).injOn (mem_orderedChunk.mp hx).1 (mem_orderedChunk.mp hy).1 hxy
  calc
    (orderedChunk W k i).card = ((orderedChunk W k i).image (orderedRank W)).card :=
      (card_image_of_injOn hinj).symm
    _ ≤ (Ico (i * k) ((i + 1) * k)).card := card_le_card hsub
    _ = k := by simp only [Nat.card_Ico, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
private theorem card_image_orderedChunkIndex_le (W : Finset α) (k : ℕ) (M : Finset α) :
    (M.image (orderedChunkIndex W k)).card ≤ 1 + W.card / k := by
  classical
  have hsub : M.image (orderedChunkIndex W k) ⊆ range (W.card / k + 1) := by
    intro i hi
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    apply mem_range.mpr
    have hle : orderedRank W x / k ≤ W.card / k := Nat.div_le_div_right (orderedRank_le_card W x)
    change orderedRank W x / k < W.card / k + 1
    omega
  simpa only [card_range, Nat.add_comm] using card_le_card hsub
theorem sum_card_image_orderedChunkIndex_le {ι : Type*}
    (V : Finset ι) (W M : ι → Finset α) (k : ℕ) :
    (∑ v ∈ V, ((M v).image (orderedChunkIndex (W v) k)).card) ≤
      V.card + (∑ v ∈ V, (W v).card) / k := by
  calc
    _ ≤ ∑ v ∈ V, (1 + (W v).card / k) :=
      sum_le_sum fun v _ => card_image_orderedChunkIndex_le (W v) k (M v)
    _ = V.card + ∑ v ∈ V, (W v).card / k := by
      rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one]
    _ ≤ _ := Nat.add_le_add_left (Nat.sum_div_le_sum_div V (fun v => (W v).card) k) _
end Finset
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.UniformGrid
section
namespace Cslib.DataStructure.SplayTree.Geometry
def occupiedColumns {α β : Type*} [DecidableEq α] [DecidableEq β]
    (occupied : Finset (α × β)) (r : β) : Finset α :=
  (occupied.filter fun p => p.2 = r).image Prod.fst
def gapIndex {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (r : β) (x : α) : ℕ :=
  Finset.orderedRank (occupiedColumns occupied r) x
def uniformKeyBand {n : ℕ} (D : ℕ) (x : Fin n) : ℕ := x.val / D
def uniformTimeBand (D : ℕ) (t : ℤ) : ℕ := (t - 1).toNat / D
def uniformOccupied {n : ℕ} (X : List (Fin n)) (D : ℕ) : Finset (ℕ × ℕ) :=
  (initialGrid X).image fun p => (uniformKeyBand D p.1, uniformTimeBand D p.2)
theorem uniformKeyBand_monotone {n : ℕ} (D : ℕ) : Monotone (@uniformKeyBand n D) :=
  fun _ _ hxy => Nat.div_le_div_right hxy
theorem uniformTimeBand_monotone (D : ℕ) : Monotone (uniformTimeBand D) :=
  fun s t hst => Nat.div_le_div_right (Int.toNat_le_toNat (by omega : s - 1 ≤ t - 1))
theorem uniformKeyBand_mul {n : ℕ} (D d : ℕ) (x : Fin n) :
    uniformKeyBand (D * d) x = uniformKeyBand D x / d :=
  (Nat.div_div_eq_div_mul x.val D d).symm
theorem uniformTimeBand_mul (D d : ℕ) (t : ℤ) :
    uniformTimeBand (D * d) t = uniformTimeBand D t / d :=
  (Nat.div_div_eq_div_mul (t - 1).toNat D d).symm
theorem uniformOccupied_mul {n : ℕ} (X : List (Fin n)) (D d : ℕ) :
    uniformOccupied X (D * d) =
      (uniformOccupied X D).image fun q => (q.1 / d, q.2 / d) := by
  simp only [uniformOccupied, Finset.image_image, Function.comp_def,
    uniformKeyBand_mul, uniformTimeBand_mul]
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
section
namespace Cslib.DataStructure.SplayTree.Geometry
open Cslib.PermutationPattern
def RightRaysDisjoint {n : ℕ} (X : List (Fin n)) (p q : Point n) : Prop :=
  p.1 ≤ accessColAt X q ∨ q.1 ≤ accessColAt X p
theorem right_representatives_separated {n : ℕ} {G : History n}
    {raw x y : Fin n} {s t : ℤ}
    (hxy : x < y) (hsource : (x, s) ∈ G)
    (hydate : colHeightBelow G y t = s)
    (hyrecord : StrictPreviousRecord G raw y t) :
    x < raw := by
  by_contra h
  have hrawx : raw ≤ x := le_of_not_gt h
  have hrawy : raw < y := lt_of_le_of_lt hrawx hxy
  have hkey : keyBetween raw y x :=
    (keyBetween_iff_of_le (le_of_lt hrawy)).mpr ⟨hrawx, le_of_lt hxy⟩
  have hlt := hyrecord.2.2 x hkey (ne_of_lt hxy)
  have hst : s < t := hydate ▸ (colHeightBelow_mem_of_pos hyrecord.2.1).2
  have hle := le_colHeightBelow_of_mem hsource hst
  omega
theorem raw_between_of_rightRaysDisjoint {n : ℕ} {X : List (Fin n)}
    {p q : Point n} (hp : accessColAt X p < p.1) (hq : accessColAt X q < q.1)
    (hpq : p.1 < q.1) (hdisj : RightRaysDisjoint X p q) :
    p.1 ≤ accessColAt X q ∧ accessColAt X q < q.1 :=
  ⟨hdisj.resolve_right (not_le_of_gt (lt_trans hp hpq)), hq⟩
def sourceBand {n : ℕ} (G : History n) (D : ℕ) (p : Point n) : ℕ :=
  uniformTimeBand D (colHeightBelow G p.1 p.2)
theorem sourceBand_mul {n : ℕ} (G : History n) (D d : ℕ) (p : Point n) :
    sourceBand G (D * d) p = sourceBand G D p / d := by
  simp only [sourceBand, uniformTimeBand_mul]
def sourceCell {n : ℕ} (G : History n) (D : ℕ) (p : Point n) : ℕ × ℕ :=
  (uniformKeyBand D p.1, sourceBand G D p)
def sourceVertex {n : ℕ} (X : List (Fin n)) (D : ℕ) (G : History n) (p : Point n) :
    ℕ × ℕ :=
  (sourceBand G D p, gapIndex (uniformOccupied X D) (sourceBand G D p) (uniformKeyBand D p.1))
structure IsCoarseRightwardFamily {n : ℕ} (X : List (Fin n)) (D : ℕ) (G : History n)
    (E : Finset (Point n)) : Prop where
  width_pos : 0 < D
  subset_strictlyVisible : E ⊆ strictlyVisible X G
  rightward : ∀ p ∈ E, accessColAt X p < p.1
  source_empty : ∀ p ∈ E, sourceCell G D p ∉ uniformOccupied X D
  receipt_after : ∀ p ∈ E, sourceBand G D p < uniformTimeBand D p.2
  rays_disjoint : ∀ p ∈ E, ∀ q ∈ E, p ≠ q →
    sourceVertex X D G p = sourceVertex X D G q → RightRaysDisjoint X p q
  key_band_inj : ∀ p ∈ E, ∀ q ∈ E,
    sourceVertex X D G p = sourceVertex X D G q →
    uniformKeyBand D p.1 = uniformKeyBand D q.1 → p = q
theorem IsCoarseRightwardFamily.mono {n : ℕ} {X : List (Fin n)} {D : ℕ}
    {G : History n} {E E' : Finset (Point n)}
    (hE : IsCoarseRightwardFamily X D G E) (hsub : E' ⊆ E) :
    IsCoarseRightwardFamily X D G E' where
  width_pos := hE.width_pos
  subset_strictlyVisible := hsub.trans hE.subset_strictlyVisible
  rightward := fun p hp => hE.rightward p (hsub hp)
  source_empty := fun p hp => hE.source_empty p (hsub hp)
  receipt_after := fun p hp => hE.receipt_after p (hsub hp)
  rays_disjoint := fun p hp q hq => hE.rays_disjoint p (hsub hp) q (hsub hq)
  key_band_inj := fun p hp q hq => hE.key_band_inj p (hsub hp) q (hsub hq)
private theorem empty_coarseRightwardFamily {n : ℕ} (X : List (Fin n)) {D : ℕ}
    (hD : 0 < D) (G : History n) : IsCoarseRightwardFamily X D G ∅ where
  width_pos := hD
  subset_strictlyVisible := Finset.empty_subset _
  rightward := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  source_empty := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  receipt_after := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  rays_disjoint := fun _ hp => False.elim (Finset.notMem_empty _ hp)
  key_band_inj := fun _ hp => False.elim (Finset.notMem_empty _ hp)
open scoped Classical in
noncomputable def rightwardFamilies {n : ℕ} (X : List (Fin n)) (D : ℕ) (G : History n) :
    Finset (Finset (Point n)) :=
  (strictlyVisible X G).powerset.filter (IsCoarseRightwardFamily X D G)
theorem mem_rightwardFamilies {n : ℕ} {X : List (Fin n)} {D : ℕ} {G : History n}
    {E : Finset (Point n)} :
    E ∈ rightwardFamilies X D G ↔ IsCoarseRightwardFamily X D G E := by
  classical
  exact Finset.mem_filter.trans
    ⟨And.right, fun h => ⟨Finset.mem_powerset.mpr h.subset_strictlyVisible, h⟩⟩
noncomputable def rightwardProfile {n : ℕ} (X : List (Fin n)) (D : ℕ)
    (G : History n) : ℕ :=
  (rightwardFamilies X D G).sup Finset.card
noncomputable def twoDirectionProfile {n : ℕ} (X : List (Fin n)) (D : ℕ)
    (G : History n) : ℕ :=
  rightwardProfile X D G + rightwardProfile (X.map Fin.rev) D (reflectHistory G)
private theorem eq_empty_of_length_le {n : ℕ} {X : List (Fin n)} {D : ℕ} {G : History n}
    {E : Finset (Point n)} (hweak : WeaklyVisible X G) (hE : IsCoarseRightwardFamily X D G E)
    (hD : X.length ≤ D) : E = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hpG : p ∈ G := strictlyVisible_subset X G (hE.subset_strictlyVisible hp)
  obtain ⟨hlo, hhi⟩ := hweak.row_bounds hpG
  have hidx : (p.2 - 1).toNat < D := by omega
  have hafter := hE.receipt_after p hp
  rw [uniformTimeBand, Nat.div_eq_of_lt hidx] at hafter
  omega
private theorem rightwardProfile_eq_zero_of_length_le {n : ℕ} {X : List (Fin n)}
    {G : History n} (hweak : WeaklyVisible X G) {D : ℕ} (hD : X.length ≤ D) :
    rightwardProfile X D G = 0 := by
  rw [rightwardProfile]
  exact Nat.eq_zero_of_le_zero <| Finset.sup_le fun E hE => by
    rw [eq_empty_of_length_le hweak (mem_rightwardFamilies.mp hE) hD, Finset.card_empty]
private theorem twoDirectionProfile_eq_zero_of_length_le {n : ℕ} {X : List (Fin n)}
    {G : History n} (hweak : WeaklyVisible X G) {D : ℕ} (hD : X.length ≤ D) :
    twoDirectionProfile X D G = 0 := by
  rw [twoDirectionProfile, rightwardProfile_eq_zero_of_length_le hweak hD,
    rightwardProfile_eq_zero_of_length_le (weaklyVisible_reflectHistory hweak)
      (by simpa only [List.length_map] using hD)]
def RightwardGridStep {n : ℕ} (X : List (Fin n)) (G : History n) (C a : ℕ) : Prop :=
  ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ X.length ⌈/⌉ D → 2 ≤ k →
    ∀ E, IsCoarseRightwardFamily X D G E →
      ∃ E' ⊆ E, IsCoarseRightwardFamily X (D * d) G E' ∧
        (E.card : ℝ) ≤ (C : ℝ) *
          ((k : ℝ) * E'.card + (G.card : ℝ) / k +
            ((X.length ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * Multiscale.logFactor a d +
            ((X.length ⌈/⌉ D : ℕ) : ℝ) * d / k)
private theorem rightwardProfile_le_step {n C a : ℕ}
    {X : List (Fin n)} {G : History n} (hgrid : RightwardGridStep X G C a)
    {D d k : ℕ} (hD : 0 < D) (hd : 2 ≤ d) (hfactor : d ≤ X.length ⌈/⌉ D) (hk : 2 ≤ k) :
    (rightwardProfile X D G : ℝ) ≤ (C : ℝ) *
      ((k : ℝ) * rightwardProfile X (D * d) G + (G.card : ℝ) / k +
        ((X.length ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * Multiscale.logFactor a d +
        ((X.length ⌈/⌉ D : ℕ) : ℝ) * d / k) := by
  have hne : (rightwardFamilies X D G).Nonempty :=
    ⟨∅, mem_rightwardFamilies.mpr (empty_coarseRightwardFamily X hD G)⟩
  obtain ⟨E, hEmem, hmax⟩ := Finset.exists_mem_eq_sup (rightwardFamilies X D G) hne Finset.card
  obtain ⟨E', _, hE', hcard⟩ :=
    hgrid D d k hD hd hfactor hk E (mem_rightwardFamilies.mp hEmem)
  rw [rightwardProfile, hmax]
  refine hcard.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg C))
  have hle : (E'.card : ℝ) ≤ rightwardProfile X (D * d) G := by
    exact_mod_cast Finset.le_sup (f := Finset.card) (mem_rightwardFamilies.mpr hE')
  have hmul := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)
  exact add_le_add (add_le_add (add_le_add hmul le_rfl) le_rfl) le_rfl
private theorem twoDirectionProfile_le_step {n C a : ℕ}
    {X : List (Fin n)} {G : History n}
    (hgrid : RightwardGridStep X G C a)
    (hreflect : RightwardGridStep (X.map Fin.rev) (reflectHistory G) C a)
    {D d k : ℕ} (hD : 0 < D) (hd : 2 ≤ d) (hfactor : d ≤ X.length ⌈/⌉ D) (hk : 2 ≤ k) :
    (twoDirectionProfile X D G : ℝ) ≤ ((2 * C : ℕ) : ℝ) *
      ((k : ℝ) * twoDirectionProfile X (D * d) G + (G.card : ℝ) / k +
        ((X.length ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * Multiscale.logFactor a d +
        ((X.length ⌈/⌉ D : ℕ) : ℝ) * d / k) := by
  have hs := rightwardProfile_le_step hgrid hD hd hfactor hk
  have hr := rightwardProfile_le_step hreflect hD hd
    (by simpa only [List.length_map] using hfactor) hk
  rw [List.length_map, card_reflectHistory] at hr
  let U : ℝ := (G.card : ℝ) / k +
    ((X.length ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * Multiscale.logFactor a d +
      ((X.length ⌈/⌉ D : ℕ) : ℝ) * d / k
  let K := (k : ℝ) * twoDirectionProfile X (D * d) G
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hs' : (rightwardProfile X D G : ℝ) ≤ (C : ℝ) *
      ((k : ℝ) * rightwardProfile X (D * d) G + U) := by
    convert hs using 1; simp only [U]; ring
  have hr' : (rightwardProfile (X.map Fin.rev) D (reflectHistory G) : ℝ) ≤ (C : ℝ) *
      ((k : ℝ) * rightwardProfile (X.map Fin.rev) (D * d) (reflectHistory G) + U) := by
    convert hr using 1; simp only [U]; ring
  calc
    (twoDirectionProfile X D G : ℝ)
      = (rightwardProfile X D G : ℝ) +
          (rightwardProfile (X.map Fin.rev) D (reflectHistory G) : ℝ) := by
        simp only [twoDirectionProfile, Nat.cast_add]
    _ ≤ _ := add_le_add hs' hr'
    _ = (C : ℝ) * (K + 2 * U) := by
        simp only [K, twoDirectionProfile, Nat.cast_add]; ring
    _ ≤ (C : ℝ) * (2 * (K + U)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hK]) (Nat.cast_nonneg C)
    _ = _ := by push_cast; simp only [K, U]; ring
theorem exists_card_le_mul_length_of_rightward_grid_step (s B C a : ℕ)
    (hstep : ∀ {n : ℕ} {Y : List (Fin n)} {H : History n} {σ : Equiv.Perm (Fin s)},
      2 ≤ s → Y.length = n → WeaklyVisible Y H →
      AvoidsPermutation σ (initialGrid Y) → RightwardGridStep Y H C a) :
    ∃ A : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ) (X : List (Fin n)) (G : History n),
      X.length = n →
      WeaklyVisible X G →
      AvoidsPermutation π (initialGrid X) →
      G.card ≤ B * (X.length + twoDirectionProfile X 1 G) →
      G.card ≤ A * X.length := by
  by_cases hs : 2 ≤ s
  · obtain ⟨A₀, hA₀⟩ := Multiscale.exists_linear_constant_of_grid_step (2 * C) a B
    obtain ⟨A, hA⟩ := exists_nat_ge A₀
    refine ⟨A, fun π n X G hlen hweak havoid hunit => ?_⟩
    have hcoeff : ((2 * C : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * C) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := 2 * C)).le
    have hreflect : AvoidsPermutation (π.trans Fin.revPerm) (initialGrid (X.map Fin.rev)) := by
      rw [initialGrid_reflect]
      exact (avoidsPermutation_rev_col_iff π (initialGrid X)).mpr havoid
    have hunitR : (G.card : ℝ) ≤ (B : ℝ) * (X.length + (twoDirectionProfile X 1 G : ℝ)) := by
      exact_mod_cast hunit
    have hbound := hA₀ X.length (G.card : ℝ) (twoDirectionProfile X 1 G : ℝ)
      (fun D => (twoDirectionProfile X D G : ℝ)) hunitR (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (fun _ hD => by simp [twoDirectionProfile_eq_zero_of_length_le hweak hD])
      (fun D d k hD hd hfactor hk =>
        (twoDirectionProfile_le_step (hstep hs hlen hweak havoid)
          (hstep hs (by simpa only [List.length_map] using hlen)
            (weaklyVisible_reflectHistory hweak) hreflect) hD hd hfactor hk).trans
          (mul_le_mul_of_nonneg_right hcoeff
            (by unfold Multiscale.logFactor; positivity)))
    exact_mod_cast hbound.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
  · refine ⟨0, fun π n X G _ hweak havoid _ => ?_⟩
    have hempty : initialGrid X = ∅ := eq_empty_of_avoidsPermutation_of_le_one (by omega) havoid
    have hzero : X.length = 0 := by
      simpa only [hempty, Finset.card_empty] using (card_initialGrid X).symm
    have hGempty : G = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      have ⟨hlo, hhi⟩ := hweak.row_bounds hp
      omega
    simp [hGempty]
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotAccounting
section
namespace Cslib.DataStructure.SplayTree.Geometry
open scoped Classical in
noncomputable def tiedMarks {n : ℕ} (X : List (Fin n)) (G : History n) : Finset (Point n) :=
  G.filter fun p =>
    p ∉ initialGrid X ∧ 0 < colHeightBelow G p.1 p.2 ∧ ¬ IsStrictlyVisible X G p
theorem mem_tiedMarks {n : ℕ} {X : List (Fin n)} {G : History n} {p : Point n} :
    p ∈ tiedMarks X G ↔
      p ∈ G ∧ p ∉ initialGrid X ∧ 0 < colHeightBelow G p.1 p.2 ∧ ¬ IsStrictlyVisible X G p := by
  classical
  exact Finset.mem_filter
theorem card_grid_le_length_add_keyCount_add_representatives_add_tiedMarks {n : ℕ}
    {X : List (Fin n)} {G : History n} (hpos : ∀ p ∈ G, 0 < p.2) :
    G.card ≤ X.length + n + (strictlyVisible X G).card + (tiedMarks X G).card := by
  classical
  let F := G.filter fun p => p ∉ initialGrid X ∧ colHeightBelow G p.1 p.2 = 0
  have hF : F.card ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_card_of_injOn Prod.fst
      (s := F) (t := (Finset.univ : Finset (Fin n))) (fun _ _ => Finset.mem_univ _)
      fun p hp q hq hk =>
        colPred_injOn G ⟨(Finset.mem_filter.mp hp).1, hpos p (Finset.mem_filter.mp hp).1⟩
          ⟨(Finset.mem_filter.mp hq).1, hpos q (Finset.mem_filter.mp hq).1⟩
          (Prod.ext hk ((Finset.mem_filter.mp hp).2.2.trans (Finset.mem_filter.mp hq).2.2.symm))
  have hsub : G ⊆ initialGrid X ∪ F ∪ strictlyVisible X G ∪ tiedMarks X G := fun p hp => by
    simp only [Finset.mem_union, Finset.mem_filter, F, mem_strictlyVisible, mem_tiedMarks]
    have := colHeightBelow_nonneg G p.1 p.2
    grind
  exact (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
    Nat.add_le_add_right ((Finset.card_union_le _ _).trans <|
      Nat.add_le_add_right ((Finset.card_union_le _ _).trans <|
        card_initialGrid X ▸ Nat.add_le_add_left hF _) _) _
theorem card_grid_le_twice_length_add_representatives {n : ℕ}
    {X : List (Fin n)} {G : History n} (hpos : ∀ p ∈ G, 0 < p.2) (hlen : n ≤ X.length)
    (hstrict : ∀ p ∈ G, p ∉ initialGrid X → 0 < colHeightBelow G p.1 p.2 →
      IsStrictlyVisible X G p) :
    G.card ≤ 2 * X.length + (strictlyVisible X G).card := by
  have hempty : tiedMarks X G = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
    (mem_tiedMarks.mp hp).2.2.2 (hstrict p (mem_tiedMarks.mp hp).1 (mem_tiedMarks.mp hp).2.1
      (mem_tiedMarks.mp hp).2.2.1)
  have hcard := card_grid_le_length_add_keyCount_add_representatives_add_tiedMarks (X := X) hpos
  rw [hempty, Finset.card_empty] at hcard
  omega
open scoped Classical in
private noncomputable def nonoriginalSourceRepresentatives {n : ℕ} (X : List (Fin n))
    (G : History n) : Finset (Point n) :=
  (strictlyVisible X G).filter fun p => colPred G p ∉ initialGrid X
open scoped Classical in
private noncomputable def initialCoarseFamily {n : ℕ} (X : List (Fin n)) (G : History n) :
    Finset (Point n) :=
  (nonoriginalSourceRepresentatives X G).filter fun p => accessColAt X p < p.1
private theorem source_eq_of_unit_vertex_eq {n : ℕ} {X : List (Fin n)} {G : History n}
    {p q : Point n} (hp : p ∈ strictlyVisible X G) (hq : q ∈ strictlyVisible X G)
    (hv : sourceVertex X 1 G p = sourceVertex X 1 G q) :
    colHeightBelow G p.1 p.2 = colHeightBelow G q.1 q.2 := by
  have hp0 := (strictlyVisible_strictRecord hp).2.1
  have hq0 := (strictlyVisible_strictRecord hq).2.1
  have hband : uniformTimeBand 1 (colHeightBelow G p.1 p.2) =
      uniformTimeBand 1 (colHeightBelow G q.1 q.2) := congrArg Prod.fst hv
  simp only [uniformTimeBand, Nat.div_one] at hband
  omega
private theorem initialCoarseFamily_admissible {n : ℕ} (X : List (Fin n)) (G : History n) :
    IsCoarseRightwardFamily X 1 G (initialCoarseFamily X G) := by
  classical
  have hmem {p} (hp : p ∈ initialCoarseFamily X G) :
      p ∈ strictlyVisible X G ∧ colPred G p ∉ initialGrid X ∧ accessColAt X p < p.1 :=
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, (Finset.mem_filter.mp hp).2⟩
  have hcol_inj {p q} (hp : p ∈ initialCoarseFamily X G) (hq : q ∈ initialCoarseFamily X G)
      (hv : sourceVertex X 1 G p = sourceVertex X 1 G q)
      (hk : uniformKeyBand 1 p.1 = uniformKeyBand 1 q.1) : p = q :=
    colPred_injOn G ⟨strictlyVisible_subset X G (hmem hp).1, strictlyVisible_row_pos (hmem hp).1⟩
      ⟨strictlyVisible_subset X G (hmem hq).1, strictlyVisible_row_pos (hmem hq).1⟩
      (Prod.ext (Fin.ext (by simpa only [uniformKeyBand, Nat.div_one] using hk) : p.1 = q.1)
        (source_eq_of_unit_vertex_eq (hmem hp).1 (hmem hq).1 hv))
  refine ⟨by decide, fun _ hp => (hmem hp).1, fun _ hp => (hmem hp).2.2, ?_, ?_, ?_,
    fun _ hp _ hq => hcol_inj hp hq⟩
  · intro p hp hocc
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hocc
    have := (row_bounds_of_mem_initialGrid hq).1
    have := (strictlyVisible_strictRecord (hmem hp).1).2.1
    simp only [sourceCell, sourceBand, uniformKeyBand, uniformTimeBand, Nat.div_one,
      Prod.mk.injEq] at heq
    exact (hmem hp).2.1
      ((Prod.ext (Fin.ext heq.1) (by omega : q.2 = colHeightBelow G p.1 p.2) :
        q = colPred G p) ▸ hq)
  · intro p hp
    have := (strictlyVisible_strictRecord (hmem hp).1).2.1
    have := colHeightBelow_lt_of_all_lt (G := G) (u := p.1) (strictlyVisible_row_pos (hmem hp).1)
    simp only [sourceBand, uniformTimeBand, Nat.div_one]
    omega
  · intro p hp q hq hpq hv
    have hsource := source_eq_of_unit_vertex_eq (hmem hp).1 (hmem hq).1 hv
    rcases lt_or_gt_of_ne
        (fun hcol => hpq (hcol_inj hp hq hv (congrArg (uniformKeyBand 1) hcol))) with
      hlt | hgt
    · exact .inl (right_representatives_separated hlt
        (hsource ▸ (colHeightBelow_mem_of_pos
          (strictlyVisible_strictRecord (hmem hp).1).2.1).1) rfl
        (strictlyVisible_strictRecord (hmem hq).1)).le
    · exact .inr (right_representatives_separated hgt
        (hsource.symm ▸ (colHeightBelow_mem_of_pos
          (strictlyVisible_strictRecord (hmem hq).1).2.1).1) rfl
        (strictlyVisible_strictRecord (hmem hp).1)).le
theorem card_representatives_le_length_add_twoDirectionProfile_one {n : ℕ}
    (X : List (Fin n)) (G : History n) :
    (strictlyVisible X G).card ≤ X.length + twoDirectionProfile X 1 G := by
  classical
  have hO : ((strictlyVisible X G).filter fun p => colPred G p ∈ initialGrid X).card ≤ X.length :=
    (Finset.card_le_card_of_injOn (colPred G) (fun _ hp => (Finset.mem_filter.mp hp).2)
      fun _ hp _ hq => colPred_injOn G
        ⟨strictlyVisible_subset X G (Finset.mem_filter.mp hp).1,
          strictlyVisible_row_pos (Finset.mem_filter.mp hp).1⟩
        ⟨strictlyVisible_subset X G (Finset.mem_filter.mp hq).1,
          strictlyVisible_row_pos (Finset.mem_filter.mp hq).1⟩).trans_eq (card_initialGrid X)
  have hsplit1 : ((strictlyVisible X G).filter fun p => colPred G p ∈ initialGrid X).card +
      (nonoriginalSourceRepresentatives X G).card = (strictlyVisible X G).card :=
    Finset.card_filter_add_card_filter_not _
  have hreflect : initialCoarseFamily (X.map Fin.rev) (reflectHistory G) =
      reflectHistory ((nonoriginalSourceRepresentatives X G).filter fun p =>
        ¬ accessColAt X p < p.1) := by
    ext q
    obtain ⟨p, rfl⟩ := Function.Involutive.surjective reflectPoint_reflectPoint q
    simp only [initialCoarseFamily, nonoriginalSourceRepresentatives, Finset.mem_filter,
      strictlyVisible_reflectHistory, initialGrid_reflect,
      show colPred (reflectHistory G) (reflectPoint p) = reflectPoint (colPred G p) from
        Prod.ext rfl (colHeightBelow_reflectHistory G p.1 p.2),
      mem_reflectHistory, accessColAt_reflect]
    simp only [reflectPoint, Fin.rev_lt_rev]
    refine and_congr_right fun hp => ?_
    have := (strictlyVisible_strictRecord hp.1).1
    omega
  have hsplit2 : (initialCoarseFamily X G).card +
      (initialCoarseFamily (X.map Fin.rev) (reflectHistory G)).card =
      (nonoriginalSourceRepresentatives X G).card := by
    rw [hreflect, card_reflectHistory]
    exact Finset.card_filter_add_card_filter_not _
  have hright : (initialCoarseFamily X G).card ≤ rightwardProfile X 1 G :=
    Finset.le_sup (f := Finset.card)
      (mem_rightwardFamilies.mpr (initialCoarseFamily_admissible X G))
  have hleft : (initialCoarseFamily (X.map Fin.rev) (reflectHistory G)).card ≤
      rightwardProfile (X.map Fin.rev) 1 (reflectHistory G) :=
    Finset.le_sup (f := Finset.card) (mem_rightwardFamilies.mpr
      (initialCoarseFamily_admissible (X.map Fin.rev) (reflectHistory G)))
  rw [twoDirectionProfile]
  omega
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.Foundations.Combinatorics.PermutationPattern.ColumnPattern
section
namespace Cslib.PermutationPattern
def ContainsColumnPattern {α : Type*} [Preorder α] {h a c : ℕ}
    (p : Fin a → Fin h) (R : Finset α) (M : α → Finset (Fin c)) : Prop :=
  ∃ (rows : Fin h → α) (cols : Fin a → Fin c),
    StrictMono rows ∧ StrictMono cols ∧ (∀ i, rows i ∈ R) ∧
      ∀ i, cols i ∈ M (rows (p i))
def AvoidsColumnPattern {α : Type*} [Preorder α] {h a c : ℕ}
    (p : Fin a → Fin h) (R : Finset α) (M : α → Finset (Fin c)) : Prop :=
  ¬ ContainsColumnPattern p R M
def columnMatrixWeight {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin c)) : ℕ :=
  ∑ u ∈ R, (M u).card
theorem containsColumnPattern_mono {α : Type*} [Preorder α] {h a c : ℕ}
    {p : Fin a → Fin h} {R T : Finset α} {M N : α → Finset (Fin c)}
    (hRT : R ⊆ T) (hMN : ∀ u ∈ R, M u ⊆ N u)
    (hp : ContainsColumnPattern p R M) : ContainsColumnPattern p T N := by
  obtain ⟨rows, cols, hr, hc, hrest⟩ := hp
  exact ⟨rows, cols, hr, hc, fun i => hRT (hrest.1 i), fun i => hMN _ (hrest.1 _) (hrest.2 i)⟩
private theorem avoidsColumnPattern_restrict_rows {α : Type*} [Preorder α] {h a c : ℕ}
    {p : Fin a → Fin h} {R T : Finset α} {M : α → Finset (Fin c)}
    (hTR : T ⊆ R) (hp : AvoidsColumnPattern p R M) : AvoidsColumnPattern p T M :=
  fun h => hp (containsColumnPattern_mono hTR (fun _ _ => Finset.Subset.refl _) h)
theorem containsColumnPattern_image_iff {α : Type*} [Preorder α] {h a c d : ℕ}
    (p : Fin a → Fin h) (R : Finset α) (M : α → Finset (Fin c)) (f : Fin c ↪o Fin d) :
    ContainsColumnPattern p R (fun u => (M u).image f) ↔ ContainsColumnPattern p R M := by
  refine ⟨?_, fun ⟨rows, cols, hr, hc, hrest⟩ => ⟨rows, f ∘ cols, hr, f.strictMono.comp hc,
    hrest.1, fun i => Finset.mem_image_of_mem f (hrest.2 i)⟩⟩
  rintro ⟨rows, cols, hr, hc, hrest⟩
  choose col hcol hmap using fun i => Finset.mem_image.mp (hrest.2 i)
  refine ⟨rows, col, hr, fun i j hij => f.lt_iff_lt.mp ?_, hrest.1, hcol⟩
  simpa only [hmap] using hc hij
theorem columnMatrixWeight_image {α : Type*} {c d : ℕ}
    (R : Finset α) (M : α → Finset (Fin c)) (f : Fin c ↪ Fin d) :
    columnMatrixWeight R (fun u => (M u).image f) = columnMatrixWeight R M :=
  Finset.sum_congr rfl fun _ _ => Finset.card_image_of_injective _ f.injective
theorem columnMatrixWeight_le_rows_mul_columns {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin c)) :
    columnMatrixWeight R M ≤ R.card * c :=
  (Finset.sum_le_sum fun u _ => (Finset.card_le_univ (M u)).trans_eq (Fintype.card_fin c)).trans_eq
    (by simp)
private theorem nonempty_rows_lt_of_avoids_single_column {α : Type*} [LinearOrder α]
    {h c : ℕ} (p : Fin 1 → Fin h) (R : Finset α) (M : α → Finset (Fin c))
    (havoid : AvoidsColumnPattern p R M) :
    (R.filter fun u => (M u).Nonempty).card < h := by
  by_contra hnot
  obtain ⟨T, hTR, hT⟩ := Finset.exists_subset_card_eq (le_of_not_gt hnot)
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hTR (T.orderEmbOfFin_mem hT (p 0)))).2
  exact havoid ⟨T.orderEmbOfFin hT, fun _ => x, (T.orderEmbOfFin hT).strictMono,
    fun i j hij => by omega,
    fun i => (Finset.mem_filter.mp (hTR (T.orderEmbOfFin_mem hT i))).1,
    fun i => by simpa only [Subsingleton.elim i 0] using hx⟩
private theorem columnMatrixWeight_le_of_avoids_single_column {α : Type*} [LinearOrder α]
    {h c : ℕ} (p : Fin 1 → Fin h) (R : Finset α) (M : α → Finset (Fin c))
    (havoid : AvoidsColumnPattern p R M) :
    columnMatrixWeight R M ≤ (h - 1) * c := by
  have heq : columnMatrixWeight R M =
      columnMatrixWeight (R.filter fun u => (M u).Nonempty) M :=
    (Finset.sum_filter_of_ne fun _ _ h => Finset.card_pos.mp (Nat.pos_of_ne_zero h)).symm
  have hactive := nonempty_rows_lt_of_avoids_single_column p R M havoid
  exact heq.trans_le <| (columnMatrixWeight_le_rows_mul_columns _ _).trans
    (Nat.mul_le_mul_right c (by omega))
private def columnLeft {α : Type*} {c : ℕ} (M : α → Finset (Fin (c + c)))
    (u : α) : Finset (Fin c) :=
  Finset.univ.filter fun x => Fin.castAdd c x ∈ M u
private def columnRight {α : Type*} {c : ℕ} (M : α → Finset (Fin (c + c)))
    (u : α) : Finset (Fin c) :=
  Finset.univ.filter fun x => Fin.natAdd c x ∈ M u
private theorem mem_columnLeft {α : Type*} {c : ℕ} {M : α → Finset (Fin (c + c))}
    {u : α} {x : Fin c} : x ∈ columnLeft M u ↔ Fin.castAdd c x ∈ M u := by
  simp [columnLeft]
private theorem mem_columnRight {α : Type*} {c : ℕ} {M : α → Finset (Fin (c + c))}
    {u : α} {x : Fin c} : x ∈ columnRight M u ↔ Fin.natAdd c x ∈ M u := by
  simp [columnRight]
private def columnLocalLeft {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) : Finset α :=
  R.filter fun u => columnRight M u = ∅
private def columnLocalRight {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) : Finset α :=
  R.filter fun u => (columnRight M u).Nonempty ∧ columnLeft M u = ∅
private def columnGlobalRows {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) : Finset α :=
  R.filter fun u => (columnLeft M u).Nonempty ∧ (columnRight M u).Nonempty
private theorem card_columnLeft_add_card_columnRight {α : Type*} {c : ℕ}
    (M : α → Finset (Fin (c + c))) (u : α) :
    (columnLeft M u).card + (columnRight M u).card = (M u).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := M u) (p := fun x => x.val < c)]
  congr 1
  · refine Finset.card_bij (fun y _ => Fin.castAdd c y)
      (fun y hy => Finset.mem_filter.mpr ⟨mem_columnLeft.mp hy, by exact y.isLt⟩)
      (fun _ _ _ _ h => (Fin.strictMono_castAdd c).injective h) fun x hx => ?_
    obtain ⟨hM, hlt⟩ := Finset.mem_filter.mp hx
    exact ⟨⟨x.val, hlt⟩, mem_columnLeft.mpr hM, Fin.ext rfl⟩
  · refine Finset.card_bij (fun y _ => Fin.natAdd c y)
      (fun y hy => Finset.mem_filter.mpr ⟨mem_columnRight.mp hy, by exact Nat.not_lt_of_ge (Nat.le_add_right _ _)⟩)
      (fun _ _ _ _ h => (Fin.strictMono_natAdd c).injective h) fun x hx => ?_
    obtain ⟨hM, hge⟩ := Finset.mem_filter.mp hx
    have hsub : Fin.natAdd c ⟨x.val - c, by omega⟩ = x := by
      ext
      dsimp only [Fin.val_natAdd]
      omega
    exact ⟨⟨x.val - c, by omega⟩, mem_columnRight.mpr (hsub.symm ▸ hM), hsub⟩
private theorem column_row_partition_card {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) :
    (columnLocalLeft R M).card + (columnLocalRight R M).card +
      (columnGlobalRows R M).card = R.card := by
  simp only [Finset.card_eq_sum_ones, columnLocalLeft, columnLocalRight,
    columnGlobalRows, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hr : columnRight M u = ∅ <;> by_cases hl : columnLeft M u = ∅ <;>
    simp [hr, hl, Finset.nonempty_iff_ne_empty]
private theorem columnMatrixWeight_partition {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) :
    columnMatrixWeight R M =
      columnMatrixWeight (columnLocalLeft R M) (columnLeft M) +
      columnMatrixWeight (columnLocalRight R M) (columnRight M) +
      columnMatrixWeight (columnGlobalRows R M) (columnLeft M) +
      columnMatrixWeight (columnGlobalRows R M) (columnRight M) := by
  simp only [columnMatrixWeight, columnLocalLeft, columnLocalRight,
    columnGlobalRows, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← card_columnLeft_add_card_columnRight M u]
  by_cases hr : columnRight M u = ∅ <;> by_cases hl : columnLeft M u = ∅ <;>
    simp [hr, hl, Finset.nonempty_iff_ne_empty]
private theorem avoidsColumnPattern_dropLast_on_global {α : Type*} [Preorder α]
    {h a c : ℕ} (p : Fin (a + 1) → Fin h) (R : Finset α)
    (M : α → Finset (Fin (c + c))) (havoid : AvoidsColumnPattern p R M) :
    AvoidsColumnPattern (fun i => p i.castSucc) (columnGlobalRows R M) (columnLeft M) := by
  rintro ⟨rows, cols, hr, hc, hrest⟩
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hrest.1 (p (Fin.last a)))).2.2
  refine havoid ⟨rows, Fin.snoc (fun i => Fin.castAdd c (cols i)) (Fin.natAdd c x),
    hr, ?_, fun i => (Finset.mem_filter.mp (hrest.1 i)).1,
    Fin.lastCases (by simpa only [Fin.snoc_last] using mem_columnRight.mp hx)
      (fun i' => by simpa only [Fin.snoc_castSucc] using mem_columnLeft.mp (hrest.2 i'))⟩
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  rw [Fin.snoc_castSucc]
  refine Fin.lastCases (fun _ => ?_) (fun j h => ?_) i.succ i.castSucc_lt_succ
  · rw [Fin.snoc_last]
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · rw [Fin.snoc_castSucc]
    exact Fin.strictMono_castAdd c (hc (Fin.castSucc_lt_castSucc_iff.mp h))
private theorem avoidsColumnPattern_dropFirst_on_global {α : Type*} [Preorder α]
    {h a c : ℕ} (p : Fin (a + 1) → Fin h) (R : Finset α)
    (M : α → Finset (Fin (c + c))) (havoid : AvoidsColumnPattern p R M) :
    AvoidsColumnPattern (fun i => p i.succ) (columnGlobalRows R M) (columnRight M) := by
  rintro ⟨rows, cols, hr, hc, hrest⟩
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hrest.1 (p 0))).2.1
  refine havoid ⟨rows, Fin.cons (Fin.castAdd c x) (fun i => Fin.natAdd c (cols i)),
    hr, ?_, fun i => (Finset.mem_filter.mp (hrest.1 i)).1,
    Fin.cases (by simpa only [Fin.cons_zero] using mem_columnLeft.mp hx)
      (fun i' => by simpa only [Fin.cons_succ] using mem_columnRight.mp (hrest.2 i'))⟩
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  rw [Fin.cons_succ]
  refine Fin.cases (fun _ => ?_) (fun j h => ?_) i.castSucc i.castSucc_lt_succ
  · rw [Fin.cons_zero]
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · rw [Fin.cons_succ]
    exact Fin.strictMono_natAdd c (hc (Fin.succ_lt_succ_iff.mp h))
private def columnDyadicWidth : ℕ → ℕ
  | 0 => 1
  | j + 1 => columnDyadicWidth j + columnDyadicWidth j
private theorem columnDyadicWidth_eq_two_pow (j : ℕ) : columnDyadicWidth j = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [columnDyadicWidth, ih, pow_succ, Nat.mul_two]
private def columnPatternConstant (h a : ℕ) : ℕ := 2 ^ a * (h + 1)
def columnPatternRectangularConstant (h a : ℕ) : ℕ := 4 ^ a * (h + 1)
private theorem columnMatrixWeight_le_dyadic_step {α : Type*}
    {h a j : ℕ} {R : Finset α}
    {M : α → Finset (Fin (columnDyadicWidth (j + 1)))}
    (hLL : columnMatrixWeight (columnLocalLeft R M) (columnLeft M) ≤
      columnPatternConstant h (a + 2) *
        ((columnLocalLeft R M).card + columnDyadicWidth j * (j + 1) ^ (a + 1)))
    (hQR : columnMatrixWeight (columnLocalRight R M) (columnRight M) ≤
      columnPatternConstant h (a + 2) *
        ((columnLocalRight R M).card + columnDyadicWidth j * (j + 1) ^ (a + 1)))
    (hGL : columnMatrixWeight (columnGlobalRows R M) (columnLeft M) ≤
      columnPatternConstant h (a + 1) *
        ((columnGlobalRows R M).card + columnDyadicWidth j * (j + 1) ^ a))
    (hGR : columnMatrixWeight (columnGlobalRows R M) (columnRight M) ≤
      columnPatternConstant h (a + 1) *
        ((columnGlobalRows R M).card + columnDyadicWidth j * (j + 1) ^ a)) :
    columnMatrixWeight R M ≤
      columnPatternConstant h (a + 2) *
        (R.card + columnDyadicWidth (j + 1) * (j + 2) ^ (a + 1)) := by
  have hcoef : columnPatternConstant h (a + 2) = 2 * columnPatternConstant h (a + 1) := by
    simp only [columnPatternConstant, pow_succ]
    ring
  have hpoly : (j + 1) ^ (a + 1) + (j + 1) ^ a ≤ (j + 2) ^ (a + 1) := calc
    _ = (j + 2) * (j + 1) ^ a := by ring
    _ ≤ (j + 2) * (j + 2) ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) a)
    _ = (j + 2) ^ (a + 1) := by ring
  have hsum : columnMatrixWeight R M ≤ columnPatternConstant h (a + 2) *
      (R.card + (columnDyadicWidth j + columnDyadicWidth j) *
        ((j + 1) ^ (a + 1) + (j + 1) ^ a)) := by
    have hcomb := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hLL hQR) hGL) hGR
    rw [← columnMatrixWeight_partition R M] at hcomb
    rw [← column_row_partition_card R M]
    rw [hcoef] at hcomb ⊢
    exact hcomb.trans <| (Nat.le_add_right _
      (2 * columnPatternConstant h (a + 1) * columnDyadicWidth j * (j + 1) ^ a)).trans_eq (by ring)
  exact hsum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hpoly) _))
private theorem columnMatrixWeight_le_dyadic {α : Type*} [LinearOrder α] (h a : ℕ) :
    ∀ (j : ℕ) (p : Fin (a + 1) → Fin h) (R : Finset α)
      (M : α → Finset (Fin (columnDyadicWidth j))),
      AvoidsColumnPattern p R M →
        columnMatrixWeight R M ≤ columnPatternConstant h (a + 1) *
          (R.card + columnDyadicWidth j * (j + 1) ^ a) := by
  induction a with
  | zero =>
    intro j p R M havoid
    have hcoef : h - 1 ≤ columnPatternConstant h 1 := by
      simp only [columnPatternConstant, pow_one]
      omega
    simpa only [Nat.pow_zero, Nat.mul_one] using
      (columnMatrixWeight_le_of_avoids_single_column p R M havoid).trans <|
        (Nat.mul_le_mul_right _ hcoef).trans <|
          Nat.mul_le_mul_left _ (Nat.le_add_left _ R.card)
  | succ a iha =>
    intro j
    induction j with
    | zero =>
      intro p R M _
      have hpos : 1 ≤ columnPatternConstant h (a + 2) :=
        Nat.mul_pos (pow_pos (by decide) _) (by omega)
      simpa only [columnDyadicWidth, Nat.mul_one, Nat.zero_add, one_pow] using
        (columnMatrixWeight_le_rows_mul_columns R M).trans <|
          (Nat.le_add_right _ 1).trans (Nat.le_mul_of_pos_left _ hpos)
    | succ j ihj =>
      intro p R M havoid
      have hleft : AvoidsColumnPattern p R (columnLeft M) := fun ⟨rows, cols, hr, hc, hrest⟩ =>
        havoid ⟨rows, fun i => Fin.castAdd _ (cols i), hr, (Fin.strictMono_castAdd _).comp hc,
          hrest.1, fun i => mem_columnLeft.mp (hrest.2 i)⟩
      have hright : AvoidsColumnPattern p R (columnRight M) := fun ⟨rows, cols, hr, hc, hrest⟩ =>
        havoid ⟨rows, fun i => Fin.natAdd _ (cols i), hr, (Fin.strictMono_natAdd _).comp hc,
          hrest.1, fun i => mem_columnRight.mp (hrest.2 i)⟩
      exact columnMatrixWeight_le_dyadic_step
        (ihj p _ _ (avoidsColumnPattern_restrict_rows (Finset.filter_subset _ _) hleft))
        (ihj p _ _ (avoidsColumnPattern_restrict_rows (Finset.filter_subset _ _) hright))
        (iha j _ _ _ (avoidsColumnPattern_dropLast_on_global p R M havoid))
        (iha j _ _ _ (avoidsColumnPattern_dropFirst_on_global p R M havoid))
private theorem columnMatrixWeight_le_linear_log {α : Type*} [LinearOrder α]
    (h a : ℕ) (p : Fin (a + 1) → Fin h) (R : Finset α)
    {c : ℕ} (M : α → Finset (Fin c)) (havoid : AvoidsColumnPattern p R M) :
    columnMatrixWeight R M ≤ columnPatternRectangularConstant h (a + 1) *
      (R.card + c * (Nat.log2 c + 1) ^ a) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have := columnMatrixWeight_le_rows_mul_columns R M
    omega
  · let j := Nat.log2 c + 1
    have hpad : c ≤ columnDyadicWidth j := by
      rw [columnDyadicWidth_eq_two_pow]
      dsimp only [j]
      rw [Nat.log2_eq_log_two]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) c).le
    have hwidth : columnDyadicWidth j ≤ 2 * c := by
      rw [columnDyadicWidth_eq_two_pow]
      dsimp only [j]
      rw [Nat.log2_eq_log_two, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hc.ne')
    let f : Fin c ↪o Fin (columnDyadicWidth j) := Fin.castLEOrderEmb hpad
    have hP : columnMatrixWeight R M ≤ columnPatternConstant h (a + 1) *
        (R.card + columnDyadicWidth j * (j + 1) ^ a) :=
      (columnMatrixWeight_image R M f.toEmbedding).symm.trans_le <|
        columnMatrixWeight_le_dyadic h a j p R (fun u => (M u).image f)
          (fun hP => havoid ((containsColumnPattern_image_iff p R M f).mp hP))
    have hpoly : (j + 1) ^ a ≤ 2 ^ a * (Nat.log2 c + 1) ^ a := by
      simpa only [mul_pow] using Nat.pow_le_pow_left (show j + 1 ≤ 2 * (Nat.log2 c + 1) by omega) a
    have herror : columnDyadicWidth j * (j + 1) ^ a ≤
        2 ^ (a + 1) * (c * (Nat.log2 c + 1) ^ a) := by
      calc columnDyadicWidth j * (j + 1) ^ a
          ≤ (2 * c) * (2 ^ a * (Nat.log2 c + 1) ^ a) := Nat.mul_le_mul hwidth hpoly
        _ = _ := by
          rw [pow_succ]
          ring
    have hR : R.card ≤ 2 ^ (a + 1) * R.card :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))
    have hmul : columnPatternConstant h (a + 1) * 2 ^ (a + 1) =
        columnPatternRectangularConstant h (a + 1) := by
      simp only [columnPatternRectangularConstant, columnPatternConstant]
      rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow]
      ring
    calc columnMatrixWeight R M
        ≤ columnPatternConstant h (a + 1) *
            (2 ^ (a + 1) * R.card + 2 ^ (a + 1) * (c * (Nat.log2 c + 1) ^ a)) :=
          hP.trans (Nat.mul_le_mul_left _ (Nat.add_le_add hR herror))
      _ = _ := by
        rw [← mul_add, ← mul_assoc, hmul]
theorem columnMatrixWeight_le_rectangular {α : Type*} [LinearOrder α]
    {h a c : ℕ} (p : Fin a → Fin h) (R : Finset α)
    (M : α → Finset (Fin c)) (havoid : AvoidsColumnPattern p R M) :
    columnMatrixWeight R M ≤ columnPatternRectangularConstant h a *
      (R.card + c * (Nat.log2 c + 1) ^ (a - 1)) := by
  cases a with
  | zero =>
    have hlt : R.card < h := by
      by_contra hnot
      obtain ⟨T, hTR, hT⟩ := Finset.exists_subset_card_eq (le_of_not_gt hnot)
      exact havoid ⟨T.orderEmbOfFin hT, Fin.elim0, (T.orderEmbOfFin hT).strictMono,
        fun i => i.elim0, fun i => hTR (T.orderEmbOfFin_mem hT i), fun i => i.elim0⟩
    simp only [columnPatternRectangularConstant, Nat.zero_sub, pow_zero, one_mul, Nat.mul_one]
    exact (columnMatrixWeight_le_rows_mul_columns R M).trans <|
      (Nat.mul_le_mul_right c (by omega)).trans (Nat.mul_le_mul_left _ (Nat.le_add_left c R.card))
  | succ b =>
    simpa only [Nat.add_sub_cancel] using columnMatrixWeight_le_linear_log h b p R M havoid
end Cslib.PermutationPattern
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.SevenMarker
section
namespace Cslib.DataStructure.SplayTree.Geometry
open Cslib.PermutationPattern
def sevenColumnPattern : Fin 7 → Fin 2 := ![0, 0, 1, 1, 1, 0, 0]
theorem seven_marker_bracket_of_labels {n d : ℕ} (X : List (Fin n))
    (p : Fin 7 → Point n) {band : Fin n → Fin d} (hband : Monotone band)
    (labels : Fin 7 → Fin d) (hlabels : StrictMono labels)
    (hlabel : (∀ i, labels i = band (p i).1) ∨
      (∀ i, labels i = band (accessColAt X (p i))))
    (hright : ∀ i, accessColAt X (p i) < (p i).1)
    (hdisj : ∀ i j, sevenColumnPattern i = sevenColumnPattern j → i ≠ j →
      RightRaysDisjoint X (p i) (p j)) :
    (p 0).1 < (p 2).1 ∧ (p 2).1 < (p 3).1 ∧ (p 3).1 < (p 5).1 ∧
      labels 0 ≤ band (p 0).1 ∧ band (p 5).1 ≤ labels 6 := by
  rcases hlabel with hlabel | hlabel
  · have hkeys : StrictMono (fun i => (p i).1) := fun i j hij =>
      hband.reflect_lt (by simpa only [← hlabel] using hlabels hij)
    exact ⟨hkeys (by decide), hkeys (by decide), hkeys (by decide), (hlabel 0).le,
      hlabel 5 ▸ (hlabels (by decide : (5 : Fin 7) < 6)).le⟩
  · have hraws : StrictMono (fun i => accessColAt X (p i)) := fun i j hij =>
      hband.reflect_lt (by simpa only [← hlabel] using hlabels hij)
    have hstep {i j : Fin 7} (hij : i < j) (hpat : sevenColumnPattern i = sevenColumnPattern j) :
        (p i).1 ≤ accessColAt X (p j) :=
      (hdisj i j hpat hij.ne).resolve_right (not_le_of_gt ((hraws hij).trans (hright j)))
    exact ⟨(hstep (by decide : (0 : Fin 7) < 1) rfl).trans_lt
        ((hraws (by decide)).trans (hright 2)),
      (hstep (by decide : (2 : Fin 7) < 3) rfl).trans_lt (hright 3),
      (hstep (by decide : (3 : Fin 7) < 4) rfl).trans_lt ((hraws (by decide)).trans (hright 5)),
      hlabel 0 ▸ hband (hright 0).le,
      hlabel 6 ▸ hband (hstep (by decide : (5 : Fin 7) < 6) rfl)⟩
theorem seven_marker_bracket_band_contains {n d : ℕ} (X : List (Fin n))
    (p : Fin 7 → Point n) {band : Fin n → Fin d} (hband : Monotone band)
    (labels : Fin 7 → Fin d) (hlabels : StrictMono labels)
    (hlabel : (∀ i, labels i = band (p i).1) ∨
      (∀ i, labels i = band (accessColAt X (p i))))
    (hright : ∀ i, accessColAt X (p i) < (p i).1)
    (hdisj : ∀ i j, sevenColumnPattern i = sevenColumnPattern j → i ≠ j →
      RightRaysDisjoint X (p i) (p j)) {z : Fin n}
    (hz : keyBetween (p 0).1 (p 5).1 z) :
    labels 0 ≤ band z ∧ band z ≤ labels 6 := by
  obtain ⟨hAB, hBF, hFE, hlow, hhigh⟩ :=
    seven_marker_bracket_of_labels X p hband labels hlabels hlabel hright hdisj
  have hz' := (keyBetween_iff_of_le (hAB.trans (hBF.trans hFE)).le).mp hz
  exact ⟨hlow.trans (hband hz'.1), (hband hz'.2).trans hhigh⟩
inductive MarkerLabelRule where
  | target
  | rawSame
  | rawCross
  deriving DecidableEq
def markerLabelKey {n : ℕ} (X : List (Fin n)) (rule : MarkerLabelRule)
    (p : Point n) : Fin n :=
  match rule with
  | .target => p.1
  | .rawSame | .rawCross => accessColAt X p
def localChildBand {n : ℕ} (D d K : ℕ) [NeZero d] (x : Fin n) : Fin d :=
  ⟨min (d - 1) (uniformKeyBand D x - K * d),
    lt_of_le_of_lt (min_le_left ..) (Nat.sub_lt (NeZero.pos d) zero_lt_one)⟩
theorem localChildBand_monotone {n : ℕ} (D d K : ℕ) [NeZero d] :
    Monotone (@localChildBand n D d K _) :=
  fun _ _ hxy => min_le_min_left _ (Nat.sub_le_sub_right (Nat.div_le_div_right hxy) _)
theorem childBand_eq_of_localChildBand_eq {n : ℕ} {D d K : ℕ} [NeZero d]
    {x y : Fin n} (hx : uniformKeyBand (D * d) x = K)
    (hy : uniformKeyBand (D * d) y = K)
    (h : localChildBand D d K x = localChildBand D d K y) :
    uniformKeyBand D x = uniformKeyBand D y := by
  rw [uniformKeyBand_mul, Nat.div_eq_iff (NeZero.pos d)] at hx hy
  have hval := congrArg Fin.val h
  simp only [localChildBand] at hval
  omega
theorem rawBand_ne_of_crossing {n : ℕ} {X : List (Fin n)} {D : ℕ}
    {p q : Point n} (hp : uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1)
    (hq : uniformKeyBand D (accessColAt X q) < uniformKeyBand D q.1)
    (hdisj : RightRaysDisjoint X p q) :
    uniformKeyBand D (accessColAt X p) ≠ uniformKeyBand D (accessColAt X q) := by
  intro heq
  exact hdisj.elim (fun h => not_le_of_gt (heq ▸ hp) (Nat.div_le_div_right h))
    (fun h => not_le_of_gt (heq.symm ▸ hq) (Nat.div_le_div_right h))
def markerPieceConstant (s : ℕ) : ℕ :=
  columnPatternRectangularConstant (s * 2) (s * 7) + 1
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.Foundations.Combinatorics.PermutationPattern.MarcusTardos
section
namespace Cslib.PermutationPattern
private theorem block_recurrence_bound_at_powers {F : ℕ → ℕ} {s a B C : ℕ}
    (hbase : F 1 ≤ C) (hstep : ∀ N : ℕ, F (s * N) ≤ a * F N + B * N)
    (hcoef : a * C + B ≤ s * C) (d : ℕ) : F (s ^ d) ≤ C * s ^ d := by
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    rw [pow_succ']
    calc
      F (s * s ^ d) ≤ a * F (s ^ d) + B * s ^ d := hstep (s ^ d)
      _ ≤ a * (C * s ^ d) + B * s ^ d :=
        Nat.add_le_add_right (Nat.mul_le_mul_left a ih) _
      _ = (a * C + B) * s ^ d := by ring
      _ ≤ (s * C) * s ^ d := Nat.mul_le_mul_right (s ^ d) hcoef
      _ = C * (s * s ^ d) := by ring
private theorem block_recurrence_linear_bound {F : ℕ → ℕ} {s a B C : ℕ}
    (hs : 1 < s) (hmono : Monotone F) (hzero : F 0 = 0)
    (hbase : F 1 ≤ C) (hstep : ∀ N : ℕ, F (s * N) ≤ a * F N + B * N)
    (hcoef : a * C + B ≤ s * C) (n : ℕ) : F n ≤ C * s * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hzero]
  · let d := Nat.log s n + 1
    have hnd : n ≤ s ^ d := (Nat.lt_pow_succ_log_self hs n).le
    have hdn : s ^ d ≤ s * n := by
      rw [show s ^ d = s * s ^ Nat.log s n by exact pow_succ' s _]
      exact Nat.mul_le_mul_left s (Nat.pow_log_le_self s (Nat.ne_of_gt hn))
    calc
      F n ≤ F (s ^ d) := hmono hnd
      _ ≤ C * s ^ d := block_recurrence_bound_at_powers hbase hstep hcoef d
      _ ≤ C * (s * n) := Nat.mul_le_mul_left C hdn
      _ = C * s * n := by ring
private theorem card_rowGroups_le_sub_one_of_common_columns
    {k h w N s : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (Fin w × Fin h))
    (havoid : AvoidsPermutation p S) (group : Fin h → Fin N) (hgroup : Monotone group)
    (col : Fin s ↪o Fin w) (C : Finset (Fin s)) (hC : C.card = k) (R : Finset (Fin N))
    (hcommon : ∀ b ∈ R, ∀ j ∈ C, ∃ r : Fin h, group r = b ∧ (col j, r) ∈ S) :
    R.card ≤ k - 1 := by
  have hlt : R.card < k := by
    by_contra hnot
    obtain ⟨R', hR'R, hR'⟩ := Finset.exists_subset_card_eq (le_of_not_gt hnot)
    let rows := R'.orderEmbOfFin hR'
    let cols := C.orderEmbOfFin hC
    have hchoices : ∀ i : Fin k, ∃ r : Fin h,
        group r = rows i ∧ (col (cols (p i)), r) ∈ S := fun i =>
      hcommon (rows i) (hR'R (R'.orderEmbOfFin_mem hR' i))
        (cols (p i)) (C.orderEmbOfFin_mem hC (p i))
    choose r hrgroup hrmem using hchoices
    have hrmono : StrictMono r := fun i j hij => by
      have hgrlt : group (r i) < group (r j) := by
        rw [hrgroup i, hrgroup j]; exact rows.strictMono hij
      exact lt_of_not_ge fun hji => (not_le_of_gt hgrlt) (hgroup hji)
    exact havoid ⟨r, fun j => col (cols j), hrmono, col.strictMono.comp cols.strictMono, hrmem⟩
  omega
private theorem card_wide_rowGroups_le_sub_one_mul_choose
    {k h w N s : ℕ} (p : Equiv.Perm (Fin k)) (S : Finset (Fin w × Fin h))
    (havoid : AvoidsPermutation p S) (group : Fin h → Fin N) (hgroup : Monotone group)
    (col : Fin s ↪o Fin w) (columns : Fin N → Finset (Fin s)) (W : Finset (Fin N))
    (hwide : ∀ b ∈ W, k ≤ (columns b).card)
    (hwitness : ∀ b ∈ W, ∀ j ∈ columns b, ∃ r : Fin h, group r = b ∧ (col j, r) ∈ S) :
    W.card ≤ (k - 1) * Nat.choose s k := by
  classical
  let chosen : Fin N → Finset (Fin s) := fun b =>
    if hb : b ∈ W then Classical.choose (Finset.exists_subset_card_eq (hwide b hb)) else ∅
  have hchosen : ∀ b ∈ W, chosen b ⊆ columns b ∧ (chosen b).card = k := fun b hb => by
    simpa only [chosen, dif_pos hb] using
      Classical.choose_spec (Finset.exists_subset_card_eq (hwide b hb))
  let choices : Finset (Finset (Fin s)) := Finset.univ.powersetCard k
  have hmaps : ∀ b ∈ W, chosen b ∈ choices := fun b hb =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hchosen b hb).2⟩
  have hfiber : ∀ C ∈ choices, (W.filter fun b => chosen b = C).card ≤ k - 1 := by
    intro C hCmem
    apply card_rowGroups_le_sub_one_of_common_columns p S havoid group hgroup col C
      (Finset.mem_powersetCard.mp hCmem).2
    intro b hb j hj
    obtain ⟨hbW, hbeq⟩ := Finset.mem_filter.mp hb
    exact hwitness b hbW j ((hchosen b hbW).1 (hbeq ▸ hj))
  simpa only [choices, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_mul_card_image_of_maps_to hmaps (k - 1) hfiber
private def matrixBlockCoords {N s : ℕ} (q : Fin (N * s) × Fin (N * s)) : Fin N × Fin N :=
  (q.1.divNat, q.2.divNat)
private def matrixBlockCell {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s)))
    (b : Fin N × Fin N) : Finset (Fin (N * s) × Fin (N * s)) :=
  S.filter fun q => matrixBlockCoords q = b
private def matrixBlockCols {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s)))
    (b : Fin N × Fin N) : Finset (Fin s) :=
  (matrixBlockCell S b).image fun q => q.1.modNat
private def matrixBlockRows {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s)))
    (b : Fin N × Fin N) : Finset (Fin s) :=
  (matrixBlockCell S b).image fun q => q.2.modNat
private def matrixBlockContract {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s))) :
    Finset (Fin N × Fin N) :=
  S.image matrixBlockCoords
private def matrixWideBlocks {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s))) (k : ℕ) :
    Finset (Fin N × Fin N) :=
  (matrixBlockContract S).filter fun b => k ≤ (matrixBlockCols S b).card
private def matrixTallBlocks {N s : ℕ} (S : Finset (Fin (N * s) × Fin (N * s))) (k : ℕ) :
    Finset (Fin N × Fin N) :=
  (matrixBlockContract S).filter fun b => k ≤ (matrixBlockRows S b).card
private def matrixBlockEmbedding {N s : ℕ} (b : Fin N) : Fin s ↪o Fin (N * s) :=
  OrderEmbedding.ofStrictMono (fun j => finProdFinEquiv (b, j)) fun _ _ hij =>
    Nat.add_lt_add_right hij _
private theorem matrixBlock_divNat_monotone {N s : ℕ} :
    Monotone (fun q : Fin (N * s) => q.divNat) :=
  fun _ _ hqr => Nat.div_le_div_right hqr
private theorem block_source_eq_embedding {N s : ℕ} {q : Fin (N * s)} {b : Fin N} {j : Fin s}
    (hdiv : q.divNat = b) (hmod : q.modNat = j) : q = matrixBlockEmbedding b j := by
  apply finProdFinEquiv.symm.injective
  change (q.divNat, q.modNat) = finProdFinEquiv.symm (finProdFinEquiv (b, j))
  rw [finProdFinEquiv.symm_apply_apply]
  exact Prod.ext hdiv hmod
private theorem matrixBlockCell_card_le_cols_mul_rows {N s : ℕ}
    (S : Finset (Fin (N * s) × Fin (N * s))) (b : Fin N × Fin N) :
    (matrixBlockCell S b).card ≤ (matrixBlockCols S b).card * (matrixBlockRows S b).card := by
  let residues := fun q : Fin (N * s) × Fin (N * s) => (q.1.modNat, q.2.modNat)
  have hinj : Set.InjOn residues (matrixBlockCell S b : Set _) := by
    intro q hq r hr heq
    have hcoords : matrixBlockCoords q = matrixBlockCoords r :=
      (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hr).2.symm
    have hdivc : q.1.divNat = r.1.divNat := congrArg Prod.fst hcoords
    have hdivr : q.2.divNat = r.2.divNat := congrArg Prod.snd hcoords
    have hmodc : q.1.modNat = r.1.modNat := congrArg Prod.fst heq
    have hmodr : q.2.modNat = r.2.modNat := congrArg Prod.snd heq
    apply Prod.ext
    · apply finProdFinEquiv.symm.injective
      exact Prod.ext hdivc hmodc
    · apply finProdFinEquiv.symm.injective
      exact Prod.ext hdivr hmodr
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_product]
  refine Finset.card_le_card fun z hz => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨q, hq, rfl⟩, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
private theorem matrixWideBlocks_card_le {k N s : ℕ} (p : Equiv.Perm (Fin k))
    (S : Finset (Fin (N * s) × Fin (N * s))) (havoid : AvoidsPermutation p S) :
    (matrixWideBlocks S k).card ≤ (k - 1) * Nat.choose s k * N := by
  have hcard := Finset.card_le_mul_card_image_of_maps_to
    (f := Prod.fst) (s := matrixWideBlocks S k) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) ((k - 1) * Nat.choose s k) ?_
  · simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  intro c _
  have hbij : ((matrixWideBlocks S k).filter fun b => b.1 = c).card =
      (Finset.univ.filter fun r : Fin N => (c, r) ∈ matrixWideBlocks S k).card := by
    refine Finset.card_bij (fun b _ => b.2) ?_ ?_ ?_
    · intro b hb
      obtain ⟨hbB, hbc⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc ▸ hbB⟩
    · intro b hb d hd heq
      exact Prod.ext ((Finset.mem_filter.mp hb).2.trans (Finset.mem_filter.mp hd).2.symm) heq
    · intro r hr
      exact ⟨(c, r), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, rfl⟩, rfl⟩
  rw [hbij]
  refine card_wide_rowGroups_le_sub_one_mul_choose p S havoid
    (fun q => q.divNat) matrixBlock_divNat_monotone (matrixBlockEmbedding c)
    (fun r => matrixBlockCols S (c, r)) _ ?_ ?_
  · intro r hr
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2).2
  · intro r _ j hj
    obtain ⟨q, hq, hqmod⟩ := Finset.mem_image.mp hj
    obtain ⟨hqS, hqcoords⟩ := Finset.mem_filter.mp hq
    exact ⟨q.2, congrArg Prod.snd hqcoords,
      by rwa [← block_source_eq_embedding (congrArg Prod.fst hqcoords) hqmod]⟩
private theorem matrixBlockCols_swap {N s : ℕ}
    (S : Finset (Fin (N * s) × Fin (N * s))) (c r : Fin N) :
    matrixBlockCols (S.image Prod.swap) (r, c) = matrixBlockRows S (c, r) := by
  ext j
  constructor
  · intro hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hqS, hqc⟩ := Finset.mem_filter.mp hq
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hqS
    refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨huv, ?_⟩, rfl⟩
    exact Prod.ext (congrArg Prod.snd hqc) (congrArg Prod.fst hqc)
  · intro hj
    obtain ⟨⟨u, v⟩, hq, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨huv, hqc⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_image.mpr ⟨(v, u), Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩, ?_⟩, rfl⟩
    exact Prod.ext (congrArg Prod.snd hqc) (congrArg Prod.fst hqc)
private theorem matrixTallBlocks_eq_swap_wide {N s : ℕ}
    (S : Finset (Fin (N * s) × Fin (N * s))) (k : ℕ) :
    matrixTallBlocks S k = (matrixWideBlocks (S.image Prod.swap) k).image Prod.swap := by
  ext ⟨c, r⟩
  constructor
  · intro h
    obtain ⟨hc, hcard⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨u, v⟩, huv, huvc⟩ := Finset.mem_image.mp hc
    refine Finset.mem_image.mpr ⟨(r, c), Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(v, u), Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩,
        Prod.ext (congrArg Prod.snd huvc) (congrArg Prod.fst huvc)⟩
    · rwa [matrixBlockCols_swap]
  · intro h
    obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp h
    cases congrArg Prod.fst heq
    cases congrArg Prod.snd heq
    obtain ⟨hc, hcard⟩ := Finset.mem_filter.mp hab
    obtain ⟨q, hq, hqc⟩ := Finset.mem_image.mp hc
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u, v), huv, ?_⟩, ?_⟩
    · exact Prod.ext (congrArg Prod.snd hqc) (congrArg Prod.fst hqc)
    · rwa [matrixBlockCols_swap] at hcard
private theorem matrixTallBlocks_card_le {k N s : ℕ} (p : Equiv.Perm (Fin k))
    (S : Finset (Fin (N * s) × Fin (N * s))) (havoid : AvoidsPermutation p S) :
    (matrixTallBlocks S k).card ≤ (k - 1) * Nat.choose s k * N := by
  rw [matrixTallBlocks_eq_swap_wide, Finset.card_image_of_injective _ Prod.swap_injective]
  exact matrixWideBlocks_card_le p.symm (S.image Prod.swap)
    (avoidsPermutation_swap_symm p S havoid)
private theorem sum_le_card_mul_add_of_two_exception_sets {ι : Type*}
    (D W T : Finset ι) (f : ι → ℕ) (q M : ℕ) (hW : W ⊆ D) (hT : T ⊆ D)
    (hlarge : ∀ b ∈ D, f b ≤ M) (hsmall : ∀ b ∈ D, b ∉ W → b ∉ T → f b ≤ q) :
    ∑ b ∈ D, f b ≤ q * D.card + M * W.card + M * T.card := by
  classical
  have hpoint : ∀ b ∈ D,
      f b ≤ q + (if b ∈ W then M else 0) + (if b ∈ T then M else 0) := by
    intro b hb
    by_cases hbW : b ∈ W
    · have := hlarge b hb; simp only [hbW, ite_true]; omega
    · by_cases hbT : b ∈ T
      · have := hlarge b hb; simp only [hbW, hbT, ite_false, ite_true]; omega
      · simpa only [hbW, hbT, ite_false, add_zero] using hsmall b hb hbW hbT
  have hsum : ∀ E : Finset ι, E ⊆ D → (∑ b ∈ D, if b ∈ E then M else 0) = M * E.card := by
    intro E hE
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hE,
      Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  calc
    ∑ b ∈ D, f b ≤ ∑ b ∈ D, (q + (if b ∈ W then M else 0) + (if b ∈ T then M else 0)) :=
      Finset.sum_le_sum hpoint
    _ = q * D.card + M * W.card + M * T.card := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum W hW, hsum T hT,
        Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
private theorem card_le_block_recurrence_of_avoidsPermutation {k N s : ℕ}
    (p : Equiv.Perm (Fin k)) (S : Finset (Fin (N * s) × Fin (N * s)))
    (havoid : AvoidsPermutation p S) :
    S.card ≤ (k - 1) ^ 2 * (matrixBlockContract S).card +
      2 * s ^ 2 * (k - 1) * Nat.choose s k * N := by
  have hsum : S.card = ∑ b ∈ matrixBlockContract S, (matrixBlockCell S b).card :=
    Finset.card_eq_sum_card_image matrixBlockCoords S
  have hlarge : ∀ b ∈ matrixBlockContract S, (matrixBlockCell S b).card ≤ s * s := fun b _ =>
    (matrixBlockCell_card_le_cols_mul_rows S b).trans <| Nat.mul_le_mul
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin s))
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin s))
  have hsmall : ∀ b ∈ matrixBlockContract S,
      b ∉ matrixWideBlocks S k → b ∉ matrixTallBlocks S k →
      (matrixBlockCell S b).card ≤ (k - 1) * (k - 1) := by
    intro b hb hw ht
    have hc : (matrixBlockCols S b).card < k :=
      not_le.mp fun h => hw (Finset.mem_filter.mpr ⟨hb, h⟩)
    have hr : (matrixBlockRows S b).card < k :=
      not_le.mp fun h => ht (Finset.mem_filter.mpr ⟨hb, h⟩)
    exact (matrixBlockCell_card_le_cols_mul_rows S b).trans
      (Nat.mul_le_mul (by omega) (by omega))
  have hcount := sum_le_card_mul_add_of_two_exception_sets
    (matrixBlockContract S) (matrixWideBlocks S k) (matrixTallBlocks S k)
    (fun b => (matrixBlockCell S b).card) ((k - 1) * (k - 1)) (s * s)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) hlarge hsmall
  rw [← hsum] at hcount
  calc
    S.card ≤ (k - 1) * (k - 1) * (matrixBlockContract S).card +
        (s * s) * (matrixWideBlocks S k).card + (s * s) * (matrixTallBlocks S k).card := hcount
    _ ≤ (k - 1) * (k - 1) * (matrixBlockContract S).card +
        (s * s) * ((k - 1) * Nat.choose s k * N) +
        (s * s) * ((k - 1) * Nat.choose s k * N) :=
      Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (matrixWideBlocks_card_le p S havoid)) _)
        (Nat.mul_le_mul_left _ (matrixTallBlocks_card_le p S havoid))
    _ = (k - 1) ^ 2 * (matrixBlockContract S).card +
        2 * s ^ 2 * (k - 1) * Nat.choose s k * N := by ring
open scoped Classical in
noncomputable def permutationExtremal {k : ℕ} (p : Equiv.Perm (Fin k)) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).powerset.filter (AvoidsPermutation p)).sup Finset.card
theorem card_le_permutationExtremal {k n : ℕ} {p : Equiv.Perm (Fin k)}
    {S : Finset (Fin n × Fin n)} (h : AvoidsPermutation p S) :
    S.card ≤ permutationExtremal p n := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), h⟩)
theorem permutationExtremal_le {k n : ℕ} {p : Equiv.Perm (Fin k)} {B : ℕ}
    (h : ∀ S : Finset (Fin n × Fin n), AvoidsPermutation p S → S.card ≤ B) :
    permutationExtremal p n ≤ B := by
  classical
  exact Finset.sup_le fun S hS => h S (Finset.mem_filter.mp hS).2
@[simp] theorem permutationExtremal_zero {k : ℕ} (p : Equiv.Perm (Fin k)) :
    permutationExtremal p 0 = 0 :=
  Nat.eq_zero_of_le_zero <| permutationExtremal_le fun S _ =>
    (Finset.card_le_univ S).trans_eq (by simp)
private theorem permutationExtremal_one_le {k : ℕ} (p : Equiv.Perm (Fin k)) :
    permutationExtremal p 1 ≤ 1 :=
  permutationExtremal_le fun S _ => (Finset.card_le_univ S).trans_eq (by simp)
theorem permutationExtremal_eq_zero_of_le_one {k : ℕ} (hk : k ≤ 1)
    (p : Equiv.Perm (Fin k)) (n : ℕ) : permutationExtremal p n = 0 :=
  Nat.eq_zero_of_le_zero <| permutationExtremal_le fun S hS => by
    simp [eq_empty_of_avoidsPermutation_of_le_one hk hS]
theorem permutationExtremal_monotone {k : ℕ} (p : Equiv.Perm (Fin k)) :
    Monotone (permutationExtremal p) := by
  intro n m hnm
  apply permutationExtremal_le
  intro S hS
  let f : Fin n → Fin m := Fin.castLE hnm
  have hf : StrictMono f := fun _ _ hij => hij
  have hinj : Function.Injective fun q : Fin n × Fin n => (f q.1, f q.2) := fun _ _ hab =>
    Prod.ext (hf.injective (congrArg Prod.fst hab)) (hf.injective (congrArg Prod.snd hab))
  have hcard := card_le_permutationExtremal (avoidsPermutation_image_monotone hf.monotone
    hf.monotone hS)
  rwa [Finset.card_image_of_injective S hinj] at hcard
def permutationBlockSize (k : ℕ) : ℕ := (k - 1) ^ 2 + 1
def permutationBlockAdditive (k : ℕ) : ℕ :=
  2 * (permutationBlockSize k) ^ 2 * (k - 1) * Nat.choose (permutationBlockSize k) k
def permutationLinearConstant (k : ℕ) : ℕ :=
  (permutationBlockAdditive k + 1) * permutationBlockSize k
theorem permutationExtremal_block_recurrence {k : ℕ} (p : Equiv.Perm (Fin k)) (N : ℕ) :
    permutationExtremal p (permutationBlockSize k * N) ≤
      (k - 1) ^ 2 * permutationExtremal p N + permutationBlockAdditive k * N := by
  rw [Nat.mul_comm (permutationBlockSize k) N]
  apply permutationExtremal_le
  intro S hS
  have hcontract : AvoidsPermutation p (matrixBlockContract S) :=
    avoidsPermutation_image_monotone matrixBlock_divNat_monotone matrixBlock_divNat_monotone hS
  exact (card_le_block_recurrence_of_avoidsPermutation p S hS).trans <|
    Nat.add_le_add_right
      (Nat.mul_le_mul_left ((k - 1) ^ 2) (card_le_permutationExtremal hcontract)) _
theorem permutationExtremal_le_linear {k : ℕ} (p : Equiv.Perm (Fin k)) (n : ℕ) :
    permutationExtremal p n ≤ permutationLinearConstant k * n := by
  by_cases hk : k ≤ 1
  · rw [permutationExtremal_eq_zero_of_le_one hk p n]
    exact Nat.zero_le _
  · have hsub : 1 ≤ k - 1 := by omega
    have hsq : 1 ≤ (k - 1) ^ 2 := by simpa [pow_two] using Nat.mul_le_mul hsub hsub
    have hs : 1 < permutationBlockSize k := by unfold permutationBlockSize; omega
    have hbase : permutationExtremal p 1 ≤ permutationBlockAdditive k + 1 :=
      (permutationExtremal_one_le p).trans (by omega)
    have hcoef : (k - 1) ^ 2 * (permutationBlockAdditive k + 1) + permutationBlockAdditive k ≤
        permutationBlockSize k * (permutationBlockAdditive k + 1) := by
      calc
        _ ≤ (k - 1) ^ 2 * (permutationBlockAdditive k + 1) + (permutationBlockAdditive k + 1) :=
          Nat.add_le_add_left (by omega) _
        _ = permutationBlockSize k * (permutationBlockAdditive k + 1) := by
          unfold permutationBlockSize; ring
    exact block_recurrence_linear_bound hs (permutationExtremal_monotone p)
      (permutationExtremal_zero p) hbase (permutationExtremal_block_recurrence p) hcoef n
theorem card_le_permutationLinearConstant_mul_dimension {k n : ℕ}
    {p : Equiv.Perm (Fin k)} {S : Finset (Fin n × Fin n)} (havoid : AvoidsPermutation p S) :
    S.card ≤ permutationLinearConstant k * n :=
  (card_le_permutationExtremal havoid).trans (permutationExtremal_le_linear p n)
theorem card_le_permutationLinearConstant_mul_of_card_le {α β : Type*}
    [LinearOrder α] [LinearOrder β] [DecidableEq α] [DecidableEq β]
    {k : ℕ} {p : Equiv.Perm (Fin k)} {S : Finset (α × β)} (m : ℕ)
    (hc : (S.image Prod.fst).card ≤ m) (hr : (S.image Prod.snd).card ≤ m)
    (havoid : AvoidsPermutation p S) :
    S.card ≤ permutationLinearConstant k * m := by
  obtain ⟨T, hcard, hiff⟩ := exists_fin_compression S m hc hr
  rw [← hcard]
  exact card_le_permutationLinearConstant_mul_dimension (fun h => havoid ((hiff k p).mp h))
end Cslib.PermutationPattern
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.DatedBarrier
section
namespace Cslib.DataStructure.SplayTree.Geometry
def touchedKeysInSlab {n : ℕ} (G : History n) (lo hi : ℤ)
    (region : Finset (Fin n)) : Finset (Fin n) :=
  ((G.filter fun p => lo ≤ p.2 ∧ p.2 ≤ hi).image Prod.fst) ∩ region
theorem mem_touchedKeysInSlab {n : ℕ} {G : History n} {lo hi : ℤ}
    {region : Finset (Fin n)} {x : Fin n} :
    x ∈ touchedKeysInSlab G lo hi region ↔
      x ∈ region ∧ ∃ v, lo ≤ v ∧ v ≤ hi ∧ (x, v) ∈ G := by
  classical
  simp only [touchedKeysInSlab, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Prod.exists]
  grind
theorem sum_card_touchedKeysInSlab_le {n : ℕ} {J : Type*}
    (G : History n) (pieces : Finset J) (first last : J → ℤ)
    (region : J → Finset (Fin n))
    (hunique : ∀ i ∈ pieces, ∀ j ∈ pieces, ∀ p ∈ G,
      first i ≤ p.2 → p.2 ≤ last i → p.1 ∈ region i →
      first j ≤ p.2 → p.2 ≤ last j → p.1 ∈ region j → i = j) :
    (∑ i ∈ pieces, (touchedKeysInSlab G (first i) (last i) (region i)).card) ≤ G.card := by
  classical
  let box i := G.filter fun p => first i ≤ p.2 ∧ p.2 ≤ last i ∧ p.1 ∈ region i
  have hdisj : (↑pieces : Set J).PairwiseDisjoint box := fun i hi j hj hne =>
    Finset.disjoint_left.mpr fun p hp hq => by
      simp only [box, Finset.mem_filter] at hp hq
      exact hne (hunique i hi j hj p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hq.2.1 hq.2.2.1 hq.2.2.2)
  exact ((Finset.sum_le_sum fun i _ =>
      (Finset.card_le_card (t := (box i).image Prod.fst) fun x hx => by
        obtain ⟨hxr, v, hlo, hhi, hxv⟩ := mem_touchedKeysInSlab.mp hx
        exact Finset.mem_image.mpr ⟨(x, v), Finset.mem_filter.mpr ⟨hxv, hlo, hhi, hxr⟩, rfl⟩).trans
        Finset.card_image_le).trans_eq (Finset.card_biUnion hdisj).symm).trans
    (Finset.card_le_card fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_biUnion.mp hp).choose_spec.2).1)
def NoOriginalInSlab {n : ℕ} (X : List (Fin n)) (lo hi : ℤ) (a e : Fin n) : Prop :=
  ∀ p ∈ initialGrid X, lo < p.2 → p.2 ≤ hi → ¬ keyBetween a e p.1
theorem exists_touch_in_earlier_slab {n : ℕ} {X : List (Fin n)} {G : History n}
    (hG : WeaklyVisible X G) {a e x : Fin n} {lo hi ta te u : ℤ}
    (hlo : 0 < lo) (hax : a < x) (hxe : x < e)
    (ha : (a, ta) ∈ G) (he : (e, te) ∈ G)
    (hloa : lo ≤ ta) (hloe : lo ≤ te) (hahi : ta ≤ hi) (hehi : te ≤ hi)
    (hxu : (x, u) ∈ G) (hhiu : hi < u)
    (hempty : NoOriginalInSlab X hi u a e) :
    ∃ v, lo ≤ v ∧ v ≤ hi ∧ (x, v) ∈ G := by
  classical
  let V := (colRowsBelow G x (u + 1)).filter (lo ≤ ·)
  have hV : V.Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨mem_colRowsBelow.mpr ⟨hxu, by omega⟩, by omega⟩⟩
  let v := V.min' hV
  obtain ⟨hvrows, hlov⟩ := Finset.mem_filter.mp (Finset.min'_mem V hV)
  obtain ⟨hxv, hvu⟩ := mem_colRowsBelow.mp hvrows
  by_cases hvhi : v ≤ hi
  · exact ⟨v, hlov, hvhi, hxv⟩
  · exfalso
    obtain ⟨k, hk, hvk, hdom⟩ := hG (x, v) hxv
    dsimp only at hvk hdom
    have hraw : ¬ keyBetween a e (X[k]'hk) := hempty (X[k]'hk, v)
      (mem_initialGrid_iff.mpr ⟨k, hk, Prod.ext rfl hvk⟩) (by omega) (by omega)
    have hheight : colHeightBelow G x v < lo := by_contra fun h => by
      obtain ⟨hmem, hlt⟩ := colHeightBelow_mem_of_pos (by omega : 0 < colHeightBelow G x v)
      have := Finset.min'_le V _
        (Finset.mem_filter.mpr ⟨mem_colRowsBelow.mpr ⟨hmem, by omega⟩, by omega⟩)
      omega
    have hxraw : x ≠ X[k]'hk := fun h =>
      hraw (h ▸ (keyBetween_iff_of_le (hax.trans hxe).le).mpr ⟨hax.le, hxe.le⟩)
    have hbar (b : Fin n) (tb : ℤ) (hb : (b, tb) ∈ G) (hlob : lo ≤ tb) (hbhi : tb ≤ hi) :
        ¬ keyBetween (X[k]'hk) x b := fun hkey => by
      have := (le_colHeightBelow_of_mem hb (by omega)).trans (hdom hxraw b hkey)
      omega
    rw [keyBetween_iff_of_le (hax.trans hxe).le] at hraw
    by_cases hxa' : X[k]'hk < a
    · exact hbar a ta ha hloa hahi
        ((keyBetween_iff_of_le (hxa'.trans hax).le).mpr ⟨hxa'.le, hax.le⟩)
    · have her : e < X[k]'hk := by omega
      exact hbar e te he hloe hehi ((keyBetween_comm _ _ _).mpr
        ((keyBetween_iff_of_le (hxe.trans her).le).mpr ⟨hxe.le, her.le⟩))
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.Foundations.Combinatorics.IntervalBundling
section
namespace Cslib
structure IntervalBundling {ι α : Type*} [LinearOrder α]
    (S : Finset ι) (left right : ι → α) where
  representatives : Finset ι
  representatives_subset : representatives ⊆ S
  assign : ι → ι
  assign_mem : ∀ i ∈ S, assign i ∈ representatives
  contains_assigned : ∀ i ∈ S, left i < right (assign i) ∧ right (assign i) ≤ right i
  representatives_disjoint : ∀ c ∈ representatives, ∀ d ∈ representatives, c ≠ d →
    right c ≤ left d ∨ right d ≤ left c
private theorem exists_intervalBundling_step {ι α : Type*} [LinearOrder α]
    {S : Finset ι} {left right : ι → α} {c : ι} (hc : c ∈ S)
    (hmin : ∀ i ∈ S, right c ≤ right i)
    (B : IntervalBundling (S.filter fun i => right c ≤ left i) left right) :
    Nonempty (IntervalBundling S left right) := by
  classical
  let T := S.filter fun i => right c ≤ left i
  have hTsub : T ⊆ S := Finset.filter_subset _ _
  refine ⟨{
    representatives := insert c B.representatives
    representatives_subset := fun i hi => by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hc
      · exact hTsub (B.representatives_subset hi)
    assign := fun i => if i ∈ T then B.assign i else c
    assign_mem := fun i hi => by
      by_cases hiT : i ∈ T
      · simpa only [if_pos hiT] using Finset.mem_insert_of_mem (B.assign_mem i hiT)
      · simp only [if_neg hiT, Finset.mem_insert_self]
    contains_assigned := fun i hi => by
      by_cases hiT : i ∈ T
      · simpa only [if_pos hiT] using B.contains_assigned i hiT
      · have hleft : left i < right c := lt_of_not_ge fun h => hiT (Finset.mem_filter.mpr ⟨hi, h⟩)
        simpa only [if_neg hiT] using And.intro hleft (hmin i hi)
    representatives_disjoint := fun i hi j hj hij => by
      rcases Finset.mem_insert.mp hi with rfl | hi <;>
        rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (hij rfl).elim
      · exact Or.inl (Finset.mem_filter.mp (B.representatives_subset hj)).2
      · exact Or.inr (Finset.mem_filter.mp (B.representatives_subset hi)).2
      · exact B.representatives_disjoint i hi j hj hij }⟩
theorem exists_intervalBundling {ι α : Type*} [LinearOrder α]
    (S : Finset ι) (left right : ι → α)
    (hproper : ∀ i ∈ S, left i < right i) :
    Nonempty (IntervalBundling S left right) := by
  classical
  revert hproper
  induction S using Finset.strongInductionOn
  next S ih =>
    intro hproper
    by_cases hS : S = ∅
    · subst S
      exact ⟨{
        representatives := ∅
        representatives_subset := Finset.Subset.refl _
        assign := id
        assign_mem := fun _ h => (Finset.notMem_empty _ h).elim
        contains_assigned := fun _ h => (Finset.notMem_empty _ h).elim
        representatives_disjoint := fun _ h => (Finset.notMem_empty _ h).elim }⟩
    · obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image S right
        (Finset.nonempty_iff_ne_empty.mpr hS)
      let T := S.filter fun i => right c ≤ left i
      have hTsub : T ⊆ S := Finset.filter_subset _ _
      have hcT : c ∉ T := fun h =>
        not_le_of_gt (hproper c hc) (Finset.mem_filter.mp h).2
      have hTss : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨hTsub, fun heq => hcT (heq ▸ hc)⟩
      obtain ⟨B⟩ := ih T hTss (fun i hi => hproper i (hTsub hi))
      exact exists_intervalBundling_step hc hmin B
namespace IntervalBundling
open scoped Classical in
noncomputable def bundle {ι α : Type*} [LinearOrder α]
    {S : Finset ι} {left right : ι → α} (B : IntervalBundling S left right)
    (c : ι) : Finset ι :=
  S.filter fun i => B.assign i = c
@[simp]
theorem mem_bundle {ι α : Type*} [LinearOrder α]
    {S : Finset ι} {left right : ι → α} {B : IntervalBundling S left right}
    {c i : ι} : i ∈ B.bundle c ↔ i ∈ S ∧ B.assign i = c := by
  classical
  simp only [bundle, Finset.mem_filter]
theorem band_injOn {ι α κ : Type*} [LinearOrder α]
    {S : Finset ι} {left right : ι → α} (B : IntervalBundling S left right)
    (band : ι → κ) (first : κ → α)
    (hfirst : ∀ i ∈ S, left i < first (band i) ∧ first (band i) ≤ right i) :
    Set.InjOn band B.representatives := by
  intro c hc d hd heq
  by_contra hne
  obtain hcd | hdc := B.representatives_disjoint c hc d hd hne
  · have hcpoint := (hfirst c (B.representatives_subset hc)).2
    have hdpoint := (hfirst d (B.representatives_subset hd)).1
    rw [heq] at hcpoint
    exact not_lt_of_ge (hcpoint.trans hcd) hdpoint
  · have hdpoint := (hfirst d (B.representatives_subset hd)).2
    have hcpoint := (hfirst c (B.representatives_subset hc)).1
    rw [heq] at hcpoint
    exact not_lt_of_ge (hdpoint.trans hdc) hcpoint
theorem source_injOn_bundle {ι α κ : Type*} [LinearOrder α]
    {S : Finset ι} {left right : ι → α} (B : IntervalBundling S left right)
    (source : ι → κ)
    (hdisjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → source i = source j →
      right i ≤ left j ∨ right j ≤ left i)
    (c : ι) : Set.InjOn source (B.bundle c) := by
  intro i hi j hj hsource
  obtain ⟨hiS, hic⟩ := mem_bundle.mp hi
  obtain ⟨hjS, hjc⟩ := mem_bundle.mp hj
  by_contra hne
  obtain hij | hji := hdisjoint i hiS j hjS hne hsource
  · have hleft := (B.contains_assigned j hjS).1
    have hiright := (B.contains_assigned i hiS).2
    rw [hic] at hiright
    rw [hjc] at hleft
    exact not_lt_of_ge (hiright.trans hij) hleft
  · have hleft := (B.contains_assigned i hiS).1
    have hjright := (B.contains_assigned j hjS).2
    rw [hjc] at hjright
    rw [hic] at hleft
    exact not_lt_of_ge (hjright.trans hji) hleft
private theorem right_lt_next_chosen {ι α κ : Type*}
    [LinearOrder α] {S : Finset ι} {left right : ι → α}
    (B : IntervalBundling S left right) (source : ι → κ)
    (hdisjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → source i = source j →
      right i ≤ left j ∨ right j ≤ left i)
    {c c' i j : ι} (hi : i ∈ B.bundle c) (hj : j ∈ B.bundle c')
    (hc : right c < right c') (hsource : source i = source j) :
    right i < right c' := by
  obtain ⟨hiS, hic⟩ := mem_bundle.mp hi
  obtain ⟨hjS, hjc⟩ := mem_bundle.mp hj
  have hicontains := B.contains_assigned i hiS
  have hjcontains := B.contains_assigned j hjS
  rw [hic] at hicontains
  rw [hjc] at hjcontains
  have hij : i ≠ j := fun hij =>
    (ne_of_lt hc) (congrArg right (hic.symm.trans ((congrArg B.assign hij).trans hjc)))
  rcases hdisjoint i hiS j hjS hij hsource with h | h
  · exact lt_of_le_of_lt h hjcontains.1
  · have := hjcontains.2.trans (h.trans hicontains.1.le)
    exact (not_le_of_gt hc this).elim
theorem shared_bundle_bracket {ι α κ : Type*}
    [LinearOrder α] {S : Finset ι} {left right : ι → α}
    (B : IntervalBundling S left right) (source : ι → κ)
    (hdisjoint : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → source i = source j →
      right i ≤ left j ∨ right j ≤ left i)
    {c₀ c₁ c₂ p₀ p₁ p₂ q₁ q₂ : ι}
    (hp₀ : p₀ ∈ B.bundle c₀) (hp₁ : p₁ ∈ B.bundle c₁)
    (hp₂ : p₂ ∈ B.bundle c₂) (hq₁ : q₁ ∈ B.bundle c₁) (hq₂ : q₂ ∈ B.bundle c₂)
    (hc₀₁ : right c₀ < right c₁) (hc₁₂ : right c₁ < right c₂)
    (hsource₀₁ : source p₀ = source p₁) (hsource₁₂ : source q₁ = source q₂) :
    right p₀ < right q₁ ∧ right q₁ < right p₂ := by
  have hleft := B.right_lt_next_chosen source hdisjoint hp₀ hp₁ hc₀₁ hsource₀₁
  have hright := B.right_lt_next_chosen source hdisjoint hq₁ hq₂ hc₁₂ hsource₁₂
  have hqcontains := (B.contains_assigned q₁ (mem_bundle.mp hq₁).1).2
  rw [(mem_bundle.mp hq₁).2] at hqcontains
  have hpcontains := (B.contains_assigned p₂ (mem_bundle.mp hp₂).1).2
  rw [(mem_bundle.mp hp₂).2] at hpcontains
  exact ⟨hleft.trans_le hqcontains, hright.trans_le hpcontains⟩
end IntervalBundling
end Cslib
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.UniformGridCounting
section
namespace Cslib.DataStructure.SplayTree.Geometry
def uniformBandFirst (D u : ℕ) : ℤ := (u * D + 1 : ℕ)
def uniformBandLast (D u : ℕ) : ℤ := ((u + 1) * D : ℕ)
theorem uniformTimeBand_eq_iff {D u : ℕ} (hD : 0 < D) {t : ℤ} (ht : 0 < t) :
    uniformTimeBand D t = u ↔ uniformBandFirst D u ≤ t ∧ t ≤ uniformBandLast D u := by
  dsimp only [uniformTimeBand, uniformBandFirst, uniformBandLast]
  rw [Nat.div_eq_iff hD, Nat.add_mul, one_mul]
  omega
theorem uniformBandLast_lt_first {D u v : ℕ} (huv : u < v) :
    uniformBandLast D u < uniformBandFirst D v :=
  Int.ofNat_lt.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_right D huv))
private theorem mem_occupiedColumns {α β : Type*} [DecidableEq α] [DecidableEq β]
    {occupied : Finset (α × β)} {r : β} {x : α} :
    x ∈ occupiedColumns occupied r ↔ (x, r) ∈ occupied := by
  simp only [occupiedColumns, Finset.mem_image, Finset.mem_filter, Prod.exists]
  grind
private theorem injOn_fst_filter_snd_eq {α β : Type*} [DecidableEq β]
    (occupied : Finset (α × β)) (r : β) :
    Set.InjOn Prod.fst (↑(occupied.filter fun q => q.2 = r) : Set (α × β)) :=
  fun _ hp _ hq h =>
    Prod.ext h ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
theorem gapIndex_mono {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (r : β) : Monotone (gapIndex occupied r) :=
  Finset.orderedRank_mono _
def SameEmptyGap {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (r : β) (x y : α) : Prop :=
  (x, r) ∉ occupied ∧ (y, r) ∉ occupied ∧ gapIndex occupied r x = gapIndex occupied r y
theorem sameEmptyGap_iff_no_occupied_between {α β : Type*}
    [LinearOrder α] [DecidableEq β] (occupied : Finset (α × β)) (r : β) (x y : α) :
    SameEmptyGap occupied r x y ↔ ∀ z ∈ Set.uIcc x y, (z, r) ∉ occupied := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [SameEmptyGap, Set.uIcc_comm, eq_comm, and_left_comm] using
      this y x (le_of_not_ge hxy)
  refine ⟨fun ⟨_, hy, hgap⟩ z hz hzO => ?_, fun hno => ⟨hno x Set.left_mem_uIcc,
      hno y Set.right_mem_uIcc, (Finset.orderedRank_eq_iff_disjoint_Ico hxy).mpr
        (Set.disjoint_left.mpr fun z hzO hzx =>
          hno z (Set.mem_uIcc_of_le hzx.1 hzx.2.le) (mem_occupiedColumns.mp hzO))⟩⟩
  rw [Set.uIcc_of_le hxy] at hz
  rcases eq_or_lt_of_le hz.2 with rfl | hlt
  · exact hy hzO
  · exact Set.disjoint_left.mp ((Finset.orderedRank_eq_iff_disjoint_Ico hxy).mp hgap)
      (mem_occupiedColumns.mpr hzO) ⟨hz.1, hlt⟩
theorem sameEmptyGap_of_image_refinement {α β γ δ : Type*}
    [LinearOrder α] [DecidableEq β] [LinearOrder γ] [DecidableEq δ]
    (occupied : Finset (α × β)) (f : α → γ) (g : β → δ) (hf : Monotone f)
    {r : β} {x y : α}
    (hgap : SameEmptyGap (occupied.image fun p => (f p.1, g p.2)) (g r) (f x) (f y)) :
    SameEmptyGap occupied r x y :=
  (sameEmptyGap_iff_no_occupied_between occupied r x y).mpr fun z hz hzO =>
    (sameEmptyGap_iff_no_occupied_between _ (g r) (f x) (f y)).mp hgap (f z)
      (hf.image_uIcc_subset ⟨z, hz, rfl⟩) (Finset.mem_image.mpr ⟨(z, r), hzO, rfl⟩)
theorem sameEmptyGap_of_sourceVertex_eq {n : ℕ} {X : List (Fin n)} {G : History n}
    {W : ℕ} {p q : Point n}
    (hp : sourceCell G W p ∉ uniformOccupied X W)
    (hq : sourceCell G W q ∉ uniformOccupied X W)
    (hparent : sourceVertex X W G p = sourceVertex X W G q) :
    SameEmptyGap (uniformOccupied X W) (sourceBand G W p)
      (uniformKeyBand W p.1) (uniformKeyBand W q.1) := by
  have hrow : sourceBand G W p = sourceBand G W q := congrArg Prod.fst hparent
  exact ⟨hp, by simpa only [sourceCell, hrow] using hq,
    by simpa only [sourceVertex, hrow] using congrArg Prod.snd hparent⟩
private theorem mem_childBandRange {d u H : ℕ} (hd : 0 < d) :
    u ∈ Finset.Ico (H * d) ((H + 1) * d) ↔ u / d = H := by
  rw [Finset.mem_Ico, Nat.div_eq_iff hd, Nat.add_mul]
  omega
private theorem gapIndex_bounds_in_childBandRange (O : Finset (ℕ × ℕ))
    {d j K u : ℕ} (hd : 0 < d) (hj : j / d = K) :
    gapIndex O u (K * d) ≤ gapIndex O u j ∧
      gapIndex O u j ≤ gapIndex O u (K * d) +
        (O.filter fun q => q.2 = u ∧ q.1 / d = K).card := by
  obtain ⟨hstart, hend⟩ := Finset.mem_Ico.mp ((mem_childBandRange hd).mpr hj)
  refine ⟨gapIndex_mono O u hstart, ?_⟩
  have hcard (x : ℕ) : gapIndex O u x = (O.filter fun p => p.2 = u ∧ p.1 < x).card := by
    change ((occupiedColumns O u).filter (· < x)).card = _
    rw [occupiedColumns, Finset.filter_image,
      Finset.card_image_of_injOn ((injOn_fst_filter_snd_eq O u).mono (Finset.filter_subset _ _)),
      Finset.filter_filter]
  rw [hcard, hcard]
  refine (Finset.card_le_card fun q hq => ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_union, Finset.mem_filter] at hq ⊢
  by_cases hqstart : q.1 < K * d
  · exact .inl ⟨hq.1, hq.2.1, hqstart⟩
  · exact .inr ⟨hq.1, hq.2.1, (mem_childBandRange hd).mp
      (Finset.mem_Ico.mpr ⟨le_of_not_gt hqstart, hq.2.2.trans hend⟩)⟩
private theorem card_child_vertices_in_parent_cell_le_of_child_bands {α : Type*}
    (O : Finset (ℕ × ℕ)) (E : Finset α) (key time : α → ℕ) (Q : ℕ × ℕ)
    {d : ℕ} (hd : 0 < d) :
    (((E.filter fun p => (key p / d, time p / d) = Q).image
          fun p => (time p, gapIndex O (time p) (key p))).card) ≤
      d + (O.filter fun q => (q.1 / d, q.2 / d) = Q).card := by
  let V := (E.filter fun p => (key p / d, time p / d) = Q).image
    fun p => (time p, gapIndex O (time p) (key p))
  let U := Finset.Ico (Q.2 * d) ((Q.2 + 1) * d)
  have hrow (u : ℕ) : (V.filter fun v => v.1 = u).card ≤
      1 + (O.filter fun q => q.2 = u ∧ q.1 / d = Q.1).card := by
    have hc := Finset.card_le_card_of_injOn Prod.snd
      (s := V.filter fun v => v.1 = u)
      (t := Finset.Icc (gapIndex O u (Q.1 * d))
        (gapIndex O u (Q.1 * d) + (O.filter fun q => q.2 = u ∧ q.1 / d = Q.1).card))
      (fun v hv => by
        obtain ⟨hvV, hrow⟩ := Finset.mem_filter.mp hv
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hvV
        dsimp only at hrow
        subst hrow
        exact Finset.mem_Icc.mpr
          (gapIndex_bounds_in_childBandRange O hd (congrArg Prod.fst (Finset.mem_filter.mp hp).2)))
      (fun _ hv _ hw heq =>
        Prod.ext ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm) heq)
    rw [Nat.card_Icc] at hc
    omega
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := U) fun v hv => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact (mem_childBandRange hd).mpr (congrArg Prod.snd (Finset.mem_filter.mp hp).2)]
  refine (Finset.sum_le_sum fun u _ => hrow u).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, mul_one,
    Finset.card_eq_sum_card_fiberwise (t := U) (f := Prod.snd) fun _ hq =>
      (mem_childBandRange hd).mpr (congrArg Prod.snd (Finset.mem_filter.mp hq).2)]
  congr 1
  · rw [Nat.card_Ico, Nat.add_mul]
    omega
  · refine Finset.sum_congr rfl fun u hu => congrArg Finset.card (Finset.ext fun q => ?_)
    have := (mem_childBandRange hd).mp hu
    simp only [Finset.mem_filter, Prod.ext_iff]
    grind
theorem sum_card_child_vertices_in_occupied_parent_cells_le_of_child_bands {α : Type*}
    (O : Finset (ℕ × ℕ)) (E : Finset α) (key time : α → ℕ) {d : ℕ} [NeZero d] :
    (∑ Q ∈ O.image (fun q => (q.1 / d, q.2 / d)),
      ((E.filter fun p => (key p / d, time p / d) = Q).image
        fun p => (time p, gapIndex O (time p) (key p))).card) ≤
      d * (O.image fun q => (q.1 / d, q.2 / d)).card + O.card := by
  refine (Finset.sum_le_sum fun Q _ =>
    card_child_vertices_in_parent_cell_le_of_child_bands O E key time Q (NeZero.pos d)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_card_fiberwise
    (fun _ hq => Finset.mem_image_of_mem (fun q : ℕ × ℕ => (q.1 / d, q.2 / d)) hq),
    Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
def uniformGapSlots (O : Finset (ℕ × ℕ)) (b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range b).biUnion fun u =>
    (Finset.range ((occupiedColumns O u).card + 1)).image fun g => (u, g)
theorem card_uniformGapSlots_le (O : Finset (ℕ × ℕ)) (b : ℕ) :
    (uniformGapSlots O b).card ≤ b + O.card := by
  have h1 : (uniformGapSlots O b).card ≤ ∑ u ∈ Finset.range b, ((occupiedColumns O u).card + 1) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ =>
      Finset.card_image_le.trans_eq (Finset.card_range _))
  simp only [occupiedColumns, Finset.card_image_of_injOn (injOn_fst_filter_snd_eq O _),
    Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.card_range,
    Finset.sum_card_fiberwise_eq_card_filter O (Finset.range b) Prod.snd] at h1
  have := Finset.card_filter_le O fun q => q.2 ∈ Finset.range b
  omega
def representativesInKeyBand {n : ℕ} (W : ℕ) (E : Finset (Point n))
    (K : ℕ) : Finset (Point n) :=
  E.filter fun p => uniformKeyBand W p.1 = K
theorem mul_card_image_parent_keyBand_le {n D d : ℕ} (hD : 0 < D) [NeZero d]
    (hfactor : d ≤ n ⌈/⌉ D) (E : Finset (Point n)) :
    d * (E.image (fun p => uniformKeyBand (D * d) p.1)).card ≤ 2 * (n ⌈/⌉ D) :=
  (Nat.mul_le_mul_left d <| (Finset.card_le_card (t := Finset.range (n ⌈/⌉ (D * d))) fun K hK => by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hK
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.mul_pos hD (NeZero.pos d))).mpr
        (p.1.isLt.trans_le (Nat.le_ceilDiv_mul (Nat.mul_pos hD (NeZero.pos d)))))).trans_eq
    (Finset.card_range _)).trans (Nat.mul_ceilDiv_mul_le_two_mul_ceilDiv hD (NeZero.pos d) hfactor)
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotIntervalBundling
section
namespace Cslib.DataStructure.SplayTree.Geometry
open Cslib
def extendedRepresentativeLeft {n : ℕ} (X : List (Fin n)) (W : ℕ)
    (p : Point n) : ℤ :=
  min (2 * (accessColAt X p).val)
    (2 * ((uniformKeyBand W p.1 * W : ℕ) : ℤ) - 1)
def extendedRepresentativeRight {n : ℕ} (p : Point n) : ℤ := 2 * p.1.val
private theorem extendedRepresentative_contains_first {n : ℕ} (X : List (Fin n)) (W : ℕ)
    (p : Point n) :
    extendedRepresentativeLeft X W p < 2 * ((uniformKeyBand W p.1 * W : ℕ) : ℤ) ∧
      2 * ((uniformKeyBand W p.1 * W : ℕ) : ℤ) ≤ extendedRepresentativeRight p := by
  have : ((uniformKeyBand W p.1 * W : ℕ) : ℤ) ≤ p.1.val :=
    Int.ofNat_le.mpr (Nat.div_mul_le_self p.1.val W)
  unfold extendedRepresentativeLeft extendedRepresentativeRight
  exact ⟨(min_le_right _ _).trans_lt (by omega), by omega⟩
theorem extendedRepresentative_proper {n : ℕ} (X : List (Fin n)) (W : ℕ)
    (p : Point n) : extendedRepresentativeLeft X W p < extendedRepresentativeRight p :=
  (extendedRepresentative_contains_first X W p).1.trans_le
    (extendedRepresentative_contains_first X W p).2
private theorem rightRaysDisjoint_of_extended {n : ℕ} {X : List (Fin n)} {W : ℕ}
    {p q : Point n}
    (h : extendedRepresentativeRight p ≤ extendedRepresentativeLeft X W q ∨
      extendedRepresentativeRight q ≤ extendedRepresentativeLeft X W p) :
    RightRaysDisjoint X p q := by
  have step (a b : Point n)
      (hab : extendedRepresentativeRight a ≤ extendedRepresentativeLeft X W b) :
      a.1 ≤ accessColAt X b := by
    have := hab.trans (min_le_left _ _)
    change 2 * (a.1.val : ℤ) ≤ 2 * ((accessColAt X b).val : ℤ) at this
    exact Fin.le_def.mpr (by omega)
  exact h.imp (step p q) (step q p)
private theorem extendedRepresentative_disjoint {n : ℕ} {X : List (Fin n)}
    {W : ℕ} (hW : 0 < W) {p q : Point n}
    (hp : accessColAt X p < p.1) (hq : accessColAt X q < q.1)
    (hdisj : RightRaysDisjoint X p q)
    (hband : uniformKeyBand W p.1 ≠ uniformKeyBand W q.1) :
    extendedRepresentativeRight p ≤ extendedRepresentativeLeft X W q ∨
      extendedRepresentativeRight q ≤ extendedRepresentativeLeft X W p := by
  have hfwd (a b : Point n) (hb : accessColAt X b < b.1) (hab : a.1 ≤ accessColAt X b)
      (hne : uniformKeyBand W a.1 ≠ uniformKeyBand W b.1) :
      extendedRepresentativeRight a ≤ extendedRepresentativeLeft X W b := by
    have hbefore : (a.1.val : ℤ) < ((uniformKeyBand W b.1 * W : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr ((Nat.div_lt_iff_lt_mul hW).mp
        (lt_of_le_of_ne (uniformKeyBand_monotone W (hab.trans_lt hb).le) hne))
    have hab' : (a.1.val : ℤ) ≤ (accessColAt X b).val := Int.ofNat_le.mpr hab
    dsimp only [extendedRepresentativeLeft, extendedRepresentativeRight]
    exact le_min (by omega) (by omega)
  exact hdisj.imp (fun h => hfwd p q hq h hband) (fun h => hfwd q p hp h hband.symm)
structure IsParentFilteredFamily {n : ℕ} (X : List (Fin n)) (D d : ℕ) (G : History n)
    (E : Finset (Point n)) : Prop where
  source_empty : ∀ p ∈ E, sourceCell G (D * d) p ∉ uniformOccupied X (D * d)
  receipt_after : ∀ p ∈ E, sourceBand G (D * d) p < uniformTimeBand (D * d) p.2
  key_band_inj : ∀ p ∈ E, ∀ q ∈ E,
    sourceVertex X D G p = sourceVertex X D G q →
    uniformKeyBand (D * d) p.1 = uniformKeyBand (D * d) q.1 → p = q
theorem IsParentFilteredFamily.mono {n : ℕ} {X : List (Fin n)} {D d : ℕ}
    {G : History n} {E E' : Finset (Point n)}
    (hF : IsParentFilteredFamily X D d G E) (hsub : E' ⊆ E) :
    IsParentFilteredFamily X D d G E' where
  source_empty := fun p hp => hF.source_empty p (hsub hp)
  receipt_after := fun p hp => hF.receipt_after p (hsub hp)
  key_band_inj := fun p hp q hq => hF.key_band_inj p (hsub hp) q (hsub hq)
theorem child_vertex_eq_of_parent_vertex_eq {n : ℕ} {X : List (Fin n)} {G : History n}
    {D d : ℕ} {p q : Point n}
    (hp : sourceCell G (D * d) p ∉ uniformOccupied X (D * d))
    (hq : sourceCell G (D * d) q ∉ uniformOccupied X (D * d))
    (hchild : sourceBand G D p = sourceBand G D q)
    (hparent : sourceVertex X (D * d) G p = sourceVertex X (D * d) G q) :
    sourceVertex X D G p = sourceVertex X D G q := by
  have hgap := sameEmptyGap_of_sourceVertex_eq hp hq hparent
  rw [uniformOccupied_mul, uniformKeyBand_mul, uniformKeyBand_mul, sourceBand_mul] at hgap
  have hchildGap := sameEmptyGap_of_image_refinement (uniformOccupied X D)
    (· / d) (· / d) (fun _ _ h => Nat.div_le_div_right h) hgap
  exact Prod.ext hchild (by simpa only [sourceVertex, hchild] using hchildGap.2.2)
theorem extendedRepresentative_disjoint_of_same_parent_child {n : ℕ} {X : List (Fin n)}
    {G : History n} {D d : ℕ} [NeZero d] {E : Finset (Point n)}
    (hE : IsCoarseRightwardFamily X D G E) (hF : IsParentFilteredFamily X D d G E)
    {p q : Point n} (hp : p ∈ E) (hq : q ∈ E) (hpq : p ≠ q)
    (hparent : sourceVertex X (D * d) G p = sourceVertex X (D * d) G q)
    (hchild : sourceBand G D p = sourceBand G D q) :
    extendedRepresentativeRight p ≤ extendedRepresentativeLeft X (D * d) q ∨
      extendedRepresentativeRight q ≤ extendedRepresentativeLeft X (D * d) p := by
  have hv := child_vertex_eq_of_parent_vertex_eq
    (hF.source_empty p hp) (hF.source_empty q hq) hchild hparent
  exact extendedRepresentative_disjoint (Nat.mul_pos hE.width_pos (NeZero.pos d))
    (hE.rightward p hp) (hE.rightward q hq) (hE.rays_disjoint p hp q hq hpq hv)
    (fun h => hpq (hF.key_band_inj p hp q hq hv h))
theorem exists_parent_intervalBundling {n : ℕ} {X : List (Fin n)} {G : History n}
    {D d : ℕ} [NeZero d] {E : Finset (Point n)}
    (hE : IsCoarseRightwardFamily X D G E) (hF : IsParentFilteredFamily X D d G E)
    (hvertex : ∀ p ∈ E, ∀ q ∈ E,
      sourceVertex X (D * d) G p = sourceVertex X (D * d) G q) :
    ∃ B : IntervalBundling E (extendedRepresentativeLeft X (D * d))
        extendedRepresentativeRight,
      IsCoarseRightwardFamily X (D * d) G B.representatives ∧
      ∀ c, Set.InjOn (sourceBand G D) (B.bundle c) := by
  classical
  obtain ⟨B⟩ := exists_intervalBundling E (extendedRepresentativeLeft X (D * d))
    extendedRepresentativeRight (fun p _ => extendedRepresentative_proper X (D * d) p)
  exact ⟨B,
    { width_pos := Nat.mul_pos hE.width_pos (NeZero.pos d)
      subset_strictlyVisible := B.representatives_subset.trans hE.subset_strictlyVisible
      rightward := fun p hp => hE.rightward p (B.representatives_subset hp)
      source_empty := fun p hp => hF.source_empty p (B.representatives_subset hp)
      receipt_after := fun p hp => hF.receipt_after p (B.representatives_subset hp)
      rays_disjoint := fun p hp q hq hpq _ =>
        rightRaysDisjoint_of_extended (B.representatives_disjoint p hp q hq hpq)
      key_band_inj := fun p hp q hq _ hband => B.band_injOn
        (fun p => uniformKeyBand (D * d) p.1) (fun K => 2 * ((K * (D * d) : ℕ) : ℤ))
        (fun p _ => extendedRepresentative_contains_first X (D * d) p) hp hq hband },
    fun c => B.source_injOn_bundle _ (fun p hp q hq hpq =>
      extendedRepresentative_disjoint_of_same_parent_child hE hF hp hq hpq (hvertex p hp q hq)) c⟩
theorem outgoing_point_eq_of_key_eq {n : ℕ} {G : History n} {p q : Point n}
    (hp : p ∈ G) (hq : q ∈ G) {hi : ℤ}
    (hps : colHeightBelow G p.1 p.2 ≤ hi) (hqs : colHeightBelow G q.1 q.2 ≤ hi)
    (hpt : hi < p.2) (hqt : hi < q.2) (hkey : p.1 = q.1) : p = q := by
  have hle {a b : Point n} (hb : b ∈ G) (ha : colHeightBelow G a.1 a.2 ≤ hi) (hbt : hi < b.2)
      (hk : a.1 = b.1) : a.2 ≤ b.2 := by_contra fun h =>
    not_le_of_gt (ha.trans_lt hbt)
      (le_colHeightBelow_of_mem (hk ▸ hb : (a.1, b.2) ∈ G) (lt_of_not_ge h))
  exact Prod.ext hkey (le_antisymm (hle hq hps hqt hkey) (hle hp hqs hpt hkey.symm))
theorem exists_touch_of_interior_shared_bundle {n : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) {W : ℕ} {E : Finset (Point n)}
    (B : IntervalBundling E (extendedRepresentativeLeft X W) extendedRepresentativeRight)
    {κ : Type*} (source : Point n → κ)
    (hdisjoint : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → source p = source q →
      extendedRepresentativeRight p ≤ extendedRepresentativeLeft X W q ∨
        extendedRepresentativeRight q ≤ extendedRepresentativeLeft X W p)
    {c₀ c₁ c₂ p₀ p₁ p₂ q₁ q₂ : Point n}
    (hp₀ : p₀ ∈ B.bundle c₀) (hp₁ : p₁ ∈ B.bundle c₁)
    (hp₂ : p₂ ∈ B.bundle c₂) (hq₁ : q₁ ∈ B.bundle c₁) (hq₂ : q₂ ∈ B.bundle c₂)
    (hc₀₁ : extendedRepresentativeRight c₀ < extendedRepresentativeRight c₁)
    (hc₁₂ : extendedRepresentativeRight c₁ < extendedRepresentativeRight c₂)
    (hsource₀₁ : source p₀ = source p₁) (hsource₁₂ : source q₁ = source q₂)
    {lo hi : ℤ} (hlo : 0 < lo)
    (hp₀lo : lo ≤ colHeightBelow G p₀.1 p₀.2) (hp₂lo : lo ≤ colHeightBelow G p₂.1 p₂.2)
    (hp₀hi : colHeightBelow G p₀.1 p₀.2 ≤ hi) (hp₂hi : colHeightBelow G p₂.1 p₂.2 ≤ hi)
    (hqh : hi < colHeightBelow G q₁.1 q₁.2)
    (hempty : NoOriginalInSlab X hi (colHeightBelow G q₁.1 q₁.2) p₀.1 p₂.1) :
    ∃ v, lo ≤ v ∧ v ≤ hi ∧ (q₁.1, v) ∈ G := by
  obtain ⟨hleft, hright⟩ := B.shared_bundle_bracket source hdisjoint
    hp₀ hp₁ hp₂ hq₁ hq₂ hc₀₁ hc₁₂ hsource₀₁ hsource₁₂
  simp only [extendedRepresentativeRight] at hleft hright
  exact exists_touch_in_earlier_slab hG hlo (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
    (colHeightBelow_mem_of_pos (by omega)).1 (colHeightBelow_mem_of_pos (by omega)).1
    hp₀lo hp₂lo hp₀hi hp₂hi (colHeightBelow_mem_of_pos (by omega)).1 hqh hempty
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.Foundations.Data.Finset.InteriorCharge
section
namespace Finset
open scoped Classical in
private theorem card_extreme_min_le {A B R : Type*} [LinearOrder R]
    (events : Finset A) (labels : Finset B) (label : A → B) (rank : A → R)
    (hlabel : Set.MapsTo label (↑events : Set A) (↑labels : Set B))
    (hinj : Set.InjOn (fun e => (label e, rank e)) (↑events : Set A)) :
    (events.filter fun e => ¬ ∃ a ∈ events, label a = label e ∧ rank a < rank e).card ≤
      labels.card := by
  apply Finset.card_le_card_of_injOn label
  · intro e he
    exact hlabel (Finset.mem_filter.mp he).1
  · intro e he f hf h
    obtain ⟨he, heL⟩ := Finset.mem_filter.mp he
    obtain ⟨hf, hfL⟩ := Finset.mem_filter.mp hf
    rcases lt_trichotomy (rank e) (rank f) with hlt | heq | hgt
    · exact (hfL ⟨e, he, h, hlt⟩).elim
    · exact hinj he hf (Prod.ext h heq)
    · exact (heL ⟨f, hf, h.symm, hgt⟩).elim
open scoped Classical in
private theorem card_extreme_max_le {A B R : Type*} [LinearOrder R]
    (events : Finset A) (labels : Finset B) (label : A → B) (rank : A → R)
    (hlabel : Set.MapsTo label (↑events : Set A) (↑labels : Set B))
    (hinj : Set.InjOn (fun e => (label e, rank e)) (↑events : Set A)) :
    (events.filter fun e => ¬ ∃ a ∈ events, label a = label e ∧ rank e < rank a).card ≤
      labels.card := by
  have hinj' : Set.InjOn (fun e => (label e, OrderDual.toDual (rank e))) (↑events : Set A) := by
    intro e he f hf h
    exact hinj he hf (Prod.ext (congrArg Prod.fst h)
      (OrderDual.toDual.injective (congrArg Prod.snd h)))
  simpa only [OrderDual.toDual_lt_toDual] using
    card_extreme_min_le events labels label (fun e => OrderDual.toDual (rank e)) hlabel hinj'
private theorem card_interior_le_of_charge {A C : Type*}
    (I events : Finset A) (points : Finset C) (charge : A → C → Prop)
    (hIsub : I ⊆ events)
    (hwit : ∀ e ∈ I, ∃ p ∈ points, charge e p)
    (hunambig : ∀ e ∈ events, ∀ f ∈ events, ∀ p, charge e p → charge f p → e = f) :
    I.card ≤ points.card := by
  classical
  have hwitness : ∀ e : I, ∃ p ∈ points, charge e.val p := fun e => hwit e.val e.property
  choose witness hw hc using hwitness
  apply Finset.card_le_card_of_injective (f := fun e : I => (⟨witness e, hw e⟩ : points))
  intro e f heq
  have hp : witness e = witness f := congrArg Subtype.val heq
  exact Subtype.ext (hunambig e.val (hIsub e.property) f.val (hIsub f.property)
    (witness e) (hc e) (hp.symm ▸ hc f))
theorem card_le_of_interior_charge {A B C R : Type*} [LinearOrder R]
    (events : Finset A) (labels : Finset B) (points : Finset C)
    (label : A → B) (rank : A → R) (charge : A → C → Prop)
    (hlabel : Set.MapsTo label (↑events : Set A) (↑labels : Set B))
    (hinj : Set.InjOn (fun e => (label e, rank e)) (↑events : Set A))
    (hcharge : ∀ e ∈ events,
      (∃ a ∈ events, label a = label e ∧ rank a < rank e) →
      (∃ b ∈ events, label b = label e ∧ rank e < rank b) →
      ∃ p ∈ points, charge e p)
    (hunambig : ∀ e ∈ events, ∀ f ∈ events, ∀ p, charge e p → charge f p → e = f) :
    events.card ≤ points.card + 2 * labels.card := by
  classical
  let hasPrev := fun e => ∃ a ∈ events, label a = label e ∧ rank a < rank e
  let hasNext := fun e => ∃ a ∈ events, label a = label e ∧ rank e < rank a
  let I := events.filter fun e => hasPrev e ∧ hasNext e
  let L := events.filter fun e => ¬ hasPrev e
  let H := events.filter fun e => ¬ hasNext e
  have hsub : events ⊆ I ∪ (L ∪ H) := by
    intro e he
    simp only [I, L, H, Finset.mem_union, Finset.mem_filter, he, true_and]
    by_cases hP : hasPrev e <;> by_cases hN : hasNext e <;> simp [hP, hN]
  have hL : L.card ≤ labels.card := by
    simpa only [L, hasPrev] using card_extreme_min_le events labels label rank hlabel hinj
  have hH : H.card ≤ labels.card := by
    simpa only [H, hasNext] using card_extreme_max_le events labels label rank hlabel hinj
  have hI := card_interior_le_of_charge I events points charge (Finset.filter_subset _ _)
    (fun e he => by
      obtain ⟨heE, hpre, hpost⟩ := Finset.mem_filter.mp he
      exact hcharge e heE hpre hpost)
    hunambig
  have := Finset.card_le_card hsub
  have := Finset.card_union_le I (L ∪ H)
  have := Finset.card_union_le L H
  omega
end Finset
end

-- CslibFrontier.Foundations.Data.Finset.OffDiag
section
open Finset
theorem Finset.sum_mul_sum_eq_sum_mul_add_sum_offDiag {α R : Type*} [CommSemiring R]
    (s : Finset α) (f g : α → R) :
    (∑ x ∈ s, f x) * ∑ x ∈ s, g x = ∑ x ∈ s, f x * g x + ∑ p ∈ s.offDiag, f p.1 * g p.2 := by
  classical
  rw [Finset.sum_mul_sum, ← sum_product' (f := fun x y => f x * g y), ← diag_union_offDiag,
    sum_union (disjoint_diag_offDiag s), sum_diag]
namespace Cslib.ForMathlib.Finset
theorem sq_sum_eq_sum_sq_add_sum_offDiag {α R : Type*} [CommSemiring R]
    (s : Finset α) (g : α → R) :
    (∑ x ∈ s, g x) ^ 2 = ∑ x ∈ s, g x ^ 2 + ∑ p ∈ s.offDiag, g p.1 * g p.2 := by
  rw [sq, sum_mul_sum_eq_sum_mul_add_sum_offDiag]
  simp only [sq]
end Cslib.ForMathlib.Finset
theorem Finset.card_offDiag_filter_lt {α β : Type*} [LinearOrder β]
    (s : Finset α) (f : α → β) (hinj : Set.InjOn f s) :
    (s.offDiag.filter fun p => f p.1 < f p.2).card = s.card.choose 2 := by
  classical
  let T := s.offDiag.filter fun p => f p.1 < f p.2
  have hinjSym : Set.InjOn (Sym2.mk.uncurry : α × α → Sym2 α) T := by
    intro p hp q hq heq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · rw [← h1, ← h2] at hq'
      exact (lt_asymm hp' hq').elim
  have himg : T.image Sym2.mk.uncurry = s.offDiag.image Sym2.mk.uncurry := by
    refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.filter_subset _ _)) ?_
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
    rcases lt_or_gt_of_ne (fun h => hne (hinj hp1 hp2 h)) with hlt | hgt
    · exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hlt⟩, rfl⟩
    · exact Finset.mem_image.mpr
        ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp2, hp1, hne.symm⟩, hgt⟩,
          Sym2.eq_swap⟩
  rw [← Finset.card_image_of_injOn hinjSym, himg, Sym2.card_image_offDiag]
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotBundleCounting
section
namespace Cslib.DataStructure.SplayTree.Geometry
open Cslib
private structure ParentBundling {n : ℕ} (X : List (Fin n)) (D d : ℕ)
    (G : History n) (E : Finset (Point n)) where
  atVertex : ∀ v, IntervalBundling (E.filter fun p => sourceVertex X (D * d) G p = v)
    (extendedRepresentativeLeft X (D * d)) extendedRepresentativeRight
  retained : ∀ v, IsCoarseRightwardFamily X (D * d) G (atVertex v).representatives
  source_inj : ∀ v c, Set.InjOn (sourceBand G D) ((atVertex v).bundle c)
namespace ParentBundling
variable {n : ℕ} {X : List (Fin n)} {D d : ℕ} {G : History n} {E : Finset (Point n)}
private def assigned (B : ParentBundling X D d G E) (p : Point n) : Point n :=
  (B.atVertex (sourceVertex X (D * d) G p)).assign p
private def representatives (B : ParentBundling X D d G E) : Finset (Point n) :=
  E.image B.assigned
private theorem assigned_mem_atVertex (B : ParentBundling X D d G E)
    {v : ℕ × ℕ} {p : Point n} (hp : p ∈ E) (hv : sourceVertex X (D * d) G p = v) :
    B.assigned p ∈ (B.atVertex v).representatives := by
  subst hv
  exact (B.atVertex _).assign_mem p (Finset.mem_filter.mpr ⟨hp, rfl⟩)
private theorem assigned_vertex (B : ParentBundling X D d G E) {p : Point n} (hp : p ∈ E) :
    sourceVertex X (D * d) G (B.assigned p) = sourceVertex X (D * d) G p :=
  (Finset.mem_filter.mp ((B.atVertex _).representatives_subset
    (B.assigned_mem_atVertex hp rfl))).2
private theorem representative_atVertex (B : ParentBundling X D d G E)
    {c : Point n} (hc : c ∈ B.representatives) :
    c ∈ (B.atVertex (sourceVertex X (D * d) G c)).representatives := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
  rw [B.assigned_vertex hp]
  exact B.assigned_mem_atVertex hp rfl
private theorem admissible (B : ParentBundling X D d G E) :
    IsCoarseRightwardFamily X (D * d) G B.representatives where
  width_pos := (B.retained (0, 0)).width_pos
  subset_strictlyVisible := fun _ hp =>
    (B.retained _).subset_strictlyVisible (B.representative_atVertex hp)
  rightward := fun p hp => (B.retained _).rightward p (B.representative_atVertex hp)
  source_empty := fun p hp => (B.retained _).source_empty p (B.representative_atVertex hp)
  receipt_after := fun p hp => (B.retained _).receipt_after p (B.representative_atVertex hp)
  rays_disjoint := fun p hp q hq hne hv => (B.retained _).rays_disjoint p
    (B.representative_atVertex hp) q (hv ▸ B.representative_atVertex hq) hne hv
  key_band_inj := fun p hp q hq hv hb => (B.retained _).key_band_inj p
    (B.representative_atVertex hp) q (hv ▸ B.representative_atVertex hq) hv hb
private def members (B : ParentBundling X D d G E) (c : Point n) : Finset (Point n) :=
  E.filter fun p => B.assigned p = c
private theorem mem_local_bundle_at {B : ParentBundling X D d G E} {v : ℕ × ℕ}
    {x c : Point n} (hx : x ∈ E) (hxc : B.assigned x = c)
    (hcv : sourceVertex X (D * d) G c = v) :
    x ∈ (B.atVertex v).bundle c := by
  subst hcv
  have hv := (B.assigned_vertex hx).symm.trans (congrArg _ hxc)
  exact IntervalBundling.mem_bundle.mpr ⟨Finset.mem_filter.mpr ⟨hx, hv⟩,
    (congrArg (fun u => (B.atVertex u).assign x) hv).symm.trans hxc⟩
private theorem source_inj_members (B : ParentBundling X D d G E) (c : Point n) :
    Set.InjOn (sourceBand G D) (↑(B.members c) : Set (Point n)) := fun _ hp _ hq h =>
  B.source_inj _ c (mem_local_bundle_at (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2 rfl)
    (mem_local_bundle_at (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2 rfl) h
private def pairs (B : ParentBundling X D d G E) : Finset (Point n × Point n) :=
  (E ×ˢ E).filter fun pq => B.assigned pq.1 = B.assigned pq.2 ∧
    sourceBand G D pq.1 < sourceBand G D pq.2
private theorem mem_pairs {B : ParentBundling X D d G E} {pq : Point n × Point n} :
    pq ∈ B.pairs ↔ pq.1 ∈ E ∧ pq.2 ∈ E ∧ B.assigned pq.1 = B.assigned pq.2 ∧
      sourceBand G D pq.1 < sourceBand G D pq.2 := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, and_assoc]
private theorem same_parent_vertex (B : ParentBundling X D d G E) {pq : Point n × Point n}
    (hpq : pq ∈ B.pairs) :
    sourceVertex X (D * d) G pq.1 = sourceVertex X (D * d) G pq.2 := by
  obtain ⟨hp, hq, heq, _⟩ := mem_pairs.mp hpq
  exact (B.assigned_vertex hp).symm.trans ((congrArg _ heq).trans (B.assigned_vertex hq))
private theorem mul_card_le (B : ParentBundling X D d G E) (k : ℕ) :
    k * E.card ≤ k * k * B.representatives.card + 4 * B.pairs.card := by
  classical
  have hpairs : B.pairs.card = ∑ c ∈ B.representatives, (B.members c).card.choose 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Point n × Point n => B.assigned p.2)
      (t := B.representatives) fun p hp => Finset.mem_image.mpr ⟨p.2, (mem_pairs.mp hp).2.1, rfl⟩]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.card_offDiag_filter_lt (B.members c) (sourceBand G D) (B.source_inj_members c)]
    refine congrArg Finset.card (Finset.ext fun p => ?_)
    simp only [Finset.mem_filter, mem_pairs, Finset.mem_offDiag, members]
    grind
  have hpt (q : ℕ) : k * q ≤ k * k + 4 * q.choose 2 := by
    rcases le_or_gt q k with hq | hq
    · exact (Nat.mul_le_mul_left k hq).trans (Nat.le_add_right _ _)
    · rcases Nat.lt_or_ge q 2 with hq2 | hq2
      · obtain rfl : k = 0 := by omega
        simp
      · have hc := Nat.add_one_mul_choose_eq (q - 1) 1
        simp only [Nat.choose_one_right, Nat.sub_add_cancel (show 1 ≤ q by omega)] at hc
        change q * (q - 1) = q.choose 2 * 2 at hc
        have : k * q ≤ 2 * (q * (q - 1)) := by
          rw [Nat.mul_comm k q, ← Nat.mul_left_comm]
          exact Nat.mul_le_mul_left q (by omega)
        omega
  rw [← (Finset.card_eq_sum_card_image B.assigned E).symm, hpairs, Finset.mul_sum]
  refine (Finset.sum_le_sum fun c _ => hpt _).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, ← Finset.mul_sum, Nat.mul_comm]
  rfl
private def pairClass (X : List (Fin n)) (D d : ℕ) (G : History n)
    (pq : Point n × Point n) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (sourceVertex X (D * d) G pq.2, sourceBand G D pq.1 % d, sourceBand G D pq.2 % d)
private def pairRank (B : ParentBundling X D d G E) (pq : Point n × Point n) : ℤ :=
  extendedRepresentativeRight (B.assigned pq.2)
private theorem child_bands_eq_of_pairClass_eq (B : ParentBundling X D d G E)
    {a b : Point n × Point n} (ha : a ∈ B.pairs) (hb : b ∈ B.pairs)
    (h : pairClass X D d G a = pairClass X D d G b) :
    sourceBand G D a.1 = sourceBand G D b.1 ∧ sourceBand G D a.2 = sourceBand G D b.2 := by
  have hp : sourceBand G (D * d) a.1 = sourceBand G (D * d) b.1 :=
    congrArg Prod.fst ((B.same_parent_vertex ha).trans
      ((congrArg Prod.fst h).trans (B.same_parent_vertex hb).symm))
  have hq : sourceBand G (D * d) a.2 = sourceBand G (D * d) b.2 := congrArg (fun z => z.1.1) h
  rw [sourceBand_mul, sourceBand_mul] at hp hq
  exact ⟨Nat.ext_div_mod hp (congrArg (fun z => z.2.1) h),
    Nat.ext_div_mod hq (congrArg (fun z => z.2.2) h)⟩
private theorem pair_eq_of_child_bands_eq_assigned_eq (B : ParentBundling X D d G E)
    {a b : Point n × Point n} (ha : a ∈ B.pairs) (hb : b ∈ B.pairs)
    (h₁ : sourceBand G D a.1 = sourceBand G D b.1)
    (h₂ : sourceBand G D a.2 = sourceBand G D b.2)
    (hc : B.assigned a.2 = B.assigned b.2) : a = b := by
  obtain ⟨ha₁, ha₂, haeq, _⟩ := mem_pairs.mp ha
  obtain ⟨hb₁, hb₂, hbeq, _⟩ := mem_pairs.mp hb
  exact Prod.ext
    (B.source_inj_members _ (Finset.mem_filter.mpr ⟨ha₁, haeq⟩)
      (Finset.mem_filter.mpr ⟨hb₁, hbeq.trans hc.symm⟩) h₁)
    (B.source_inj_members _ (Finset.mem_filter.mpr ⟨ha₂, rfl⟩)
      (Finset.mem_filter.mpr ⟨hb₂, hc.symm⟩) h₂)
private def contactCharge (G : History n) (D : ℕ)
    (pq : Point n × Point n) (w : Point n) : Prop :=
  w.1 = pq.2.1 ∧ uniformTimeBand D w.2 = sourceBand G D pq.1
private theorem contactCharge_unique (B : ParentBundling X D d G E) [NeZero d]
    (hE : IsCoarseRightwardFamily X D G E) (hF : IsParentFilteredFamily X D d G E)
    {a b : Point n × Point n} (ha : a ∈ B.pairs) (hb : b ∈ B.pairs)
    {w : Point n} (hwa : contactCharge G D a w) (hwb : contactCharge G D b w) : a = b := by
  have hca : sourceBand G D a.1 = sourceBand G D b.1 := hwa.2.symm.trans hwb.2
  have hpar : sourceBand G (D * d) a.2 = sourceBand G (D * d) b.2 :=
    (congrArg Prod.fst (B.same_parent_vertex ha)).symm.trans
      ((by simpa only [sourceBand_mul] using congrArg (· / d) hca :
        sourceBand G (D * d) a.1 = sourceBand G (D * d) b.1).trans
        (congrArg Prod.fst (B.same_parent_vertex hb)))
  have hW := Nat.mul_pos hE.width_pos (NeZero.pos d)
  have hinfo {p : Point n} (hp : p ∈ E) : p ∈ G ∧
      colHeightBelow G p.1 p.2 ≤ uniformBandLast (D * d) (sourceBand G (D * d) p) ∧
      uniformBandLast (D * d) (sourceBand G (D * d) p) < p.2 := by
    obtain ⟨hpG, _, _, _, _, hpPos, _⟩ := mem_strictlyVisible.mp (hE.subset_strictlyVisible hp)
    exact ⟨hpG, ((uniformTimeBand_eq_iff hW hpPos).mp rfl).2,
      (uniformBandLast_lt_first (hF.receipt_after p hp)).trans_le
        ((uniformTimeBand_eq_iff hW (by omega)).mp rfl).1⟩
  obtain ⟨haG, hAs, hAp⟩ := hinfo (mem_pairs.mp ha).2.1
  obtain ⟨hbG, hBs, hBp⟩ := hinfo (mem_pairs.mp hb).2.1
  have hq := outgoing_point_eq_of_key_eq haG hbG hAs (hpar ▸ hBs) hAp (hpar ▸ hBp)
    (hwa.1.symm.trans hwb.1)
  exact B.pair_eq_of_child_bands_eq_assigned_eq ha hb hca
    (congrArg (sourceBand G D) hq) (congrArg B.assigned hq)
private theorem exists_contactCharge (B : ParentBundling X D d G E) [NeZero d]
    (hG : WeaklyVisible X G) (hE : IsCoarseRightwardFamily X D G E)
    (hF : IsParentFilteredFamily X D d G E)
    {p : Point n × Point n} (hp : p ∈ B.pairs)
    (hprev : ∃ a ∈ B.pairs,
      pairClass X D d G a = pairClass X D d G p ∧ B.pairRank a < B.pairRank p)
    (hnext : ∃ b ∈ B.pairs,
      pairClass X D d G b = pairClass X D d G p ∧ B.pairRank p < B.pairRank b) :
    ∃ w ∈ G, contactCharge G D p w := by
  obtain ⟨a, ha, haLab, haRank⟩ := hprev
  obtain ⟨b, hb, hbLab, hbRank⟩ := hnext
  obtain ⟨ha₁, ha₂, hae, _⟩ := mem_pairs.mp ha
  obtain ⟨hp₁, hp₂, hpe, hpl⟩ := mem_pairs.mp hp
  obtain ⟨hb₁, hb₂, hbe, _⟩ := mem_pairs.mp hb
  obtain ⟨has₁, _⟩ := B.child_bands_eq_of_pairClass_eq ha hp haLab
  obtain ⟨hbs₁, hbs₂⟩ := B.child_bands_eq_of_pairClass_eq hb hp hbLab
  let v := sourceVertex X (D * d) G p.2
  have htb {q : Point n} (hq : q ∈ E) {u : ℕ} (hu : sourceBand G D q = u) :=
    (uniformTimeBand_eq_iff hE.width_pos
      (strictlyVisible_strictRecord (hE.subset_strictlyVisible hq)).2.1).mp hu
  have hA := htb ha₁ has₁
  have hB := htb hb₁ hbs₁
  have hAparent : sourceVertex X (D * d) G a.1 = v :=
    (B.same_parent_vertex ha).trans (congrArg Prod.fst haLab)
  have hBparent : sourceVertex X (D * d) G b.1 = v :=
    (B.same_parent_vertex hb).trans (congrArg Prod.fst hbLab)
  have hnorig : NoOriginalInSlab X (uniformBandLast D (sourceBand G D p.1))
      (colHeightBelow G p.2.1 p.2.2) a.1.1 b.1.1 := fun q hq hlo hhi hkey => by
    have htime : uniformTimeBand (D * d) q.2 = sourceBand G (D * d) a.1 := le_antisymm
      ((uniformTimeBand_monotone (D * d) hhi :
          uniformTimeBand (D * d) q.2 ≤ sourceBand G (D * d) p.2).trans_eq
        (congrArg Prod.fst hAparent).symm)
      (uniformTimeBand_monotone (D * d) (hA.2.trans hlo.le))
    exact (sameEmptyGap_iff_no_occupied_between _ _ _ _).mp
      (sameEmptyGap_of_sourceVertex_eq (hF.source_empty a.1 ha₁) (hF.source_empty b.1 hb₁)
        (hAparent.trans hBparent.symm)) _
      ((uniformKeyBand_monotone (D * d)).image_uIcc_subset ⟨q.1, hkey, rfl⟩)
      (Finset.mem_image.mpr ⟨q, hq, Prod.ext rfl htime⟩)
  have hpos : 0 < uniformBandFirst D (sourceBand G D p.1) := Nat.cast_pos.mpr (Nat.succ_pos _)
  obtain ⟨t, htlo, hthi, htmem⟩ := exists_touch_of_interior_shared_bundle hG
    (B.atVertex v) (sourceBand G D) (fun x hx y hy hxy =>
      extendedRepresentative_disjoint_of_same_parent_child hE hF
        (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
    (mem_local_bundle_at ha₁ hae ((B.assigned_vertex ha₂).trans (congrArg Prod.fst haLab)))
    (mem_local_bundle_at hp₁ hpe (B.assigned_vertex hp₂))
    (mem_local_bundle_at hb₁ hbe ((B.assigned_vertex hb₂).trans (congrArg Prod.fst hbLab)))
    (mem_local_bundle_at hp₂ rfl (B.assigned_vertex hp₂))
    (mem_local_bundle_at hb₂ rfl ((B.assigned_vertex hb₂).trans (congrArg Prod.fst hbLab)))
    haRank hbRank has₁ hbs₂.symm hpos hA.1 hB.1 hA.2 hB.2
    ((uniformBandLast_lt_first hpl).trans_le (htb hp₂ rfl).1) hnorig
  exact ⟨(p.2.1, t), htmem, rfl,
    (uniformTimeBand_eq_iff hE.width_pos (hpos.trans_le htlo)).mpr ⟨htlo, hthi⟩⟩
private theorem card_pairs_le (B : ParentBundling X D d G E) [NeZero d]
    (hG : WeaklyVisible X G) (hE : IsCoarseRightwardFamily X D G E)
    (hF : IsParentFilteredFamily X D d G E) :
    B.pairs.card ≤ G.card +
      2 * ((E.image (sourceVertex X (D * d) G)).card * (d * d)) := by
  classical
  have hinj : Set.InjOn (fun pq => (pairClass X D d G pq, B.pairRank pq))
      (↑B.pairs : Set (Point n × Point n)) := fun a ha b hb heq => by
    obtain ⟨h₁, h₂⟩ := B.child_bands_eq_of_pairClass_eq ha hb (congrArg Prod.fst heq)
    have hass : B.assigned a.2 = B.assigned b.2 := by_contra fun hne => by
      have haE := (mem_pairs.mp ha).2.1
      have hbE := (mem_pairs.mp hb).2.1
      have hv := (B.assigned_vertex haE).trans
        ((congrArg (fun z => z.1.1) heq).trans (B.assigned_vertex hbE).symm)
      have hr : extendedRepresentativeRight (B.assigned a.2) =
          extendedRepresentativeRight (B.assigned b.2) := congrArg Prod.snd heq
      rcases (B.atVertex _).representatives_disjoint _
          (B.representative_atVertex (Finset.mem_image.mpr ⟨a.2, haE, rfl⟩)) _
          (hv ▸ B.representative_atVertex (Finset.mem_image.mpr ⟨b.2, hbE, rfl⟩)) hne with h | h
      · exact not_le_of_gt (extendedRepresentative_proper X _ (B.assigned b.2)) (hr ▸ h)
      · exact not_le_of_gt (extendedRepresentative_proper X _ (B.assigned a.2)) (hr.symm ▸ h)
    exact B.pair_eq_of_child_bands_eq_assigned_eq ha hb h₁ h₂ hass
  simpa only [Finset.card_product, Finset.card_range] using
    Finset.card_le_of_interior_charge B.pairs
      ((E.image (sourceVertex X (D * d) G)) ×ˢ (Finset.range d ×ˢ Finset.range d)) G
      (pairClass X D d G) B.pairRank (contactCharge G D) (fun p hp =>
        Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p.2, (mem_pairs.mp hp).2.1, rfl⟩,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos d)),
            Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos d))⟩⟩)
      hinj (fun _ hp => B.exists_contactCharge hG hE hF hp)
      (fun _ ha _ hb _ => B.contactCharge_unique hE hF ha hb)
end ParentBundling
theorem exists_coarseParentFamily_card_bound {n : ℕ} {X : List (Fin n)} {D d : ℕ} [NeZero d]
    {G : History n} {E : Finset (Point n)}
    (hG : WeaklyVisible X G) (hE : IsCoarseRightwardFamily X D G E)
    (hF : IsParentFilteredFamily X D d G E) (k : ℕ) :
    ∃ E' ⊆ E, IsCoarseRightwardFamily X (D * d) G E' ∧
      k * E.card ≤ k * k * E'.card +
        4 * (G.card + 2 * ((E.image (sourceVertex X (D * d) G)).card *
          (d * d))) := by
  have hex (v : ℕ × ℕ) := exists_parent_intervalBundling
    (E := E.filter fun p => sourceVertex X (D * d) G p = v) (hE.mono (Finset.filter_subset _ _))
    (hF.mono (Finset.filter_subset _ _))
    fun _ hp _ hq => (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
  choose atV hfam hsrc using hex
  let B : ParentBundling X D d G E := ⟨atV, hfam, hsrc⟩
  have hpairs := B.card_pairs_le hG hE hF
  exact ⟨B.representatives,
    fun _ hp => (Finset.mem_filter.mp ((B.atVertex _).representatives_subset
      (B.representative_atVertex hp))).1,
    B.admissible, (B.mul_card_le k).trans (by gcongr)⟩
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotDiscardCounting
section
namespace Cslib.DataStructure.SplayTree.Geometry
open Cslib.PermutationPattern
theorem card_uniformOccupied_le {n k : ℕ} {X : List (Fin n)}
    {π : Equiv.Perm (Fin k)} {D : ℕ} (hD : 0 < D)
    (havoid : AvoidsPermutation π (initialGrid X)) :
    (uniformOccupied X D).card ≤
      permutationLinearConstant k * (max n X.length ⌈/⌉ D) := by
  classical
  let B := max n X.length ⌈/⌉ D
  have hproj (proj : ℕ × ℕ → ℕ)
      (hlt : ∀ p ∈ initialGrid X, proj (uniformKeyBand D p.1, uniformTimeBand D p.2) < B) :
      ((uniformOccupied X D).image proj).card ≤ B :=
    (Finset.card_le_card (t := Finset.range B) fun j hj => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_range.mpr (hlt p hp)).trans_eq (Finset.card_range B)
  have hdiv {j : ℕ} (hj : j < max n X.length) : j / D < B :=
    (Nat.div_lt_iff_lt_mul hD).mpr (hj.trans_le (Nat.le_ceilDiv_mul hD))
  exact card_le_permutationLinearConstant_mul_of_card_le B
    (hproj Prod.fst fun p _ => hdiv (p.1.isLt.trans_le (le_max_left _ _)))
    (hproj Prod.snd fun p hp => hdiv <| by
      have := row_bounds_of_mem_initialGrid hp
      omega)
    (avoidsPermutation_image_monotone
      (uniformKeyBand_monotone D) (uniformTimeBand_monotone D) havoid)
def representativesInSourceCell {n : ℕ} (G : History n) (D : ℕ)
    (E : Finset (Point n)) (Q : ℕ × ℕ) : Finset (Point n) :=
  E.filter fun p => sourceCell G D p = Q
private theorem sourceVertex_mem_uniformGapSlots {n D : ℕ}
    {X : List (Fin n)} {G : History n}
    {p : Point n} (hp : p ∈ strictlyVisible X G) (hD : 0 < D) :
    sourceVertex X D G p ∈ uniformGapSlots (uniformOccupied X D) (X.length ⌈/⌉ D) := by
  obtain ⟨k, hk, hrow, hrec⟩ := (mem_strictlyVisible.mp hp).2
  have hlt := (colHeightBelow_mem_of_pos hrec.2.1).2
  have hu : sourceBand G D p < X.length ⌈/⌉ D := (Nat.div_lt_iff_lt_mul hD).mpr
    ((by omega : (colHeightBelow G p.1 p.2 - 1).toNat < X.length).trans_le (Nat.le_ceilDiv_mul hD))
  exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr hu, Finset.mem_image.mpr
    ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.orderedRank_le_card _ _)), rfl⟩⟩
theorem card_image_sourceVertex_le {n : ℕ} {X : List (Fin n)} {G : History n}
    {E : Finset (Point n)} (hE : E ⊆ strictlyVisible X G)
    {W : ℕ} (hW : 0 < W) :
    (E.image (sourceVertex X W G)).card ≤ X.length ⌈/⌉ W + (uniformOccupied X W).card :=
  (Finset.card_le_card fun _ hu => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    exact sourceVertex_mem_uniformGapSlots (hE hp) hW).trans (card_uniformGapSlots_le _ _)
theorem sum_card_child_vertices_in_occupied_parent_cells_le_of_avoids
    {n D d r : ℕ} [NeZero d] {X : List (Fin n)} (G : History n)
    (E : Finset (Point n)) {π : Equiv.Perm (Fin r)}
    (havoid : AvoidsPermutation π (initialGrid X))
    (hD : 0 < D) (hfactor : d ≤ max n X.length ⌈/⌉ D) :
    (∑ Q ∈ uniformOccupied X (D * d),
      ((representativesInSourceCell G (D * d) E Q).image
        (sourceVertex X D G)).card) ≤
      3 * permutationLinearConstant r * (max n X.length ⌈/⌉ D) := by
  have hsum : (∑ Q ∈ uniformOccupied X (D * d),
      ((representativesInSourceCell G (D * d) E Q).image (sourceVertex X D G)).card) ≤
      d * (uniformOccupied X (D * d)).card + (uniformOccupied X D).card := by
    rw [uniformOccupied_mul]
    unfold sourceVertex representativesInSourceCell sourceCell
    simpa only [uniformKeyBand_mul, sourceBand_mul] using
      sum_card_child_vertices_in_occupied_parent_cells_le_of_child_bands
        (uniformOccupied X D) E (fun p => uniformKeyBand D p.1) (sourceBand G D)
  have hc := card_uniformOccupied_le hD havoid (π := π)
  have hp := card_uniformOccupied_le (Nat.mul_pos hD (NeZero.pos d)) havoid (π := π)
  have hmul := Nat.mul_ceilDiv_mul_le_two_mul_ceilDiv hD (NeZero.pos d) hfactor
  have h1 := Nat.mul_le_mul_left d hp
  have h2 := Nat.mul_le_mul_left (permutationLinearConstant r) hmul
  linarith
theorem card_representatives_in_parent_source_time_le_of_avoids
    {n D d r : ℕ} [NeZero d] {X : List (Fin n)} {G : History n}
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E)
    {π : Equiv.Perm (Fin r)} (havoid : AvoidsPermutation π (initialGrid X))
    (hfactor : d ≤ max n X.length ⌈/⌉ D)
    (hempty : ∀ p ∈ E, sourceCell G (D * d) p ∉ uniformOccupied X (D * d))
    (hsame : ∀ p ∈ E, uniformTimeBand (D * d) p.2 = sourceBand G (D * d) p) :
    E.card ≤ 2 * (1 + permutationLinearConstant r) * (max n X.length ⌈/⌉ D) := by
  have hW := Nat.mul_pos hE.width_pos (NeZero.pos d)
  let f : Point n → ℕ × (ℕ × ℕ) := fun p => (sourceBand G D p % d, sourceVertex X (D * d) G p)
  let S := uniformGapSlots (uniformOccupied X (D * d)) (X.length ⌈/⌉ (D * d))
  have hinj : (↑E : Set (Point n)).InjOn f := fun p hp q hq hpq => by_contra fun hne => by
    have hparent : sourceVertex X (D * d) G p = sourceVertex X (D * d) G q := congrArg Prod.snd hpq
    have hpar : sourceBand G (D * d) p = sourceBand G (D * d) q := congrArg Prod.fst hparent
    have hdiv : sourceBand G D p / d = sourceBand G D q / d := by
      rwa [sourceBand_mul, sourceBand_mul] at hpar
    have hchild := Nat.ext_div_mod hdiv (congrArg Prod.fst hpq)
    have hgap := sameEmptyGap_of_sourceVertex_eq (hempty p hp) (hempty q hq) hparent
    have hnobar (a : Point n) (ha : a ∈ E)
        (ht : uniformTimeBand (D * d) a.2 = sourceBand G (D * d) p)
        (hkey : keyBetween p.1 q.1 (accessColAt X a)) : False := by
      obtain ⟨k, hk, hrow, _⟩ := (mem_strictlyVisible.mp (hE.subset_strictlyVisible ha)).2
      exact (sameEmptyGap_iff_no_occupied_between _ _ _ _).mp hgap _
        ((uniformKeyBand_monotone (D * d)).image_uIcc_subset ⟨accessColAt X a, hkey, rfl⟩)
        (Finset.mem_image.mpr ⟨(accessColAt X a, a.2),
          accessColAt_mem_initialGrid (by omega) (by omega), Prod.ext rfl ht⟩)
    rcases hE.rays_disjoint p hp q hq hne
        (child_vertex_eq_of_parent_vertex_eq (hempty p hp) (hempty q hq) hchild hparent) with h | h
    · exact hnobar q hq ((hsame q hq).trans (congrArg Prod.fst hparent).symm)
        ⟨(min_le_left _ _).trans h, (hE.rightward q hq).le.trans (le_max_right _ _)⟩
    · exact hnobar p hp (hsame p hp)
        ⟨(min_le_right _ _).trans h, (hE.rightward p hp).le.trans (le_max_left _ _)⟩
  have hcard : E.card ≤ d * (X.length ⌈/⌉ (D * d) + (uniformOccupied X (D * d)).card) :=
    ((Finset.card_le_card_of_injOn f (fun p hp => Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos d)),
          sourceVertex_mem_uniformGapSlots (hE.subset_strictlyVisible hp) hW⟩) hinj).trans_eq
      (by rw [Finset.card_product, Finset.card_range])).trans
      (Nat.mul_le_mul_left d (card_uniformGapSlots_le _ _))
  have hp := card_uniformOccupied_le hW havoid (π := π)
  have hmul := Nat.mul_ceilDiv_mul_le_two_mul_ceilDiv hE.width_pos (NeZero.pos d) hfactor
  have hlen : X.length ⌈/⌉ (D * d) ≤ max n X.length ⌈/⌉ (D * d) :=
    (Nat.ceilDiv_le_iff hW).mpr ((le_max_right n X.length).trans (Nat.le_ceilDiv_mul hW))
  have h1 := Nat.mul_le_mul_left d (Nat.add_le_add hlen hp)
  have h2 := Nat.mul_le_mul_left (1 + permutationLinearConstant r) hmul
  nlinarith
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.Foundations.Combinatorics.ConflictDeletion
section
namespace Cslib.ConflictDeletion
private def monochromaticConflictCount {R I : Type*} [Fintype I]
    (edge : I → R × R) {q : ℕ} (colour : R → Fin q) : ℕ :=
  ∑ i, if colour (edge i).1 = colour (edge i).2 then 1 else 0
private theorem mul_sum_same_colour_eq_card {R : Type*} [Fintype R] [DecidableEq R]
    (q : ℕ) {a b : R} (hab : a ≠ b) :
    q * (∑ colour : R → Fin q, if colour a = colour b then 1 else 0) =
      Fintype.card (R → Fin q) := by
  classical
  let e := Equiv.funSplitAt a (Fin q)
  let B := {z : R // z ≠ a} → Fin q
  let f : Fin q × B → ℕ := fun v => if v.1 = v.2 ⟨b, Ne.symm hab⟩ then 1 else 0
  have hsum : (∑ colour : R → Fin q, if colour a = colour b then 1 else 0) =
      Fintype.card B := by
    calc
      _ = ∑ v : Fin q × B, f v := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ g : B, ∑ c : Fin q, if c = g ⟨b, Ne.symm hab⟩ then 1 else 0 :=
        Fintype.sum_prod_type_right f
      _ = Fintype.card B := by simp
  rw [hsum]
  have hcard := Fintype.card_congr e
  simpa only [Fintype.card_prod, Fintype.card_fin] using hcard.symm
private theorem exists_colour_mul_monochromatic_le {R I : Type*}
    [Finite R] [Fintype I] (edge : I → R × R)
    (hloop : ∀ i, (edge i).1 ≠ (edge i).2) {q : ℕ} (hq : 0 < q) :
    ∃ colour : R → Fin q,
      q * monochromaticConflictCount edge colour ≤ Fintype.card I := by
  classical
  have := Fintype.ofFinite R
  let defaultColour : R → Fin q := fun _ => ⟨0, hq⟩
  have hnonempty : (Finset.univ : Finset (R → Fin q)).Nonempty :=
    ⟨defaultColour, Finset.mem_univ _⟩
  have htotal :
      (∑ colour : R → Fin q, q * monochromaticConflictCount edge colour) =
        ∑ _colour : R → Fin q, Fintype.card I := by
    simp only [monochromaticConflictCount, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _i : I, Fintype.card (R → Fin q) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum]
        exact mul_sum_same_colour_eq_card q (hloop i)
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨colour, _, hcolour⟩ := Finset.exists_le_of_sum_le hnonempty htotal.le
  exact ⟨colour, hcolour⟩
def markersInColour {R M : Type*} [Fintype M] (row : M → R)
    {q : ℕ} (colour : R → Fin q) (c : Fin q) : Finset M :=
  Finset.univ.filter fun m => colour (row m) = c
def conflictsInColour {R I : Type*} [Fintype I] (edge : I → R × R)
    {q : ℕ} (colour : R → Fin q) (c : Fin q) : Finset I :=
  Finset.univ.filter fun i => colour (edge i).1 = c ∧ colour (edge i).2 = c
def conflictSurvivors {R M I : Type*} [Fintype M] [Fintype I] [DecidableEq M]
    (row : M → R) (edge : I → R × R) (head : I → M)
    {q : ℕ} (colour : R → Fin q) (c : Fin q) : Finset M :=
  markersInColour row colour c \ (conflictsInColour edge colour c).image head
private theorem sum_card_markersInColour {R M : Type*} [Fintype M]
    (row : M → R) {q : ℕ} (colour : R → Fin q) :
    (∑ c, (markersInColour row colour c).card) = Fintype.card M := by
  classical
    simpa only [markersInColour, Function.comp_apply, Finset.mem_univ, Finset.filter_true,
      Finset.card_univ] using
      Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ : Finset M) (Finset.univ : Finset (Fin q)) (colour ∘ row)
private theorem sum_card_conflictsInColour {R I : Type*} [Fintype I]
    (edge : I → R × R) {q : ℕ} (colour : R → Fin q) :
    (∑ c, (conflictsInColour edge colour c).card) =
      monochromaticConflictCount edge colour := by
  classical
  simp only [conflictsInColour, Finset.card_eq_sum_ones, Finset.sum_filter,
    monochromaticConflictCount]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases heq : colour (edge i).1 = colour (edge i).2
  · simp [heq]
  · have hne : ∀ c, ¬ (colour (edge i).1 = c ∧ colour (edge i).2 = c) := fun c h =>
      heq (h.1.trans h.2.symm)
    simp [hne, heq]
private theorem card_le_of_colour_class_deletions {R M I : Type*}
    [Fintype R] [Fintype M] [Fintype I] [DecidableEq M]
    (row : M → R) (edge : I → R × R) (head : I → M)
    {q : ℕ} (colour : R → Fin q) (A B : ℕ)
    (hbound : ∀ c, (conflictSurvivors row edge head colour c).card ≤
      A * (markersInColour (fun r : R => r) colour c).card + B) :
    Fintype.card M ≤ A * Fintype.card R + q * B +
      monochromaticConflictCount edge colour := by
  classical
  have hclass : ∀ c, (markersInColour row colour c).card ≤
      A * (markersInColour (fun r : R => r) colour c).card + B +
        (conflictsInColour edge colour c).card := by
    intro c
    have hcover := Finset.card_le_card_sdiff_add_card
      (s := markersInColour row colour c)
      (t := (conflictsInColour edge colour c).image head)
    have hdelete := Finset.card_image_le (s := conflictsInColour edge colour c) (f := head)
    have hsurvive := hbound c
    change (markersInColour row colour c).card ≤
      (conflictSurvivors row edge head colour c).card +
        ((conflictsInColour edge colour c).image head).card at hcover
    omega
  have hsum := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset (Fin q))) => hclass c)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    sum_card_markersInColour, sum_card_conflictsInColour] at hsum
  exact hsum
theorem card_markers_le_of_conflict_bound {R M I : Type*}
    [Fintype R] [Fintype M] [Fintype I] [DecidableEq M]
    (row : M → R) (edge : I → R × R) (head : I → M)
    (hloop : ∀ i, (edge i).1 ≠ (edge i).2)
    {q : ℕ} (hq : 0 < q) (hconflicts : Fintype.card I ≤ q * Fintype.card R)
    (A B : ℕ)
    (hbound : ∀ (colour : R → Fin q) c,
      (conflictSurvivors row edge head colour c).card ≤
        A * (markersInColour (fun r : R => r) colour c).card + B) :
    Fintype.card M ≤ (A + 1) * Fintype.card R + q * B := by
  classical
  obtain ⟨colour, hcolour⟩ := exists_colour_mul_monochromatic_le edge hloop hq
  have hsmall : monochromaticConflictCount edge colour ≤ Fintype.card R :=
    Nat.le_of_mul_le_mul_left (hcolour.trans hconflicts) hq
  have h := card_le_of_colour_class_deletions row edge head colour A B (hbound colour)
  nlinarith
end Cslib.ConflictDeletion
end

-- CslibFrontier.Foundations.Combinatorics.PermutationPattern.SlabCapture
section
namespace Cslib.PermutationPattern
open Cslib.ConflictDeletion
def columnPatternInflation {k h a : ℕ} (π : Equiv.Perm (Fin k))
    (Q : Fin a → Fin h) : Fin (k * a) → Fin (k * h) :=
  fun x => finProdFinEquiv
    (π.symm (finProdFinEquiv.symm x).1, Q (finProdFinEquiv.symm x).2)
private theorem columnPatternInflation_apply_pair {k h a : ℕ}
    (π : Equiv.Perm (Fin k)) (Q : Fin a → Fin h) (i : Fin k) (b : Fin a) :
    columnPatternInflation π Q (finProdFinEquiv (π i, b)) =
      finProdFinEquiv (i, Q b) := by
  simp [columnPatternInflation]
private theorem columnPatternBlock_strictMono {k a : ℕ} (i : Fin k) :
    StrictMono (fun b : Fin a => finProdFinEquiv (i, b)) := by
  intro b c hbc
  change b.val + a * i.val < c.val + a * i.val
  exact Nat.add_lt_add_right hbc _
private theorem columnPatternBlock_separated {k a : ℕ} {i j : Fin k}
    (hij : i < j) (b c : Fin a) :
    finProdFinEquiv (i, b) < finProdFinEquiv (j, c) := by
  change b.val + a * i.val < c.val + a * j.val
  have hbij : i.val + 1 ≤ j.val := hij
  have hscaled := Nat.mul_le_mul_left a hbij
  have hb := b.isLt
  nlinarith
private def ColumnPatternSlabCapture {α β V : Type*}
    [Preorder β] [Preorder V]
    {h a c : ℕ} [NeZero h] [NeZero a]
    (Q : Fin a → Fin h) (keyBand : α → Fin c) (bandEnd : V → β)
    (rows : Finset V) (mat : V → Finset (Fin c)) (originals : Finset (α × β)) : Prop :=
  ∀ (rs : Fin h → V) (cs : Fin a → Fin c),
    StrictMono rs → StrictMono cs → (∀ i, rs i ∈ rows) → (∀ j, cs j ∈ mat (rs (Q j))) →
    ∃ p ∈ originals, cs ⊥ ≤ keyBand p.1 ∧ keyBand p.1 ≤ cs ⊤ ∧
      bandEnd (rs ⊥) < p.2 ∧ p.2 ≤ bandEnd (rs ⊤)
private theorem containsPermutation_of_columnInflation_slabCapture
    {α β V : Type*}
    [LinearOrder α] [Preorder β] [Preorder V]
    {k h a c : ℕ} [NeZero h] [NeZero a]
    {π : Equiv.Perm (Fin k)} {Q : Fin a → Fin h}
    {keyBand : α → Fin c} {bandEnd : V → β}
    {rows : Finset V} {mat : V → Finset (Fin c)} {originals : Finset (α × β)}
    (hkey : Monotone keyBand) (hend : Monotone bandEnd)
    (hcap : ColumnPatternSlabCapture Q keyBand bandEnd rows mat originals)
    (h : ContainsColumnPattern (columnPatternInflation π Q) rows mat) :
    ContainsPermutation π originals := by
  classical
  obtain ⟨rs, cs, hr, hc, hrs, hmem⟩ := h
  have hblocks (i : Fin k) : ∃ p ∈ originals,
      cs (finProdFinEquiv (π i, (⊥ : Fin a))) ≤ keyBand p.1 ∧
      keyBand p.1 ≤ cs (finProdFinEquiv (π i, (⊤ : Fin a))) ∧
      bandEnd (rs (finProdFinEquiv (i, (⊥ : Fin h)))) < p.2 ∧
      p.2 ≤ bandEnd (rs (finProdFinEquiv (i, (⊤ : Fin h)))) := by
    apply hcap (fun b => rs (finProdFinEquiv (i, b)))
      (fun b => cs (finProdFinEquiv (π i, b)))
      (hr.comp (columnPatternBlock_strictMono i))
      (hc.comp (columnPatternBlock_strictMono (π i)))
      (fun b => hrs _)
    intro b
    simpa only [columnPatternInflation_apply_pair] using hmem (finProdFinEquiv (π i, b))
  choose p hp hcl hcu hrl hru using hblocks
  refine ⟨fun i => (p i).2, fun j => (p (π.symm j)).1, ?_, ?_, ?_⟩
  · intro i j hij
    have hends := hend (hr (columnPatternBlock_separated hij ⊤ ⊥)).le
    exact lt_of_le_of_lt (hru i) (lt_of_le_of_lt hends (hrl j))
  · intro i j hij
    have hupper := hcu (π.symm i)
    have hlower := hcl (π.symm j)
    simp only [π.apply_symm_apply] at hupper hlower
    exact hkey.reflect_lt
      (lt_of_le_of_lt hupper (lt_of_lt_of_le (hc (columnPatternBlock_separated hij ⊤ ⊥)) hlower))
  · intro i
    simpa only [π.symm_apply_apply, Prod.eta] using hp i
private theorem avoids_columnInflation_of_slabCapture
    {α β V : Type*}
    [LinearOrder α] [Preorder β] [Preorder V]
    {k h a c : ℕ} [NeZero h] [NeZero a]
    {π : Equiv.Perm (Fin k)} {Q : Fin a → Fin h}
    {keyBand : α → Fin c} {bandEnd : V → β}
    {rows : Finset V} {mat : V → Finset (Fin c)} {originals : Finset (α × β)}
    (hkey : Monotone keyBand) (hend : Monotone bandEnd)
    (hcap : ColumnPatternSlabCapture Q keyBand bandEnd rows mat originals)
    (havoid : AvoidsPermutation π originals) :
    AvoidsColumnPattern (columnPatternInflation π Q) rows mat :=
  fun h => havoid (containsPermutation_of_columnInflation_slabCapture hkey hend hcap h)
def markerColumns {M R : Type*} [DecidableEq R] {c : ℕ}
    (T : Finset M) (row : M → R) (column : M → Fin c) (r : R) : Finset (Fin c) :=
  (T.filter fun m => row m = r).image column
private theorem columnMatrixWeight_markerColumns {M R : Type*}
    [DecidableEq R] {c : ℕ} (T : Finset M) (rows : Finset R)
    (row : M → R) (column : M → Fin c)
    (hinj : Function.Injective fun m => (column m, row m))
    (hrows : ∀ m ∈ T, row m ∈ rows) :
    columnMatrixWeight rows (markerColumns T row column) = T.card := by
  classical
  unfold columnMatrixWeight
  have hcard : ∀ r ∈ rows, (markerColumns T row column r).card =
      (T.filter fun m => row m = r).card := by
    intro r _
    apply Finset.card_image_iff.mpr
    intro m hm n hn hcol
    exact hinj (Prod.ext hcol ((Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp hn).2.symm))
  calc
    _ = ∑ r ∈ rows, (T.filter fun m => row m = r).card := Finset.sum_congr rfl hcard
    _ = T.card := (Finset.card_eq_sum_card_fiberwise hrows).symm
def ColumnPatternSlabCaptureOrConflict {α β V M I : Type*}
    [Preorder β] [Preorder V] [Fintype M] [DecidableEq V]
    {h a c : ℕ} [NeZero h] [NeZero a]
    (Q : Fin a → Fin h) (keyBand : α → Fin c) (bandEnd : V → β)
    (originals : Finset (α × β)) (row : M → V) (column : M → Fin c)
    (edge : I → V × V) (head : I → M) : Prop :=
  ∀ (rows : Fin h → V) (cols : Fin a → Fin c),
    StrictMono rows → StrictMono cols →
    (∀ j, cols j ∈ markerColumns Finset.univ row column (rows (Q j))) →
    (∃ p ∈ originals, cols ⊥ ≤ keyBand p.1 ∧ keyBand p.1 ≤ cols ⊤ ∧
      bandEnd (rows ⊥) < p.2 ∧ p.2 ≤ bandEnd (rows ⊤)) ∨
    ∃ i, (∃ u, (edge i).1 = rows u) ∧ (∃ v, (edge i).2 = rows v) ∧
      ∃ j, column (head i) = cols j ∧ row (head i) = rows (Q j)
private theorem slabCapture_conflictSurvivors {α β V M I : Type*}
    [Preorder β] [LinearOrder V]
    [Fintype V] [Fintype M] [Fintype I] [DecidableEq M]
    {h a c q : ℕ} [NeZero h] [NeZero a]
    {Q : Fin a → Fin h} {keyBand : α → Fin c} {bandEnd : V → β}
    {originals : Finset (α × β)}
    (row : M → V) (column : M → Fin c) (edge : I → V × V) (head : I → M)
    (hinj : Function.Injective fun m => (column m, row m))
    (hlocal : ColumnPatternSlabCaptureOrConflict Q keyBand bandEnd originals row column edge head)
    (colour : V → Fin q) (b : Fin q) :
    ColumnPatternSlabCapture Q keyBand bandEnd
      (markersInColour (fun v : V => v) colour b)
      (markerColumns (conflictSurvivors row edge head colour b) row column) originals := by
  classical
  intro rs cs hr hc hrs hmem
  have horiginal : ∀ j, cs j ∈ markerColumns Finset.univ row column (rs (Q j)) := by
    intro j
    obtain ⟨m, hm, hmcol⟩ := Finset.mem_image.mp (hmem j)
    have hmrow := (Finset.mem_filter.mp hm).2
    exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmrow⟩, hmcol⟩
  have hrowColour : ∀ u, colour (rs u) = b := fun u => (Finset.mem_filter.mp (hrs u)).2
  rcases hlocal rs cs hr hc horiginal with hcapture | hconflict
  · exact hcapture
  · obtain ⟨i, ⟨u, hu⟩, ⟨v, hv⟩, j, hcol, hrow⟩ := hconflict
    have hi : i ∈ conflictsInColour edge colour b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu]; exact hrowColour u,
        by rw [hv]; exact hrowColour v⟩
    obtain ⟨m, hm, hmcol⟩ := Finset.mem_image.mp (hmem j)
    obtain ⟨hmS, hmrow⟩ := Finset.mem_filter.mp hm
    have heq : m = head i := hinj (Prod.ext (hmcol.trans hcol.symm) (hmrow.trans hrow.symm))
    have hdeleted : head i ∈ (conflictsInColour edge colour b).image head :=
      Finset.mem_image.mpr ⟨i, hi, rfl⟩
    exact ((Finset.mem_sdiff.mp hmS).2 (heq ▸ hdeleted)).elim
theorem card_markers_le_of_slab_capture_or_conflict {α β V M I : Type*}
    [LinearOrder α] [Preorder β] [LinearOrder V]
    [Fintype V] [Fintype M] [Fintype I]
    {k h a c q : ℕ} [NeZero h] [NeZero a]
    (π : Equiv.Perm (Fin k)) (Q : Fin a → Fin h)
    {keyBand : α → Fin c} {bandEnd : V → β} {originals : Finset (α × β)}
    (hkey : Monotone keyBand) (hend : Monotone bandEnd)
    (havoid : AvoidsPermutation π originals)
    (row : M → V) (column : M → Fin c) (edge : I → V × V) (head : I → M)
    (hinj : Function.Injective fun m => (column m, row m))
    (hlocal : ColumnPatternSlabCaptureOrConflict Q keyBand bandEnd originals row column edge head)
    (hloop : ∀ i, (edge i).1 ≠ (edge i).2)
    (hq : 0 < q) (hconflicts : Fintype.card I ≤ q * Fintype.card V) :
    Fintype.card M ≤ (columnPatternRectangularConstant (k * h) (k * a) + 1) *
      Fintype.card V + q *
        (columnPatternRectangularConstant (k * h) (k * a) * c *
          (Nat.log 2 c + 1) ^ (k * a - 1)) := by
  classical
  apply card_markers_le_of_conflict_bound row edge head hloop hq hconflicts
  intro colour b
  let S := conflictSurvivors row edge head colour b
  let rows := markersInColour (fun v : V => v) colour b
  have hcap := slabCapture_conflictSurvivors row column edge head hinj hlocal colour b
  have havoid' := avoids_columnInflation_of_slabCapture (π := π) hkey hend hcap havoid
  have hrowS : ∀ m ∈ S, row m ∈ rows := fun m hm =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hm).1).2⟩
  have hweight := columnMatrixWeight_markerColumns S rows row column hinj hrowS
  have hbound := columnMatrixWeight_le_rectangular
    (columnPatternInflation π Q) rows (markerColumns S row column) havoid'
  rw [hweight, Nat.log2_eq_log_two] at hbound
  calc
    S.card ≤ columnPatternRectangularConstant (k * h) (k * a) *
      (rows.card + c * (Nat.log 2 c + 1) ^ (k * a - 1)) := hbound
    _ = _ := by ring
end Cslib.PermutationPattern
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotConflicts
section
namespace Cslib.DataStructure.SplayTree.Geometry
open Cslib.PermutationPattern
private theorem no_later_conflict_of_same_inner_keys {n : ℕ} {X : List (Fin n)} {G : History n}
    {pB pF qF : Point n}
    (hpB : accessColAt X pB < pB.1) (hpF : pF ∈ strictlyVisible X G)
    (hqF : qF ∈ strictlyVisible X G) (hpFr : accessColAt X pF < pF.1)
    (hBF : pB.1 < pF.1) (hdisj : RightRaysDisjoint X pB pF) (hkey : pF.1 = qF.1)
    {lo hi : ℤ} {a e : Fin n}
    (hsource : lo < colHeightBelow G pF.1 pF.2)
    (hsource_order : colHeightBelow G pF.1 pF.2 < colHeightBelow G qF.1 qF.2)
    (hsource_end : colHeightBelow G qF.1 qF.2 ≤ hi) (haB : a ≤ pB.1) (hFe : pF.1 ≤ e)
    (hempty : NoOriginalInSlab X lo hi a e) : False := by
  have hraw := raw_between_of_rightRaysDisjoint hpB hpFr hBF hdisj
  obtain ⟨_, i, hi_lt, hrow, _⟩ := (mem_strictlyVisible.mp hpF).2
  have hreceipt : pF.2 ≤ colHeightBelow G qF.1 qF.2 := by_contra fun h =>
    not_le_of_gt hsource_order (le_colHeightBelow_of_mem
      (hkey.symm ▸ (colHeightBelow_mem_of_pos (strictlyVisible_strictRecord hqF).2.1).1)
      (lt_of_not_ge h))
  exact hempty (accessColAt X pF, pF.2) (accessColAt_mem_initialGrid (by omega) (by omega))
    (hsource.trans (colHeightBelow_mem_of_pos (strictlyVisible_strictRecord hpF).2.1).2)
    (hreceipt.trans hsource_end)
    ((keyBetween_iff_of_le (haB.trans (hBF.le.trans hFe))).mpr
      ⟨haB.trans hraw.1, hraw.2.le.trans hFe⟩)
structure RepresentativeRowGeometry {n : ℕ} {B V : Type*} [LinearOrder B]
    (X : List (Fin n)) (G : History n) (band : V → B)
    (first last : B → ℤ) (keys : V → Finset (Fin n))
    (groups : V → Finset (Point n)) : Prop where
  band_order : ∀ i j, i < j → last i < first j
  strictlyVisible : ∀ r p, p ∈ groups r → p ∈ strictlyVisible X G
  rightward : ∀ r p, p ∈ groups r → accessColAt X p < p.1
  source_bounds : ∀ r p, p ∈ groups r →
    first (band r) ≤ colHeightBelow G p.1 p.2 ∧ colHeightBelow G p.1 p.2 ≤ last (band r)
  target_in_chunk : ∀ r p, p ∈ groups r → p.1 ∈ keys r
  rays_disjoint : ∀ r p, p ∈ groups r → ∀ q, q ∈ groups r → p ≠ q →
    RightRaysDisjoint X p q
private structure RepresentativeConflict (V : Type*) (n : ℕ) where
  outer : V
  inner : V
  low : Fin n
  high : Fin n
  deriving DecidableEq
private instance {V : Type*} [Fintype V] (n : ℕ) : Fintype (RepresentativeConflict V n) :=
  Fintype.ofEquiv (V × V × Fin n × Fin n) {
    toFun := fun ⟨outer, inner, low, high⟩ => ⟨outer, inner, low, high⟩
    invFun := fun p => (p.outer, p.inner, p.low, p.high)
    left_inv := fun ⟨_, _, _, _⟩ => rfl
    right_inv := fun ⟨_, _, _, _⟩ => rfl }
private structure IsRepresentativeConflict {n : ℕ} {B V : Type*} [LT B]
    (X : List (Fin n)) (band : V → B) (last : B → ℤ)
    (keys : V → Finset (Fin n)) (groups : V → Finset (Point n))
    (c : RepresentativeConflict V n) : Prop where
  later : band c.outer < band c.inner
  increasing : c.low < c.high
  low_outer : c.low ∈ keys c.outer
  high_outer : c.high ∈ keys c.outer
  low_inner : ∃ p ∈ groups c.inner, p.1 = c.low
  high_inner : ∃ p ∈ groups c.inner, p.1 = c.high
  bracket : ∃ a ∈ keys c.outer, ∃ e ∈ keys c.outer,
    a < c.low ∧ c.high < e ∧
      NoOriginalInSlab X (last (band c.outer)) (last (band c.inner)) a e
open scoped Classical in
private noncomputable def representativeConflicts {n : ℕ} {B V : Type*} [LT B] [Fintype V]
    (X : List (Fin n)) (band : V → B) (last : B → ℤ)
    (keys : V → Finset (Fin n)) (groups : V → Finset (Point n)) :
    Finset (RepresentativeConflict V n) :=
  Finset.univ.filter (IsRepresentativeConflict X band last keys groups)
private theorem mem_representativeConflicts {n : ℕ} {B V : Type*} [LT B] [Fintype V]
    {X : List (Fin n)} {band : V → B} {last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {c : RepresentativeConflict V n} :
    c ∈ representativeConflicts X band last keys groups ↔
      IsRepresentativeConflict X band last keys groups c := by
  classical
  simp [representativeConflicts]
private theorem not_two_conflicts_in_increasing_inner_bands {n : ℕ} {B V : Type*} [LinearOrder B]
    {X : List (Fin n)} {G : History n} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (geometry : RepresentativeRowGeometry X G band first last keys groups)
    {c d : RepresentativeConflict V n}
    (hc : IsRepresentativeConflict X band last keys groups c)
    (hd : IsRepresentativeConflict X band last keys groups d)
    (houter : c.outer = d.outer) (hlow : c.low = d.low) (hhigh : c.high = d.high)
    (hbands : band c.inner < band d.inner) : False := by
  obtain ⟨pB, hpB, hpBkey⟩ := hc.low_inner
  obtain ⟨pF, hpF, hpFkey⟩ := hc.high_inner
  obtain ⟨qF, hqF, hqFkey⟩ := hd.high_inner
  obtain ⟨a, _, e, _, halow, hhighe, hempty⟩ := hd.bracket
  have hpBF : pB.1 < pF.1 := hpBkey.symm ▸ hpFkey.symm ▸ hc.increasing
  exact no_later_conflict_of_same_inner_keys (lo := last (band d.outer)) (hi := last (band d.inner))
    (geometry.rightward c.inner pB hpB) (geometry.strictlyVisible c.inner pF hpF)
    (geometry.strictlyVisible d.inner qF hqF) (geometry.rightward c.inner pF hpF) hpBF
    (geometry.rays_disjoint c.inner pB hpB pF hpF fun heq => hpBF.ne (congrArg Prod.fst heq))
    (hpFkey.trans (hhigh.trans hqFkey.symm))
    ((houter ▸ geometry.band_order _ _ hc.later).trans_le (geometry.source_bounds c.inner pF hpF).1)
    ((geometry.source_bounds c.inner pF hpF).2.trans_lt
      ((geometry.band_order _ _ hbands).trans_le (geometry.source_bounds d.inner qF hqF).1))
    (geometry.source_bounds d.inner qF hqF).2
    (halow.trans_eq (hlow.symm.trans hpBkey.symm)).le
    ((hpFkey.trans hhigh).symm ▸ hhighe.le) hempty
structure RepresentativeChunkGeometry {n : ℕ} {B V : Type*}
    [LinearOrder B] [LinearOrder V]
    (X : List (Fin n)) (G : History n) (band : V → B) (first last : B → ℤ)
    (keys : V → Finset (Fin n)) (groups : V → Finset (Point n))
    (region : V → Finset (Fin n)) (k : ℕ) (chunkIndex : V → ℕ) : Prop
    extends RepresentativeRowGeometry X G band first last keys groups where
  band_mono : Monotone band
  first_pos : ∀ D, 0 < first D
  region_convex : ∀ r a, a ∈ region r → ∀ e, e ∈ region r →
    ∀ x, keyBetween a e x → x ∈ region r
  chunk_eq : ∀ r, keys r = Finset.orderedChunk
    (touchedKeysInSlab G (first (band r)) (last (band r)) (region r)) k (chunkIndex r)
  same_time_keys_order : ∀ r s, r < s → band r = band s →
    ∀ x ∈ keys r, ∀ y ∈ keys s, x < y
private theorem representativeConflict_inner_unique {n : ℕ} {B V : Type*}
    [LinearOrder B] [LinearOrder V]
    {X : List (Fin n)} {G : History n} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    {c d : RepresentativeConflict V n}
    (hc : IsRepresentativeConflict X band last keys groups c)
    (hd : IsRepresentativeConflict X band last keys groups d)
    (houter : c.outer = d.outer) (hlow : c.low = d.low) (hhigh : c.high = d.high) :
    c.inner = d.inner := by
  rcases lt_trichotomy (band c.inner) (band d.inner) with hlt | heq | hgt
  · exact (not_two_conflicts_in_increasing_inner_bands geometry.toRepresentativeRowGeometry
      hc hd houter hlow hhigh hlt).elim
  · by_contra hne
    obtain ⟨_, hpF, hpFkey⟩ := hc.high_inner
    obtain ⟨_, hqF, hqFkey⟩ := hd.high_inner
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl _ (geometry.same_time_keys_order _ _ hlt heq _
        (hpFkey ▸ geometry.target_in_chunk _ _ hpF) _
        (hhigh.symm ▸ hqFkey ▸ geometry.target_in_chunk _ _ hqF))
    · exact lt_irrefl _ (geometry.same_time_keys_order _ _ hgt heq.symm _
        (hhigh.symm ▸ hqFkey ▸ geometry.target_in_chunk _ _ hqF) _
        (hpFkey ▸ geometry.target_in_chunk _ _ hpF))
  · exact (not_two_conflicts_in_increasing_inner_bands geometry.toRepresentativeRowGeometry
      hd hc houter.symm hlow.symm hhigh.symm hgt).elim
private theorem card_representativeConflicts_le {n : ℕ} {B V : Type*}
    [LinearOrder B] [LinearOrder V] [Fintype V]
    {X : List (Fin n)} {G : History n} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    (hkeys : ∀ r, (keys r).card ≤ k) :
    (representativeConflicts X band last keys groups).card ≤ Fintype.card V * (k * k) := by
  classical
  let f : ↥(representativeConflicts X band last keys groups) → Σ r : V, (keys r) × (keys r) :=
    fun c => ⟨c.val.outer, ⟨c.val.low, (mem_representativeConflicts.mp c.property).low_outer⟩,
      ⟨c.val.high, (mem_representativeConflicts.mp c.property).high_outer⟩⟩
  have hf : Function.Injective f := fun c d h => by
    have houter : c.val.outer = d.val.outer := congrArg Sigma.fst h
    have hlow : c.val.low = d.val.low := congrArg (fun x => (x.2.1 : Fin n)) h
    have hhigh : c.val.high = d.val.high := congrArg (fun x => (x.2.2 : Fin n)) h
    have hinner := representativeConflict_inner_unique geometry
      (mem_representativeConflicts.mp c.property) (mem_representativeConflicts.mp d.property)
      houter hlow hhigh
    exact Subtype.ext <| match c.val, d.val, houter, hinner, hlow, hhigh with
      | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_prod] at hcard
  have hsum : ∑ r : V, (keys r).card * (keys r).card ≤ ∑ _r : V, k * k :=
    Finset.sum_le_sum fun r _ => by gcongr <;> exact hkeys r
  simpa using hcard.trans hsum
private theorem seven_marker_disjoint_of_labels {n d : ℕ} {B V : Type*} [LinearOrder B]
    {X : List (Fin n)} {G : History n} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (geometry : RepresentativeRowGeometry X G band first last keys groups)
    (rows : Fin 2 → V) (p : Fin 7 → Point n)
    (hmem : ∀ i, p i ∈ groups (rows (sevenColumnPattern i)))
    {keyBand : Fin n → Fin d} (labels : Fin 7 → Fin d) (hlabels : StrictMono labels)
    (hlabel : (∀ i, labels i = keyBand (p i).1) ∨
      (∀ i, labels i = keyBand (accessColAt X (p i)))) :
    ∀ i j, sevenColumnPattern i = sevenColumnPattern j → i ≠ j →
      RightRaysDisjoint X (p i) (p j) := fun i j hpat hij =>
  geometry.rays_disjoint _ _ (hmem i) _ (hpat ▸ hmem j) fun heq => hij (hlabels.injective <| by
    rcases hlabel with h | h <;> rw [h i, h j, heq])
private theorem promote_inner_key_to_outer_chunk {n : ℕ} {B V : Type*}
    [LinearOrder B] [LinearOrder V]
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G)
    {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    (rows : Fin 2 → V) (p : Fin 7 → Point n) (hbands : band (rows 0) < band (rows 1))
    (hA : (p 0).1 ∈ keys (rows 0)) (hE : (p 5).1 ∈ keys (rows 0))
    (hempty : NoOriginalInSlab X (last (band (rows 0))) (last (band (rows 1)))
      (p 0).1 (p 5).1)
    {x : Fin n} (hAx : (p 0).1 < x) (hxE : x < (p 5).1)
    (hxgroup : ∃ g ∈ groups (rows 1), g.1 = x) : x ∈ keys (rows 0) := by
  have hAchunk := geometry.chunk_eq (rows 0) ▸ hA
  have hEchunk := geometry.chunk_eq (rows 0) ▸ hE
  obtain ⟨hAreg, ta, htaLo, htaHi, hta⟩ :=
    mem_touchedKeysInSlab.mp (Finset.mem_orderedChunk.mp hAchunk).1
  obtain ⟨hEreg, te, hteLo, hteHi, hte⟩ :=
    mem_touchedKeysInSlab.mp (Finset.mem_orderedChunk.mp hEchunk).1
  obtain ⟨g, hg, hgkey⟩ := hxgroup
  have hsource := geometry.source_bounds _ _ hg
  exact (geometry.chunk_eq (rows 0)).symm ▸ Finset.mem_orderedChunk_of_between hAchunk hEchunk
    (mem_touchedKeysInSlab.mpr ⟨geometry.region_convex _ _ hAreg _ hEreg _
      ((keyBetween_iff_of_le (hAx.trans hxE).le).mpr ⟨hAx.le, hxE.le⟩),
      exists_touch_in_earlier_slab hG (geometry.first_pos _) hAx hxE
        hta hte htaLo hteLo htaHi hteHi
        (hgkey ▸ (colHeightBelow_mem_of_pos
          (strictlyVisible_strictRecord (geometry.strictlyVisible _ _ hg)).2.1).1)
        ((geometry.band_order _ _ hbands).trans_le hsource.1)
        fun q hq hlo hhi hbr => hempty q hq hlo (hhi.trans hsource.2) hbr⟩)
    hAx.le hxE.le
private theorem seven_marker_conflict_of_no_original {n d : ℕ}
    {B V : Type*} [LinearOrder B] [LinearOrder V]
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G)
    {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    (rows : Fin 2 → V) (hrows : StrictMono rows)
    (p : Fin 7 → Point n) (hmem : ∀ i, p i ∈ groups (rows (sevenColumnPattern i)))
    {keyBand : Fin n → Fin d} (hkeyBand : Monotone keyBand)
    (labels : Fin 7 → Fin d) (hlabels : StrictMono labels)
    (hlabel : (∀ i, labels i = keyBand (p i).1) ∨
      (∀ i, labels i = keyBand (accessColAt X (p i))))
    (hempty : NoOriginalInSlab X (last (band (rows 0))) (last (band (rows 1)))
      (p 0).1 (p 5).1) :
    IsRepresentativeConflict X band last keys groups ⟨rows 0, rows 1, (p 2).1, (p 3).1⟩ := by
  obtain ⟨hAB, hBF, hFE, _, _⟩ := seven_marker_bracket_of_labels X p hkeyBand labels hlabels hlabel
    (fun i => geometry.rightward _ _ (hmem i))
    (seven_marker_disjoint_of_labels geometry.toRepresentativeRowGeometry
      rows p hmem labels hlabels hlabel)
  have hA := geometry.target_in_chunk _ _ (hmem 0)
  have hE := geometry.target_in_chunk _ _ (hmem 5)
  have hbands : band (rows 0) < band (rows 1) :=
    lt_of_le_of_ne (geometry.band_mono (hrows (by decide : (0 : Fin 2) < 1)).le)
      fun heq => not_lt_of_ge (hBF.trans hFE).le
        (geometry.same_time_keys_order _ _ (hrows (by decide)) heq _ hE _
          (geometry.target_in_chunk _ _ (hmem 2)))
  exact ⟨hbands, hBF,
    promote_inner_key_to_outer_chunk hG geometry rows p hbands hA hE hempty hAB (hBF.trans hFE)
      ⟨p 2, hmem 2, rfl⟩,
    promote_inner_key_to_outer_chunk hG geometry rows p hbands hA hE hempty (hAB.trans hBF) hFE
      ⟨p 3, hmem 3, rfl⟩,
    ⟨p 2, hmem 2, rfl⟩, ⟨p 3, hmem 3, rfl⟩, ⟨(p 0).1, hA, (p 5).1, hE, hAB, hFE, hempty⟩⟩
open scoped Classical in
private noncomputable def representativeConflictHead {n : ℕ} {B V : Type*} [LT B] [Fintype V]
    {X : List (Fin n)} {band : V → B} {last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (c : ↥(representativeConflicts X band last keys groups)) :
    Σ r : V, ↥(groups r) :=
  let hc := mem_representativeConflicts.mp c.property
  ⟨c.val.inner, Classical.choose hc.high_inner, (Classical.choose_spec hc.high_inner).1⟩
private theorem seven_marker_capture_or_conflict {n d : ℕ}
    {B V : Type*} [LinearOrder B] [LinearOrder V] [Fintype V]
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G)
    {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    {keyBand : Fin n → Fin d} (hkeyBand : Monotone keyBand)
    (column : (Σ r : V, ↥(groups r)) → Fin d)
    (hlabel : (∀ m, column m = keyBand m.2.val.1) ∨
      (∀ m, column m = keyBand (accessColAt X m.2.val))) :
    ColumnPatternSlabCaptureOrConflict sevenColumnPattern keyBand (last ∘ band)
      (initialGrid X) Sigma.fst column
      (fun c : ↥(representativeConflicts X band last keys groups) =>
        (c.val.outer, c.val.inner)) representativeConflictHead := by
  classical
  intro rows labels hrows hlabels hmem
  have hmarkers i : ∃ m : Σ r : V, ↥(groups r),
      column m = labels i ∧ m.1 = rows (sevenColumnPattern i) :=
    (Finset.mem_image.mp (hmem i)).imp fun m ⟨hm, hcol⟩ => ⟨hcol, (Finset.mem_filter.mp hm).2⟩
  choose m hmcol hmrow using hmarkers
  let p : Fin 7 → Point n := fun i => (m i).2.val
  have hp : ∀ i, p i ∈ groups (rows (sevenColumnPattern i)) := fun i => hmrow i ▸ (m i).2.property
  have hl : (∀ i, labels i = keyBand (p i).1) ∨
      (∀ i, labels i = keyBand (accessColAt X (p i))) :=
    hlabel.imp (fun h i => (hmcol i).symm.trans (h (m i)))
      (fun h i => (hmcol i).symm.trans (h (m i)))
  by_cases ho : ∃ q ∈ initialGrid X,
      last (band (rows 0)) < q.2 ∧ q.2 ≤ last (band (rows 1)) ∧ keyBetween (p 0).1 (p 5).1 q.1
  · obtain ⟨q, hq, hlo, hhi, hbr⟩ := ho
    have hb := seven_marker_bracket_band_contains X p hkeyBand labels hlabels hl
      (fun i => geometry.rightward _ _ (hp i))
      (seven_marker_disjoint_of_labels geometry.toRepresentativeRowGeometry
        rows p hp labels hlabels hl) hbr
    exact .inl ⟨q, hq, hb.1, hb.2, hlo, hhi⟩
  · let ci : ↥(representativeConflicts X band last keys groups) :=
      ⟨⟨rows 0, rows 1, (p 2).1, (p 3).1⟩, mem_representativeConflicts.mpr
        (seven_marker_conflict_of_no_original hG geometry rows hrows p hp hkeyBand labels hlabels hl
          fun q hq hlo hhi hbr => ho ⟨q, hq, hlo, hhi, hbr⟩)⟩
    have hhead : representativeConflictHead ci = m 3 :=
      Sigma.ext (hmrow 3).symm <| (Subtype.heq_iff_coe_eq fun _ => by
          rw [show (representativeConflictHead ci).1 = (m 3).1 from (hmrow 3).symm]).mpr <|
        by_contra fun hne => by
          have hkey : (representativeConflictHead ci).2.val.1 = (m 3).2.val.1 :=
            (Classical.choose_spec (mem_representativeConflicts.mp ci.property).high_inner).2
          rcases geometry.rays_disjoint (rows 1) _ (representativeConflictHead ci).2.property _
              (hmrow 3 ▸ (m 3).2.property) hne with h | h
          · exact not_le_of_gt
              (geometry.rightward (rows 1) _ (hmrow 3 ▸ (m 3).2.property)) (hkey ▸ h)
          · exact not_le_of_gt
              (geometry.rightward (rows 1) _ (representativeConflictHead ci).2.property)
              (hkey.symm ▸ h)
    exact .inr ⟨ci, ⟨0, rfl⟩, ⟨1, rfl⟩, 3, hhead ▸ hmcol 3, hhead ▸ hmrow 3⟩
theorem card_seven_markers_le {n d s : ℕ}
    {B V : Type*} [LinearOrder B] [LinearOrder V] [Fintype V]
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G)
    {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    (hk : 0 < k) (hlast : Monotone last)
    {keyBand : Fin n → Fin d} (hkeyBand : Monotone keyBand)
    (column : (Σ r : V, ↥(groups r)) → Fin d)
    (hlabel : (∀ m, column m = keyBand m.2.val.1) ∨
      (∀ m, column m = keyBand (accessColAt X m.2.val)))
    (hinj : Function.Injective fun m => (column m, m.1))
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X)) :
    Fintype.card (Σ r : V, ↥(groups r)) ≤
      (columnPatternRectangularConstant (s * 2) (s * 7) + 1) * Fintype.card V +
      (k * k) * (columnPatternRectangularConstant (s * 2) (s * 7) * d *
        (Nat.log 2 d + 1) ^ (s * 7 - 1)) := by
  classical
  exact card_markers_le_of_slab_capture_or_conflict π sevenColumnPattern
    hkeyBand (hlast.comp geometry.band_mono) havoid Sigma.fst column
    (fun c : ↥(representativeConflicts X band last keys groups) => (c.val.outer, c.val.inner))
    representativeConflictHead hinj
    (seven_marker_capture_or_conflict hG geometry hkeyBand column hlabel)
    (fun c heq => (mem_representativeConflicts.mp c.property).later.ne (congrArg band heq))
    (Nat.mul_pos hk hk)
    (by simpa only [Fintype.card_coe, Nat.mul_comm] using
      card_representativeConflicts_le geometry fun r =>
        geometry.chunk_eq r ▸ Finset.card_orderedChunk_le _ hk _)
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.Foundations.Data.Finset.CardCover
section
namespace Finset
theorem card_filter_le_card_filter {α : Type*} {s : Finset α} {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ x ∈ s, p x → q x) :
    #{x ∈ s | p x} ≤ #{x ∈ s | q x} :=
  card_le_card fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, h x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩
theorem card_le_card_add_card {α : Type*} {s t₁ t₂ : Finset α}
    (h : ∀ x ∈ s, x ∈ t₁ ∨ x ∈ t₂) : #s ≤ #t₁ + #t₂ := by
  classical exact (card_le_card fun x hx => mem_union.mpr (h x hx)).trans (card_union_le t₁ t₂)
theorem card_le_sum_card {α ι : Type*} {s : Finset α} {t : Finset ι} {f : ι → Finset α}
    (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i) : #s ≤ ∑ i ∈ t, #(f i) := by
  classical exact (card_le_card fun x hx => mem_biUnion.mpr (h x hx)).trans card_biUnion_le
theorem card_le_sum_of_forall_exists {α ι : Type*} {s : Finset α} {t : Finset ι}
    (f : ι → Finset α) {g : ι → ℕ}
    (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i) (hg : ∀ i ∈ t, #(f i) ≤ g i) : #s ≤ ∑ i ∈ t, g i :=
  (card_le_sum_card h).trans (sum_le_sum hg)
theorem card_le_card_mul_of_forall_exists {α ι : Type*} {s : Finset α} {t : Finset ι}
    (f : ι → Finset α) {n : ℕ}
    (h : ∀ x ∈ s, ∃ i ∈ t, x ∈ f i) (hn : ∀ i ∈ t, #(f i) ≤ n) : #s ≤ #t * n :=
  (card_le_sum_of_forall_exists f h hn).trans_eq (sum_const_nat fun _ _ => rfl)
end Finset
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotMarkers
section
namespace Cslib.DataStructure.SplayTree.Geometry
open Cslib.PermutationPattern
private abbrev MarkerVirtualRowId := ℕ ×ₗ (ℕ ×ₗ ℕ)
private def markerRowTime (r : MarkerVirtualRowId) : ℕ := (ofLex r).1
private def markerRowGap (r : MarkerVirtualRowId) : ℕ := (ofLex (ofLex r).2).1
private def markerRowChunk (r : MarkerVirtualRowId) : ℕ := (ofLex (ofLex r).2).2
private def markerGapRegion {n : ℕ} (X : List (Fin n)) (D : ℕ)
    (region : Finset (Fin n)) (u g : ℕ) : Finset (Fin n) :=
  region.filter fun x => (uniformKeyBand D x, u) ∉ uniformOccupied X D ∧
    gapIndex (uniformOccupied X D) u (uniformKeyBand D x) = g
private theorem markerGapRegion_convex {n : ℕ} (X : List (Fin n)) (D : ℕ)
    {region : Finset (Fin n)}
    (hregion : ∀ a ∈ region, ∀ e ∈ region, ∀ x, keyBetween a e x → x ∈ region)
    (u g : ℕ) :
    ∀ a ∈ markerGapRegion X D region u g, ∀ e ∈ markerGapRegion X D region u g,
      ∀ x, keyBetween a e x → x ∈ markerGapRegion X D region u g := fun a ha e he x hax => by
  obtain ⟨haR, hae, hag⟩ := Finset.mem_filter.mp ha
  obtain ⟨heR, hee, heg⟩ := Finset.mem_filter.mp he
  have hno := (sameEmptyGap_iff_no_occupied_between (uniformOccupied X D) u _ _).mp
    ⟨hae, hee, hag.trans heg.symm⟩
  have hxgap := (sameEmptyGap_iff_no_occupied_between (uniformOccupied X D) u _ _).mpr fun z hz =>
    hno z (Set.uIcc_subset_uIcc_left
      ((uniformKeyBand_monotone D).image_uIcc_subset ⟨x, hax, rfl⟩) hz)
  exact Finset.mem_filter.mpr ⟨hregion a haR e heR x hax, hxgap.2.1, hxgap.2.2.symm.trans hag⟩
private theorem markerGapBox_vertex_unique {n : ℕ} {X : List (Fin n)} {D : ℕ}
    (hD : 0 < D) {region region' : Finset (Fin n)} {u g v h : ℕ} {x : Fin n} {t : ℤ}
    (hxu : x ∈ markerGapRegion X D region u g)
    (hxv : x ∈ markerGapRegion X D region' v h)
    (hulo : uniformBandFirst D u ≤ t) (huhi : t ≤ uniformBandLast D u)
    (hvlo : uniformBandFirst D v ≤ t) (hvhi : t ≤ uniformBandLast D v) :
    (u, g) = (v, h) := by
  have htu : 0 < t := lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos _)) hulo
  have huv := ((uniformTimeBand_eq_iff hD htu).mpr ⟨hulo, huhi⟩).symm.trans
    ((uniformTimeBand_eq_iff hD htu).mpr ⟨hvlo, hvhi⟩)
  exact Prod.ext huv ((Finset.mem_filter.mp hxu).2.2.symm.trans
    (huv ▸ (Finset.mem_filter.mp hxv).2.2))
private def uniformKeyRegion (n D K : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => uniformKeyBand D x = K
private theorem uniformKeyRegion_convex (n D K : ℕ) :
    ∀ a ∈ uniformKeyRegion n D K, ∀ e ∈ uniformKeyRegion n D K,
      ∀ x, keyBetween a e x → x ∈ uniformKeyRegion n D K := fun a ha e he x hx => by
  have h := (uniformKeyBand_monotone D).image_uIcc_subset ⟨x, hx, rfl⟩
  rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp he).2, Set.uIcc_self] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
private def markerTouchedKeys {n : ℕ} (X : List (Fin n)) (G : History n)
    (D : ℕ) (region : Finset (Fin n)) (u g : ℕ) : Finset (Fin n) :=
  touchedKeysInSlab G (uniformBandFirst D u) (uniformBandLast D u)
    (markerGapRegion X D region u g)
private def markerVirtualRowId {n : ℕ} (X : List (Fin n)) (G : History n)
    (D k : ℕ) (region : Finset (Fin n)) (p : Point n) : MarkerVirtualRowId :=
  let v := sourceVertex X D G p
  toLex (v.1, toLex (v.2, Finset.orderedChunkIndex (markerTouchedKeys X G D region v.1 v.2) k p.1))
private def markerVirtualRows {n : ℕ} (X : List (Fin n)) (G : History n)
    (D k : ℕ) (region : Finset (Fin n)) (E : Finset (Point n)) : Finset MarkerVirtualRowId :=
  E.image (markerVirtualRowId X G D k region)
private abbrev MarkerVirtualRows {n : ℕ} (X : List (Fin n)) (G : History n) (D k : ℕ)
    (region : Finset (Fin n)) (E : Finset (Point n)) :=
  ↥(markerVirtualRows X G D k region E)
private def markerRowKeys {n : ℕ} (X : List (Fin n)) (G : History n) (D k : ℕ)
    (region : Finset (Fin n)) (r : MarkerVirtualRowId) : Finset (Fin n) :=
  Finset.orderedChunk (markerTouchedKeys X G D region (markerRowTime r) (markerRowGap r))
    k (markerRowChunk r)
private def markerRowGroups {n : ℕ} (X : List (Fin n)) (G : History n) (D k : ℕ)
    (region : Finset (Fin n)) (E : Finset (Point n)) (r : MarkerVirtualRowId) :
    Finset (Point n) :=
  E.filter fun p => markerVirtualRowId X G D k region p = r
private theorem markerRowKeys_order {n : ℕ} {X : List (Fin n)} {G : History n}
    {D k : ℕ} {region : Finset (Fin n)} {r s : MarkerVirtualRowId}
    (hrs : r < s) (ht : markerRowTime r = markerRowTime s)
    {x y : Fin n} (hx : x ∈ markerRowKeys X G D k region r)
    (hy : y ∈ markerRowKeys X G D k region s) : x < y := by
  have hrest : (ofLex r).2 < (ofLex s).2 :=
    (Prod.Lex.lt_iff.mp hrs).resolve_left (fun h => lt_irrefl _ (h.trans_eq ht.symm)) |>.2
  rcases Prod.Lex.lt_iff.mp hrest with hgap | ⟨hg, hchunk⟩
  · have hxg :=
      (Finset.mem_filter.mp (mem_touchedKeysInSlab.mp (Finset.mem_orderedChunk.mp hx).1).1).2.2
    have hyg :=
      (Finset.mem_filter.mp (mem_touchedKeysInSlab.mp (Finset.mem_orderedChunk.mp hy).1).1).2.2
    change markerRowGap r < markerRowGap s at hgap
    rw [← hxg, ← hyg, ht] at hgap
    exact (uniformKeyBand_monotone D).reflect_lt
      ((gapIndex_mono (uniformOccupied X D) (markerRowTime s)).reflect_lt hgap)
  · have hg' : markerRowGap r = markerRowGap s := hg
    exact Finset.orderedChunk_lt_of_index_lt hx
      (by simpa only [markerRowKeys, markerRowChunk, ht, hg'] using hy) hchunk
private theorem representativeChunkGeometry_markerVirtualRows {n : ℕ} {X : List (Fin n)}
    {G : History n} {D k : ℕ} {E : Finset (Point n)}
    (hE : IsCoarseRightwardFamily X D G E) {region : Finset (Fin n)}
    (hconvex : ∀ a ∈ region, ∀ e ∈ region, ∀ x, keyBetween a e x → x ∈ region)
    (hregion : ∀ p ∈ E, p.1 ∈ region) :
    RepresentativeChunkGeometry X G
      (fun r : MarkerVirtualRows X G D k region E => markerRowTime r.val)
      (uniformBandFirst D) (uniformBandLast D)
      (fun r => markerRowKeys X G D k region r.val)
      (fun r => markerRowGroups X G D k region E r.val)
      (fun r => markerGapRegion X D region (markerRowTime r.val) (markerRowGap r.val))
      k (fun r => markerRowChunk r.val) where
  band_order _ _ h := uniformBandLast_lt_first h
  strictlyVisible _ _ hp := hE.subset_strictlyVisible (Finset.mem_filter.mp hp).1
  rightward _ _ hp := hE.rightward _ (Finset.mem_filter.mp hp).1
  source_bounds _ _ hp := (uniformTimeBand_eq_iff hE.width_pos
      (strictlyVisible_strictRecord (hE.subset_strictlyVisible (Finset.mem_filter.mp hp).1)).2.1).mp
    (congrArg markerRowTime (Finset.mem_filter.mp hp).2)
  target_in_chunk _ p hp := by
    have hpE := (Finset.mem_filter.mp hp).1
    rw [← (Finset.mem_filter.mp hp).2]
    have hpos := (strictlyVisible_strictRecord (hE.subset_strictlyVisible hpE)).2.1
    have hb := (uniformTimeBand_eq_iff hE.width_pos hpos).mp rfl
    exact Finset.mem_orderedChunk_self k <| mem_touchedKeysInSlab.mpr
      ⟨Finset.mem_filter.mpr ⟨hregion p hpE, hE.source_empty p hpE, rfl⟩,
        colHeightBelow G p.1 p.2, hb.1, hb.2, (colHeightBelow_mem_of_pos hpos).1⟩
  rays_disjoint _ p hp q hq hpq := hE.rays_disjoint p (Finset.mem_filter.mp hp).1 q
    (Finset.mem_filter.mp hq).1 hpq (congrArg (fun r => (markerRowTime r, markerRowGap r))
      ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm))
  band_mono _ _ hrs := (Prod.Lex.toLex_le_toLex'.mp hrs).1
  first_pos u := Nat.cast_pos.mpr (Nat.succ_pos _)
  region_convex _ := markerGapRegion_convex X D hconvex _ _
  chunk_eq _ := rfl
  same_time_keys_order _ _ hrs ht _ hx _ hy := markerRowKeys_order hrs ht hx hy
private theorem card_markerVirtualRows_le {n : ℕ} {X : List (Fin n)} {G : History n}
    {D k : ℕ} (E : Finset (Point n)) (region : Finset (Fin n)) :
    (markerVirtualRows X G D k region E).card ≤
      (E.image (sourceVertex X D G)).card +
        (∑ v ∈ E.image (sourceVertex X D G),
          (markerTouchedKeys X G D region v.1 v.2).card) / k := by
  classical
  refine (Finset.card_le_sum_of_forall_exists
      (fun v => (((E.filter fun p => sourceVertex X D G p = v).image Prod.fst).image
        (Finset.orderedChunkIndex (markerTouchedKeys X G D region v.1 v.2) k)).image fun i =>
        toLex (v.1, toLex (v.2, i)))
      (fun r hr => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
        exact ⟨_, Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, rfl⟩)))⟩)
      fun _ _ => Finset.card_image_le).trans (Finset.sum_card_image_orderedChunkIndex_le _ _ _ k)
private def markerPieceTouchedCount {n : ℕ} (X : List (Fin n)) (G : History n)
    (D d K : ℕ) (E : Finset (Point n)) : ℕ :=
  ∑ v ∈ E.image (sourceVertex X D G),
    (markerTouchedKeys X G D (uniformKeyRegion n (D * d) K) v.1 v.2).card
private theorem card_coarseMarkerPiece_le {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (π : Equiv.Perm (Fin s))
    (havoid : AvoidsPermutation π (initialGrid X)) {D d k K : ℕ} [NeZero d] (hk : 0 < k)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) (rule : MarkerLabelRule)
    (hregion : ∀ p ∈ E, uniformKeyBand (D * d) p.1 = K)
    (hlabel : ∀ p ∈ E, uniformKeyBand (D * d) (markerLabelKey X rule p) = K)
    (hsame : rule = .rawSame → ∀ p ∈ E,
      uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1)
    (hcross : rule = .rawCross → ∀ p ∈ E,
      uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1) :
    E.card ≤ markerPieceConstant s *
      ((E.image (sourceVertex X D G)).card + markerPieceTouchedCount X G D d K E / k +
        k * k * d * Multiscale.logFactor (s * 7 - 1) d) := by
  classical
  let R := uniformKeyRegion n (D * d) K
  let V := MarkerVirtualRows X G D k R E
  let groups (r : V) := markerRowGroups X G D k R E r.val
  let M := Σ r : V, ↥(groups r)
  let column : M → Fin d := fun m => localChildBand D d K (markerLabelKey X rule m.2.val)
  have hrule : (∀ m : M, column m = localChildBand D d K m.2.val.1) ∨
      (∀ m : M, column m = localChildBand D d K (accessColAt X m.2.val)) := by
    cases rule <;> [exact .inl fun _ => rfl; exact .inr fun _ => rfl; exact .inr fun _ => rfl]
  have hinj : Function.Injective fun m : M => (column m, m.1) := fun p q h => by
    have hr : p.1 = q.1 := congrArg Prod.snd h
    obtain ⟨hpE, hpr⟩ := Finset.mem_filter.mp p.2.property
    obtain ⟨hqE, hqr⟩ := Finset.mem_filter.mp q.2.property
    have hv : sourceVertex X D G p.2.val = sourceVertex X D G q.2.val :=
      congrArg (fun r => (markerRowTime r, markerRowGap r))
        (hpr.trans ((congrArg Subtype.val hr).trans hqr.symm))
    have hb := childBand_eq_of_localChildBand_eq (hlabel _ hpE) (hlabel _ hqE) (congrArg Prod.fst h)
    have heq : p.2.val = q.2.val := by
      cases rule
      · exact hE.key_band_inj _ hpE _ hqE hv hb
      · exact hE.key_band_inj _ hpE _ hqE hv
          ((hsame rfl _ hpE).symm.trans (hb.trans (hsame rfl _ hqE)))
      · exact by_contra fun hne => rawBand_ne_of_crossing (hcross rfl _ hpE) (hcross rfl _ hqE)
          (hE.rays_disjoint _ hpE _ hqE hne hv) hb
    exact Sigma.ext hr ((Subtype.heq_iff_coe_eq fun _ => by rw [hr]).mpr heq)
  have h := card_seven_markers_le hG (representativeChunkGeometry_markerVirtualRows (k := k) hE
    (uniformKeyRegion_convex n (D * d) K) fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hregion p hp⟩) hk
    (fun _ _ hab => Int.ofNat_le.mpr (Nat.mul_le_mul_right D (Nat.succ_le_succ hab)))
    (localChildBand_monotone D d K) column hrule hinj π havoid
  have hM : Fintype.card M = E.card := by
    simp only [M, Fintype.card_sigma, Fintype.card_coe]
    exact (Finset.sum_coe_sort _ fun r => (markerRowGroups X G D k R E r).card).trans
      (Finset.card_eq_sum_card_image (markerVirtualRowId X G D k R) E).symm
  have hV : Fintype.card V ≤
      (E.image (sourceVertex X D G)).card + markerPieceTouchedCount X G D d K E / k := by
    simpa only [V, MarkerVirtualRows, R, markerPieceTouchedCount, Fintype.card_coe] using
      card_markerVirtualRows_le (X := X) (G := G) (D := D) (k := k) E R
  have hlog : (Nat.log 2 d + 1) ^ (s * 7 - 1) ≤ Multiscale.logFactor (s * 7 - 1) d :=
    Nat.pow_le_pow_left
      (Nat.add_comm (Nat.log 2 d) 1 ▸ Nat.add_le_add_left (Nat.log_mono_right (by omega)) 1) _
  have hcoeff : columnPatternRectangularConstant (s * 2) (s * 7) ≤ markerPieceConstant s :=
    Nat.le_succ _
  rw [hM] at h
  change E.card ≤ markerPieceConstant s * Fintype.card V +
    k * k * (columnPatternRectangularConstant (s * 2) (s * 7) * d *
      (Nat.log 2 d + 1) ^ (s * 7 - 1)) at h
  refine (h.trans (by gcongr : _ ≤ markerPieceConstant s *
    ((E.image (sourceVertex X D G)).card + markerPieceTouchedCount X G D d K E / k) +
    k * k * (markerPieceConstant s * d * Multiscale.logFactor (s * 7 - 1) d))).trans_eq ?_
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]
theorem sum_card_coarseMarkerPieces_le {n s : ℕ} {ι : Type*}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (π : Equiv.Perm (Fin s))
    (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} (hD : 0 < D) [NeZero d] (hk : 0 < k)
    (I : Finset ι) (K : ι → ℕ) (E : ι → Finset (Point n)) (rule : ι → MarkerLabelRule)
    (hE : ∀ i ∈ I, IsCoarseRightwardFamily X D G (E i))
    (hregion : ∀ i ∈ I, ∀ p ∈ E i, uniformKeyBand (D * d) p.1 = K i)
    (hlabel : ∀ i ∈ I, ∀ p ∈ E i, uniformKeyBand (D * d) (markerLabelKey X (rule i) p) = K i)
    (hsame : ∀ i ∈ I, rule i = .rawSame → ∀ p ∈ E i,
      uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1)
    (hcross : ∀ i ∈ I, rule i = .rawCross → ∀ p ∈ E i,
      uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1)
    (hunique : ∀ i ∈ I, ∀ j ∈ I, ∀ v,
      v ∈ (E i).image (sourceVertex X D G) → v ∈ (E j).image (sourceVertex X D G) →
      K i = K j → i = j) :
    (∑ i ∈ I, (E i).card) ≤ markerPieceConstant s *
      ((∑ i ∈ I, ((E i).image (sourceVertex X D G)).card) + G.card / k +
        I.card * (k * k * d * Multiscale.logFactor (s * 7 - 1) d)) := by
  classical
  have hW : (∑ i ∈ I, markerPieceTouchedCount X G D d (K i) (E i)) ≤ G.card := by
    rw [show (∑ i ∈ I, markerPieceTouchedCount X G D d (K i) (E i)) =
        ∑ p ∈ I.sigma fun i => (E i).image (sourceVertex X D G),
          (touchedKeysInSlab G (uniformBandFirst D p.2.1) (uniformBandLast D p.2.1)
            (markerGapRegion X D (uniformKeyRegion n (D * d) (K p.1)) p.2.1 p.2.2)).card from
      Finset.sum_sigma' I _ _]
    refine sum_card_touchedKeysInSlab_le G _ _ _ _
      fun ⟨i, u⟩ hi ⟨j, v⟩ hj p _ hiLo hiHi hri hjLo hjHi hrj => ?_
    obtain rfl : u = v := markerGapBox_vertex_unique hD hri hrj hiLo hiHi hjLo hjHi
    exact Sigma.ext (hunique i (Finset.mem_sigma.mp hi).1 j (Finset.mem_sigma.mp hj).1 u
      (Finset.mem_sigma.mp hi).2 (Finset.mem_sigma.mp hj).2
      ((Finset.mem_filter.mp (Finset.mem_filter.mp hri).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp hrj).1).2)) HEq.rfl
  have hquot : (∑ i ∈ I, markerPieceTouchedCount X G D d (K i) (E i) / k) ≤ G.card / k :=
    (Nat.sum_div_le_sum_div I _ k).trans (Nat.div_le_div_right hW)
  refine (Finset.sum_le_sum fun i hi => card_coarseMarkerPiece_le hG π havoid hk (hE i hi)
      (rule i) (hregion i hi) (hlabel i hi) (hsame i hi) (hcross i hi)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Nat.nsmul_eq_mul]
  gcongr
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.Foundations.Data.Finset.FiberImage
section
namespace Cslib.ForMathlib.Finset
open _root_.Finset
theorem sum_card_image_filter_eq_card_image_prod {α β γ : Type*}
    [DecidableEq β] [DecidableEq γ] (S : Finset α) (f : α → β) (g : α → γ) :
    (∑ b ∈ S.image f, ((S.filter fun x => f x = b).image g).card) =
      (S.image fun x => (f x, g x)).card := by
  classical
  let P := S.image fun x => (f x, g x)
  have hproj : P.image Prod.fst = S.image f := by
    simp only [P, image_image, Function.comp_def]
  have hfibre (b : β) : ((S.filter fun x => f x = b).image g).card =
      (P.filter fun p => p.1 = b).card := by
    have himg : (P.filter fun p => p.1 = b).image Prod.snd =
        (S.filter fun x => f x = b).image g := by
      rw [filter_image, image_image]
      rfl
    rw [← himg]
    exact card_image_of_injOn fun _ hp _ hq h =>
      Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h
  calc
    _ = ∑ b ∈ P.image Prod.fst, (P.filter fun p => p.1 = b).card := by
      rw [hproj]
      exact sum_congr rfl fun b _ => hfibre b
    _ = P.card := (card_eq_sum_card_image Prod.fst P).symm
end Cslib.ForMathlib.Finset
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotShortRays
section
namespace Cslib.DataStructure.SplayTree.Geometry
open Cslib.PermutationPattern
open Cslib.ForMathlib.Finset (sum_card_image_filter_eq_card_image_prod)
def occupiedParentSourceRepresentatives {n : ℕ} (X : List (Fin n)) (G : History n)
    (D d : ℕ) (E : Finset (Point n)) : Finset (Point n) :=
  E.filter fun p => sourceCell G (D * d) p ∈ uniformOccupied X (D * d)
private theorem occupiedParentSource_fibres_unique {n : ℕ} {X : List (Fin n)} {G : History n}
    {D d : ℕ} {E : Finset (Point n)} {i j : ℕ × ℕ} {v : ℕ × ℕ}
    (hvi : v ∈ (representativesInSourceCell G (D * d) E i).image (sourceVertex X D G))
    (hvj : v ∈ (representativesInSourceCell G (D * d) E j).image (sourceVertex X D G))
    (hkey : i.1 = j.1) : i = j := by
  obtain ⟨p, hp, hpv⟩ := Finset.mem_image.mp hvi
  obtain ⟨q, hq, hqv⟩ := Finset.mem_image.mp hvj
  have hvertexTime : ∀ (u : ℕ × ℕ) (r : Point n),
      r ∈ representativesInSourceCell G (D * d) E u → (sourceVertex X D G r).1 / d = u.2 := by
    intro u r hr
    change sourceBand G D r / d = _
    rw [← sourceBand_mul]
    exact congrArg Prod.snd (Finset.mem_filter.mp hr).2
  have htime := (hvertexTime i p hp).symm.trans
    ((congrArg (fun t => t.1 / d) (hpv.trans hqv.symm)).trans (hvertexTime j q hq))
  exact Prod.ext hkey htime
theorem card_occupiedParentSourceRepresentatives_le {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} [NeZero d] (hk : 0 < k) (hfactor : d ≤ X.length ⌈/⌉ D)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) :
    (occupiedParentSourceRepresentatives X G D d E).card ≤ markerPieceConstant s *
      (3 * permutationLinearConstant s * (X.length ⌈/⌉ D) + G.card / k +
        2 * permutationLinearConstant s * (X.length ⌈/⌉ D) *
          (k * k * Multiscale.logFactor (s * 7 - 1) d)) := by
  classical
  let I := uniformOccupied X (D * d)
  let Fibre := representativesInSourceCell G (D * d) E
  have hsum := sum_card_coarseMarkerPieces_le hG π havoid hE.width_pos hk
    I Prod.fst Fibre (fun _ => .target) (fun _ _ => hE.mono (Finset.filter_subset _ _))
    (fun _ _ _ hp => congrArg Prod.fst (Finset.mem_filter.mp hp).2)
    (fun _ _ _ hp => congrArg Prod.fst (Finset.mem_filter.mp hp).2)
    (fun _ _ h => MarkerLabelRule.noConfusion h)
    (fun _ _ h => MarkerLabelRule.noConfusion h)
    (fun _ _ _ _ _ => occupiedParentSource_fibres_unique)
  have hcard :
      (∑ i ∈ I, (Fibre i).card) = (occupiedParentSourceRepresentatives X G D d E).card :=
    Finset.sum_card_fiberwise_eq_card_filter E I (sourceCell G (D * d))
  rw [hcard] at hsum
  have hR := (sum_card_child_vertices_in_occupied_parent_cells_le_of_avoids G E havoid
    hE.width_pos (by simpa only [hlen, max_self] using hfactor)).trans_eq
    (congrArg (fun m => 3 * permutationLinearConstant s * (m ⌈/⌉ D))
      (show max n X.length = X.length by rw [hlen, max_self]))
  have hO := card_uniformOccupied_le (Nat.mul_pos hE.width_pos (NeZero.pos d)) havoid
  rw [hlen, max_self, congrArg (· ⌈/⌉ (D * d)) hlen.symm] at hO
  have hB := Nat.mul_ceilDiv_mul_le_two_mul_ceilDiv hE.width_pos (NeZero.pos d) hfactor
  let B := X.length ⌈/⌉ D
  let C := permutationLinearConstant s
  let L := Multiscale.logFactor (s * 7 - 1) d
  have hI : I.card * d ≤ 2 * C * B := calc
    _ ≤ (C * (X.length ⌈/⌉ (D * d))) * d := Nat.mul_le_mul_right _ hO
    _ = C * (d * (X.length ⌈/⌉ (D * d))) := by ring
    _ ≤ C * (2 * B) := Nat.mul_le_mul_left _ hB
    _ = _ := by ring
  refine hsum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_right hR _) ?_))
  calc
    I.card * (k * k * d * L) = (I.card * d) * (k * k * L) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hI
def lateEmptyParentRepresentatives {n : ℕ} (X : List (Fin n)) (G : History n)
    (D d : ℕ) (E : Finset (Point n)) : Finset (Point n) :=
  E.filter fun p => sourceCell G (D * d) p ∉ uniformOccupied X (D * d) ∧
    sourceBand G (D * d) p < uniformTimeBand (D * d) p.2
def earlyEmptyParentRepresentatives {n : ℕ} (X : List (Fin n)) (G : History n)
    (D d : ℕ) (E : Finset (Point n)) : Finset (Point n) :=
  E.filter fun p => sourceCell G (D * d) p ∉ uniformOccupied X (D * d) ∧
    uniformTimeBand (D * d) p.2 = sourceBand G (D * d) p
private theorem card_le_add_add_of_subset_union {α : Type*} [DecidableEq α]
    {E A B C : Finset α} (hsub : E ⊆ (A ∪ B) ∪ C) :
    E.card ≤ A.card + B.card + C.card :=
  (Finset.card_le_card hsub).trans
    ((Finset.card_union_le (A ∪ B) C).trans (Nat.add_le_add_right (Finset.card_union_le A B) _))
theorem card_earlyEmptyParentRepresentatives_le {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X))
    {D d : ℕ} [NeZero d] (hfactor : d ≤ X.length ⌈/⌉ D)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) :
    (earlyEmptyParentRepresentatives X G D d E).card ≤
      2 * (1 + permutationLinearConstant s) * (X.length ⌈/⌉ D) := by
  simpa only [earlyEmptyParentRepresentatives, hlen, max_self] using
    card_representatives_in_parent_source_time_le_of_avoids (π := π)
      (hE.mono (Finset.filter_subset _ _)) havoid (by simpa only [hlen, max_self] using hfactor)
      (fun _ hp => (Finset.mem_filter.mp hp).2.1)
      (fun _ hp => (Finset.mem_filter.mp hp).2.2)
theorem card_le_occupied_add_early_add_late {n : ℕ}
    (X : List (Fin n)) (G : History n) (D d : ℕ)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) :
    E.card ≤ (occupiedParentSourceRepresentatives X G D d E).card +
      (earlyEmptyParentRepresentatives X G D d E).card +
      (lateEmptyParentRepresentatives X G D d E).card := by
  classical
  refine card_le_add_add_of_subset_union fun p hp => ?_
  by_cases ho : sourceCell G (D * d) p ∈ uniformOccupied X (D * d)
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, ho⟩))
  · have hpos := (strictlyVisible_strictRecord (hE.subset_strictlyVisible hp)).2.1
    have hle : sourceBand G (D * d) p ≤ uniformTimeBand (D * d) p.2 :=
      uniformTimeBand_monotone _ (colHeightBelow_mem_of_pos hpos).2.le
    rcases lt_or_eq_of_le hle with hl | he
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, ho, hl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hp, ho, he.symm⟩))
def childVertexParentKey {n : ℕ} (X : List (Fin n)) (G : History n)
    (D d : ℕ) (p : Point n) : (ℕ × ℕ) × ℕ :=
  (sourceVertex X D G p, uniformKeyBand (D * d) p.1)
private theorem eq_of_long_rays_same_childVertexParentKey {n D d : ℕ} {X : List (Fin n)}
    {G : History n} {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E)
    {p q : Point n} (hp : p ∈ E) (hq : q ∈ E)
    (hlongp : uniformKeyBand (D * d) (accessColAt X p) ≠ uniformKeyBand (D * d) p.1)
    (hlongq : uniformKeyBand (D * d) (accessColAt X q) ≠ uniformKeyBand (D * d) q.1)
    (hlabel : childVertexParentKey X G D d p = childVertexParentKey X G D d q) : p = q := by
  by_contra hne
  let band := @uniformKeyBand n (D * d)
  have hmono : Monotone band := uniformKeyBand_monotone _
  have hb : band p.1 = band q.1 := congrArg Prod.snd hlabel
  have hpr : band (accessColAt X p) < band p.1 :=
    lt_of_le_of_ne (hmono (hE.rightward p hp).le) hlongp
  have hqr : band (accessColAt X q) < band q.1 :=
    lt_of_le_of_ne (hmono (hE.rightward q hq).le) hlongq
  rcases hE.rays_disjoint p hp q hq hne (congrArg Prod.fst hlabel) with h | h
  · exact (not_le_of_gt hqr) (hb ▸ hmono h)
  · exact (not_le_of_gt hpr) (hb.symm ▸ hmono h)
private theorem card_long_parent_rays_le {n D d : ℕ} {X : List (Fin n)} {G : History n}
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) :
    (E.filter fun p => uniformKeyBand (D * d) (accessColAt X p) ≠
        uniformKeyBand (D * d) p.1).card ≤ (E.image (childVertexParentKey X G D d)).card := by
  apply Finset.card_le_card_of_injOn (childVertexParentKey X G D d)
  · intro p hp
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
  · intro p hp q hq heq
    obtain ⟨hpE, hpl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqE, hql⟩ := Finset.mem_filter.mp hq
    exact eq_of_long_rays_same_childVertexParentKey hE hpE hqE hpl hql heq
private theorem sum_card_child_vertices_in_parent_key_bands {n D d : ℕ}
    (X : List (Fin n)) (G : History n) (E : Finset (Point n)) :
    (∑ K ∈ E.image (fun p => uniformKeyBand (D * d) p.1),
      ((representativesInKeyBand (D * d) E K).image (sourceVertex X D G)).card) =
      (E.image (childVertexParentKey X G D d)).card := by
  unfold representativesInKeyBand
  rw [sum_card_image_filter_eq_card_image_prod E
    (fun p => uniformKeyBand (D * d) p.1) (sourceVertex X D G)]
  rw [← Finset.card_image_of_injective _ (@Prod.swap_injective ℕ (ℕ × ℕ))]
  rw [Finset.image_image]
  rfl
private theorem sum_card_child_vertices_in_parent_key_bands_le {n D d : ℕ}
    (X : List (Fin n)) (G : History n) {E F : Finset (Point n)} (hF : F ⊆ E) :
    (∑ K ∈ E.image (fun p => uniformKeyBand (D * d) p.1),
      ((representativesInKeyBand (D * d) F K).image (sourceVertex X D G)).card) ≤
      (E.image (childVertexParentKey X G D d)).card := by
  rw [← sum_card_child_vertices_in_parent_key_bands X G E]
  exact Finset.sum_le_sum fun _ _ =>
    Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset_filter _ hF))
private def shortRepresentativeRays {n : ℕ} (X : List (Fin n)) (D d : ℕ)
    (E : Finset (Point n)) (sameChild : Bool) : Finset (Point n) :=
  E.filter fun p =>
    uniformKeyBand (D * d) (accessColAt X p) = uniformKeyBand (D * d) p.1 ∧
    decide (uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1) = sameChild
private theorem shortRepresentativeRays_sum_eq {n : ℕ} (X : List (Fin n)) (D d : ℕ)
    (E : Finset (Point n)) (sameChild : Bool) :
    let F := shortRepresentativeRays X D d E sameChild
    let I := E.image (fun p => uniformKeyBand (D * d) p.1)
    (∑ i ∈ I, (representativesInKeyBand (D * d) F i).card) = F.card := by
  intro F I
  have hF : F ⊆ E := Finset.filter_subset _ _
  calc
    _ = (F.filter fun p => uniformKeyBand (D * d) p.1 ∈ I).card :=
      Finset.sum_card_fiberwise_eq_card_filter F I fun p => uniformKeyBand (D * d) p.1
    _ = F.card := by
      rw [Finset.filter_eq_self.mpr]
      exact fun p hp => Finset.mem_image_of_mem _ (hF hp)
private theorem shortRepresentativeRays_raw_props {n D d : ℕ} {X : List (Fin n)} {G : History n}
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) (sameChild : Bool) :
    let F := shortRepresentativeRays X D d E sameChild
    let I := E.image (fun p => uniformKeyBand (D * d) p.1)
    let Fibre := representativesInKeyBand (D * d) F
    let rule := if sameChild then MarkerLabelRule.rawSame else MarkerLabelRule.rawCross
    (∀ i ∈ I, ∀ p ∈ Fibre i, uniformKeyBand (D * d) (markerLabelKey X rule p) = i) ∧
    (∀ i ∈ I, rule = .rawSame → ∀ p ∈ Fibre i,
      uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1) ∧
    (∀ i ∈ I, rule = .rawCross → ∀ p ∈ Fibre i,
      uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1) := by
  intro F I Fibre rule
  have hF : F ⊆ E := Finset.filter_subset _ _
  have hS : ∀ i, Fibre i ⊆ F := fun _ => Finset.filter_subset _ _
  refine ⟨fun i _ p hp => ?_, fun i _ hr p hp => ?_, fun i _ hr p hp => ?_⟩
  · have hraw := ((Finset.mem_filter.mp (hS i hp)).2.1).trans (Finset.mem_filter.mp hp).2
    cases sameChild <;> exact hraw
  · have heq := (Finset.mem_filter.mp (hS i hp)).2.2
    cases sameChild
    · exact MarkerLabelRule.noConfusion hr
    · exact of_decide_eq_true heq
  · have heq := (Finset.mem_filter.mp (hS i hp)).2.2
    cases sameChild
    · exact lt_of_le_of_ne (uniformKeyBand_monotone D (hE.rightward _ (hF (hS i hp))).le)
        (of_decide_eq_false heq)
    · exact MarkerLabelRule.noConfusion hr
private theorem card_shortRepresentativeRays_le {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} [NeZero d] (hk : 0 < k) (hfactor : d ≤ X.length ⌈/⌉ D)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E)
    (sameChild : Bool) :
    (shortRepresentativeRays X D d E sameChild).card ≤ markerPieceConstant s *
      ((E.image (childVertexParentKey X G D d)).card + G.card / k +
        2 * (X.length ⌈/⌉ D) * (k * k * Multiscale.logFactor (s * 7 - 1) d)) := by
  classical
  let F := shortRepresentativeRays X D d E sameChild
  let I := E.image (fun p => uniformKeyBand (D * d) p.1)
  let Fibre := representativesInKeyBand (D * d) F
  let rule := if sameChild then MarkerLabelRule.rawSame else MarkerLabelRule.rawCross
  have hF : F ⊆ E := Finset.filter_subset _ _
  have hS : ∀ i, Fibre i ⊆ F := fun _ => Finset.filter_subset _ _
  have hprops := shortRepresentativeRays_raw_props (d := d) hE sameChild
  have h := sum_card_coarseMarkerPieces_le hG π havoid hE.width_pos hk I id Fibre
    (fun _ => rule) (fun i _ => hE.mono ((hS i).trans hF))
    (fun _ _ _ hp => (Finset.mem_filter.mp hp).2) hprops.1 hprops.2.1 hprops.2.2
    fun _ _ _ _ _ _ _ heq => heq
  rw [shortRepresentativeRays_sum_eq X D d E sameChild] at h
  have hR := sum_card_child_vertices_in_parent_key_bands_le (D := D) (d := d) X G hF
  have hI : d * I.card ≤ 2 * (X.length ⌈/⌉ D) :=
    (mul_card_image_parent_keyBand_le hE.width_pos (hlen ▸ hfactor) E).trans (by rw [hlen])
  refine h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add_right hR _) ?_))
  calc
    I.card * (k * k * d * Multiscale.logFactor (s * 7 - 1) d) =
        (d * I.card) * (k * k * Multiscale.logFactor (s * 7 - 1) d) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hI
private theorem card_representatives_le_long_add_short {n : ℕ} (X : List (Fin n)) (D d : ℕ)
    (E : Finset (Point n)) :
    E.card ≤ (E.filter fun p => uniformKeyBand (D * d) (accessColAt X p) ≠
      uniformKeyBand (D * d) p.1).card +
      (shortRepresentativeRays X D d E true).card +
      (shortRepresentativeRays X D d E false).card := by
  classical
  refine card_le_add_add_of_subset_union fun p hp => ?_
  by_cases hparent : uniformKeyBand (D * d) (accessColAt X p) = uniformKeyBand (D * d) p.1
  · by_cases hchild : uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hp, hparent, decide_eq_true hchild⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hparent, decide_eq_false hchild⟩)
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hparent⟩))
theorem card_representatives_le_pair_count {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} [NeZero d] (hk : 0 < k) (hfactor : d ≤ X.length ⌈/⌉ D)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) :
    E.card ≤ (E.image (childVertexParentKey X G D d)).card + 2 * markerPieceConstant s *
      ((E.image (childVertexParentKey X G D d)).card + G.card / k +
        2 * (X.length ⌈/⌉ D) * (k * k * Multiscale.logFactor (s * 7 - 1) d)) := by
  have hlong := card_long_parent_rays_le (d := d) hE
  have htrue := card_shortRepresentativeRays_le hG hlen π havoid hk hfactor hE true
  have hfalse := card_shortRepresentativeRays_le hG hlen π havoid hk hfactor hE false
  have hb := (card_representatives_le_long_add_short X D d E).trans
    (Nat.add_le_add (Nat.add_le_add hlong htrue) hfalse)
  exact hb.trans_eq (by ring)
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotGridStep
section
namespace Cslib.DataStructure.SplayTree.Geometry
open Cslib.PermutationPattern
def gridStepConstant (s : ℕ) : ℕ :=
  (1 + 2 * markerPieceConstant s) * (5 + 16 * (1 + permutationLinearConstant s)) +
    7 * markerPieceConstant s * permutationLinearConstant s +
    7 * markerPieceConstant s + 2 * (1 + permutationLinearConstant s)
private theorem combine_grid_step_bounds
    (C P : ℝ) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (e e' occ early late M N b d k L : ℝ)
    (hN : 0 ≤ N) (hE' : 0 ≤ e') (hb : 0 ≤ b) (hd : 0 ≤ d) (hk : 0 < k) (hL : 0 ≤ L)
    (hbig : 1 ≤ k * k * L)
    (hsplit : e ≤ occ + early + late)
    (hocc : occ ≤ C * (3 * P * b + N / k + 2 * P * b * (k * k * L)))
    (hearly : early ≤ 2 * (1 + P) * b)
    (hlate : late ≤ M + 2 * C * (M + N / k + 2 * b * (k * k * L)))
    (hM : M ≤ k * e' + 4 * (N / k) + (16 * (1 + P)) * (b * d / k)) :
    e ≤ ((1 + 2 * C) * (5 + 16 * (1 + P)) + 7 * C * P + 7 * C + 2 * (1 + P)) *
      (k * e' + N / k + b * k ^ 2 * L + b * d / k) := by
  let U := k * e' + N / k + b * k ^ 2 * L + b * d / k
  have h1 : 0 ≤ k * e' := by positivity
  have h2 : 0 ≤ N / k := by positivity
  have h3 : 0 ≤ b * k ^ 2 * L := by positivity
  have h4 : 0 ≤ b * d / k := by positivity
  have hbu : b ≤ U := by nlinarith
  have hm : M ≤ (5 + 16 * (1 + P)) * U := by nlinarith
  have hAo : occ ≤ (5 * C * P + C) * U := by
    have hCP : 0 ≤ C * P := by positivity
    nlinarith [mul_nonneg hCP (sub_nonneg.mpr hbu),
      mul_nonneg hCP (sub_nonneg.mpr (show b * k ^ 2 * L ≤ U by linarith))]
  nlinarith [mul_nonneg (mul_nonneg hC hP) (hb.trans hbu)]
private theorem exists_thin_lateEmpty_bound {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} [NeZero d] (hk : 0 < k) (hfactor : d ≤ X.length ⌈/⌉ D)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) :
    ∃ E' ⊆ E, IsCoarseRightwardFamily X (D * d) G E' ∧
      (((lateEmptyParentRepresentatives X G D d E).image
          (childVertexParentKey X G D d)).card : ℝ) ≤
        k * E'.card + 4 * ((G.card : ℝ) / k) +
          (16 * (1 + (permutationLinearConstant s : ℝ))) *
            (((X.length ⌈/⌉ D : ℕ) : ℝ) * d / k) := by
  have hd : 0 < d := NeZero.pos d
  let L := lateEmptyParentRepresentatives X G D d E
  have hLsub : L ⊆ E := Finset.filter_subset _ _
  let label := childVertexParentKey X G D d
  obtain ⟨F, hFL', hFinj, hFimg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (↑L : Set (Point n)) (L.image label) fun _ hb => Finset.mem_image.mp hb
  have hFL : F ⊆ L := fun _ hp => hFL' hp
  have hF := (hE.mono hLsub).mono hFL
  obtain ⟨E', hE'F, hE', hpair⟩ := exists_coarseParentFamily_card_bound hG hF
    { source_empty := fun _ hp => (Finset.mem_filter.mp (hFL hp)).2.1
      receipt_after := fun _ hp => (Finset.mem_filter.mp (hFL hp)).2.2
      key_band_inj := fun _ hp _ hq hv hb => hFinj hp hq (Prod.ext hv hb) } k
  refine ⟨E', hE'F.trans (hFL.trans hLsub), hE', ?_⟩
  let B := X.length ⌈/⌉ D
  let P := permutationLinearConstant s
  have hO : (uniformOccupied X (D * d)).card ≤ P * (X.length ⌈/⌉ (D * d)) := by
    simpa only [hlen, max_self] using
      card_uniformOccupied_le (D := D * d) (Nat.mul_pos hE.width_pos hd) havoid
  have hV : (F.image (sourceVertex X (D * d) G)).card ≤ (1 + P) * (X.length ⌈/⌉ (D * d)) := by
    have hW := Nat.mul_pos hE.width_pos hd
    have := (card_image_sourceVertex_le hF.subset_strictlyVisible hW).trans (by gcongr)
    linarith
  have hB := Nat.mul_ceilDiv_mul_le_two_mul_ceilDiv (m := X.length) hE.width_pos hd hfactor
  have hboundary :
      2 * ((F.image (sourceVertex X (D * d) G)).card * (d * d)) ≤ 4 * (1 + P) * B * d := by
    have := Nat.mul_le_mul_right (d * d) hV
    have := Nat.mul_le_mul_left ((1 + P) * d) hB
    nlinarith
  have hpairN : k * (L.image label).card ≤ k * k * E'.card + 4 * (G.card + 4 * (1 + P) * B * d) :=
    ((Finset.card_image_of_injOn hFinj).symm.trans (congrArg Finset.card hFimg)) ▸
      hpair.trans (by gcongr)
  have hreal : (k : ℝ) * ((L.image label).card : ℝ) ≤ (k : ℝ) * k * E'.card +
      4 * ((G.card : ℝ) + 4 * (1 + (P : ℝ)) * (B : ℝ) * d) := by exact_mod_cast hpairN
  rw [← le_div_iff₀' (by positivity : (0 : ℝ) < k)] at hreal
  refine hreal.trans_eq ?_
  field_simp
  ring
theorem rightwardGridStep_of_avoidsPermutation {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X)) :
    RightwardGridStep X G (gridStepConstant s) (s * 7 - 1) := by
  classical
  intro D d k _ hd hfactor hk E hE
  have : NeZero d := ⟨by omega⟩
  have hk0 : 0 < k := by omega
  obtain ⟨E', hE'sub, hE', hM⟩ := exists_thin_lateEmpty_bound hG hlen π havoid hk0 hfactor hE
  refine ⟨E', hE'sub, hE', ?_⟩
  let L := lateEmptyParentRepresentatives X G D d E
  let B := X.length ⌈/⌉ D
  let P := permutationLinearConstant s
  let C := markerPieceConstant s
  let N := G.card
  let M := (L.image (childVertexParentKey X G D d)).card
  let J := Multiscale.logFactor (s * 7 - 1) d
  have hdiv : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N k)
  have hoccR : ((occupiedParentSourceRepresentatives X G D d E).card : ℝ) ≤
      C * (3 * P * B + (N : ℝ) / k + 2 * P * B * (k * k * J)) :=
    (by exact_mod_cast card_occupiedParentSourceRepresentatives_le hG hlen π havoid hk0 hfactor hE :
      ((occupiedParentSourceRepresentatives X G D d E).card : ℝ) ≤
        C * (3 * P * B + ((N / k : ℕ) : ℝ) + 2 * P * B * (k * k * J))).trans (by gcongr)
  have hlateR : (L.card : ℝ) ≤ (M : ℝ) + 2 * C * (M + (N : ℝ) / k + 2 * B * (k * k * J)) :=
    (by
      exact_mod_cast card_representatives_le_pair_count hG hlen π havoid hk0 hfactor
        (hE.mono (Finset.filter_subset _ _)) :
      (L.card : ℝ) ≤ M + 2 * C * (M + ((N / k : ℕ) : ℝ) + 2 * B * (k * k * J))).trans (by gcongr)
  have hbig : (1 : ℝ) ≤ (k : ℝ) * k * J := by
    have : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast (by nlinarith : 1 ≤ k * k * J)
  simpa only [gridStepConstant, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    combine_grid_step_bounds (C : ℝ) (P : ℝ) (by positivity) (by positivity)
      (E.card : ℝ) (E'.card : ℝ) ((occupiedParentSourceRepresentatives X G D d E).card : ℝ)
      ((earlyEmptyParentRepresentatives X G D d E).card : ℝ) (L.card : ℝ) (M : ℝ) (N : ℝ)
      (B : ℝ) (d : ℝ) (k : ℝ) (J : ℝ) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) hbig
      (by exact_mod_cast card_le_occupied_add_early_add_late X G D d hE) hoccR
      (by exact_mod_cast card_earlyEmptyParentRepresentatives_le hlen π havoid hfactor hE) hlateR hM
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.PatternLinear
section
namespace Cslib.DataStructure.SplayTree.Geometry
open Cslib.PermutationPattern
theorem containsPermutation_initialGrid_iff {s n : ℕ} (π : Equiv.Perm (Fin s))
    (X : List (Fin n)) :
    ContainsPermutation π (initialGrid X) ↔ ContainsListPattern π X := by
  constructor
  · rintro ⟨r, c, hr, hc, hmem⟩
    refine ⟨fun i => (r i - 1).toNat, c, fun i j hij => ?_, hc, fun i => ?_⟩
    · obtain ⟨_, _, ha⟩ := mem_initialGrid_iff.mp (hmem i)
      obtain ⟨_, _, hb⟩ := mem_initialGrid_iff.mp (hmem j)
      have := hr hij
      have := congrArg Prod.snd ha
      have := congrArg Prod.snd hb
      dsimp only
      omega
    · obtain ⟨idx, hidx, he⟩ := mem_initialGrid_iff.mp (hmem i)
      have := congrArg Prod.snd he
      simpa only [show (r i - 1).toNat = idx by omega, List.getElem?_eq_getElem hidx] using
        congrArg some (congrArg Prod.fst he : c (π i) = X[idx]'hidx).symm
  · rintro ⟨time, key, htime, hkey, hmem⟩
    refine ⟨fun i => ((time i + 1 : ℕ) : ℤ), key,
      fun i j hij => Int.ofNat_lt.mpr (Nat.succ_lt_succ (htime hij)), hkey, fun i => ?_⟩
    obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp (hmem i)
    exact mem_initialGrid_iff.mpr ⟨time i, hi, Prod.ext hval.symm rfl⟩
theorem avoidsPermutation_initialGrid_iff {s n : ℕ} (π : Equiv.Perm (Fin s)) (X : List (Fin n)) :
    AvoidsPermutation π (initialGrid X) ↔ AvoidsListPattern π X :=
  (containsPermutation_initialGrid_iff π X).not
theorem exists_card_le_mul_length_of_mul_profile_budget_of_length_eq (s B : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ) (X : List (Fin n)) (G : History n),
      X.length = n → WeaklyVisible X G → AvoidsPermutation π (initialGrid X) →
      G.card ≤ B * (X.length + twoDirectionProfile X 1 G) →
      G.card ≤ C * X.length :=
  exists_card_le_mul_length_of_rightward_grid_step s B (gridStepConstant s) (s * 7 - 1)
    fun _ hlen hweak havoid => rightwardGridStep_of_avoidsPermutation hweak hlen _ havoid
theorem weaklyVisible_linear (s b : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ) (X : List (Fin n)) (G : History n),
      X.length = n → AvoidsPermutation π (initialGrid X) → WeaklyVisible X G →
      G.card ≤ b * (X.length + (strictlyVisible X G).card) → G.card ≤ C * n := by
  obtain ⟨C, hC⟩ :=
    exists_card_le_mul_length_of_mul_profile_budget_of_length_eq s (2 * b + 1)
  refine ⟨C, fun π n X G hlen havoid hv hG => ?_⟩
  have hu := card_representatives_le_length_add_twoDirectionProfile_one X G
  have h1 := hG.trans
    (Nat.mul_le_mul_left b (show _ ≤ 2 * (X.length + twoDirectionProfile X 1 G) by omega))
  rw [← Nat.mul_assoc, Nat.mul_comm b 2] at h1
  simpa only [hlen] using
    hC π n X G hlen hv havoid (h1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
private theorem prior_mem_accumulatedHistoryFrom {n : ℕ}
    {P : History n} {h : HeightState n} {t : ℕ} {X : List (Fin n)} {p : Point n}
    (hp : p ∈ accumulatedHistoryFrom P h t X) (hlt : p.2 < (t : ℤ)) : p ∈ P :=
  ((mem_historyFromTrace P t (runFrom h t X).trace p).mp hp).resolve_right
    fun ⟨_, _, _, hrow⟩ => by omega
private theorem greedy_previous_date_le_of_record {n : ℕ}
    {P : History n} {h : HeightState n} {t : ℕ} {a x z : Fin n} {X : List (Fin n)}
    (rep : Represents P h) (below : HistoryBelow P t) (hrecord : recordVisible h a x)
    (hz : keyBetween a x z) (hzx : z ≠ x) :
    let G := (accumulatedHistoryFrom P h t (a :: X)).filter fun p => 0 < p.2
    colHeightBelow G z (t : ℤ) ≤ colHeightBelow G x (t : ℤ) ∧
      (0 < colHeightBelow G x (t : ℤ) →
        colHeightBelow G z (t : ℤ) < colHeightBelow G x (t : ℤ)) := by
  let G := (accumulatedHistoryFrom P h t (a :: X)).filter fun p => 0 < p.2
  obtain ⟨u, huP, hu⟩ := rep.2 x hrecord.2.1
  have hcol {y : Fin n} {r : ℤ} (hr : r ∈ colRowsBelow G y (t : ℤ)) : (y, r) ∈ P :=
    prior_mem_accumulatedHistoryFrom (Finset.mem_filter.mp (mem_colRowsBelow.mp hr).1).1
      (mem_colRowsBelow.mp hr).2
  have hxdate : colHeightBelow G x (t : ℤ) = max 0 u := le_antisymm
    ((Finset.fold_max_le _).mpr ⟨le_max_left _ _, fun r hr =>
      (WithBot.coe_le_coe.mp (hu ▸ rep.1 (x, r) (hcol hr))).trans (le_max_right _ _)⟩)
    (max_le (colHeightBelow_nonneg _ _ _) (if hup : 0 < u then
      le_colHeightBelow_of_mem
        (Finset.mem_filter.mpr ⟨subset_accumulatedHistoryFrom P h t (a :: X) huP, hup⟩)
        (below _ huP)
      else (le_of_not_gt hup).trans (colHeightBelow_nonneg _ _ _)))
  have hzprev : ∀ r ∈ colRowsBelow G z (t : ℤ), r < u := fun r hr =>
    WithBot.coe_lt_coe.mp (hu ▸ (rep.1 (z, r) (hcol hr)).trans_lt (hrecord.2.2 z hz hzx))
  dsimp only
  rw [hxdate, colHeightBelow]
  refine ⟨(Finset.fold_max_le _).mpr
      ⟨le_max_left _ _, fun r hr => (hzprev r hr).le.trans (le_max_right _ _)⟩,
    fun hpos => ?_⟩
  rw [max_eq_right (by omega)] at hpos ⊢
  exact (Finset.fold_max_lt _).mpr ⟨hpos, hzprev⟩
private theorem greedy_previous_date_le_of_mem_accumulatedHistoryFrom {n : ℕ}
    {P : History n} {h : HeightState n} {t : ℕ} {X : List (Fin n)}
    {k : ℕ} {x z : Fin n} (rep : Represents P h) (below : HistoryBelow P t)
    (hk : k < X.length) (hx : (x, ((t + k : ℕ) : ℤ)) ∈ accumulatedHistoryFrom P h t X)
    (hne : x ≠ X[k]) (hz : keyBetween X[k] x z) (hzx : z ≠ x) :
    let G := (accumulatedHistoryFrom P h t X).filter fun p => 0 < p.2
    colHeightBelow G z ((t + k : ℕ) : ℤ) ≤ colHeightBelow G x ((t + k : ℕ) : ℤ) ∧
      (0 < colHeightBelow G x ((t + k : ℕ) : ℤ) →
        colHeightBelow G z ((t + k : ℕ) : ℤ) < colHeightBelow G x ((t + k : ℕ) : ℤ)) := by
  induction X generalizing P h t k with
  | nil => simp at hk
  | cons a X ih =>
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero] at hx hne hz ⊢
      have ht := (mem_addRow.mp (prior_mem_accumulatedHistoryFrom
        (accumulatedHistoryFrom_cons .. ▸ hx) (by omega))).resolve_left fun hxP =>
        lt_irrefl _ (below _ hxP)
      exact greedy_previous_date_le_of_record rep below
        ((mem_touchSet.mp ht.1).resolve_left hne) hz hzx
    | succ k =>
      rw [accumulatedHistoryFrom_cons, show t + k.succ = t + 1 + k by omega] at hx ⊢
      exact ih (rep.addRow_updateHeights (rep.freshAt below))
        (addRow_historyBelow_succ below) (Nat.lt_of_succ_lt_succ hk) hx hne hz
theorem exists_positiveRowCostFrom_le_mul_length_of_avoidsPermutation (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) (n : ℕ) (initial : History n) (heights : HeightState n),
      Represents initial heights → HistoryBelow initial 1 → ∀ (X : List (Fin n)),
      X.length = n → AvoidsPermutation π (initialGrid X) →
        positiveRowCostFrom heights X ≤ C * X.length := by
  obtain ⟨C, hC⟩ := exists_card_le_mul_length_of_mul_profile_budget_of_length_eq s 3
  refine ⟨C, fun π n initial heights rep below X hlen havoid => ?_⟩
  let G := (accumulatedHistoryFrom initial heights 1 X).filter fun p => 0 < p.2
  have hrec {p : Point n} (hp : p ∈ G) :
      ∃ (k : ℕ) (hk : k < X.length), p.2 = ((k + 1 : ℕ) : ℤ) ∧
        (p.1 ≠ X[k]'hk → WeakPreviousRecord G (X[k]'hk) p.1 p.2 ∧
          (0 < colHeightBelow G p.1 p.2 → StrictPreviousRecord G (X[k]'hk) p.1 p.2)) := by
    obtain ⟨hmem, hpos⟩ := Finset.mem_filter.mp hp
    have hlt := accumulatedHistoryFrom_historyBelow X below p hmem
    have hk : (p.2 - 1).toNat < X.length := by omega
    have hrow : p.2 = (((p.2 - 1).toNat + 1 : ℕ) : ℤ) := by omega
    refine ⟨(p.2 - 1).toNat, hk, hrow, fun hneq => ?_⟩
    have hdate {z : Fin n} (hz : keyBetween (X[(p.2 - 1).toNat]'hk) p.1 z) (hzx : z ≠ p.1) := by
      simpa only [G, Nat.add_comm 1 _, ← hrow] using
        greedy_previous_date_le_of_mem_accumulatedHistoryFrom (k := (p.2 - 1).toNat) rep below hk
          (by simpa only [Nat.add_comm 1 _, ← hrow] using hmem) hneq hz hzx
    exact ⟨fun z hz => if hzx : z = p.1 then hzx ▸ le_rfl else (hdate hz hzx).1,
      fun hposc => ⟨hneq, hposc, fun z hz hzx => (hdate hz hzx).2 hposc⟩⟩
  have hgrid : G.card ≤ 2 * X.length + (strictlyVisible X G).card :=
    card_grid_le_twice_length_add_representatives
      (fun p hp => (Finset.mem_filter.mp hp).2) hlen.ge fun p hp hp0 hpos => by
        obtain ⟨k, hk, hrow, hdom⟩ := hrec hp
        exact ⟨k, hk, hrow,
          (hdom fun h => hp0 (mem_initialGrid_iff.mpr ⟨k, hk, Prod.ext h hrow⟩)).2 hpos⟩
  have hweak : WeaklyVisible X G := fun _ hp => by
    obtain ⟨k, hk, hrow, hdom⟩ := hrec hp
    exact ⟨k, hk, hrow, fun h => (hdom h).1⟩
  have hrep := card_representatives_le_length_add_twoDirectionProfile_one X G
  simpa only [G, card_positive_accumulatedHistoryFrom_one (heights := heights) X below] using
    hC π n X G hlen hweak havoid (by omega)
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.DataStructure.SplayTree.StampedSplay
section
namespace Cslib.DataStructure.SplayTree.Stamped
open Cslib.DataStructure.SearchTree (inorder inorder_map mem_inorder_node elements Ordered
  mem_elements_node searchVisits)
variable {α β : Type*}
inductive Role where
  | root
  | leftArm
  | rightArm
  | leaf
  deriving Repr, DecidableEq
structure Entry (α : Type*) where
  key : α
  date : ℕ
  role : Role
  deriving Repr, DecidableEq
def Role.eligible : Role → Bool
  | .leaf => false
  | _ => true
def Entry.eligible (e : Entry α) : Bool := e.role.eligible
def Entry.stamp (now : ℕ) (role : Role) (e : Entry α) : Entry α :=
  ⟨e.key, now, role⟩
structure Frame (α : Type*) where
  dir : Bool
  entry : α
  other : BinaryTree α
  deriving Repr, DecidableEq
def Frame.fill (f : Frame α) (t : BinaryTree α) : BinaryTree α :=
  if f.dir then .node f.entry t f.other else .node f.entry f.other t
def plug (t : BinaryTree α) : List (Frame α) → BinaryTree α
  | [] => t
  | f :: fs => plug (f.fill t) fs
structure Spine (α : Type*) where
  focus : α
  left : BinaryTree α
  right : BinaryTree α
  frames : List (Frame α)
  deriving Repr, DecidableEq
def Spine.before (s : Spine α) : BinaryTree α :=
  plug (.node s.focus s.left s.right) s.frames
def Spine.path (s : Spine α) : List α :=
  s.focus :: s.frames.map Frame.entry
def locate [LT β] [DecidableLT β] (key : α → β) (x : β)
    (fs : List (Frame α)) : BinaryTree α → Option (Spine α)
  | .nil => none
  | .node a l r =>
      if x < key a then locate key x (⟨true, a, r⟩ :: fs) l
      else if key a < x then locate key x (⟨false, a, l⟩ :: fs) r
      else some ⟨a, l, r, fs⟩
theorem locate_before [LT β] [DecidableLT β] (key : α → β) (x : β)
    (fs : List (Frame α)) (t : BinaryTree α) {s : Spine α}
    (h : locate key x fs t = some s) : s.before = plug t fs := by
  induction t generalizing fs with
  | nil => simp [locate] at h
  | node a l r hl hr =>
      simp only [locate] at h
      split at h
      · exact hl _ h
      · split at h
        · exact hr _ h
        · cases h
          rfl
theorem locate_focus [LinearOrder β] (key : α → β) (x : β)
    (fs : List (Frame α)) (t : BinaryTree α) {s : Spine α}
    (h : locate key x fs t = some s) : key s.focus = x := by
  induction t generalizing fs with
  | nil => simp [locate] at h
  | node a l r hl hr =>
      simp only [locate] at h
      split at h
      · exact hl _ h
      · split at h
        · exact hr _ h
        · cases h
          exact le_antisymm (by simpa using ‹¬ x < key a›) (by simpa using ‹¬ key a < x›)
def rebuild (stamp : Role → α → α) (x : α) (l r : BinaryTree α) :
    List (Frame α) → BinaryTree α
  | [] => .node (stamp .root x) l r
  | [⟨true, p, a⟩] => .node (stamp .root x) l (.node (stamp .rightArm p) r a)
  | [⟨false, p, a⟩] => .node (stamp .root x) (.node (stamp .leftArm p) a l) r
  | ⟨true, p, a⟩ :: ⟨true, g, b⟩ :: fs =>
      rebuild stamp x l (.node (stamp .rightArm p) r (.node (stamp .leaf g) a b)) fs
  | ⟨false, p, a⟩ :: ⟨false, g, b⟩ :: fs =>
      rebuild stamp x (.node (stamp .leftArm p) (.node (stamp .leaf g) b a) l) r fs
  | ⟨true, p, a⟩ :: ⟨false, g, b⟩ :: fs =>
      rebuild stamp x (.node (stamp .leftArm g) b l) (.node (stamp .rightArm p) r a) fs
  | ⟨false, p, a⟩ :: ⟨true, g, b⟩ :: fs =>
      rebuild stamp x (.node (stamp .leftArm p) a l) (.node (stamp .rightArm g) r b) fs
def Spine.after (s : Spine α) : BinaryTree α :=
  rebuild (fun _ => id) s.focus s.left s.right s.frames
def Spine.stampedAfter (s : Spine (Entry α)) (now : ℕ) : BinaryTree (Entry α) :=
  rebuild (Entry.stamp now) s.focus s.left s.right s.frames
def zigzags : List (Frame α) → ℕ
  | p :: g :: fs => (p.dir != g.dir).toNat + zigzags fs
  | _ => 0
def Spine.zigzags (s : Spine α) : ℕ := Stamped.zigzags s.frames
def Frame.map (f : α → β) (a : Frame α) : Frame β :=
  ⟨a.dir, f a.entry, a.other.map f⟩
def Spine.map (f : α → β) (s : Spine α) : Spine β :=
  ⟨f s.focus, s.left.map f, s.right.map f, s.frames.map (Frame.map f)⟩
private theorem rebuild_map (stamp : Role → α → α) (f : α → β)
    (h : ∀ role x, f (stamp role x) = f x) (x : α) (l r : BinaryTree α)
    (fs : List (Frame α)) :
    (rebuild stamp x l r fs).map f =
      rebuild (fun _ => id) (f x) (l.map f) (r.map f) (fs.map (Frame.map f)) := by
  induction l, r, fs using rebuild.induct stamp <;>
    simp_all [rebuild, Frame.map, BinaryTree.map]
theorem Spine.erase_stampedAfter (s : Spine (Entry α)) (now : ℕ) :
    (s.stampedAfter now).map Entry.key = (s.map Entry.key).after :=
  rebuild_map (Entry.stamp now) Entry.key (fun _ _ => rfl) _ _ _ _
private theorem inorder_plug_congr (fs : List (Frame α)) {u v : BinaryTree α}
    (h : inorder u = inorder v) :
    inorder (plug u fs) = inorder (plug v fs) := by
  induction fs generalizing u v with
  | nil => exact h
  | cons f fs ih =>
      apply ih
      cases f with
      | mk dir a b => cases dir <;> simp [Frame.fill, h]
private theorem inorder_rebuild (x : α) (l r : BinaryTree α) (fs : List (Frame α)) :
    inorder (rebuild (fun _ => id) x l r fs) = inorder (plug (.node x l r) fs) := by
  induction l, r, fs using rebuild.induct (fun _ : Role => @id α) <;>
    simp only [rebuild, id_eq, plug, Frame.fill, Bool.false_eq_true, ite_false, ite_true] <;>
    first
    | simp
    | (rename_i ih; simp only [id_eq] at ih; rw [ih]; apply inorder_plug_congr; simp)
theorem Spine.inorder_after (s : Spine α) : inorder s.after = inorder s.before :=
  inorder_rebuild _ _ _ _
def Frame.toSplayFrame : Frame α → SplayTree.Frame α
  | ⟨true, key, other⟩ => .left key other
  | ⟨false, key, other⟩ => .right other key
private theorem rebuild_eq_splayUp_tree (x : α) (l r : BinaryTree α) (fs : List (Frame α)) :
    rebuild (fun _ => id) x l r fs =
      (SplayTree.splayUp x l r (fs.map Frame.toSplayFrame)).tree := by
  induction l, r, fs using rebuild.induct (fun _ : Role => @id α) <;>
    simp_all [rebuild, SplayTree.splayUp, Frame.toSplayFrame]
theorem Spine.after_eq_splayUp_tree (s : Spine α) :
    s.after = (SplayTree.splayUp s.focus s.left s.right (s.frames.map Frame.toSplayFrame)).tree :=
  rebuild_eq_splayUp_tree s.focus s.left s.right s.frames
theorem locate_map [LT β] [DecidableLT β] (key : α → β) (x : β) (t : BinaryTree α)
    (fs : List (Frame α)) :
    locate id x (fs.map (Frame.map key)) (t.map key) =
      (locate key x fs t).map (Spine.map key) := by
  induction t generalizing fs with
  | nil => rfl
  | node p l r hl hr =>
      simp only [BinaryTree.map, locate, id_eq]
      split
      · exact hl (⟨true, p, r⟩ :: fs)
      · split
        · exact hr (⟨false, p, l⟩ :: fs)
        · rfl
private theorem mem_child_of_ordered [LinearOrder β]
    {a : β} {l r : BinaryTree β} (ht : Ordered (BinaryTree.node a l r))
    {x : β} (hx : x ∈ elements (BinaryTree.node a l r)) :
    (x < a → x ∈ elements l) ∧ (a < x → x ∈ elements r) := by
  rcases mem_elements_node.mp hx with rfl | hxl | hxr
  · exact ⟨fun h => (lt_irrefl _ h).elim, fun h => (lt_irrefl _ h).elim⟩
  · exact ⟨fun _ => hxl, fun h => (lt_asymm h (ht.2.2.1 x hxl)).elim⟩
  · exact ⟨fun h => (lt_asymm h (ht.2.2.2 x hxr)).elim, fun _ => hxr⟩
theorem locate_isSome_of_ordered_mem [LinearOrder β] (key : α → β) {t : BinaryTree α}
    (ht : Ordered (t.map key)) {x : β} (hx : x ∈ elements (t.map key))
    (fs : List (Frame α)) :
    (locate key x fs t).isSome := by
  induction t generalizing fs with
  | nil => simp [BinaryTree.map] at hx
  | node a l r ihl ihr =>
      simp only [BinaryTree.map] at ht hx
      have hchild := mem_child_of_ordered ht hx
      simp only [locate]
      split_ifs with hxa hax
      · exact ihl ht.1 (hchild.1 hxa) _
      · exact ihr ht.2.1 (hchild.2 hax) _
      · rfl
private theorem focusSearch_of_locate_id [LinearOrder β] {t : BinaryTree β}
    {x : β} {fs : List (Frame β)} {s : Spine β}
    (h : locate id x fs t = some s) :
    SplayTree.focusSearch x t (fs.map Frame.toSplayFrame) =
      some ⟨s.focus, s.left, s.right, s.frames.map Frame.toSplayFrame⟩ := by
  induction t generalizing fs with
  | nil => simp [locate] at h
  | node a l r ihl ihr =>
      simp only [locate, id_eq] at h
      simp only [SplayTree.focusSearch]
      split_ifs at h ⊢ with hxa hax
      · have ih := ihl h
        simp only [List.map_cons, Frame.toSplayFrame] at ih
        rw [ih]; rfl
      · have ih := ihr h
        simp only [List.map_cons, Frame.toSplayFrame] at ih
        rw [ih]; rfl
      · cases h
        rfl
theorem locate_id_spec [LinearOrder β] {t : BinaryTree β} {x : β} {s : Spine β}
    (h : locate id x [] t = some s) :
    s.after = (SplayTree.splay x t).tree ∧
      s.frames.length = (SplayTree.splay x t).rotations ∧
      s.path.length = (SplayTree.splay x t).rotations + 1 ∧
      s.path.length = searchVisits x t := by
  have hfs := focusSearch_of_locate_id h
  simp only [List.map_nil] at hfs
  have hne : t ≠ .nil := by rintro rfl; simp [locate] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [SplayTree.splay, hfs, Spine.after_eq_splayUp_tree]
  · simp [SplayTree.splay, hfs]
  · simp [Spine.path, SplayTree.splay, hfs]
  · rw [← SplayTree.rotations_splay_add_one_eq_searchVisits hne x]
    simp [Spine.path, SplayTree.splay, hfs]
def Role.next : Role → Bool → Option Role
  | .root, true => some .leftArm
  | .root, false => some .rightArm
  | .leftArm, true => some .leaf
  | .leftArm, false => some .leftArm
  | .rightArm, true => some .rightArm
  | .rightArm, false => some .leaf
  | .leaf, _ => none
def Role.edge (p : Role) (dir : Bool) (c : Role) : Prop :=
  p.next dir = some c
def Child (p : Entry α) (dir : Bool) : BinaryTree (Entry α) → Prop
  | .nil => True
  | .node c _ _ =>
      c.date ≤ p.date ∧ (0 < p.date → c.date = p.date → Role.edge p.role dir c.role)
def Valid : BinaryTree (Entry α) → Prop
  | .nil => True
  | .node p l r => Valid l ∧ Valid r ∧ Child p true l ∧ Child p false r
def OlderBy (date : α → ℕ) (now : ℕ) (t : BinaryTree α) : Prop :=
  ∀ e ∈ inorder t, date e < now
theorem olderBy_node_iff {date : α → ℕ} {now : ℕ} {a : α} {l r : BinaryTree α} :
    OlderBy date now (.node a l r) ↔
      date a < now ∧ OlderBy date now l ∧ OlderBy date now r := by
  simp only [OlderBy, mem_inorder_node]
  grind
theorem olderBy_mono {date : α → ℕ} {u v : ℕ} {t : BinaryTree α}
    (hu : OlderBy date u t) (h : u ≤ v) : OlderBy date v t :=
  fun e he => (hu e he).trans_le h
def Older (now : ℕ) (t : BinaryTree (Entry α)) : Prop :=
  OlderBy Entry.date now t
theorem older_node_iff {now : ℕ} {a : Entry α} {l r : BinaryTree (Entry α)} :
    Older now (.node a l r) ↔ a.date < now ∧ Older now l ∧ Older now r :=
  olderBy_node_iff
theorem valid_child_dominates {p : Entry α} {dir : Bool} {t : BinaryTree (Entry α)}
    (hv : Valid t) (hc : Child p dir t) : ∀ e ∈ inorder t, e.date ≤ p.date := by
  induction t generalizing p dir with
  | nil => simp
  | node a l r hl hr =>
      obtain ⟨vl, vr, cl, cr⟩ := hv
      obtain ⟨hle, _⟩ := hc
      intro e he
      rcases mem_inorder_node.mp he with h | rfl | h
      · exact (hl vl cl _ h).trans hle
      · exact hle
      · exact (hr vr cr _ h).trans hle
theorem valid_child_tie {p e : Entry α} {dir : Bool} {t : BinaryTree (Entry α)}
    (hv : Valid t) (hc : Child p dir t) (he : e ∈ inorder t)
    (hp : 0 < p.date) (ht : e.date = p.date) : p.eligible = true := by
  cases t with
  | nil => simp at he
  | node a l r =>
      have hle : e.date ≤ a.date := by
        rcases mem_inorder_node.mp he with h | rfl | h
        · exact valid_child_dominates hv.1 hv.2.2.1 _ h
        · rfl
        · exact valid_child_dominates hv.2.1 hv.2.2.2 _ h
      obtain ⟨ha, hedge⟩ := hc
      have h := hedge hp (by omega)
      cases hrole : p.role <;> simp_all [Role.edge, Role.next, Entry.eligible, Role.eligible]
theorem plug_descendants (P : BinaryTree α → Prop)
    (left : ∀ {a : α} {l r : BinaryTree α}, P (.node a l r) → P l)
    (right : ∀ {a : α} {l r : BinaryTree α}, P (.node a l r) → P r)
    (t : BinaryTree α) (fs : List (Frame α)) (h : P (plug t fs)) :
    P t ∧ ∀ f ∈ fs, P f.other := by
  induction fs generalizing t with
  | nil => exact ⟨h, by simp⟩
  | cons f fs ih =>
      obtain ⟨hn, hs⟩ := ih (f.fill t) h
      rcases f with ⟨d, a, b⟩
      cases d <;> simp only [Frame.fill, Bool.false_eq_true, ite_false, ite_true] at hn <;>
        simp only [List.mem_cons, forall_eq_or_imp] <;> grind
private def RootFits (now : ℕ) (tag : Option Role) : BinaryTree (Entry α) → Prop
  | .nil => True
  | .node a _ _ => a.date = now → tag = some a.role
private def Ready (now : ℕ) (tag : Option Role) (t : BinaryTree (Entry α)) : Prop :=
  Valid t ∧ Older (now + 1) t ∧ RootFits now tag t
private theorem ready_old (now : ℕ) (tag : Option Role) {t : BinaryTree (Entry α)}
    (h : Valid t ∧ Older now t) : Ready now tag t := by
  refine ⟨h.1, olderBy_mono h.2 (Nat.le_succ _), ?_⟩
  cases t with
  | nil => trivial
  | node a _ _ =>
      intro he
      exact (Nat.ne_of_lt (older_node_iff.mp h.2).1 he).elim
private theorem child_ready (now : ℕ) (p : Entry α) (role : Role) (d : Bool)
    {t : BinaryTree (Entry α)} (h : Ready now (role.next d) t) :
    Child (p.stamp now role) d t := by
  cases t with
  | nil => trivial
  | node a _ _ => exact ⟨Nat.le_of_lt_succ (older_node_iff.mp h.2.1).1, fun _ he => h.2.2 he⟩
private theorem ready_node (now : ℕ) (p : Entry α) (role : Role) {l r : BinaryTree (Entry α)}
    (hl : Ready now (role.next true) l) (hr : Ready now (role.next false) r) :
    Ready now (some role) (.node (p.stamp now role) l r) :=
  ⟨⟨hl.1, hr.1, child_ready _ _ _ _ hl, child_ready _ _ _ _ hr⟩,
    older_node_iff.mpr ⟨Nat.lt_succ_self _, hl.2.1, hr.2.1⟩, fun _ => rfl⟩
private theorem ready_rebuild (now : ℕ) (x : Entry α) (l r : BinaryTree (Entry α))
    (fs : List (Frame (Entry α))) (hl : Ready now (some .leftArm) l)
    (hr : Ready now (some .rightArm) r)
    (hfs : ∀ f ∈ fs, Valid f.other ∧ Older now f.other) :
    Ready now (some .root) (rebuild (Entry.stamp now) x l r fs) := by
  induction l, r, fs using rebuild.induct (Entry.stamp now) with
  | case1 => exact ready_node now x .root hl hr
  | case2 l r p a =>
      exact ready_node now x .root hl
        (ready_node now p .rightArm hr (ready_old _ _ (hfs _ (List.mem_cons_self ..))))
  | case3 l r p a =>
      exact ready_node now x .root
        (ready_node now p .leftArm (ready_old _ _ (hfs _ (List.mem_cons_self ..))) hl) hr
  | case4 l r p a g b fs ih =>
      have ha := hfs _ (List.mem_cons_self ..)
      have hb := hfs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact ih hl (ready_node now p .rightArm hr
        (ready_node now g .leaf (ready_old _ _ ha) (ready_old _ _ hb)))
        (fun f hf => hfs f (by simp [hf]))
  | case5 l r p a g b fs ih =>
      have ha := hfs _ (List.mem_cons_self ..)
      have hb := hfs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact ih (ready_node now p .leftArm
        (ready_node now g .leaf (ready_old _ _ hb) (ready_old _ _ ha)) hl) hr
        (fun f hf => hfs f (by simp [hf]))
  | case6 l r p a g b fs ih =>
      have ha := hfs _ (List.mem_cons_self ..)
      have hb := hfs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact ih (ready_node now g .leftArm (ready_old _ _ hb) hl)
        (ready_node now p .rightArm hr (ready_old _ _ ha))
        (fun f hf => hfs f (by simp [hf]))
  | case7 l r p a g b fs ih =>
      have ha := hfs _ (List.mem_cons_self ..)
      have hb := hfs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact ih (ready_node now p .leftArm (ready_old _ _ ha) hl)
        (ready_node now g .rightArm hr (ready_old _ _ hb))
        (fun f hf => hfs f (by simp [hf]))
theorem Spine.valid_stampedAfter (s : Spine (Entry α)) (now : ℕ)
    (hv : Valid s.before) (ht : Older now s.before) :
    Valid (s.stampedAfter now) ∧ Older (now + 1) (s.stampedAfter now) := by
  obtain ⟨v, vf⟩ := plug_descendants Valid (fun h => h.1) (fun h => h.2.1) _ _ hv
  obtain ⟨o, ofr⟩ := plug_descendants (Older now)
    (fun h => (older_node_iff.mp h).2.1) (fun h => (older_node_iff.mp h).2.2) _ _ ht
  have h := ready_rebuild now s.focus s.left s.right s.frames
    (ready_old _ _ ⟨v.1, (older_node_iff.mp o).2.1⟩)
    (ready_old _ _ ⟨v.2.1, (older_node_iff.mp o).2.2⟩)
    (fun f hf => ⟨vf f hf, ofr f hf⟩)
  exact ⟨h.1, h.2.1⟩
def initial (t : BinaryTree α) : BinaryTree (Entry α) :=
  t.map (fun x => (⟨x, 0, .leaf⟩ : Entry α))
theorem valid_initial (t : BinaryTree α) : Valid (initial t) ∧ Older 1 (initial t) := by
  induction t with
  | nil => exact ⟨trivial, by simp [initial, BinaryTree.map, Older, OlderBy]⟩
  | node a l r hl hr =>
      refine ⟨⟨hl.1, hr.1, ?_, ?_⟩, older_node_iff.mpr ⟨Nat.zero_lt_one, hl.2, hr.2⟩⟩
      · cases l <;> simp [BinaryTree.map, Child]
      · cases r <;> simp [BinaryTree.map, Child]
def treeFlagSum (flag : α → Bool) : BinaryTree α → ℕ
  | .nil => 0
  | .node a l r => (flag a).toNat + treeFlagSum flag l + treeFlagSum flag r
def listFlagSum (flag : α → Bool) (p : List α) : ℕ :=
  (p.map fun e => (flag e).toNat).sum
theorem listFlagSum_eq_length_filter (flag : α → Bool) (p : List α) :
    listFlagSum flag p = (p.filter flag).length := by
  induction p with
  | nil => rfl
  | cons e es ih => cases h : flag e <;> simp_all [listFlagSum, Nat.add_comm]
def offFlagSum (flag : α → Bool) (fs : List (Frame α)) : ℕ :=
  (fs.map fun f => treeFlagSum flag f.other).sum
theorem treeFlagSum_plug (flag : α → Bool) (t : BinaryTree α) (fs : List (Frame α)) :
    treeFlagSum flag (plug t fs) =
      treeFlagSum flag t + listFlagSum flag (fs.map Frame.entry) + offFlagSum flag fs := by
  induction fs generalizing t with
  | nil => simp [plug, listFlagSum, offFlagSum]
  | cons f fs ih =>
      rcases f with ⟨dir, a, b⟩
      cases dir <;> simp [plug, ih, Frame.fill, treeFlagSum, listFlagSum, offFlagSum] <;> omega
theorem nodup_of_perm_append {xs ys zs : List α} {f : α → β}
    (hp : xs.Perm (ys ++ zs)) (hn : (xs.map f).Nodup) : (ys.map f).Nodup := by
  have h := (hp.map f).nodup_iff.mp hn
  rw [List.map_append, List.nodup_append] at h
  exact h.1
theorem survivor_date_of_perm [DecidableEq β] {before path off : List α} {key : α → β}
    {date : α → ℕ} {now : ℕ} (hp : before.Perm (path ++ off)) (hn : (before.map key).Nodup)
    {v : α} (hv : v ∈ off ∨ ∃ u ∈ path, key u = key v ∧ date v = now) :
    ∃ z ∈ before, key z = key v ∧ date v = if key v ∈ path.map key then now else date z := by
  have hnd := (hp.map key).nodup_iff.mp hn
  rw [List.map_append, List.nodup_append] at hnd
  rcases hv with hoff | ⟨u, hu, heq, hdate⟩
  · have hnot : key v ∉ path.map key := fun hk => hnd.2.2 _ hk _ (List.mem_map_of_mem hoff) rfl
    exact ⟨v, hp.mem_iff.mpr (List.mem_append_right _ hoff), rfl, by simp [hnot]⟩
  · have hmem : key v ∈ path.map key := heq ▸ List.mem_map_of_mem hu
    exact ⟨u, hp.mem_iff.mpr (List.mem_append_left _ hu), heq, hdate.trans (if_pos hmem).symm⟩
end Cslib.DataStructure.SplayTree.Stamped
end

-- CslibFrontier.DataStructure.SplayTree.SplayVisibility
section
namespace Cslib.DataStructure.SplayTree.Stamped
open Cslib.DataStructure.SearchTree (inorder inorder_node inorder_map mem_inorder_node Ordered
  mem_inorder_iff_mem_elements)
open Cslib.DataStructure.SplayTree.Geometry
variable {α β : Type*}
def Role.level : Role → ℕ
  | .root => 2
  | .leaf => 0
  | _ => 1
private theorem Role.level_le_two (r : Role) : r.level ≤ 2 := by
  cases r <;> decide
private theorem turn_on_same_date {c p g : Role} {a b : Bool}
    (hp : Role.edge p a c) (hg : Role.edge g b p) :
    (a != b).toNat + c.level ≤ g.level := by
  cases p <;> cases a <;> cases b <;> cases g <;> cases c <;>
    simp_all [Role.edge, Role.next, Role.level]
def boundaries (child : Entry α) : List (Frame (Entry α)) → List (Entry α)
  | [] => []
  | f :: fs =>
      if child.date < f.entry.date ∨ f.entry.date = 0 then
        f.entry :: boundaries f.entry fs
      else
        boundaries f.entry fs
private theorem head_child {c : Entry α} {l r : BinaryTree (Entry α)}
    {f : Frame (Entry α)} (h : Valid (f.fill (.node c l r))) :
    c.date ≤ f.entry.date ∧
      (0 < f.entry.date → c.date = f.entry.date → Role.edge f.entry.role f.dir c.role) := by
  rcases f with ⟨d, p, o⟩
  cases d
  · exact h.2.2.2
  · exact h.2.2.1
def EdgeChain (c : Entry α) : List (Frame (Entry α)) → Prop
  | [] => True
  | f :: fs =>
      (c.date ≤ f.entry.date ∧
        (0 < f.entry.date → c.date = f.entry.date → Role.edge f.entry.role f.dir c.role)) ∧
      EdgeChain f.entry fs
theorem chain_of_valid {c : Entry α} {l r : BinaryTree (Entry α)}
    {fs : List (Frame (Entry α))} (h : Valid (plug (.node c l r) fs)) :
    EdgeChain c fs := by
  induction fs generalizing c l r with
  | nil => trivial
  | cons f fs ih =>
      obtain ⟨hv, _⟩ := plug_descendants Valid (fun h => h.1) (fun h => h.2.1)
        (f.fill (.node c l r)) fs h
      refine ⟨head_child hv, ?_⟩
      rcases f with ⟨d, p, o⟩
      cases d <;> apply ih h
theorem zigzags_le_boundaries (c : Entry α) (fs : List (Frame (Entry α)))
    (h : EdgeChain c fs) : zigzags fs + c.role.level ≤ 2 + 3 * (boundaries c fs).length := by
  induction fs using zigzags.induct generalizing c with
  | case1 p g fs ih =>
      obtain ⟨⟨hcp, ep⟩, ⟨hpg, eg⟩, tail⟩ := h
      have hrec := ih g.entry tail
      have hc := c.role.level_le_two
      have ht : (p.dir != g.dir).toNat ≤ 1 := by cases p.dir <;> cases g.dir <;> decide
      simp only [zigzags, boundaries]
      split_ifs with a b b
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · simp only [List.length_cons]; omega
      · have step := turn_on_same_date (ep (by omega) (by omega)) (eg (by omega) (by omega))
        omega
  | case2 fs hshort =>
      cases fs with
      | nil => simpa [zigzags, boundaries] using c.role.level_le_two
      | cons f fs =>
          cases fs with
          | nil =>
              simp only [zigzags, Nat.zero_add]
              have := c.role.level_le_two
              omega
          | cons g fs => exact (hshort f g fs rfl).elim
def potential : BinaryTree (Entry α) → ℕ :=
  treeFlagSum Entry.eligible
def pathFlags : List (Entry α) → ℕ :=
  listFlagSum Entry.eligible
@[simp] theorem potential_initial (t : BinaryTree α) : potential (initial t) = 0 := by
  induction t with
  | nil => rfl
  | node a l r hl hr =>
      change (⟨a, 0, .leaf⟩ : Entry α).eligible.toNat +
        potential (initial l) + potential (initial r) = 0
      simp [hl, hr, Entry.eligible, Role.eligible]
private theorem plug_potential (t : BinaryTree (Entry α)) (fs : List (Frame (Entry α))) :
    potential (plug t fs) =
      potential t + pathFlags (fs.map Frame.entry) + offFlagSum Entry.eligible fs :=
  treeFlagSum_plug Entry.eligible t fs
private theorem rebuild_potential (now : ℕ) (x : Entry α) (l r : BinaryTree (Entry α))
    (fs : List (Frame (Entry α))) :
    potential (rebuild (Entry.stamp now) x l r fs) =
      potential l + potential r + offFlagSum Entry.eligible fs +
        (fs.length + 1) / 2 + zigzags fs + 1 := by
  induction l, r, fs using rebuild.induct (Entry.stamp now) <;>
    simp_all [rebuild, potential, treeFlagSum, Entry.stamp, Entry.eligible, zigzags, offFlagSum,
      Role.eligible] <;> omega
theorem Spine.potential_balance (s : Spine (Entry α)) (now : ℕ) :
    potential (s.stampedAfter now) + pathFlags s.path =
      potential s.before + s.path.length / 2 + s.zigzags + 1 := by
  simp only [Spine.stampedAfter, Spine.before, Spine.path, Spine.zigzags, rebuild_potential,
    plug_potential]
  simp only [potential, treeFlagSum, pathFlags, listFlagSum, List.length_cons, List.length_map,
    List.map_cons, List.sum_cons]
  omega
def frameOff (fs : List (Frame α)) : List α :=
  fs.flatMap (fun f => inorder f.other)
def Spine.offPath (s : Spine α) : List α :=
  inorder s.left ++ inorder s.right ++ frameOff s.frames
private theorem plug_multiset (t : BinaryTree α) (fs : List (Frame α)) :
    (↑(inorder (plug t fs)) : Multiset α) =
      ↑(inorder t) + ↑(fs.map Frame.entry) + ↑(frameOff fs) := by
  induction fs generalizing t with
  | nil => simp [plug, frameOff]
  | cons f fs ih =>
      rcases f with ⟨d, a, b⟩
      cases d <;>
        simp only [plug, ih, Frame.fill, Bool.false_eq_true, ite_false, ite_true,
          inorder_node, frameOff, List.map_cons, List.flatMap_cons, ← Multiset.coe_add,
          ← Multiset.cons_coe, ← Multiset.singleton_add] <;> ac_rfl
theorem Spine.inorder_perm_path_offPath (s : Spine α) :
    (inorder s.before).Perm (s.path ++ s.offPath) := by
  apply Multiset.coe_eq_coe.mp
  simp only [Spine.before, Spine.path, Spine.offPath, plug_multiset, inorder_node,
    ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
  ac_rfl
theorem Spine.nodup_path (s : Spine α) (f : α → β) (hn : ((inorder s.before).map f).Nodup) :
    (s.path.map f).Nodup :=
  nodup_of_perm_append s.inorder_perm_path_offPath hn
private theorem rebuild_source (stamp : Role → α → α) (x : α) (l r : BinaryTree α)
    (fs : List (Frame α)) {v : α} (hv : v ∈ inorder (rebuild stamp x l r fs)) :
    v ∈ inorder l ∨ v ∈ inorder r ∨ v ∈ frameOff fs ∨
      ∃ y ∈ x :: fs.map Frame.entry, ∃ tag, v = stamp tag y := by
  induction l, r, fs using rebuild.induct stamp <;>
    simp only [rebuild, mem_inorder_node] at hv <;>
    simp only [List.map_cons, List.mem_cons, frameOff, List.flatMap_cons, List.mem_append,
      List.flatMap_nil, List.map_nil, List.mem_nil_iff, or_false, false_or] at * <;>
    first
    | (rename_i ih; have u := ih hv; simp only [mem_inorder_node] at u; grind only)
    | grind only
theorem Spine.survivor_date [DecidableEq α] (s : Spine (Entry α)) (now : ℕ)
    (hn : ((inorder s.before).map Entry.key).Nodup) {v : Entry α}
    (hv : v ∈ inorder (s.stampedAfter now)) :
    ∃ z ∈ inorder s.before, z.key = v.key ∧
      v.date = if v.key ∈ s.path.map Entry.key then now else z.date := by
  apply survivor_date_of_perm s.inorder_perm_path_offPath hn
  rcases rebuild_source _ _ _ _ _ hv with h | h | h | ⟨u, hu, _, rfl⟩
  · exact .inl (List.mem_append_left _ (List.mem_append_left _ h))
  · exact .inl (List.mem_append_left _ (List.mem_append_right _ h))
  · exact .inl (List.mem_append_right _ h)
  · exact .inr ⟨u, hu, rfl, rfl⟩
section Visibility
variable {n : ℕ}
def ClosedInterval (t : BinaryTree (Fin n)) : Prop :=
  ∀ a ∈ inorder t, ∀ b ∈ inorder t, ∀ y, keyBetween a b y → y ∈ inorder t
private theorem left_of_lt {p y : Fin n} {l r : BinaryTree (Fin n)}
    (ho : Ordered (.node p l r)) (hy : y ∈ inorder (.node p l r)) (hlt : y < p) :
    y ∈ inorder l := by
  rcases mem_inorder_node.mp hy with h | rfl | h
  · exact h
  · exact (lt_irrefl _ hlt).elim
  · exact (lt_asymm hlt (ho.2.2.2 _ (mem_inorder_iff_mem_elements.mp h))).elim
private theorem right_of_gt {p y : Fin n} {l r : BinaryTree (Fin n)}
    (ho : Ordered (.node p l r)) (hy : y ∈ inorder (.node p l r)) (hlt : p < y) :
    y ∈ inorder r := by
  rcases mem_inorder_node.mp hy with h | rfl | h
  · exact (lt_asymm hlt (ho.2.2.1 _ (mem_inorder_iff_mem_elements.mp h))).elim
  · exact (lt_irrefl _ hlt).elim
  · exact h
theorem ClosedInterval.left {p : Fin n} {l r : BinaryTree (Fin n)}
    (hc : ClosedInterval (.node p l r)) (ho : Ordered (.node p l r)) :
    ClosedInterval l := by
  intro a ha b hb z hz
  have hm := hc a (mem_inorder_node.mpr (.inl ha)) b (mem_inorder_node.mpr (.inl hb)) z hz
  have hla := ho.2.2.1 _ (mem_inorder_iff_mem_elements.mp ha)
  have hlb := ho.2.2.1 _ (mem_inorder_iff_mem_elements.mp hb)
  exact left_of_lt ho hm (hz.2.trans_lt (max_lt hla hlb))
theorem ClosedInterval.right {p : Fin n} {l r : BinaryTree (Fin n)}
    (hc : ClosedInterval (.node p l r)) (ho : Ordered (.node p l r)) :
    ClosedInterval r := by
  intro a ha b hb z hz
  have hm := hc a (mem_inorder_node.mpr (.inr (.inr ha))) b
    (mem_inorder_node.mpr (.inr (.inr hb))) z hz
  have hra := ho.2.2.2 _ (mem_inorder_iff_mem_elements.mp ha)
  have hrb := ho.2.2.2 _ (mem_inorder_iff_mem_elements.mp hb)
  exact right_of_gt ho hm ((lt_min hra hrb).trans_le hz.1)
private structure Context (G : History n) (time : ℤ) (t : BinaryTree (Entry (Fin n))) : Prop where
  ordered : Ordered (t.map Entry.key)
  closed : ClosedInterval (t.map Entry.key)
  valid : Valid t
  dates : ∀ e ∈ inorder t, (e.date : ℤ) = colHeightBelow G e.key time
private theorem Context.left {G : History n} {time : ℤ} {p : Entry (Fin n)}
    {l r : BinaryTree (Entry (Fin n))} (h : Context G time (.node p l r)) :
    Context G time l :=
  ⟨h.ordered.1, h.closed.left h.ordered, h.valid.1,
    fun e he => h.dates e (mem_inorder_node.mpr (.inl he))⟩
private theorem Context.right {G : History n} {time : ℤ} {p : Entry (Fin n)}
    {l r : BinaryTree (Entry (Fin n))} (h : Context G time (.node p l r)) :
    Context G time r :=
  ⟨h.ordered.2.1, h.closed.right h.ordered, h.valid.2.1,
    fun e he => h.dates e (mem_inorder_node.mpr (.inr (.inr he)))⟩
private theorem projected_mem {t : BinaryTree (Entry (Fin n))} {y : Fin n} :
    y ∈ inorder (t.map Entry.key) ↔ ∃ e ∈ inorder t, e.key = y := by
  rw [inorder_map, List.mem_map]
private theorem key_mem_fill (f : Frame (Entry (Fin n))) {t : BinaryTree (Entry (Fin n))}
    {x : Fin n} (hx : x ∈ inorder (t.map Entry.key)) :
    x ∈ inorder ((f.fill t).map Entry.key) := by
  rcases f with ⟨d, p, o⟩
  cases d
  · change x ∈ inorder (o.map Entry.key) ++ p.key :: inorder (t.map Entry.key)
    simp only [List.mem_append, List.mem_cons]
    exact .inr (.inr hx)
  · change x ∈ inorder (t.map Entry.key) ++ p.key :: inorder (o.map Entry.key)
    simp only [List.mem_append, List.mem_cons]
    exact .inl hx
private theorem ray_in_child {G : History n} {time : ℤ} (f : Frame (Entry (Fin n)))
    {t : BinaryTree (Entry (Fin n))} (h : Context G time (f.fill t)) {x : Fin n}
    (hx : x ∈ inorder (t.map Entry.key)) :
    x ≠ f.entry.key ∧ ∀ z, keyBetween x f.entry.key z → z ≠ f.entry.key →
      z ∈ inorder (t.map Entry.key) := by
  rcases f with ⟨d, p, o⟩
  cases d
  · change Context G time (.node p o t) at h
    have hg : p.key < x := h.ordered.2.2.2 _ (mem_inorder_iff_mem_elements.mp hx)
    refine ⟨hg.ne', fun z hz hn => ?_⟩
    have hm := h.closed x (mem_inorder_node.mpr (.inr (.inr hx))) p.key
      (mem_inorder_node.mpr (.inr (.inl rfl))) z hz
    exact right_of_gt h.ordered hm (lt_of_le_of_ne
      (by simpa only [min_eq_right hg.le] using hz.1) hn.symm)
  · change Context G time (.node p t o) at h
    have hg : x < p.key := h.ordered.2.2.1 _ (mem_inorder_iff_mem_elements.mp hx)
    refine ⟨hg.ne, fun z hz hn => ?_⟩
    have hm := h.closed x (mem_inorder_node.mpr (.inl hx)) p.key
      (mem_inorder_node.mpr (.inr (.inl rfl))) z hz
    exact left_of_lt h.ordered hm (lt_of_le_of_ne
      (by simpa only [max_eq_right hg.le] using hz.2) hn)
private theorem child_data {G : History n} {time : ℤ} (f : Frame (Entry (Fin n)))
    {t : BinaryTree (Entry (Fin n))} (h : Context G time (f.fill t)) :
    Context G time t ∧ Child f.entry f.dir t ∧
      (f.entry.date : ℤ) = colHeightBelow G f.entry.key time := by
  rcases f with ⟨d, p, o⟩
  cases d
  · change Context G time (.node p o t) at h
    exact ⟨h.right, h.valid.2.2.2, h.dates p (mem_inorder_node.mpr (.inr (.inl rfl)))⟩
  · change Context G time (.node p t o) at h
    exact ⟨h.left, h.valid.2.2.1, h.dates p (mem_inorder_node.mpr (.inr (.inl rfl)))⟩
private theorem at_edge {G : History n} {time : ℤ} {c : Entry (Fin n)}
    {l r : BinaryTree (Entry (Fin n))} (f : Frame (Entry (Fin n)))
    (h : Context G time (f.fill (.node c l r))) {x : Fin n}
    (hx : x ∈ inorder ((BinaryTree.node c l r).map Entry.key)) :
    WeakPreviousRecord G x f.entry.key time ∧
      (0 < f.entry.date → (f.entry.role = .leaf ∨ c.date < f.entry.date) →
        StrictPreviousRecord G x f.entry.key time) := by
  obtain ⟨hn, ray⟩ := ray_in_child f h hx
  obtain ⟨inner, edge, hd⟩ := child_data f h
  constructor
  · intro z hz
    by_cases he : z = f.entry.key
    · exact he ▸ le_rfl
    obtain ⟨e, hm, rfl⟩ := projected_mem.mp (ray z hz he)
    rw [← inner.dates e hm, ← hd]
    exact_mod_cast valid_child_dominates inner.valid edge e hm
  · intro hp cause
    refine ⟨hn.symm, by rw [← hd]; exact_mod_cast hp, fun z hz he => ?_⟩
    obtain ⟨e, hm, rfl⟩ := projected_mem.mp (ray z hz he)
    rw [← inner.dates e hm, ← hd]
    suffices lt : e.date < f.entry.date by exact_mod_cast lt
    rcases cause with role | drop
    · refine lt_of_le_of_ne (valid_child_dominates inner.valid edge e hm) (fun eq => ?_)
      have eligible := valid_child_tie inner.valid edge hm hp eq
      simp [Entry.eligible, role, Role.eligible] at eligible
    · apply lt_of_le_of_lt _ drop
      rcases mem_inorder_node.mp hm with hl | rfl | hr
      · exact valid_child_dominates inner.valid.1 inner.valid.2.2.1 e hl
      · rfl
      · exact valid_child_dominates inner.valid.2.1 inner.valid.2.2.2 e hr
private theorem frames_records {G : History n} {time : ℤ} {x : Fin n}
    (c : Entry (Fin n)) (l r : BinaryTree (Entry (Fin n)))
    (fs : List (Frame (Entry (Fin n)))) (h : Context G time (plug (.node c l r) fs))
    (hx : x ∈ inorder ((BinaryTree.node c l r).map Entry.key)) :
    (∀ e ∈ fs.map Frame.entry, WeakPreviousRecord G x e.key time ∧
      (0 < e.date → e.role = .leaf → StrictPreviousRecord G x e.key time)) ∧
    (∀ e ∈ boundaries c fs, e.date = 0 ∨ StrictPreviousRecord G x e.key time) := by
  induction fs generalizing c l r with
  | nil => simp [boundaries]
  | cons f fs ih =>
      have localCtx := (plug_descendants (Context G time) Context.left Context.right
        (f.fill (.node c l r)) fs h).1
      obtain ⟨weak, strict⟩ := at_edge f localCtx hx
      have outer := key_mem_fill f hx
      have tail :
          (∀ e ∈ fs.map Frame.entry, WeakPreviousRecord G x e.key time ∧
            (0 < e.date → e.role = .leaf → StrictPreviousRecord G x e.key time)) ∧
          (∀ e ∈ boundaries f.entry fs, e.date = 0 ∨ StrictPreviousRecord G x e.key time) := by
        rcases f with ⟨d, p, o⟩
        cases d <;> exact ih _ _ _ h outer
      refine ⟨?_, ?_⟩
      · simpa only [List.map_cons, List.mem_cons, forall_eq_or_imp] using
          And.intro (And.intro weak (fun hp hr => strict hp (.inl hr))) tail.1
      · intro e he
        rw [boundaries] at he
        split at he
        · rcases List.mem_cons.mp he with rfl | hm
          · by_cases hz : f.entry.date = 0
            · exact .inl hz
            · exact .inr (strict (Nat.pos_of_ne_zero hz) (.inr (‹_ ∨ _›.resolve_right hz)))
          · exact tail.2 e hm
        · exact tail.2 e he
theorem locate_visibility_of_closed {G : History n} {time : ℤ}
    (t : BinaryTree (Entry (Fin n))) (x : Fin n) {s : Spine (Entry (Fin n))}
    (ho : Ordered (t.map Entry.key)) (hc : ClosedInterval (t.map Entry.key))
    (hv : Valid t) (hd : ∀ e ∈ inorder t, (e.date : ℤ) = colHeightBelow G e.key time)
    (hs : locate Entry.key x [] t = some s) :
    (∀ e ∈ s.path, e.key ≠ x → WeakPreviousRecord G x e.key time ∧
      (0 < e.date → e.role = .leaf → StrictPreviousRecord G x e.key time)) ∧
    (∀ e ∈ boundaries s.focus s.frames, e.date = 0 ∨ StrictPreviousRecord G x e.key time) := by
  have root : Context G time t := ⟨ho, hc, hv, hd⟩
  have he := locate_before Entry.key x [] t hs
  change s.before = t at he
  have eq := locate_focus Entry.key x [] t hs
  have hf : x ∈ inorder ((BinaryTree.node s.focus s.left s.right).map Entry.key) :=
    mem_inorder_node.mpr (.inr (.inl eq.symm))
  obtain ⟨records, bounds⟩ := frames_records s.focus s.left s.right s.frames (he.symm ▸ root) hf
  refine ⟨?_, bounds⟩
  intro e hm hn
  rcases List.mem_cons.mp hm with rfl | hm
  · exact (hn eq).elim
  · exact records e hm
end Visibility
end Cslib.DataStructure.SplayTree.Stamped
end

-- CslibFrontier.DataStructure.SplayTree.Geometry.MarkedTrace
section
namespace Cslib.DataStructure.SplayTree.Geometry
open Cslib.PermutationPattern
theorem colHeightBelow_add_visit {n : ℕ} {past : History n} {t : ℕ}
    (hb : HistoryBelow past t) (marks : Finset (Fin n)) (x : Fin n) :
    colHeightBelow (addRow past marks t) x (t + 1 : ℕ) =
      if x ∈ marks then (t : ℤ) else colHeightBelow past x t := by
  split_ifs with hx
  · exact le_antisymm
      ((Finset.fold_max_le _).mpr ⟨Int.natCast_nonneg _, fun d hd =>
        Int.lt_add_one_iff.mp (mem_colRowsBelow.mp hd).2⟩)
      (le_colHeightBelow_of_mem (mem_addRow.mpr (.inr ⟨hx, rfl⟩)) (by omega))
  · refine congrArg (Finset.fold max 0 id) (Finset.ext fun d => ?_)
    simp only [mem_colRowsBelow, mem_addRow, hx, false_and, or_false]
    exact ⟨fun ⟨hp, _⟩ => ⟨hp, hb _ hp⟩, fun ⟨hp, _⟩ => ⟨hp, by omega⟩⟩
structure MarkedRow (n : ℕ) where
  request : Fin n
  marks : Finset (Fin n)
  charged : Finset (Fin n)
namespace MarkedRow
variable {n : ℕ}
def history (past : History n) (t : ℕ) (rows : List (MarkedRow n)) :
    History n :=
  historyFromTrace past t (rows.map marks)
def Certified (past : History n) (t credit : ℕ) :
    List (MarkedRow n) → Prop
  | [] => True
  | r :: rs =>
    (∀ x ∈ r.marks, x ≠ r.request → WeakPreviousRecord past r.request x t) ∧
    (∀ x ∈ r.marks, x ≠ r.request → 0 < colHeightBelow past x t →
      x ∉ r.charged → StrictPreviousRecord past r.request x t) ∧
    ∃ available, 2 * (r.charged.card + available) ≤ r.marks.card + 2 * credit ∧
      Certified (addRow past r.marks t) (t + 1) available rs
theorem height_before (past : History n) (t : ℕ) (rows : List (MarkedRow n))
    (x : Fin n) :
    colHeightBelow (history past t rows) x t = colHeightBelow past x t := by
  refine congrArg (Finset.fold max 0 id) (Finset.ext fun d => ?_)
  simp only [mem_colRowsBelow, history, mem_historyFromTrace]
  grind
private theorem records {past : History n} {t credit : ℕ}
    {rows : List (MarkedRow n)} (h : Certified past t credit rows) (k : ℕ)
    (hk : k < rows.length) {x : Fin n} (hx : x ∈ rows[k].marks)
    (hn : x ≠ rows[k].request) :
    let G := history past t rows
    let r := rows[k]
    WeakPreviousRecord G r.request x (t + k : ℕ) ∧
      (0 < colHeightBelow G x (t + k : ℕ) → x ∉ r.charged →
        StrictPreviousRecord G r.request x (t + k : ℕ)) := by
  induction rows generalizing past t k credit with
  | nil => simp at hk
  | cons r rs ih =>
    obtain ⟨hw, hs, _, _, htail⟩ := h
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      simpa only [WeakPreviousRecord, StrictPreviousRecord, height_before past t (r :: rs)] using
        And.intro (hw _ hx hn) (hs _ hx hn)
    | succ k =>
      simpa only [history, List.map_cons, historyFromTrace, List.getElem_cons_succ,
        Nat.add_right_comm t 1 k, Nat.add_assoc] using ih htail k (Nat.lt_of_succ_lt_succ hk) hx hn
private theorem charge_budget {past : History n} {t credit : ℕ}
    {rows : List (MarkedRow n)} (h : Certified past t credit rows) :
    2 * (rows.map (fun r => r.charged.card)).sum ≤
      (rows.map (fun r => r.marks.card)).sum + 2 * credit := by
  induction rows generalizing past t credit with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨_, _, _, _, htail⟩ := h
    have := ih htail
    simp only [List.map_cons, List.sum_cons]
    omega
theorem exists_linear_cost (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) {n : ℕ} (rows : List (MarkedRow n)),
      Certified ∅ 1 0 rows → (rows.map request).length = n →
      AvoidsPermutation π (initialGrid (rows.map request)) →
      (rows.map (fun r => r.marks.card)).sum ≤ C * rows.length := by
  obtain ⟨C, hC⟩ := exists_card_le_mul_length_of_mul_profile_budget_of_length_eq s 6
  refine ⟨C, fun π {n} rows h hlen ha => ?_⟩
  let X := rows.map request
  let G := history ∅ 1 rows
  have hG : G.card = (rows.map fun r => r.marks.card).sum := by
    simp only [G, history, card_historyFromTrace (historyBelow_empty n 1), Finset.card_empty,
      zero_add, traceCost, List.map_map, Function.comp_def]
  have hweak : WeaklyVisible X G := fun p hp => by
    obtain ⟨k, hk, hx, ht⟩ :=
      ((mem_historyFromTrace _ _ _ _).mp hp).resolve_left (Finset.notMem_empty _)
    simp only [List.length_map, List.getElem_map] at hk hx
    refine ⟨k, by simpa only [X, List.length_map] using hk, by omega, fun hne => ?_⟩
    simp only [X, List.getElem_map] at hne ⊢
    exact ht ▸ (records h k hk hx hne).1
  have htied : 2 * (tiedMarks X G).card ≤ G.card := by
    have hc := Finset.card_le_card (s := tiedMarks X G)
      (t := historyFromTrace (∅ : History n) 1 (rows.map charged)) fun p hp => by
      obtain ⟨hg, hnot, hpos, hfail⟩ := mem_tiedMarks.mp hp
      obtain ⟨k, hk, hx, ht⟩ :=
        ((mem_historyFromTrace (∅ : History n) 1 (rows.map marks) p).mp hg).resolve_left
          (Finset.notMem_empty _)
      simp only [List.length_map, List.getElem_map] at hk hx
      have ht' : p.2 = ((k + 1 : ℕ) : ℤ) := by omega
      have hkx : k < X.length := by simpa only [X, List.length_map] using hk
      have hn : p.1 ≠ rows[k].request := fun he =>
        hnot (mem_initialGrid_iff.mpr ⟨k, hkx,
          Prod.ext (by simpa only [X, List.getElem_map] using he) ht'⟩)
      have hkc : k < (rows.map charged).length := by simpa only [List.length_map] using hk
      refine (mem_historyFromTrace (∅ : History n) 1 (rows.map charged) p).mpr
        (.inr ⟨k, hkc, ?_, ht⟩)
      rw [List.getElem_map]
      exact by_contra fun hncharge => hfail ⟨k, hkx, ht', by
        simpa only [X, List.getElem_map, ht] using (records h k hk hx hn).2 (ht ▸ hpos) hncharge⟩
    simp only [card_historyFromTrace (historyBelow_empty n 1), Finset.card_empty, zero_add,
      traceCost, List.map_map, Function.comp_def] at hc
    have := charge_budget h
    omega
  have := card_grid_le_length_add_keyCount_add_representatives_add_tiedMarks (X := X)
    fun p hp => (hweak.row_bounds hp).1
  have := card_representatives_le_length_add_twoDirectionProfile_one X G
  have : X.length = n := hlen
  simpa only [hG, X, List.length_map] using hC π n X G hlen hweak ha (by omega)
end MarkedRow
end Cslib.DataStructure.SplayTree.Geometry
end

-- CslibFrontier.DataStructure.SplayTree.SplayTrace
section
namespace Cslib.DataStructure.SplayTree.Stamped
open Cslib.PermutationPattern
open Cslib.DataStructure.SearchTree (inorder inorder_map elements Ordered
  mem_inorder_iff_mem_elements)
open Cslib.DataStructure.SplayTree.Geometry
variable {n : ℕ}
def RowFacts (G : History n) (t : ℕ) (r : MarkedRow n) : Prop :=
  (∀ x ∈ r.marks, x ≠ r.request → WeakPreviousRecord G r.request x t) ∧
  (∀ x ∈ r.charged, x ∈ r.marks ∧
    (x = r.request ∨ colHeightBelow G x t = 0 ∨ StrictPreviousRecord G r.request x t))
def SearchCertificate (past : History n) (t credit : ℕ) : List (MarkedRow n) → Prop
  | [] => True
  | r :: rs =>
      RowFacts past t r ∧ ∃ available,
        r.marks.card + 2 * available ≤ 2 * credit + 32 * (1 + r.charged.card) ∧
        SearchCertificate (addRow past r.marks t) (t + 1) available rs
private theorem row_facts {past : History n} {t credit : ℕ} {rows : List (MarkedRow n)}
    (h : SearchCertificate past t credit rows) (k : ℕ) (hk : k < rows.length) :
    RowFacts (MarkedRow.history past t rows) (t + k) rows[k] := by
  induction rows generalizing past t credit k with
  | nil => simp at hk
  | cons r rs ih =>
      obtain ⟨head, av, _, tail⟩ := h
      cases k with
      | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero, RowFacts, WeakPreviousRecord,
            StrictPreviousRecord, MarkedRow.height_before]
          exact head
      | succ k =>
          have hrec := ih tail k (by simpa using hk)
          simpa only [MarkedRow.history, List.map_cons, historyFromTrace, List.getElem_cons_succ,
            Nat.add_right_comm t 1 k, Nat.add_assoc] using hrec
private theorem weaklyVisible_search_history (rows : List (MarkedRow n))
    (h : SearchCertificate ∅ 1 0 rows) :
    WeaklyVisible (rows.map MarkedRow.request) (MarkedRow.history ∅ 1 rows) := by
  intro p hp
  obtain hp | ⟨k, hk, hx, ht⟩ := (mem_historyFromTrace _ _ _ _).mp hp
  · exact (Finset.notMem_empty _ hp).elim
  simp only [List.length_map, List.getElem_map] at hk hx ⊢
  refine ⟨k, hk, by omega, fun hne => ?_⟩
  rw [ht]
  exact (row_facts h k hk).1 _ hx hne
private theorem amortized_marks_le {past : History n} {t credit : ℕ} {rows : List (MarkedRow n)}
    (h : SearchCertificate past t credit rows) :
    (rows.map (fun r => r.marks.card)).sum ≤
      2 * credit + 32 * (rows.length + (rows.map (fun r => r.charged.card)).sum) := by
  induction rows generalizing past t credit with
  | nil => simp
  | cons r rs ih =>
      obtain ⟨_, av, step, tail⟩ := h
      have := ih tail
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
private theorem first_marks_le {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) :
    (G.filter fun p => colHeightBelow G p.1 p.2 = 0).card ≤ n := by
  let A := G.filter fun p => colHeightBelow G p.1 p.2 = 0
  have hinj : Set.InjOn Prod.fst (A : Set (Point n)) := by
    intro p hp q hq heq
    obtain ⟨hpG, hp0⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqG, hq0⟩ := Finset.mem_filter.mp hq
    exact colPred_injOn G ⟨hpG, (hG.row_bounds hpG).1⟩ ⟨hqG, (hG.row_bounds hqG).1⟩
      (Prod.ext heq (hp0.trans hq0.symm))
  exact (Finset.card_image_of_injOn hinj).ge.trans
    (by simpa using Finset.card_le_univ (A.image Prod.fst))
private theorem payers_le (rows : List (MarkedRow n)) (h : SearchCertificate ∅ 1 0 rows) :
    (rows.map (fun r => r.charged.card)).sum ≤
      rows.length + n +
        (strictlyVisible (rows.map MarkedRow.request) (MarkedRow.history ∅ 1 rows)).card := by
  classical
  let G := MarkedRow.history ∅ 1 rows
  let X := rows.map MarkedRow.request
  let F := G.filter fun p => colHeightBelow G p.1 p.2 = 0
  let P := historyFromTrace (∅ : History n) 1 (rows.map MarkedRow.charged)
  have sub : P ⊆ initialGrid X ∪ F ∪ strictlyVisible X G := by
    intro p hp
    obtain hp | ⟨k, hk, hx, ht⟩ := (mem_historyFromTrace _ _ _ _).mp hp
    · exact (Finset.notMem_empty _ hp).elim
    simp only [List.length_map, List.getElem_map] at hk hx
    obtain ⟨hm, pay⟩ := (row_facts h k hk).2 _ hx
    have hg : p ∈ G := (mem_historyFromTrace _ _ _ _).mpr
      (.inr ⟨k, by simpa using hk, by simpa using hm, ht⟩)
    have ht' : p.2 = ((k + 1 : ℕ) : ℤ) := by omega
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hi : p ∈ initialGrid X
    · exact .inl (.inl hi)
    obtain eq | hz | hs := pay
    · exact .inl (.inl (mem_initialGrid_iff.mpr
        ⟨k, by simpa [X] using hk, Prod.ext (by simpa [X] using eq) ht'⟩))
    · exact .inl (.inr (Finset.mem_filter.mpr ⟨hg, by rwa [ht]⟩))
    · refine .inr (mem_strictlyVisible.mpr ⟨hg, k, by simpa [X] using hk, ht', ?_⟩)
      simpa only [X, List.getElem_map, ht] using hs
  have e := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have e' := Finset.card_union_le (initialGrid X) F
  have hf : F.card ≤ n := first_marks_le (weaklyVisible_search_history rows h)
  simp only [P, card_historyFromTrace (historyBelow_empty n 1), Finset.card_empty, zero_add,
    traceCost, List.map_map, Function.comp_def] at e
  rw [card_initialGrid] at e'
  have hl : X.length = rows.length := List.length_map _
  rw [hl] at e'
  change _ ≤ rows.length + n + (strictlyVisible X G).card
  omega
private theorem exists_weaklyVisible_of_certificate (rows : List (MarkedRow n))
    (cert : SearchCertificate ∅ 1 0 rows) :
    let G := MarkedRow.history ∅ 1 rows
    WeaklyVisible (rows.map MarkedRow.request) G ∧
      G.card = (rows.map (fun r => r.marks.card)).sum ∧
      G.card ≤ 32 * (2 * rows.length + n +
        (strictlyVisible (rows.map MarkedRow.request) G).card) := by
  have hcard : (MarkedRow.history ∅ 1 rows).card = (rows.map (fun r => r.marks.card)).sum := by
    simp only [MarkedRow.history, card_historyFromTrace (historyBelow_empty n 1),
      Finset.card_empty, zero_add, traceCost, List.map_map, Function.comp_def]
  have ha := amortized_marks_le cert
  have hp := payers_le rows cert
  exact ⟨weaklyVisible_search_history rows cert, hcard, by omega⟩
theorem exists_search_cost_bound (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) {n : ℕ} (rows : List (MarkedRow n)),
      SearchCertificate ∅ 1 0 rows → rows.length = n →
      AvoidsPermutation π (initialGrid (rows.map MarkedRow.request)) →
      (rows.map (fun r => r.marks.card)).sum ≤ C * rows.length := by
  obtain ⟨C, hC⟩ :=
    exists_card_le_mul_length_of_mul_profile_budget_of_length_eq s 128
  refine ⟨C, fun π {n} rows cert hlen avoid => ?_⟩
  obtain ⟨hweak, hcard, hbudget⟩ := exists_weaklyVisible_of_certificate rows cert
  have hmaplen : (rows.map MarkedRow.request).length = n := by
    simpa only [List.length_map] using hlen
  have hu := card_representatives_le_length_add_twoDirectionProfile_one
    (rows.map MarkedRow.request) (MarkedRow.history ∅ 1 rows)
  simp only [List.length_map] at hu
  have hnat : (MarkedRow.history ∅ 1 rows).card ≤
      128 * ((rows.map MarkedRow.request).length +
        twoDirectionProfile (rows.map MarkedRow.request) 1 (MarkedRow.history ∅ 1 rows)) := by
    simp only [List.length_map]
    omega
  have bound := hC π n (rows.map MarkedRow.request) (MarkedRow.history ∅ 1 rows)
    hmaplen hweak avoid hnat
  simpa only [hcard, List.length_map] using bound
def markedSearchRow (s : Spine (Entry (Fin n))) : MarkedRow n where
  request := s.focus.key
  marks := (s.path.map Entry.key).toFinset
  charged := ((boundaries s.focus s.frames).map Entry.key).toFinset ∪
    ((s.path.filter (fun e => !e.eligible)).map Entry.key).toFinset
private theorem boundaries_sublist {α : Type*} (c : Entry α) (fs : List (Frame (Entry α))) :
    (boundaries c fs).Sublist (fs.map Frame.entry) := by
  induction fs generalizing c with
  | nil => exact .slnil
  | cons f fs ih =>
      simp only [boundaries, List.map_cons]
      split
      · exact (ih f.entry).cons_cons _
      · exact (ih f.entry).cons _
private theorem boundaries_path {α : Type*} (s : Spine (Entry α)) :
    (boundaries s.focus s.frames).Sublist s.path :=
  (boundaries_sublist s.focus s.frames).cons _
private theorem ineligible_length {α : Type*} (p : List (Entry α)) :
    (p.filter (fun e => !e.eligible)).length + pathFlags p = p.length := by
  induction p with
  | nil => rfl
  | cons e p ih =>
      cases he : e.eligible <;> simp_all [pathFlags, listFlagSum] <;> omega
theorem search_step_balance (s : Spine (Entry (Fin n))) (now : ℕ) (hv : Valid s.before)
    (hn : (s.path.map Entry.key).Nodup) :
    (markedSearchRow s).marks.card + 2 * potential (s.stampedAfter now) ≤
      2 * potential s.before + 32 * (1 + (markedSearchRow s).charged.card) := by
  have hb := (boundaries_path s).map Entry.key
  have hi := (List.filter_sublist (p := fun e : Entry (Fin n) => !e.eligible)
    (l := s.path)).map Entry.key
  have lb := List.toFinset_card_of_nodup (hn.sublist hb)
  have li := List.toFinset_card_of_nodup (hn.sublist hi)
  simp only [List.length_map] at lb li
  have en := ineligible_length s.path
  have bc : (boundaries s.focus s.frames).length ≤ (markedSearchRow s).charged.card :=
    lb ▸ Finset.card_le_card (Finset.subset_union_left (s₂ := _))
  have ic : (s.path.filter (fun e => !e.eligible)).length ≤ (markedSearchRow s).charged.card :=
    li ▸ Finset.card_le_card (Finset.subset_union_right (s₁ := _))
  have z := zigzags_le_boundaries _ _ (chain_of_valid hv)
  change s.zigzags + _ ≤ _ at z
  have balance := s.potential_balance now
  have marks : (markedSearchRow s).marks.card = s.path.length :=
    (List.toFinset_card_of_nodup hn).trans (List.length_map _)
  omega
theorem search_step_facts_of_closed {now : ℕ} {past : History n}
    {t : BinaryTree (Entry (Fin n))} {x : Fin n} {s : Spine (Entry (Fin n))}
    (ht : Ordered (t.map Entry.key)) (hc : ClosedInterval (t.map Entry.key)) (hv : Valid t)
    (hd : ∀ e ∈ inorder t, (e.date : ℤ) = colHeightBelow past e.key now)
    (hl : locate Entry.key x [] t = some s) : RowFacts past now (markedSearchRow s) := by
  have focus := locate_focus Entry.key x [] t hl
  have vis := locate_visibility_of_closed t x ht hc hv hd hl
  have before : s.before = t := locate_before Entry.key x [] t hl
  have ep (e : Entry (Fin n)) (he : e ∈ s.path) : e ∈ inorder t := by
    rw [← before]
    exact s.inorder_perm_path_offPath.mem_iff.mpr (List.mem_append_left _ he)
  change (∀ y ∈ (s.path.map Entry.key).toFinset, y ≠ s.focus.key →
      WeakPreviousRecord past s.focus.key y now) ∧ _
  rw [focus]
  constructor
  · intro y hy h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact (vis.1 e he h).1
  · intro y hy
    change y ∈ (_ : Finset (Fin n)) ∪ _ at hy
    have conclude (e : Entry (Fin n)) (he : e ∈ s.path)
        (pay : e.key = x ∨ e.date = 0 ∨ StrictPreviousRecord past x e.key now) :
        e.key ∈ (markedSearchRow s).marks ∧
          (e.key = (markedSearchRow s).request ∨ colHeightBelow past e.key now = 0 ∨
            StrictPreviousRecord past (markedSearchRow s).request e.key now) := by
      refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, he, rfl⟩), ?_⟩
      change e.key = s.focus.key ∨ _ ∨ StrictPreviousRecord past s.focus.key e.key now
      rw [focus, ← hd e (ep e he)]
      simpa only [Nat.cast_eq_zero] using pay
    rcases Finset.mem_union.mp hy with hb | hi
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
      exact conclude e ((boundaries_path s).subset he) (.inr (vis.2 e he))
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      obtain ⟨he, hf⟩ := List.mem_filter.mp he
      apply conclude e he
      by_cases hx : e.key = x
      · exact .inl hx
      by_cases hz : e.date = 0
      · exact .inr (.inl hz)
      have leaf : e.role = .leaf := by
        cases h : e.role <;> simp_all [Entry.eligible, Role.eligible]
      exact .inr (.inr ((vis.1 e he hx).2 (by omega) leaf))
private theorem closedInterval_of_elements_eq {t t' : BinaryTree (Fin n)}
    (heq : elements t' = elements t) (hc : ClosedInterval t) : ClosedInterval t' := by
  intro a ha b hb y hy
  rw [mem_inorder_iff_mem_elements, heq] at ha hb ⊢
  exact mem_inorder_iff_mem_elements.mp
    (hc a (mem_inorder_iff_mem_elements.mpr ha) b (mem_inorder_iff_mem_elements.mpr hb) y hy)
private theorem certified_rows_of_steps
    (X : List (Fin n)) (T : BinaryTree (Fin n)) (ht : Ordered T) (hc : ClosedInterval T)
    (hX : ∀ x ∈ X, x ∈ elements T)
    (u : BinaryTree (Entry (Fin n))) (now : ℕ) (H : History n)
    (he : u.map Entry.key = T) (hv : Valid u) (ho : Older now u) (hb : HistoryBelow H now)
    (hd : ∀ e ∈ inorder u, (e.date : ℤ) = colHeightBelow H e.key now) :
    ∃ rows : List (MarkedRow n), rows.map MarkedRow.request = X ∧
      (rows.map (fun r => r.marks.card)).sum = splaySeqRotations X T + X.length ∧
      SearchCertificate H now (potential u) rows := by
  induction X generalizing T u now H with
  | nil => exact ⟨[], rfl, rfl, trivial⟩
  | cons x xs ih =>
      have hx : x ∈ elements T := hX x List.mem_cons_self
      have hordU : Ordered (u.map Entry.key) := he.symm ▸ ht
      have hmemU : x ∈ elements (u.map Entry.key) := he.symm ▸ hx
      obtain ⟨s, hl⟩ := Option.isSome_iff_exists.mp
        (locate_isSome_of_ordered_mem Entry.key hordU hmemU [])
      have old : s.before = u := locate_before Entry.key x [] u hl
      have nd : ((inorder s.before).map Entry.key).Nodup := by
        rw [← inorder_map, old, he]
        exact ht.nodup_inorder
      have pn := s.nodup_path Entry.key nd
      have card : (markedSearchRow s).marks.card = s.path.length := by
        rw [markedSearchRow, List.toFinset_card_of_nodup pn, List.length_map]
      have hlocT : locate id x [] T = some (s.map Entry.key) := by
        have m := locate_map Entry.key x u []
        rw [List.map_nil, he, hl] at m
        exact m
      have hspec := locate_id_spec hlocT
      have next : (s.stampedAfter now).map Entry.key = (splay x T).tree := by
        rw [Spine.erase_stampedAfter]
        exact hspec.1
      obtain ⟨valid, older⟩ := s.valid_stampedAfter now (old ▸ hv) (old ▸ ho)
      have dates : ∀ e ∈ inorder (s.stampedAfter now), (e.date : ℤ) =
          colHeightBelow (addRow H (markedSearchRow s).marks now) e.key (now + 1 : ℕ) := by
        intro e hm
        obtain ⟨z, hz, zk, eq⟩ := s.survivor_date now nd hm
        rw [eq, colHeightBelow_add_visit hb, markedSearchRow]
        simp only [List.mem_toFinset]
        split_ifs
        · rfl
        · rw [← zk]; exact hd z (old ▸ hz)
      have hxs' : ∀ y ∈ xs, y ∈ elements (splay x T).tree := fun y hy =>
        (elements_splay x T).symm ▸ hX y (List.mem_cons_of_mem x hy)
      obtain ⟨rows, req, sum, cert⟩ := ih (splay x T).tree (ordered_splay ht x)
        (closedInterval_of_elements_eq (elements_splay x T) hc) hxs'
        (s.stampedAfter now) (now + 1) (addRow H (markedSearchRow s).marks now)
        next valid older (addRow_historyBelow_succ hb) dates
      refine ⟨markedSearchRow s :: rows, ?_, ?_, ?_⟩
      · rw [List.map_cons, markedSearchRow, locate_focus _ _ _ _ hl, req]
      · have hlen : s.path.length = (splay x T).rotations + 1 := by
          simpa [Spine.path, Spine.map] using hspec.2.2.1
        simp only [List.map_cons, List.sum_cons, splaySeqRotations, splaySeq,
          List.length_cons] at sum ⊢
        omega
      · exact ⟨search_step_facts_of_closed hordU (he.symm ▸ hc) hv hd hl,
          potential (s.stampedAfter now),
          old ▸ search_step_balance s now (old ▸ hv) pn, cert⟩
theorem initial_erase {α : Type*} (t : BinaryTree α) : (initial t).map Entry.key = t := by
  induction t with
  | nil => rfl
  | node a _ _ hl hr => exact congrArg₂ (BinaryTree.node a) hl hr
theorem initial_dates (t : BinaryTree (Fin n)) (e : Entry (Fin n)) (he : e ∈ inorder (initial t)) :
    (e.date : ℤ) = colHeightBelow (∅ : History n) e.key 1 := by
  have h := (valid_initial t).2 e he
  simp [colHeightBelow, colRowsBelow]
  omega
theorem exists_certified_search_rows (t : BinaryTree (Fin n)) (ht : Ordered t)
    (hfull : elements t = Finset.univ) (X : List (Fin n)) :
    ∃ rows : List (MarkedRow n), rows.map MarkedRow.request = X ∧
      (rows.map (fun r => r.marks.card)).sum = splaySeqRotations X t + X.length ∧
      SearchCertificate ∅ 1 0 rows := by
  obtain ⟨hv, ho⟩ := valid_initial t
  have hc : ClosedInterval t := fun _ _ _ _ y _ =>
    mem_inorder_iff_mem_elements.mpr (hfull ▸ Finset.mem_univ y)
  have h := certified_rows_of_steps X t ht hc (fun x _ => hfull ▸ Finset.mem_univ x)
    (initial t) 1 ∅ (initial_erase t) hv ho (historyBelow_empty n 1) (initial_dates t)
  simpa only [potential_initial] using h
end Cslib.DataStructure.SplayTree.Stamped
end

-- CslibFrontier.DataStructure.SplayTree.PatternLinear
section
namespace Cslib.DataStructure.SplayTree
open Cslib.PermutationPattern
open Cslib.DataStructure.SearchTree (elements Ordered mem_elements_node card_elements
  preorder length_preorder mem_preorder_iff_mem_elements)
section OrderEmbedding
variable {α β : Type*}
private def Frame.map (f : α → β) : Frame α → Frame β
  | .left k r => .left (f k) (r.map f)
  | .right l k => .right (l.map f) (f k)
private def Focus.map (f : α → β) (fc : Focus α) : Focus β :=
  ⟨f fc.key, fc.leftSub.map f, fc.rightSub.map f, fc.ctx.map (Frame.map f)⟩
private theorem splayUp_map (f : α → β) (x : α) (l r : BinaryTree α) (ctx : List (Frame α)) :
    splayUp (f x) (l.map f) (r.map f) (ctx.map (Frame.map f)) =
      ⟨(splayUp x l r ctx).tree.map f, (splayUp x l r ctx).rotations⟩ := by
  fun_induction splayUp x l r ctx with
  | case1 | case2 | case3 => simp [splayUp, Frame.map, BinaryTree.map]
  | case4 _ _ _ _ _ _ _ _ ih | case5 _ _ _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ _ _ ih
    | case7 _ _ _ _ _ _ _ _ ih =>
      simp only [BinaryTree.map] at ih
      simp only [List.map_cons, Frame.map, splayUp]
      rw [ih]
private theorem focusSearch_map [LinearOrder α] [LinearOrder β] (e : α ↪o β) (x : α)
    (t : BinaryTree α) (ctx : List (Frame α)) :
    focusSearch (e x) (t.map e) (ctx.map (Frame.map e)) =
      (focusSearch x t ctx).map (Focus.map e) := by
  induction t generalizing ctx with
  | nil => rfl
  | node a l r ihl ihr =>
      simp only [BinaryTree.map, focusSearch, e.lt_iff_lt]
      split_ifs with hxa hax
      · have ih := ihl (.left a r :: ctx)
        simp only [List.map_cons, Frame.map] at ih
        rw [ih]
        cases focusSearch x l (.left a r :: ctx) <;> rfl
      · have ih := ihr (.right l a :: ctx)
        simp only [List.map_cons, Frame.map] at ih
        rw [ih]
        cases focusSearch x r (.right l a :: ctx) <;> rfl
      · rfl
theorem splay_map [LinearOrder α] [LinearOrder β] (e : α ↪o β) (x : α) (t : BinaryTree α) :
    splay (e x) (t.map e) = ⟨(splay x t).tree.map e, (splay x t).rotations⟩ := by
  simp only [splay, ← List.map_nil (f := Frame.map e), focusSearch_map]
  cases focusSearch x t [] with
  | none => rfl
  | some fc =>
      simp only [Option.map_some, Focus.map]
      exact splayUp_map e fc.key fc.leftSub fc.rightSub fc.ctx
private theorem splaySeq_map [LinearOrder α] [LinearOrder β] (e : α ↪o β) (xs : List α)
    (t : BinaryTree α) :
    (splaySeq (xs.map e) (t.map e)).1 = (splaySeq xs t).1.map e ∧
      (splaySeq (xs.map e) (t.map e)).2.map SplayResult.rotations =
        (splaySeq xs t).2.map SplayResult.rotations := by
  induction xs generalizing t with
  | nil => simp [splaySeq]
  | cons x xs ih =>
      simp only [List.map_cons, splaySeq, splay_map]
      obtain ⟨ht, hr⟩ := ih (splay x t).tree
      exact ⟨ht, by simp [hr]⟩
private theorem splaySeqRotations_map [LinearOrder α] [LinearOrder β] (e : α ↪o β) (xs : List α)
    (t : BinaryTree α) :
    splaySeqRotations (xs.map e) (t.map e) = splaySeqRotations xs t := by
  unfold splaySeqRotations
  rw [(splaySeq_map e xs t).2]
private theorem splaySeqCost_map [LinearOrder α] [LinearOrder β] (e : α ↪o β) (xs : List α)
    (t : BinaryTree α) :
    splaySeqCost (xs.map e) (t.map e) = splaySeqCost xs t := by
  have hmap : ∀ l : List (SplayResult α),
      l.map splayCost = (l.map SplayResult.rotations).map (fun r => max r 1) := by
    intro l
    simp [splayCost, List.map_map, Function.comp_def]
  have hmap' : ∀ l : List (SplayResult β),
      l.map splayCost = (l.map SplayResult.rotations).map (fun r => max r 1) := by
    intro l
    simp [splayCost, List.map_map, Function.comp_def]
  unfold splaySeqCost
  rw [hmap', hmap, (splaySeq_map e xs t).2]
end OrderEmbedding
section Patterns
private theorem avoidsListPattern_map_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ↪o β)
    {s : ℕ} (π : Equiv.Perm (Fin s)) (xs : List α) :
    AvoidsListPattern π (xs.map e) ↔ AvoidsListPattern π xs := by
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨time, key, htime, hkey, hmem⟩
    have hidx : ∀ i, ∃ x, xs[time i]? = some x ∧ e x = key (π i) := fun i => by
      simpa [List.getElem?_map] using hmem i
    choose x hx hxe using hidx
    refine ⟨time, fun j => x (π.symm j), htime, ?_, ?_⟩
    · intro i j hij
      have hlt : e (x (π.symm i)) < e (x (π.symm j)) := by
        rw [hxe, hxe, π.apply_symm_apply, π.apply_symm_apply]
        exact hkey hij
      exact e.lt_iff_lt.mp hlt
    · intro i
      simpa only [Equiv.symm_apply_apply] using hx i
  · rintro ⟨time, key, htime, hkey, hmem⟩
    refine ⟨time, e ∘ key, htime, e.strictMono.comp hkey, fun i => ?_⟩
    simp [List.getElem?_map, hmem i]
end Patterns
section Pullback
private theorem splaySeqCost_le_splaySeqRotations_add_length {α : Type*} [LinearOrder α]
    (xs : List α) (t : BinaryTree α) :
    splaySeqCost xs t ≤ splaySeqRotations xs t + xs.length := by
  induction xs generalizing t with
  | nil => simp [splaySeqRotations]
  | cons x xs ih =>
      simp only [splaySeqCost_cons, splaySeqRotations, splaySeq, List.map_cons,
        List.sum_cons, List.length_cons]
      have h1 : splayCost (splay x t) ≤ (splay x t).rotations + 1 := by
        simp only [splayCost]
        omega
      have h2 : splaySeqCost xs (splay x t).tree ≤
          ((splaySeq xs (splay x t).tree).2.map SplayResult.rotations).sum + xs.length :=
        ih (splay x t).tree
      omega
private theorem elements_map {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (t : BinaryTree α) :
    elements (t.map f) = (elements t).image f := by
  induction t with
  | nil => simp [BinaryTree.map, elements]
  | node a l r ihl ihr =>
      simp [BinaryTree.map, elements, ihl, ihr, Finset.image_insert, Finset.image_union]
private theorem ordered_of_map_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ↪o β) {t : BinaryTree α} (ht : Ordered (t.map e)) : Ordered t := by
  induction t with
  | nil => trivial
  | node a l r ihl ihr =>
      simp only [BinaryTree.map, Ordered, elements_map, Finset.mem_image] at ht
      refine ⟨ihl ht.1, ihr ht.2.1, ?_, ?_⟩
      · intro x hx
        exact e.lt_iff_lt.mp (ht.2.2.1 (e x) ⟨x, hx, rfl⟩)
      · intro x hx
        exact e.lt_iff_lt.mp (ht.2.2.2 (e x) ⟨x, hx, rfl⟩)
private theorem exists_tree_map_eq {α β : Type*} [LinearOrder α] (f : β → α)
    (t : BinaryTree α) (hf : ∀ y ∈ elements t, ∃ x : β, f x = y) :
    ∃ t₀ : BinaryTree β, t₀.map f = t := by
  induction t with
  | nil => exact ⟨.nil, rfl⟩
  | node a l r ihl ihr =>
      obtain ⟨a₀, ha₀⟩ := hf a (mem_elements_node.mpr (.inl rfl))
      obtain ⟨l₀, hl₀⟩ := ihl fun y hy => hf y (mem_elements_node.mpr (.inr (.inl hy)))
      obtain ⟨r₀, hr₀⟩ := ihr fun y hy => hf y (mem_elements_node.mpr (.inr (.inr hy)))
      exact ⟨.node a₀ l₀ r₀, by simp [BinaryTree.map, ha₀, hl₀, hr₀]⟩
private theorem exists_list_map_eq {α β : Type*} (f : β → α) (xs : List α)
    (hf : ∀ y ∈ xs, ∃ x : β, f x = y) :
    ∃ xs₀ : List β, xs₀.map f = xs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
      obtain ⟨x, hx⟩ := hf y List.mem_cons_self
      obtain ⟨xs₀, hxs₀⟩ := ih fun z hz => hf z (List.mem_cons_of_mem y hz)
      exact ⟨x :: xs₀, by simp [hx, hxs₀]⟩
private theorem elements_eq_univ_of_map_orderEmbOfFin {α : Type*} [LinearOrder α]
    {m : ℕ} (e : Fin m ↪o α) (s : Finset α) (hs : Set.range e = (s : Set α))
    {t₀ : BinaryTree (Fin m)} (ht : elements (t₀.map e) = s) :
    elements t₀ = Finset.univ := by
  ext i
  simp only [Finset.mem_univ, iff_true]
  have hei : e i ∈ elements (t₀.map e) := by
    rw [ht]
    have : e i ∈ Set.range e := ⟨i, rfl⟩
    rwa [hs] at this
  rw [elements_map] at hei
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hei
  rwa [e.injective hji] at hj
theorem pullback_ordered_tree_list {α : Type*} [LinearOrder α] (t : BinaryTree α) (xs : List α)
    (ht : Ordered t) (hxs : ∀ x ∈ xs, x ∈ elements t) :
    ∃ (e : Fin (elements t).card ↪o α)
      (t₀ : BinaryTree (Fin (elements t).card)) (xs₀ : List (Fin (elements t).card)),
      t₀.map e = t ∧ xs₀.map e = xs ∧ Ordered t₀ ∧ elements t₀ = Finset.univ := by
  let e : Fin (elements t).card ↪o α := (elements t).orderEmbOfFin rfl
  have hrange : Set.range e = (elements t : Set α) := Finset.range_orderEmbOfFin (elements t) rfl
  have hmem : ∀ y ∈ elements t, ∃ i : Fin (elements t).card, e i = y := fun y hy =>
    Set.mem_range.mp (hrange.symm ▸ hy)
  obtain ⟨t₀, ht₀_map⟩ := exists_tree_map_eq e t hmem
  obtain ⟨xs₀, hxs₀_map⟩ := exists_list_map_eq e xs fun y hy => hmem y (hxs y hy)
  exact ⟨e, t₀, xs₀, ht₀_map, hxs₀_map, ordered_of_map_orderEmbedding e (ht₀_map.symm ▸ ht),
    elements_eq_univ_of_map_orderEmbOfFin e (elements t) hrange (ht₀_map.symm ▸ rfl)⟩
private theorem pullback_splaySeq {α : Type*} [LinearOrder α] {s : ℕ}
    (π : Equiv.Perm (Fin s)) (t : BinaryTree α) (xs : List α)
    (ht : Ordered t) (hxs : ∀ x ∈ xs, x ∈ elements t)
    (havoid : AvoidsListPattern π xs) :
    ∃ (t₀ : BinaryTree (Fin (elements t).card)) (xs₀ : List (Fin (elements t).card)),
      Ordered t₀ ∧ elements t₀ = Finset.univ ∧
      xs₀.length = xs.length ∧
      AvoidsPermutation π (Geometry.initialGrid xs₀) ∧
      splaySeqRotations xs t = splaySeqRotations xs₀ t₀ ∧
      splaySeqCost xs t = splaySeqCost xs₀ t₀ := by
  obtain ⟨e, t₀, xs₀, ht₀_map, hxs₀_map, ht₀, hfull⟩ := pullback_ordered_tree_list t xs ht hxs
  have hav₀ : AvoidsPermutation π (Geometry.initialGrid xs₀) := by
    rw [Geometry.avoidsPermutation_initialGrid_iff, ← avoidsListPattern_map_iff e, hxs₀_map]
    exact havoid
  have hrot : splaySeqRotations (xs₀.map e) (t₀.map e) = splaySeqRotations xs₀ t₀ :=
    splaySeqRotations_map e xs₀ t₀
  have hcost : splaySeqCost (xs₀.map e) (t₀.map e) = splaySeqCost xs₀ t₀ :=
    splaySeqCost_map e xs₀ t₀
  rw [hxs₀_map, ht₀_map] at hrot hcost
  refine ⟨t₀, xs₀, ht₀, hfull, ?_, hav₀, hrot, hcost⟩
  · rw [← hxs₀_map, List.length_map]
end Pullback
section Headlines
private theorem exists_splaySeqRotations_le_of_avoidsPermutation (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) {n : ℕ} (t : BinaryTree (Fin n)) (xs : List (Fin n)),
      Ordered t → elements t = Finset.univ → xs.length = n →
      AvoidsPermutation π (Geometry.initialGrid xs) →
      splaySeqRotations xs t + xs.length ≤ C * xs.length ∧
        splaySeqRotations xs t ≤ C * xs.length ∧
        splaySeqCost xs t ≤ C * xs.length := by
  obtain ⟨C, hC⟩ := Stamped.exists_search_cost_bound s
  refine ⟨C, fun π {n} t xs ht hfull hlen havoid => ?_⟩
  obtain ⟨rows, reqs, sum, cert⟩ := Stamped.exists_certified_search_rows t ht hfull xs
  have hrlen : rows.length = xs.length := by
    simpa only [List.length_map] using congrArg List.length reqs
  have hbound := hC π rows cert (hrlen.trans hlen) (reqs ▸ havoid)
  have hvis : splaySeqRotations xs t + xs.length ≤ C * xs.length := by
    simpa only [sum, hrlen] using hbound
  have hcost := splaySeqCost_le_splaySeqRotations_add_length xs t
  exact ⟨hvis, by omega, hcost.trans hvis⟩
theorem exists_splaySeqRotations_le_of_avoidsPattern (s : ℕ) :
    ∃ C : ℕ, ∀ (π : Equiv.Perm (Fin s)) {α : Type*} [LinearOrder α]
      (t : BinaryTree α) (xs : List α),
      Ordered t → (∀ x ∈ xs, x ∈ elements t) → xs.length = (elements t).card →
      AvoidsListPattern π xs →
      splaySeqRotations xs t + xs.length ≤ C * xs.length ∧
        splaySeqRotations xs t ≤ C * xs.length ∧
        splaySeqCost xs t ≤ C * xs.length := by
  obtain ⟨C, hC⟩ := exists_splaySeqRotations_le_of_avoidsPermutation s
  refine ⟨C, fun π {α} _ t xs ht hxs hlen havoid => ?_⟩
  obtain ⟨t₀, xs₀, ht₀, hfull, hlen₀, hav₀, hrot, hcost⟩ :=
    pullback_splaySeq π t xs ht hxs havoid
  obtain ⟨h1, h2, h3⟩ := hC π t₀ xs₀ ht₀ hfull (hlen₀.trans hlen) hav₀
  have h1' : splaySeqRotations xs t + xs.length ≤ C * xs.length := by
    simpa only [hrot, hlen₀] using h1
  have h2' : splaySeqRotations xs t ≤ C * xs.length := by
    simpa only [hrot, hlen₀] using h2
  have h3' : splaySeqCost xs t ≤ C * xs.length := by
    simpa only [hcost, hlen₀] using h3
  exact ⟨h1', h2', h3'⟩
end Headlines
end Cslib.DataStructure.SplayTree
end

/- 将 OMA 的中序表、先序表和由下至上的旋转计数对应到上面的定理。 -/
namespace TraversalBridge
open OMA.S_splay_traversal_conjecture
open Cslib.DataStructure
open SearchTree (inorder elements Ordered)
open SplayTree (Frame focusSearch splayUp splaySeqRotations)

def encode : Tree → BinaryTree ℕ
  | .nil => .nil
  | .node l k r => .node k (encode l) (encode r)

def frame : Fr → Frame ℕ
  | .L k s => .left k (encode s)
  | .R s k => .right (encode s) k

theorem inorder_encode (t : Tree) : inorder (encode t) = t.keys := by
  induction t <;> simp_all [encode, Tree.keys]

theorem preorder_encode (t : Tree) : SearchTree.preorder (encode t) = t.preorder := by
  induction t <;> simp_all [encode, Tree.preorder]

theorem ordered_encode {t : Tree} {n : ℕ} (ht : t.keys = List.range n) :
    Ordered (encode t) := by
  rw [SearchTree.ordered_iff_pairwise_inorder, inorder_encode, ht]
  exact List.pairwise_lt_range

theorem mem_encoded {t : Tree} {n x : ℕ} (ht : t.keys = List.range n) :
    x ∈ elements (encode t) ↔ x < n := by
  rw [← SearchTree.mem_inorder_iff_mem_elements, inorder_encode, ht, List.mem_range]

theorem find_hit (x : ℕ) (t : Tree) (p : List Fr)
    (ht : Ordered (encode t)) (hx : x ∈ elements (encode t)) :
    ∃ l r q, t.find x p = some (l, r, q) ∧
      focusSearch x (encode t) (p.map frame) =
        some ⟨x, encode l, encode r, q.map frame⟩ := by
  induction t generalizing p with
  | nil => simp [encode] at hx
  | node l k r il ir =>
    rw [encode, SearchTree.mem_elements_node] at hx
    rw [encode, Ordered] at ht
    rcases lt_trichotomy x k with h | rfl | h
    · have hl := (hx.resolve_left h.ne).resolve_right fun a => (ht.2.2.2 x a).not_ge h.le
      obtain ⟨a,b,q,hf,hg⟩ := il (.L k r :: p) ht.1 hl
      simp only [List.map_cons, frame] at hg
      exact ⟨a,b,q, by simp [Tree.find, h.ne, h, hf], by simp [encode, focusSearch, h, hg]⟩
    · exact ⟨l,r,p, by simp [Tree.find], by simp [encode, focusSearch]⟩
    · have hr := (hx.resolve_left h.ne').resolve_left fun a => (ht.2.2.1 x a).not_ge h.le
      obtain ⟨a,b,q,hf,hg⟩ := ir (.R l k :: p) ht.2.1 hr
      simp only [List.map_cons, frame] at hg
      exact ⟨a,b,q, by simp [Tree.find, h.ne', h.not_gt, hf],
        by simp [encode, focusSearch, h.not_gt, h, hg]⟩

theorem up_eq (x : ℕ) (l r : Tree) (p : List Fr) (c : ℕ) :
    encode (up x l r p c).1 = (splayUp x (encode l) (encode r) (p.map frame)).tree ∧
    (up x l r p c).2 = c + (splayUp x (encode l) (encode r) (p.map frame)).rotations := by
  fun_induction up x l r p c <;>
    simp_all only [List.map_nil, List.map_cons, frame, encode, splayUp,
      Nat.add_zero, Nat.add_assoc, Nat.add_comm, and_self]

theorem splay_eq (x : ℕ) (t : Tree) (ht : Ordered (encode t)) (hx : x ∈ elements (encode t)) :
    encode (splay x t).1 = (SplayTree.splay x (encode t)).tree ∧
      (splay x t).2 = (SplayTree.splay x (encode t)).rotations := by
  obtain ⟨l,r,q,hf,hg⟩ := find_hit x t [] ht hx
  simp only [List.map_nil] at hg
  simpa only [splay, SplayTree.splay, hf, hg, Nat.zero_add] using up_eq x l r q 0

theorem rot_eq (xs : List ℕ) (t : Tree) (ht : Ordered (encode t))
    (hx : ∀ x ∈ xs, x ∈ elements (encode t)) :
    rot xs t = splaySeqRotations xs (encode t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨he,hr⟩ := splay_eq x t ht (hx x (by simp))
    have hnext : Ordered (encode (splay x t).1) := he.symm ▸ SplayTree.ordered_splay ht x
    have hxs : ∀ y ∈ xs, y ∈ elements (encode (splay x t).1) := by
      rw [he, SplayTree.elements_splay]
      exact fun y hy => hx y (List.mem_cons_of_mem _ hy)
    rw [rot, ih _ hnext hxs, he, hr]
    rfl

end TraversalBridge

open TraversalBridge Cslib.DataStructure Cslib.PermutationPattern
theorem OMA.solution : type_of% @OMA.S_splay_traversal_conjecture.main := by
  obtain ⟨C,hC⟩ := SplayTree.exists_splaySeqRotations_le_of_avoidsPattern 3
  refine ⟨C, fun n t u ht hu => ?_⟩
  have ot := ordered_encode ht
  have ou := ordered_encode hu
  have hmem : ∀ x ∈ SearchTree.preorder (encode u), x ∈ SearchTree.elements (encode t) :=
    fun x hx => (mem_encoded ht).mpr ((mem_encoded hu).mp
      (SearchTree.mem_preorder_iff_mem_elements.mp hx))
  have hlen : (SearchTree.preorder (encode u)).length = n := by
    rw [(SearchTree.preorder_perm_inorder _).length_eq, inorder_encode, hu, List.length_range]
  have hcard : (SearchTree.elements (encode t)).card = n := by
    rw [SearchTree.card_elements ot, ← SearchTree.length_inorder, inorder_encode,
      ht, List.length_range]
  have h := (hC pattern231 _ _ ot hmem (hlen.trans hcard.symm) ou.avoids231_preorder).2.1
  rw [← preorder_encode, rot_eq _ _ ot hmem, ← hlen]
  exact h
