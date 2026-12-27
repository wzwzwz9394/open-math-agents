import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Logic.Equiv.Fintype

-- Credit: @lfzax
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8ea7b1ad51853f1dadfb8a090b6324e4ce1f151/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H2.R1.H2.lean
/- The support argument builds on work by @OrcaWhisper.
Add an isolated vertex carrying all seven labels. If n supports are pairs,
then 16 ≤ n ≤ 19 and the remaining 19−n supports are triples, besides
the unique singleton. The total deficit from seven full columns is n−16.
The deletion trees cover fifty pair lists. Each completion is refuted by
forced edges or a relabelling to one of 36 resolution certificates. -/

section
open Finset SimpleGraph

namespace Singleton20

/-- The old vertices occupy the successor positions. Zero is isolated. -/
def liftGraph (F : SimpleGraph (Fin 20)) : SimpleGraph (Fin 21) where
  Adj := Fin.cases (fun _ => False) (fun i => Fin.cases False (F.Adj i))
  symm := ⟨by
    intro i j h
    cases i using Fin.cases with
    | zero => exact False.elim h
    | succ i =>
      cases j using Fin.cases with
      | zero => exact h
      | succ j => exact (show F.Adj i j from h).symm⟩
  loopless := ⟨by
    intro i
    cases i using Fin.cases with
    | zero => exact fun h => h
    | succ i => exact F.loopless.irrefl i⟩

def liftRows (A : Fin 20 → Finset (Fin 7)) : Fin 21 → Finset (Fin 7) :=
  Fin.cases univ A

theorem lift_tri (F : SimpleGraph (Fin 20)) (tri : F.CliqueFree 3) :
    (liftGraph F).CliqueFree 3 := by
  intro C hc
  obtain ⟨x, y, z, xy, xz, yz, _⟩ := SimpleGraph.is3Clique_iff.mp hc
  cases x using Fin.cases with
  | zero => exact xy
  | succ x =>
    cases y using Fin.cases with
    | zero => exact xy
    | succ y =>
      cases z using Fin.cases with
      | zero => exact xz
      | succ z =>
        exact tri {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩)

theorem lift_count (A : Fin 20 → Finset (Fin 7))
    (q : Finset (Fin 7) → Prop) [DecidablePred q] :
    (univ.filter (fun i => q (liftRows A i))).card =
      (if q univ then 1 else 0) + (univ.filter (fun i => q (A i))).card := by
  have h : (∑ i, if q (liftRows A i) then (1 : ℕ) else 0) =
      (if q univ then 1 else 0) + ∑ i, if q (A i) then 1 else 0 :=
    Fin.sum_univ_succ (fun i => if q (liftRows A i) then (1 : ℕ) else 0)
  simpa only [sum_boole, Nat.cast_id] using h

theorem lift_size (A : Fin 20 → Finset (Fin 7)) (k : ℕ) (hk : 7 ≠ k) :
    (univ.filter (fun i => (liftRows A i).card = k)).card =
      (univ.filter (fun i => (A i).card = k)).card := by
  simpa only [card_univ, Fintype.card_fin, if_neg hk, zero_add] using
    lift_count A (fun p => p.card = k)

/-- Sets missing zero inherit Hall directly. Those containing zero see all
seven labels and contain at most six old vertices. -/
theorem lift_hall (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (noSeven : Fᶜ.CliqueFree 7)
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card) :
    ∀ I : Finset (Fin 21), (liftGraph F)ᶜ.IsClique I → I.card ≤ (I.biUnion (liftRows A)).card := by
  intro I free
  let J := univ.filter (fun j : Fin 20 => j.succ ∈ I)
  have memJ (j : Fin 20) : j ∈ J ↔ j.succ ∈ I := by simp [J]
  have independent : Fᶜ.IsClique J := by
    intro x hx y hy ne
    exact ⟨ne, (free ((memJ x).mp hx) ((memJ y).mp hy) (fun e => ne (Fin.succ_inj.mp e))).2⟩
  let s : Fin 20 ↪ Fin 21 := ⟨Fin.succ, fun _ _ eq => Fin.succ_inj.mp eq⟩
  have memMap (j : Fin 20) : j.succ ∈ J.map s ↔ j.succ ∈ I := by
    change s j ∈ J.map s ↔ _
    rw [mem_map']
    exact memJ j
  have missing : (0 : Fin 21) ∉ J.map s := by
    intro h
    obtain ⟨j, _, eq⟩ := mem_map.mp h
    exact Fin.succ_ne_zero j eq
  by_cases hzero : (0 : Fin 21) ∈ I
  · have eq : I = insert 0 (J.map s) := by
      ext i
      refine Fin.cases (by simp [hzero]) (fun j => ?_) i
      simpa only [mem_insert, Fin.succ_ne_zero, false_or] using (memMap j).symm
    have big : (univ : Finset (Fin 7)) ⊆ I.biUnion (liftRows A) := by
      intro y _
      exact mem_biUnion.mpr ⟨0, hzero, show y ∈ (univ : Finset (Fin 7)) from mem_univ y⟩
    have le := (hall J independent).trans (card_le_univ _)
    rw [Fintype.card_fin] at le
    have ne : J.card ≠ 7 := fun h => noSeven J ⟨independent, h⟩
    apply le_trans _ (card_le_card big)
    rw [eq, card_insert_of_notMem missing, card_map, card_univ, Fintype.card_fin]
    omega
  · have eq : I = J.map s := by
      ext i
      exact Fin.cases (iff_of_false hzero missing) (fun j => (memMap j).symm) i
    have sub : J.biUnion A ⊆ I.biUnion (liftRows A) := by
      intro y hy
      obtain ⟨j, hj, hy⟩ := mem_biUnion.mp hy
      exact mem_biUnion.mpr ⟨j.succ, (memJ j).mp hj, hy⟩
    have count : I.card = J.card := by rw [eq, card_map]
    exact count.trans_le ((hall J independent).trans (card_le_card sub))

theorem lift20 (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (tri : F.CliqueFree 3) (noSeven : Fᶜ.CliqueFree 7)
    (nonzero : ∀ i, 1 ≤ (A i).card)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (columns : ∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6)
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card) :
    (liftGraph F).CliqueFree 3 ∧
    (∀ i, 1 ≤ (liftRows A i).card) ∧
    (∀ i j, (liftGraph F).Adj i j → Disjoint (liftRows A i) (liftRows A j)) ∧
    (∀ y, (univ.filter (fun i => y ∈ liftRows A i)).card ≤ 7) ∧
    (∀ I : Finset (Fin 21), (liftGraph F)ᶜ.IsClique I → I.card ≤ (I.biUnion (liftRows A)).card) ∧
    (∑ i, (liftRows A i).card) ≤ 49 ∧
    (univ.filter (fun i => (liftRows A i).card = 1)).card =
      (univ.filter (fun i => (A i).card = 1)).card ∧
    (univ.filter (fun i => (liftRows A i).card = 2)).card =
      (univ.filter (fun i => (A i).card = 2)).card := by
  have cap (y : Fin 7) : (univ.filter (fun i => y ∈ liftRows A i)).card ≤ 7 := by
    have e := lift_count A (fun p => y ∈ p)
    rw [if_pos (mem_univ y)] at e
    rw [e]
    have := columns y
    omega
  refine ⟨lift_tri F tri, ?_, ?_, cap, lift_hall F A noSeven hall, ?_,
    lift_size A 1 (by decide), lift_size A 2 (by decide)⟩
  · refine Fin.cases ?_ nonzero
    change 1 ≤ (univ : Finset (Fin 7)).card
    simp
  · intro i j e
    cases i using Fin.cases with
    | zero => exact False.elim e
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim e
      | succ j => exact apart i j e
  · calc
      _ = ∑ i : Fin 21, ∑ y : Fin 7, if y ∈ liftRows A i then (1 : ℕ) else 0 := by
        simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
      _ = ∑ y : Fin 7, ∑ i : Fin 21, if y ∈ liftRows A i then (1 : ℕ) else 0 := sum_comm
      _ ≤ ∑ _ : Fin 7, (7 : ℕ) := by
        apply sum_le_sum
        intro y _
        simpa only [sum_boole, Nat.cast_id] using cap y
      _ = 49 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end Singleton20
end

section
namespace Unit21
open Finset

-- Consecutive blocks encode the 21 supports (width 7) or forced edges
-- in both directions (width 21). The first row is least significant.
def line (n b : ℕ) (i : Fin 21) : ℕ :=
  (b >>> (n * i.val)) % (2 ^ n)

def rows (p : ℕ) (i : Fin 21) : Finset (Fin 7) :=
  univ.filter fun x => (line 7 p i).testBit x.val

end Unit21
end

section
namespace Unit21
open SimpleGraph Finset

private def vertices : List (Fin 21) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]

private def marked (b i : ℕ) : Bool := decide (b / 2 ^ i % 2 = 1)

private def pick (cert : ℕ) := vertices.filter fun x => marked cert x.val

private def labels (p : ℕ) (s : List (Fin 21)) : List (Fin 7) :=
  let b := s.foldr (fun i a => line 7 p i ||| a) 0
  ([0,1,2,3,4,5,6] : List (Fin 7)).filter fun x => marked b x.val

private def addEdge (m : ℕ) (i j : Fin 21) : ℕ :=
  m ||| 2 ^ (21*i.val + j.val) ||| 2 ^ (21*j.val + i.val)

-- An edge needs disjoint labels and no known common neighbor.
private def possible (p m : ℕ) (i j : Fin 21) : Bool :=
  (line 7 p i &&& line 7 p j == 0) && (line 21 m i &&& line 21 m j == 0)

private def pairs (p m : ℕ) : List (Fin 21) → List (Fin 21 × Fin 21)
  | [] => []
  | i :: s => ((s.filter (possible p m i)).map (fun j => (i,j))) ++ pairs p m s

-- Each 21-bit block names a subset too large for its labels. With no
-- possible edge it contradicts Hall; with one, that edge is forced.
private def run (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, cert, m =>
    let s := pick cert
    decide ((labels p s).length < s.length) &&
      match pairs p m s with
      | [] => true
      | [(i,j)] => run p k (cert >>> 21) (addEdge m i j)
      | _ => false

def check (p cert : ℕ) : Bool := run p 32 cert 0

private theorem mark_eq (b i : ℕ) : marked b i = b.testBit i := by
  rw [marked,Nat.testBit_eq_decide_div_mod_eq]

private theorem labels_bound (p : ℕ) (s : List (Fin 21)) :
    (s.toFinset.biUnion (rows p)).card ≤ (labels p s).length := by
  apply le_trans _ (List.toFinset_card_le _)
  apply card_le_card
  intro x hx0
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx0
  have hit : (line 7 p i).testBit x.val = true := (mem_filter.mp hx).2
  have all : ∀ y : Fin 7, y ∈ ([0,1,2,3,4,5,6] : List (Fin 7)) := by decide +kernel
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  refine ⟨all x, ?_⟩
  rw [mark_eq]
  have mem := List.mem_toFinset.mp hi
  clear hi hx hx0
  induction s with
  | nil => simp at mem
  | cons j s ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Or.inl hit
    · exact Or.inr (ih tail)

private def Known (G : SimpleGraph (Fin 21)) (m : ℕ) : Prop :=
  ∀ i j : Fin 21, m.testBit (21*i.val + j.val) = true → G.Adj i j

variable {G : SimpleGraph (Fin 21)} {p m : ℕ}

private theorem add_sound (kn : Known G m) {i j : Fin 21} (e : G.Adj i j) :
    Known G (addEdge m i j) := by
  intro x y hit
  simp only [addEdge,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq] at hit
  rcases hit with (old | fwd) | rev
  · exact kn x y old
  · rw [show x = i by omega, show y = j by omega]
    exact e
  · rw [show x = j by omega, show y = i by omega]
    exact e.symm

private theorem line_disjoint {n b : ℕ} {i j : Fin 21}
    (d : ∀ x : Fin n, ¬ ((line n b i).testBit x.val = true ∧
      (line n b j).testBit x.val = true)) : line n b i &&& line n b j = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases hk : k < n
  · apply Bool.eq_false_iff.mpr
    intro h
    rw [Bool.and_eq_true] at h
    exact d ⟨k,hk⟩ h
  · simp [line,Nat.testBit_mod_two_pow,hk]

private theorem possible_of_edge (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (rows p i) (rows p j))
    (kn : Known G m) {i j : Fin 21} (e : G.Adj i j) : possible p m i j = true := by
  simp only [possible,Bool.and_eq_true,beq_iff_eq]
  constructor
  · apply line_disjoint
    rintro x ⟨hi,hj⟩
    exact disjoint_left.mp (apart i j e) (mem_filter.mpr ⟨mem_univ x,hi⟩)
      (mem_filter.mpr ⟨mem_univ x,hj⟩)
  · apply line_disjoint
    rintro x ⟨hi,hj⟩
    simp only [line,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      Bool.and_eq_true] at hi hj
    exact tri {i,j,x} (is3Clique_triple_iff.mpr ⟨e,kn i x hi.2,kn j x hj.2⟩)

private theorem independent (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (rows p i) (rows p j))
    (kn : Known G m) (s : List (Fin 21))
    (none : ∀ e ∈ pairs p m s, ¬ G.Adj e.1 e.2) : Gᶜ.IsClique s.toFinset := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [pairs] at none
    have miss (j : Fin 21) (hj : j ∈ s) (e : G.Adj i j) : False := by
      apply none (i,j) _ e
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨j,List.mem_filter.mpr ⟨hj,possible_of_edge tri apart kn e⟩,rfl⟩)
    have tail := ih fun e he => none e (List.mem_append_right _ he)
    intro x hx y hy ne
    rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | xs
    · rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl | ys
      · exact (ne rfl).elim
      · exact ⟨ne,miss _ ys⟩
    · rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl | ys
      · exact ⟨ne,fun e => miss _ xs e.symm⟩
      · exact tail (List.mem_toFinset.mpr xs) (List.mem_toFinset.mpr ys) ne

private theorem run_sound (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (rows p i) (rows p j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion (rows p)).card)
    {k cert : ℕ} (kn : Known G m) (ok : run p k cert m = true) : False := by
  induction k generalizing cert m with
  | zero => simp [run] at ok
  | succ k ih =>
    rw [run,Bool.and_eq_true,decide_eq_true_eq] at ok
    have forced : ∃ e ∈ pairs p m (pick cert), G.Adj e.1 e.2 := by
      by_contra no
      have h := independent tri apart kn (pick cert) (fun e he edge => no ⟨e,he,edge⟩)
      have bound := (hall _ h).trans (labels_bound p _)
      have nodup : vertices.Nodup := by decide +kernel
      have nd : (pick cert).Nodup := nodup.filter _
      rw [List.toFinset_card_of_nodup nd] at bound
      exact (not_lt_of_ge bound) ok.1
    obtain ⟨e,he,edge⟩ := forced
    have next := ok.2
    split at next
    · rename_i eq
      simp [eq] at he
    · rename_i i j eq
      rw [eq,List.mem_singleton] at he
      subst e
      exact ih (add_sound kn edge) next
    · contradiction

theorem sound {p cert : ℕ} (ok : check p cert = true) :
    ∀ G : SimpleGraph (Fin 21), G.CliqueFree 3 →
      (∀ i j, G.Adj i j → Disjoint (rows p i) (rows p j)) →
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion (rows p)).card) →
      False := by
  intro G tri apart hall
  exact run_sound tri apart hall (m := 0) (fun _ _ h => by simp at h) ok

end Unit21
end

section
/- Every step certifies a subset with more vertices than labels.
The only possible edge in that subset must be present. A final
subset without possible edges contradicts the Hall condition. -/
namespace Unit21
open SimpleGraph Finset
def Impossible (p : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin 21), G.CliqueFree 3 →
    (∀ i j, G.Adj i j → Disjoint (rows p i) (rows p j)) →
    (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion (rows p)).card) → False

end Unit21
end

section
namespace Pair21
open Finset

abbrev Row := Finset (Fin 7)
abbrev Rows := Finset Row
def pairs : Rows := (univ : Row).powersetCard 2
def d0 : Rows := ∅
def d1 : Rows := {{0,1}}
def d2 : Rows := {{0,1},{2,3}}
def d3 : Rows := {{0,1},{2,3},{4,5}}
def standard : Finset Rows := {d0,d1,d2,d3}

def Safe (D T : Rows) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ d ∈ D, 4 ≤ (a ∪ b ∪ d).card

def Counts (P : Fin 21 → Row) (D T : Rows) : Prop :=
  ∀ p ∈ pairs, (univ.filter fun i => P i = p).card =
    (if p ∈ D then 2 else if p ∈ T then 1 else 0)

def renameRows (σ : Equiv.Perm (Fin 7)) (U : Rows) : Rows :=
  U.image (fun p => p.map σ.toEmbedding)

end Pair21
end

section
namespace Pair21
open Finset

private theorem two {p : Row} : p ∈ pairs ↔ p.card = 2 :=
  ⟨fun h => (mem_powersetCard.mp h).2,
   fun h => mem_powersetCard.mpr ⟨subset_univ _,h⟩⟩

-- Use disjoint fibers so repeated rows are always counted as distinct vertices.
private theorem count_union (P : Fin 21 → Row) (A : Rows) :
    (A.biUnion fun p => univ.filter (fun i => P i = p)).card =
      ∑ p ∈ A, (univ.filter fun i => P i = p).card := by
  apply card_biUnion
  intro a _ b _ ne
  exact disjoint_left.mpr fun _ ha hb =>
    ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

-- Pair supports in at most three labels all intersect. Hall thus allows
-- at most three indices among all their fibers together.
private theorem small_union (P : Fin 21 → Row)
    (hall : ∀ I : Finset (Fin 21), (∀ i ∈ I, ∀ j ∈ I, ¬ Disjoint (P i) (P j)) →
      I.card ≤ (I.biUnion P).card)
    (C : Row) (small : C.card ≤ 3) (A : Rows)
    (within : ∀ p ∈ A, p.card = 2 ∧ p ⊆ C) :
    (∑ p ∈ A, (univ.filter fun i => P i = p).card) ≤ 3 := by
  rw [← count_union]
  let I := A.biUnion fun p => univ.filter fun i => P i = p
  have inside {i} (h : i ∈ I) : (P i).card = 2 ∧ P i ⊆ C := by
    obtain ⟨p, hp, hi⟩ := mem_biUnion.mp h
    rw [(mem_filter.mp hi).2]
    exact within p hp
  have sub : I.biUnion P ⊆ C := by
    intro z hz
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp hz
    exact (inside hi).2 h
  refine (hall I ?_).trans ((card_le_card sub).trans small)
  intro i hi j hj dis
  have h := card_le_card (union_subset (inside hi).2 (inside hj).2)
  rw [card_union_of_disjoint dis, (inside hi).1, (inside hj).1] at h
  omega

-- All disjoint two-point families of the same size are equivalent.
-- Extend the two pointwise injections on the disjoint union to a permutation.
private theorem match_rows (A B : Rows)
    (same : A.card = B.card)
    (sz : ∀ p ∈ A, p.card = 2) (tz : ∀ p ∈ B, p.card = 2)
    (left : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → Disjoint p q)
    (right : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → Disjoint p q) :
    ∃ σ : Equiv.Perm (Fin 7), renameRows σ A = B := by
  classical
  let e : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simpa using same)
  let t (i : ↥A) : ↥i.val ≃ ↥(e i).val := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, sz _ i.property, tz _ (e i).property])
  let f : (Σ i : ↥A, ↥i.val) → Fin 7 := fun z => z.2.val
  let g : (Σ i : ↥A, ↥i.val) → Fin 7 := fun z => (t z.1 z.2).val
  have fi : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    change a.val = b.val at h
    have eq : i = j := by
      apply Subtype.ext
      by_contra ne
      exact disjoint_left.mp (left _ i.property _ j.property ne) a.property (h.symm ▸ b.property)
    subst j
    exact congrArg (fun v : ↥i.val => (⟨i, v⟩ : Σ j : ↥A, ↥j.val)) (Subtype.ext h)
  have gi : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    change (t i a).val = (t j b).val at h
    have eq : i = j := by
      apply e.injective
      apply Subtype.ext
      by_contra ne
      exact disjoint_left.mp (right _ (e i).property _ (e j).property ne)
        (t i a).property (h.symm ▸ (t j b).property)
    subst j
    exact congrArg (fun v : ↥i.val => (⟨i, v⟩ : Σ j : ↥A, ↥j.val)) ((t i).injective (Subtype.ext h))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g fi gi
  have moved (i : ↥A) : i.val.map σ.toEmbedding = (e i).val := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hz
      have h : σ a = (t i ⟨a,ha⟩).val := hσ ⟨i,⟨a,ha⟩⟩
      exact h.symm ▸ (t i ⟨a,ha⟩).property
    · rw [card_map, sz _ i.property, tz _ (e i).property]
  refine ⟨σ, ?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (moved ⟨q,hq⟩).symm ▸ (e ⟨q,hq⟩).property
  · intro hp
    obtain ⟨i, hi⟩ := e.surjective ⟨p,hp⟩
    exact mem_image.mpr ⟨i.val, i.property, (moved i).trans (congrArg Subtype.val hi)⟩

private theorem normalize (D : Rows) (sz : ∀ p ∈ D, p.card = 2)
    (dis : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → Disjoint p q) :
    ∃ σ : Equiv.Perm (Fin 7), renameRows σ D ∈ standard := by
  have n := card_le_univ (D.biUnion id)
  have pd : (D : Set Row).PairwiseDisjoint id := fun p hp q hq ne => dis p hp q hq ne
  rw [card_biUnion pd, Fintype.card_fin] at n
  have eq : (∑ p ∈ D, (id p).card) = ∑ _p ∈ D, (2 : ℕ) :=
    sum_congr rfl sz
  rw [eq, sum_const, smul_eq_mul] at n
  have choose : ∃ E ∈ standard, D.card = E.card ∧ (∀ p ∈ E, p.card = 2) ∧
      (∀ p ∈ E, ∀ q ∈ E, p ≠ q → Disjoint p q) := by
    rcases (show D.card = 0 ∨ D.card = 1 ∨ D.card = 2 ∨ D.card = 3 by omega) with h|h|h|h
    · refine ⟨d0, by decide, h.trans (by decide), ?_, ?_⟩ <;> simp [d0]
    · refine ⟨d1, by decide, h.trans (by decide), ?_, ?_⟩ <;> simp [d1]
    · refine ⟨d2, by decide, h.trans (by decide), ?_, ?_⟩ <;> simp [d2]
    · refine ⟨d3, by decide, h.trans (by decide), ?_, ?_⟩ <;> simp [d3]
  obtain ⟨E,he,same,tz,right⟩ := choose
  obtain ⟨σ,hσ⟩ := match_rows D E same sz tz dis right
  exact ⟨σ,hσ.symm ▸ he⟩

theorem start (P : Fin 21 → Row)
    (hall : ∀ I : Finset (Fin 21), (∀ i ∈ I, ∀ j ∈ I, ¬ Disjoint (P i) (P j)) →
      I.card ≤ (I.biUnion P).card)
    (low : 14 ≤ (univ.filter (fun i => (P i).card = 2)).card)
    (high : (univ.filter (fun i => (P i).card = 2)).card ≤ 19)
    (mult : ∀ p : Row, p.card = 2 → (univ.filter (fun i => P i = p)).card ≤ 2) :
    ∃ (σ : Equiv.Perm (Fin 7)) (D T : Rows),
      D ∈ standard ∧ T ⊆ pairs \ D ∧ Safe D T ∧
      14 ≤ 2 * D.card + T.card ∧ 2 * D.card + T.card ≤ 19 ∧
      Counts (fun i => (P i).map σ.toEmbedding) D T := by
  let F := fun p : Row => univ.filter fun i => P i = p
  let D := pairs.filter fun p => (F p).card = 2
  let T := pairs.filter fun p => (F p).card = 1
  have sz {p} (h : p ∈ D) : p.card = 2 := two.mp (mem_filter.mp h).1
  have tz {p} (h : p ∈ T) : p.card = 2 := two.mp (mem_filter.mp h).1
  have dbl {p} (h : p ∈ D) : (F p).card = 2 := (mem_filter.mp h).2
  have one {p} (h : p ∈ T) : (F p).card = 1 := (mem_filter.mp h).2
  have parts : Disjoint T D :=
    disjoint_left.mpr fun _ a b => by have := one a; have := dbl b; omega
  have dis (p) (hp : p ∈ D) (q) (hq : q ∈ D) (ne : p ≠ q) : Disjoint p q := by
    by_contra h
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
    have pos := card_pos.mpr (show (p ∩ q).Nonempty from ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩)
    have count := card_union_add_card_inter p q
    rw [sz hp,sz hq] at count
    have bad := small_union P hall (p ∪ q) (by omega) {p,q} (by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact ⟨sz hp, subset_union_left⟩
      · rw [mem_singleton.mp ha]
        exact ⟨sz hq, subset_union_right⟩)
    change (∑ a ∈ ({p,q} : Rows), (F a).card) ≤ 3 at bad
    simp [ne, dbl hp, dbl hq] at bad
  have safe : Safe D T := by
    intro a ha b hb ne d hd
    have ad : a ≠ d := fun eq => disjoint_left.mp parts ha (eq.symm ▸ hd)
    have bd : b ≠ d := fun eq => disjoint_left.mp parts hb (eq.symm ▸ hd)
    by_contra! h
    have bad := small_union P hall (a ∪ b ∪ d) (by omega) {a,b,d} (by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl|rfl|rfl
      · exact ⟨tz ha, subset_trans subset_union_left subset_union_left⟩
      · exact ⟨tz hb, subset_trans subset_union_right subset_union_left⟩
      · exact ⟨sz hd, subset_union_right⟩)
    change (∑ p ∈ ({a,b,d} : Rows), (F p).card) ≤ 3 at bad
    simp [ne, ad, bd, one ha, one hb, dbl hd] at bad
  have counted : Counts P D T := by
    intro p hp
    have bound : (F p).card ≤ 2 := mult p (two.mp hp)
    change (F p).card = _
    simp only [D,T,mem_filter,hp,true_and]
    split_ifs <;> omega
  have total : (univ.filter (fun i => (P i).card = 2)).card = 2 * D.card + T.card := by
    have all : univ.filter (fun i => (P i).card = 2) = (D ∪ T).biUnion F := by
      ext i
      constructor
      · intro hi
        have hp := two.mpr (mem_filter.mp hi).2
        have pos : 0 < (F (P i)).card :=
          card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
        have bound : (F (P i)).card ≤ 2 := mult (P i) (two.mp hp)
        refine mem_biUnion.mpr ⟨P i, ?_,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
        simp only [mem_union,D,T,mem_filter,hp,true_and]
        omega
      · intro hi
        obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hi
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [(mem_filter.mp hi).2]
        exact (mem_union.mp hp).elim sz tz
    have count : ((D ∪ T).biUnion F).card = ∑ p ∈ D ∪ T, (F p).card :=
      count_union P (D ∪ T)
    have dc : (∑ p ∈ D, (F p).card) = ∑ _p ∈ D, (2 : ℕ) := sum_congr rfl fun _ h => dbl h
    have tc : (∑ p ∈ T, (F p).card) = ∑ _p ∈ T, (1 : ℕ) := sum_congr rfl fun _ h => one h
    rw [all, count, sum_union parts.symm, dc, tc]
    simp [Nat.mul_comm]
  obtain ⟨σ, hσ⟩ := normalize D (fun _ h => sz h) dis
  have inj : Function.Injective (fun p : Row => p.map σ.toEmbedding) :=
    σ.finsetCongr.injective
  have renamed (A : Rows) (p : Row) : p.map σ.toEmbedding ∈ renameRows σ A ↔ p ∈ A :=
    ⟨fun h => by
      obtain ⟨q,hq,eq⟩ := mem_image.mp h
      exact inj eq ▸ hq,
     fun h => mem_image.mpr ⟨p,h,rfl⟩⟩
  refine ⟨σ,renameRows σ D,renameRows σ T,hσ,?_,?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact mem_sdiff.mpr ⟨two.mpr ((card_map _).trans (tz hp)),
      fun h => disjoint_left.mp parts hp ((renamed D p).mp h)⟩
  · intro a ha b hb ne d hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
    rw [← map_union, ← map_union, card_map]
    exact safe u hu v hv (fun e => ne (congrArg (fun p : Row => p.map σ.toEmbedding) e)) w hw
  · rw [renameRows, renameRows, card_image_of_injective _ inj,
      card_image_of_injective _ inj]
    exact low.trans_eq total
  · rw [renameRows, renameRows, card_image_of_injective _ inj,
      card_image_of_injective _ inj]
    exact total.symm.trans_le high
  · intro q hq
    obtain ⟨p, rfl⟩ := σ.finsetCongr.surjective q
    change p.map σ.toEmbedding ∈ pairs at hq
    have hp : p ∈ pairs := two.mpr (by simpa using two.mp hq)
    have eq (i : Fin 21) : (P i).map σ.toEmbedding = p.map σ.toEmbedding ↔ P i = p :=
      inj.eq_iff
    change (univ.filter fun i => (P i).map σ.toEmbedding = p.map σ.toEmbedding).card =
      (if p.map σ.toEmbedding ∈ renameRows σ D then 2
       else if p.map σ.toEmbedding ∈ renameRows σ T then 1 else 0)
    simp only [eq,renamed]
    exact counted p hp

end Pair21
end

section
namespace Pair21
open Finset

def Step (D : Rows) (all : Finset Rows) (U : Rows) (e : Row) : Prop :=
  ∃ σ : Equiv.Perm (Fin 7), renameRows σ D = D ∧ renameRows σ (U.erase e) ∈ all

def Rule (D : Rows) (all final : Finset Rows) (U : Rows) : Prop :=
  (∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ (∃ d ∈ D, (a ∪ b ∪ d).card < 4) ∧
      (14 < 2 * D.card + U.card → Step D all U a ∧ Step D all U b)) ∨
  ((2 * D.card + U.card ≤ 19 → U ∈ final) ∧
    (14 < 2 * D.card + U.card → ∀ e ∈ U, Step D all U e))

def Tree (D : Rows) (final : Finset Rows) : Prop :=
  ∃ all : Finset Rows, pairs \ D ∈ all ∧ ∀ U ∈ all, Rule D all final U

end Pair21
end

section
namespace Pair21
open Finset

theorem rename_id (U : Rows) : renameRows (Equiv.refl _) U = U := by
  simp [renameRows]

theorem rename_comp (σ τ : Equiv.Perm (Fin 7)) (U : Rows) :
    renameRows (σ.trans τ) U = renameRows τ (renameRows σ U) := by
  rw [renameRows,renameRows,renameRows,image_image]
  apply image_congr
  intro p _
  simp only [Function.comp_apply,map_map]
  rfl

theorem rename_card (σ : Equiv.Perm (Fin 7)) (U : Rows) :
    (renameRows σ U).card = U.card :=
  card_image_of_injective _ σ.finsetCongr.injective

theorem safe_map {D T : Rows} (safe : Safe D T) (σ : Equiv.Perm (Fin 7))
    (fixD : renameRows σ D = D) : Safe D (renameRows σ T) := by
  intro a ha b hb ne d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  rw [← fixD] at hd
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
  rw [← map_union,← map_union,card_map]
  exact safe x hx y hy (by rintro rfl; exact ne rfl) z hz

-- Each step deletes an ordinary pair that is absent from T. In a conflict
-- at least one of the two indicated pairs must be absent. Once the ground
-- set has the same size as T, a conflict is itself impossible.
theorem descend {D : Rows} {final : Finset Rows} (tree : Tree D final)
    (T : Rows) (sub : T ⊆ pairs \ D) (safe : Safe D T)
    (low : 14 ≤ 2 * D.card + T.card) (high : 2 * D.card + T.card ≤ 19) :
    ∃ σ : Equiv.Perm (Fin 7), renameRows σ D = D ∧ renameRows σ T ∈ final := by
  obtain ⟨all,top,rule⟩ := tree
  suffices ∀ n, ∀ U ∈ all, U.card = n → ∀ S : Rows, S ⊆ U → Safe D S → S.card = T.card →
      ∃ σ : Equiv.Perm (Fin 7), renameRows σ D = D ∧ renameRows σ S ∈ final by
    exact this _ _ top rfl T sub safe rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hU size S subset hs amount
    have le := card_le_card subset
    by_cases eq : S.card = U.card
    · have same : S = U := eq_of_subset_of_card_le subset eq.ge
      subst S
      rcases rule U hU with ⟨a,ha,b,hb,ne,⟨d,hd,bad⟩,_⟩ | ⟨done,_⟩
      · exact False.elim ((not_lt_of_ge (hs _ ha _ hb ne _ hd)) bad)
      · exact ⟨Equiv.refl _,rename_id D,by rw [rename_id]; exact done (by omega)⟩
    have large : 14 < 2 * D.card + U.card := by omega
    obtain ⟨e,he,miss,move⟩ : ∃ e ∈ U, e ∉ S ∧ Step D all U e := by
      rcases rule U hU with ⟨a,ha,b,hb,ne,⟨d,hd,bad⟩,next⟩ | ⟨_,next⟩
      · by_cases ina : a ∈ S
        · exact ⟨b,hb,fun inb => (not_lt_of_ge (hs _ ina _ inb ne _ hd)) bad,(next large).2⟩
        · exact ⟨a,ha,ina,(next large).1⟩
      · have gap : ∃ e ∈ U, e ∉ S := by
          by_contra h
          have back : U ⊆ S := by
            intro x hx
            by_contra miss
            exact h ⟨x,hx,miss⟩
          exact eq (congrArg card (Subset.antisymm subset back))
        obtain ⟨e,he,miss⟩ := gap
        exact ⟨e,he,miss,next large e he⟩
    obtain ⟨σ,hσ,edge⟩ := move
    have smaller : (renameRows σ (U.erase e)).card < n := by
      rw [rename_card,card_erase_of_mem he]
      omega
    have below : renameRows σ S ⊆ renameRows σ (U.erase e) :=
      image_subset_image (fun _ h => mem_erase.mpr ⟨fun eq => miss (eq ▸ h),subset h⟩)
    obtain ⟨τ,hτ,atEnd⟩ := ih _ smaller _ edge rfl _ below (safe_map hs σ hσ)
      ((rename_card σ S).trans amount)
    exact ⟨σ.trans τ,by rw [rename_comp,hσ,hτ],by rw [rename_comp]; exact atEnd⟩

end Pair21
end

section
namespace Pair21
open Finset
namespace Skeleton

-- Ordinary edge ij has code 7*i+j. All uses of a certificate are checked,
-- including preservation of the doubled pairs by the supplied permutation.
private def point (x : ℕ) : Fin 7 := ⟨x%7,Nat.mod_lt _ (by decide)⟩
def row (e : ℕ) : Row := {point (e/7),point e}
def decode (s : List ℕ) : Rows := (s.map row).toFinset

private def perm (v : ℕ) (x : Fin 7) : Fin 7 := point ((v >>> (3*x.val)) % 8)

private def tag (f : Fin 7 → Fin 7) (x : ℕ) : ℕ :=
  2 ^ (f (point (x/7))).val ||| 2 ^ (f (point x)).val

private def pack (f : Fin 7 → Fin 7) (s : List ℕ) : ℕ :=
  s.foldr (fun x m => m ||| 2 ^ tag f x) 0

private theorem in_pack (f : Fin 7 → Fin 7) (s : List ℕ) (k : ℕ) :
    (pack f s).testBit k = true ↔ ∃ x ∈ s, tag f x = k := by
  induction s with
  | nil => simp [pack]
  | cons x xs ih =>
    change (pack f xs ||| 2 ^ tag f x).testBit k = true ↔ _
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,ih,decide_eq_true_eq,
      List.mem_cons]
    grind

private def mask (m : ℕ) : Row := univ.filter fun i => m.testBit i.val

private theorem mapped (σ : Equiv.Perm (Fin 7)) (x : ℕ) :
    (row x).map σ.toEmbedding = mask (tag σ x) := by
  ext i
  simp [row,mask,tag,Nat.testBit_two_pow,Fin.val_inj]
  exact or_congr eq_comm eq_comm

private theorem ordinary (x : ℕ) : row x = mask (tag id x) := by
  ext i
  simp [row,mask,tag,Nat.testBit_two_pow,Fin.val_inj]
  exact or_congr eq_comm eq_comm

private theorem packed_eq (σ : Equiv.Perm (Fin 7)) (s t : List ℕ)
    (h : pack σ s = pack id t) : renameRows σ (decode s) = decode t := by
  ext a
  constructor
  · intro ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    have bit := (in_pack σ s (tag σ x)).mpr ⟨x,hx,rfl⟩
    rw [h,in_pack] at bit
    obtain ⟨y,hy,eq⟩ := bit
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨y,hy,by rw [ordinary y,eq,mapped]⟩)
  · intro ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have bit := (in_pack id t (tag id y)).mpr ⟨y,hy,rfl⟩
    rw [← h,in_pack] at bit
    obtain ⟨x,hx,eq⟩ := bit
    exact mem_image.mpr ⟨row x,List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩),
      by rw [mapped,eq,ordinary y]⟩

private def drop (s : List ℕ) (e : ℕ) := s.filter fun x => decide (row x ≠ row e)

private theorem decode_drop (s : List ℕ) (e : ℕ) :
    decode (drop s e) = (decode s).erase (row e) := by
  ext a
  simp only [decode,drop,List.mem_toFinset,List.mem_map,List.mem_filter,
    decide_eq_true_eq,mem_erase]
  constructor
  · rintro ⟨x,⟨hx,hne⟩,rfl⟩
    exact ⟨hne,x,hx,rfl⟩
  · rintro ⟨hne,x,hx,rfl⟩
    exact ⟨x,⟨hx,hne⟩,rfl⟩

inductive Branch where
  | split (a b left right : ℕ)
  | plain (terminal : Bool) (hints : List ℕ)

abbrev Node := List ℕ × Branch

private def terminal : Branch → Bool
  | .split .. => false
  | .plain b _ => b

def finals (t : List Node) : List (List ℕ) := (t.filter fun x => terminal x.2).map Prod.fst
def models (ss : List (List ℕ)) : Finset Rows := (ss.map decode).toFinset
private def domain (t : List Node) : Finset Rows := models (t.map Prod.fst)

private theorem in_domain {t : List Node} {v : Node} (h : v ∈ t) : decode v.1 ∈ domain t :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨v,h,rfl⟩,rfl⟩)

-- A hint stores the destination index in its low byte and the seven
-- images of the permutation in consecutive three-bit blocks above it.
private def checkEdge (d : List ℕ) (t : List Node) (s : List ℕ) (e h : ℕ) : Bool :=
  let f := perm (h >>> 8)
  match t[h%256]? with
  | none => false
  | some v =>
    decide (∀ i j, f i = f j → i = j) &&
    (pack f d == pack id d) && (pack f (drop s e) == pack id v.1)

private theorem edge_ok {d s : List ℕ} {t : List Node} {e h : ℕ}
    (ok : checkEdge d t s e h = true) :
    Step (decode d) (domain t) (decode s) (row e) := by
  unfold checkEdge at ok
  split at ok
  · contradiction
  rename_i v hv
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  let f := perm (h >>> 8)
  have inj : Function.Injective f := fun i j => ok.1.1 i j
  let σ := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩)
  refine ⟨σ,packed_eq σ d d ok.1.2,?_⟩
  rw [← decode_drop,packed_eq σ _ _ ok.2]
  exact in_domain (List.mem_of_getElem? hv)

private def checkAll (d : List ℕ) (t : List Node) (s : List ℕ) :
    List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | e :: es, h :: hs => checkEdge d t s e h && checkAll d t s es hs

private theorem all_ok {d s es hs : List ℕ} {t : List Node}
    (ok : checkAll d t s es hs = true) :
    ∀ e ∈ es, Step (decode d) (domain t) (decode s) (row e) := by
  induction es generalizing hs with
  | nil => simp
  | cons e es ih =>
    cases hs with
    | nil => simp [checkAll] at ok
    | cons h hs =>
      rw [checkAll,Bool.and_eq_true] at ok
      intro x hx
      rcases List.mem_cons.mp hx with rfl | xt
      · exact edge_ok ok.1
      · exact ih ok.2 x xt

def checkRule (d : List ℕ) (t : List Node) (v : Node) : Bool :=
  let D := decode d
  let U := decode v.1
  let n := 2*D.card + U.card
  match v.2 with
  | .split a b x y =>
    decide (row a ∈ U ∧ row b ∈ U ∧ row a ≠ row b ∧
      ∃ q ∈ D, (row a ∪ row b ∪ q).card < 4) &&
      (decide (n ≤ 14) || (checkEdge d t v.1 a x && checkEdge d t v.1 b y))
  | .plain f hs =>
    (decide (19 < n) || f) && (decide (n ≤ 14) || checkAll d t v.1 v.1 hs)

theorem rule_ok {d : List ℕ} {t : List Node} {v : Node} (hv : v ∈ t)
    (ok : checkRule d t v = true) :
    Rule (decode d) (domain t) (models (finals t)) (decode v.1) := by
  rcases v with ⟨s,_|_⟩
  · rename_i a b x y
    simp only [checkRule,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨ha,hb,ne,bad⟩,go⟩ := ok
    refine Or.inl ⟨row a,ha,row b,hb,ne,bad,fun gt => ?_⟩
    have steps := go.resolve_left (not_le_of_gt gt)
    exact ⟨edge_ok steps.1,edge_ok steps.2⟩
  · rename_i f hs
    simp only [checkRule,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    refine Or.inr ⟨fun le => ?_,fun gt e he => ?_⟩
    · have yes := ok.1.resolve_left (not_lt_of_ge le)
      apply List.mem_toFinset.mpr
      apply List.mem_map.mpr
      exact ⟨s,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hv,yes⟩,rfl⟩,rfl⟩
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      exact all_ok (ok.2.resolve_left (not_le_of_gt gt)) u hu

def initial (d : List ℕ) : List Node → Bool
  | [] => false
  | v :: _ => decide (pairs \ decode d = decode v.1)

theorem tree_ok (d : List ℕ) (t : List Node) (start : initial d t = true)
    (valid : t.all (checkRule d t) = true) :
    Tree (decode d) (models (finals t)) := by
  refine ⟨domain t,?_,?_⟩
  · cases t with
    | nil => simp [initial] at start
    | cons v vs =>
      rw [initial,decide_eq_true_eq] at start
      rw [start]
      exact in_domain (List.mem_cons_self)
  · intro u hu
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
    exact rule_ok hv (List.all_eq_true.mp valid v hv)

end Skeleton
end Pair21

namespace Pair21
open Skeleton

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part0_0 : List Node := [
  ([1,2,9,3,10,17,4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain false [449218561,449204225,449186305,448960513,448826113,448811777,446078977,445025281,445010945,444767233,415672321,407276801,407262465,407018753,404137217,113684481,46566913,46552577,46308865,43427329,13020673]),
  ([2,9,3,10,17,4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain false [449218562,449216770,449103874,448971266,449218563,447154178,446104066,448301059,447154179,424101890,415711746,432703491,424101891,423184387,180848642,113738242,248285187,180848643,179931139,164333571]),
  ([9,3,10,17,4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449218564,449218565,449218566,449204230,448301061,448301062,448286726,449218567,432703493,432703494,432689158,441878535,432703495,248285189,248285190,248270854,317097991,248285191,240945159]),
  ([2,9,3,10,4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449204230,449055494,448829702,448826118,447154183,446104071,445914119,445684743,425134087,416743943,416553991,416324615,449218568,182913031,115802631,115612679,115383303,390498312,317097992]),
  ([3,10,17,4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449218569,449216777,449186313,448301065,448299273,448268809,449218570,432703497,432701705,432671241,441878538,432703498,248285193,248283401,248252937,317097994,248285194,240945162]),
  ([9,10,17,4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449218569,449103881,448960521,449218571,449218572,449204236,448960524,441878539,441878540,441864204,441620492,449218573,317097995,317097996,317083660,316839948,390498317,317097997]),
  ([9,3,17,4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449216777,449103881,449218574,448301068,447152396,449218575,449102095,433621004,425132300,441878543,433259023,449218576,250120204,182911244,317097999,249758223,390498320,317098000]),
  ([9,3,10,17,4,11,18,5,12,19,26,33,6,13,20,27,34,41],.plain true [449218570,448960524,449102095,449059087,446208012,446104079,446046735,432703501,432703504,432689168,449218577,448301073,256542733,256542736,256528400,390498321,322603025,449218578]),
  ([2,9,3,10,4,11,18,25,5,12,19,26,6,13,20,27,34,41],.plain true [449204240,449055504,448829712,448826128,429477904,420039440,419849488,428909840,414797840,405359376,405169424,414229776,182913042,115802642,96742930,96513554,84356626,69676562])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part0_1 : List Node := [
  ([10,17,4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449218579,449204243,449218580,449218581,449204245,449218582,441878548,441878549,441864213,441878550,449218583,317098004,317098005,317083669,317098006,390498327,317098007]),
  ([3,10,17,4,11,18,5,12,19,26,33,6,13,20,27,34,41],.plain true [449218582,449216790,449186326,448301078,448299286,448268822,432703511,432701719,432671255,449218584,448301080,256542743,256540951,256510487,390498328,322603032,449218585]),
  ([9,10,17,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449218580,449103892,448960532,447154196,446078996,445964308,449218586,449218587,449204251,448960539,446079003,390498330,390498331,390483995,390240283,387358747,449218588]),
  ([9,10,17,4,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449218581,449103893,448960534,447154196,449218589,449103901,441878555,449218590,449218591,449103903,449218592,324438043,390498334,390498335,390383647,390498336,449218593]),
  ([9,10,17,4,11,18,25,5,12,19,26,6,13,20,27,34,41],.plain true [449218583,449103895,448960535,446079003,449218592,449204256,448960544,416718875,441878560,441864224,441620512,317098012,317098017,317083681,316839969,449218594,441878562]),
  ([9,3,4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449186323,448960531,448301085,447939101,447881757,447777821,433621021,433259037,433201693,433097757,449218595,250120221,249758237,249700893,249596957,390498339,317098019]),
  ([9,3,17,4,11,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449200661,449103894,447881757,446208022,446104093,449218596,433621023,425132320,423239968,449218597,448286757,257460255,190251296,188358944,390498341,389566501,449218598]),
  ([9,3,17,4,11,18,25,5,12,19,26,6,13,20,27,34,41],.plain true [449216791,449103895,449218595,447268895,447152415,448286757,438389541,415944735,415711775,424286501,423709477,250120225,182911265,317098022,249758246,449218599,441878567]),
  ([9,3,10,17,4,11,18,5,12,19,33,6,13,20,27,34,41],.plain true [449218584,448960542,422661152,422603808,446208032,446104101,446046757,416847904,407194405,407137061,404040472,250120226,250120231,250105895,87127074,159609895,137589799]),
  ([9,3,10,17,4,11,18,5,12,19,26,33,6,13,20,27,34],.plain true [449218585,448960545,449102118,449059110,446208033,446104102,446046758,282892321,215810598,215753254,137589799,135754791,106731553,98370086,98312742,20149287,18314279])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part0_2 : List Node := [
  ([17,4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449218600,449218601,449216809,449218602,449103914,441878569,441876777,441878570,441763882,449218603,317098025,317096233,317098026,316983338,390498347,317098027]),
  ([10,17,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449218601,449204265,448301097,447240233,449218604,449218605,449218606,449204270,449218607,448301103,390498349,390498350,390484014,390498351,389580847,449218608]),
  ([10,17,4,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449216809,449204266,448301097,448268842,449218609,441878574,432701742,449218610,449218611,448299315,324438062,256540974,390498354,390498355,389579059,449218612]),
  ([10,17,4,11,18,5,12,19,26,33,6,13,20,27,34,41],.plain true [449103914,449075242,449218604,449218609,449204273,441878575,441878579,441864243,449218613,449218614,324438063,324438067,324423731,390498357,390498358,449218615]),
  ([10,17,4,11,18,25,5,12,19,26,6,13,20,27,34,41],.plain true [449218603,449204267,448301103,448299315,448270643,449218614,433621039,433619251,433590579,441878582,317098032,317098036,317083700,317098039,449218616,441878584]),
  ([3,10,17,4,11,18,5,12,19,33,6,13,20,27,34,41],.plain true [449218613,449216821,449186357,448301110,448299318,448268854,433621046,433619254,433588790,449218617,250120248,250118456,250087992,449218618,449218619,441878587]),
  ([3,10,17,4,11,18,5,12,19,26,33,6,13,20,27,34],.plain true [449218615,449216823,449186359,448301111,448299319,448268855,299665463,299663671,299633207,441878587,365725755,240945207,240943415,240912951,250120251,248285243]),
  ([9,10,17,11,18,25,12,19,26,33,6,13,20,27,34,41],.plain true [449218605,449103917,448960557,447154221,446079021,445964333,424101933,415672365,415557677,413607981,449218620,449218621,449204285,448960573,446079037,415672381]),
  ([9,10,17,11,18,25,5,19,26,33,6,13,20,27,34,41],.plain true [449218606,449103918,448960559,447154222,446208047,445978671,424101933,449218622,449103934,447154238,390498365,449218623,449218624,449103936,447154240,449218625]),
  ([9,10,17,11,18,25,5,12,19,26,33,6,13,20,27,34],.plain true [449218608,449103920,448960560,447154224,446079024,445964336,415672381,449218625,449204289,448960577,446079041,122071101,390498369,390484033,390240321,387358785])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part0_3 : List Node := [
  ([9,10,17,4,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [448268842,449103921,449075249,446208041,449218626,441878590,449218627,449204291,449218628,449218629,324438078,390498371,390484035,390498372,390498373,449218630]),
  ([9,10,17,4,18,25,5,19,26,33,6,13,20,27,34,41],.plain true [432701742,432357678,448960565,447154222,449218627,449103939,425134126,441878595,441763907,413745973,317098047,164331839,449218631,449103943,430522695,423182663]),
  ([9,10,17,4,18,25,5,12,26,33,6,13,20,27,34,41],.plain true [449218610,449103923,441735219,447268911,449204291,449103940,416847919,441878595,441620548,449218632,324438080,390498375,317083719,449218633,449218634,441864266]),
  ([9,10,17,4,18,25,5,12,19,26,6,13,20,27,34,41],.plain true [448299315,448069939,448960566,446107694,449218629,449103941,425134142,413745973,449218632,449103944,324438081,254361927,390498378,390383690,449218635,449218636]),
  ([9,10,17,4,18,25,5,12,19,26,33,6,13,20,27,34],.plain true [449218612,449103924,448960567,447154224,449218630,449103942,425134144,423182663,441864266,441634890,449218636,115806272,188301639,324423754,324194378,390498380]),
  ([9,10,17,4,11,18,25,5,12,19,26,6,13,20,27,41],.plain true [449218616,449103928,448960568,446079039,449218635,449204299,448960587,416718913,441878604,441864268,441620556,123117633,324438092,324423756,324180044,11105082]),
  ([9,3,4,11,18,25,5,12,19,26,6,13,20,27,34,41],.plain true [449186347,448960555,448301124,447939140,447881796,447777860,433621060,433259076,433201732,433097796,250120262,249758278,249700934,249596998,449218637,441878605]),
  ([9,3,17,4,11,5,12,19,26,33,6,13,20,27,34,41],.plain true [449200689,448974897,446716977,445030705,444910641,433621064,432226888,429402696,430001224,427992392,257460296,256066120,253241928,253840456,251831624,449218638]),
  ([9,3,17,4,11,25,5,12,19,33,6,13,20,27,34,41],.plain true [449200691,441634867,447881795,446208054,446104132,430001224,425248836,416613174,414722632,449218639,257460298,249889098,188358988,165760076,449218640,441762128]),
  ([9,3,17,4,11,25,5,12,19,26,33,6,13,20,27,34],.plain true [449200692,449103927,447881798,446208055,446104134,449218638,433621065,359072074,356262218,441762128,438966608,181164105,182911306,180101450,249758288,245113424])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part0_4 : List Node := [
  ([9,3,17,4,11,18,25,5,12,19,26,6,13,20,27,41],.plain true [449216824,449103928,449218637,312266823,311919175,160197708,159622476,415944778,415711818,424286544,423709520,122343498,122110538,112992848,188828496,11246651]),
  ([4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449218641,449216849,449186385,448826193,441878609,441876817,441846353,441486161,449218642,317098065,317096273,317065809,316705617,390498386,317098066]),
  ([17,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449218641,449218643,449218644,449103956,449218645,449218646,449218647,449103959,449218648,390498389,390498390,390498391,390383703,390498392,449218649]),
  ([17,4,11,25,5,12,19,26,33,6,13,20,27,34,41],.plain true [449186385,449218644,449216852,449218650,441878615,441876823,449218651,449218652,449218653,324438103,324436311,390498395,390498396,390498397,449218654]),
  ([17,4,11,18,25,5,12,19,26,6,13,20,27,34,41],.plain true [449218642,449218648,449216856,449218653,449103965,441878616,441876824,441878621,441763933,317098073,317096281,317098078,316983390,449218655,441878623]),
  ([10,17,11,18,5,12,19,26,33,6,13,20,27,34,41],.plain true [449103956,447914068,446107732,446079060,449218656,449218657,449204321,446881889,445964385,390498400,390498401,390484065,388161633,387244129,449218658]),
  ([10,17,11,18,25,12,19,26,33,6,13,20,27,34,41],.plain true [449218645,449204309,448301141,447240277,449218656,432703573,424302677,441878624,432703584,449218659,449218660,449204324,449218661,448301157,432703589]),
  ([10,17,11,18,25,5,19,26,33,6,13,20,27,34,41],.plain true [449218646,449204311,448301142,448286807,449218657,432703573,432671323,449218662,448301158,390498404,449218663,449218664,449218665,448301161,449218666]),
  ([10,17,11,18,25,5,12,19,33,6,13,20,27,34,41],.plain true [449103959,449075287,448301144,447240280,446881889,441878624,449218662,449204326,449218667,390498405,390498409,390484073,449218668,449218669,449218670]),
  ([10,17,11,18,25,5,12,19,26,33,6,13,20,27,34],.plain true [449218649,449204313,448301145,447240281,449218658,432703589,449218666,449204330,449218670,448301166,256542821,390498410,390484074,390498414,389580910]),
  ([10,17,4,18,5,12,19,26,33,6,13,20,27,34,41],.plain true [449102164,449204314,446107732,447220570,441878630,440041830,449218671,449218672,448299376,324438118,322601318,390498415,390498416,389579120,449218673])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part0_5 : List Node := [
  ([10,17,4,18,25,5,12,26,33,6,13,20,27,34,41],.plain true [449216855,441848151,448301143,440011351,449218671,433606743,432685655,441864303,432671343,324438120,248267368,240913000,449218674,448299378,432671346]),
  ([10,17,4,18,25,5,12,19,33,6,13,20,27,34,41],.plain true [449102167,449204316,448301144,448268893,449218672,441878625,432701798,441864303,449218675,324438121,256541034,390498418,449218676,449218677,449218678]),
  ([10,17,4,18,25,5,12,19,26,33,6,13,20,27,34],.plain true [449216857,449204318,448301145,448268894,449218673,433621097,432701801,432671346,449218678,448299382,257460329,256541033,256510578,390498422,389579126]),
  ([10,17,4,11,18,5,12,19,33,6,13,20,27,34,41],.plain true [449103963,449075291,446881889,449218672,449204336,424861793,441878640,441864304,449218679,317098092,317098100,317083764,449218680,449218681,441878649]),
  ([10,17,4,11,18,5,12,19,26,6,13,20,27,34,41],.plain true [449103965,449075293,445964385,448299376,448270704,441878635,441878643,441864307,449218679,324438126,324438134,324423798,390498425,449218682,449218683]),
  ([10,17,4,11,18,5,12,19,26,33,6,13,20,27,34],.plain true [449103966,449075294,449218658,449218673,449204337,441878637,441878645,441864309,441878649,449218683,250120301,324438133,324423797,324438137,390498427]),
  ([10,17,4,11,18,25,5,12,19,26,6,13,20,27,41],.plain true [449218655,449204319,448301164,448299380,448270708,449218682,433621102,433619318,433590646,441878651,257460334,257458550,257429878,324438139,449218684]),
  ([3,10,17,4,11,18,5,12,19,6,13,20,27,34,41],.plain true [449218679,449216887,449186423,448301175,448299383,448268919,432703607,432701815,432671351,248285308,248283516,248253052,211889788,210054780,202714748]),
  ([3,10,17,4,11,18,5,12,19,33,6,13,20,34,41],.plain true [449218680,449216888,449186424,448301178,448299386,448268922,433621114,433619322,433588858,211889788,250120314,250118522,250088058,94449276,87109244]),
  ([3,10,17,4,11,18,5,12,19,33,6,13,20,27,41],.plain true [449218681,449216889,449186425,389580921,389579129,389548665,433621115,433619323,433588859,210054780,256542843,256541051,256510587,94449276,449218685]),
  ([9,10,17,11,18,25,12,19,26,33,13,20,27,34,41],.plain true [449218659,449103971,448960611,447154275,446079075,445964387,424101987,415672419,415557731,413608035,180848739,113684579,113569891,111620195,88567907])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part0_6 : List Node := [
  ([9,10,17,11,18,25,12,19,26,33,6,20,27,34,41],.plain true [449218660,449103972,448960613,447154276,446208101,445978725,424101988,415930469,415586405,413751397,180848739,449218686,449103998,447154302,424102014]),
  ([9,10,17,11,18,25,5,26,33,6,13,20,27,34,41],.plain true [432671323,449103974,449075302,447268966,447240294,445964395,415930453,449218687,448301183,390498430,449218688,449204352,449218689,448301185,449218690]),
  ([9,10,17,11,18,25,5,19,26,33,6,20,27,34,41],.plain true [449218663,449103975,448960620,447154279,446208108,445978732,424101988,449218688,449104000,447154304,189220964,390498432,390383744,388434048,88834936]),
  ([9,10,17,11,18,25,5,19,26,33,6,13,27,34,41],.plain true [449218664,449103977,390355049,447268969,388520041,445978733,424331365,449204352,449104001,447268993,122329189,390498432,390240385,387487873,449218691]),
  ([9,10,17,11,18,25,5,19,26,33,6,13,20,27,34],.plain true [449218666,449103978,448960622,447154282,446208110,445978734,415715428,449218690,449104002,447154306,189220990,88834936,449218691,449104003,447154307]),
  ([9,10,17,4,5,12,19,26,33,6,13,20,27,34,41],.plain true [447220570,446761818,446718810,446079059,441878655,449218692,449204356,448960644,436637055,324438143,390498436,390484100,390240388,319196543,449218693]),
  ([9,10,17,4,25,5,19,26,33,6,13,20,27,34,41],.plain true [440025687,439697766,449075312,446222423,449218692,425248870,423240068,449218694,421200752,324438144,237846912,449218695,449218696,430637447,430637448]),
  ([9,10,17,4,25,5,12,19,33,6,13,20,27,34,41],.plain true [448268893,449103983,449075311,446208088,448960644,416604267,449218694,449204358,449218697,324438145,390498440,390484104,449218698,449218699,449218700]),
  ([9,10,17,4,25,5,12,19,26,6,13,20,27,34,41],.plain true [448268892,448070000,448012656,446208086,436637055,433621119,421200752,421143408,449218697,324438146,245170823,245113479,390498443,235703682,361532555]),
  ([9,10,17,4,25,5,12,19,26,33,6,13,20,27,34],.plain true [448268894,449103985,449075313,446208089,449218693,433621121,430637448,430580104,449218700,361532555,257460353,254476680,254419336,390498444,244092043]),
  ([9,10,17,4,18,25,5,19,26,33,6,13,27,34,41],.plain true [432701800,432357738,316954740,447268969,449218695,449104008,425248873,441878663,441763976,413860729,115906668,164446592,316840074,449218701,441878669])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part0_7 : List Node := [
  ([9,10,17,4,18,25,5,12,26,6,13,20,27,34,41],.plain true [432671343,449103987,441735283,446222438,421143408,449104009,416847974,413860720,441620617,324438147,390498445,375804045,449218702,449218703,441864335]),
  ([9,10,17,4,18,25,5,12,26,33,6,13,20,34,41],.plain true [449218674,390383730,316840050,447268973,449204360,390254728,350658669,441878664,375560328,449218702,115662957,324323464,316954760,390383758,316840078]),
  ([9,10,17,4,18,25,5,12,26,33,6,13,20,27,41],.plain true [448299378,449103989,441735286,387502185,430580103,449104011,416847982,423297416,441620620,449218703,190367873,120259449,317083789,390383758,449218704]),
  ([9,10,17,4,18,25,5,12,19,26,6,13,20,27,41],.plain true [448299380,448070004,448960634,446107751,235703682,235244930,425134210,287015796,449218703,449104015,190253186,169575284,390498447,390383759,84647034]),
  ([9,10,17,4,18,25,5,12,19,26,6,13,20,27,34],.plain true [448299382,448070006,448960635,446107754,361532555,361073803,416747648,279675764,441864335,441634959,115806339,103515018,390498448,390383760,84647034]),
  ([9,3,4,11,18,25,5,12,19,26,6,13,20,27,41],.plain true [449186399,448960607,448301194,447939210,447881866,447777930,433621132,433259148,433201804,433097868,257460364,257098380,257041036,256937100,10956413]),
  ([9,3,17,4,11,5,12,19,26,33,6,13,20,27,34],.plain true [449200753,448974961,446717041,445030769,444910705,433621134,432226958,429402766,430001294,427992462,257460366,256066190,253241998,253840526,251831694]),
  ([9,3,17,4,11,25,5,12,19,6,13,20,27,34,41],.plain true [449200755,441634931,423648646,437950579,428510342,419620211,415930502,406146163,405171315,257460368,249889168,246161808,214013328,210285968,202714768]),
  ([9,3,17,4,11,25,5,12,19,33,6,13,20,27,41],.plain true [449200757,441634934,447881864,320510070,387383944,243443341,425248908,416613243,414722702,210285968,122329228,122110606,120202107,96572816,449218705]),
  ([11,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true []),
  ([4,11,18,25,5,12,19,26,6,13,20,27,34,41],.plain true []),
  ([17,18,25,5,12,19,26,33,6,13,20,27,34,41],.plain true []),
  ([17,11,25,5,12,19,26,33,6,13,20,27,34,41],.plain true []),
  ([17,11,18,25,12,19,26,33,6,13,20,27,34,41],.plain true []),
  ([17,11,18,25,5,19,26,33,6,13,20,27,34,41],.plain true []),
  ([17,11,18,25,5,12,26,33,6,13,20,27,34,41],.plain true []),
  ([17,11,18,25,5,12,19,26,6,13,20,27,34,41],.plain true []),
  ([17,11,18,25,5,12,19,26,33,6,13,20,27,34],.plain true []),
  ([17,4,11,5,12,19,26,33,6,13,20,27,34,41],.plain true []),
  ([17,4,11,25,5,12,26,33,6,13,20,27,34,41],.plain true []),
  ([17,4,11,25,5,12,19,33,6,13,20,27,34,41],.plain true []),
  ([17,4,11,25,5,12,19,26,6,13,20,27,34,41],.plain true []),
  ([17,4,11,25,5,12,19,26,33,6,13,20,27,34],.plain true []),
  ([17,4,11,18,25,5,12,19,26,6,13,20,27,41],.plain true []),
  ([10,17,11,18,12,19,26,33,6,13,20,27,34,41],.plain true []),
  ([10,17,11,18,5,19,26,33,6,13,20,27,34,41],.plain true []),
  ([10,17,11,18,5,12,19,26,33,6,13,20,27,34],.plain true []),
  ([10,17,11,18,25,12,19,26,33,13,20,27,34,41],.plain true []),
  ([10,17,11,18,25,12,19,26,33,6,20,27,34,41],.plain true []),
  ([10,17,11,18,25,12,19,26,33,6,13,20,34,41],.plain true []),
  ([10,17,11,18,25,5,19,33,6,13,20,27,34,41],.plain true []),
  ([10,17,11,18,25,5,19,26,33,6,20,27,34,41],.plain true []),
  ([10,17,11,18,25,5,19,26,33,6,13,27,34,41],.plain true []),
  ([10,17,11,18,25,5,19,26,33,6,13,20,34,41],.plain true []),
  ([10,17,11,18,25,5,19,26,33,6,13,20,27,34],.plain true []),
  ([10,17,11,18,25,5,12,19,6,13,20,27,34,41],.plain true []),
  ([10,17,11,18,25,5,12,19,33,6,13,20,34,41],.plain true []),
  ([10,17,11,18,25,5,12,19,33,6,13,20,27,41],.plain true []),
  ([10,17,11,18,25,5,12,19,33,6,13,20,27,34],.plain true []),
  ([10,17,4,18,5,12,26,33,6,13,20,27,34,41],.plain true []),
  ([10,17,4,18,5,12,19,33,6,13,20,27,34,41],.plain true []),
  ([10,17,4,18,5,12,19,26,33,6,13,20,27,34],.plain true []),
  ([10,17,4,18,25,5,12,26,33,6,13,20,34,41],.plain true []),
  ([10,17,4,18,25,5,12,19,6,13,20,27,34,41],.plain true []),
  ([10,17,4,18,25,5,12,19,33,6,13,20,34,41],.plain true []),
  ([10,17,4,18,25,5,12,19,33,6,13,20,27,41],.plain true []),
  ([10,17,4,18,25,5,12,19,33,6,13,20,27,34],.plain true []),
  ([10,17,4,11,18,5,12,19,6,13,20,27,34,41],.plain true []),
  ([10,17,4,11,18,5,12,19,33,6,13,20,34,41],.plain true []),
  ([10,17,4,11,18,5,12,19,33,6,13,20,27,41],.plain true [])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part0_8 : List Node := [
  ([10,17,4,11,18,5,12,19,26,6,13,20,27,41],.plain true []),
  ([10,17,4,11,18,5,12,19,26,6,13,20,27,34],.plain true []),
  ([10,17,4,11,18,25,5,12,19,26,6,13,20,27],.plain true []),
  ([3,10,17,4,11,18,5,12,19,33,6,13,20,27],.plain true []),
  ([9,10,17,11,18,25,12,19,26,33,6,27,34,41],.plain true []),
  ([9,10,17,11,18,25,5,33,6,13,20,27,34,41],.plain true []),
  ([9,10,17,11,18,25,5,26,33,6,20,27,34,41],.plain true []),
  ([9,10,17,11,18,25,5,26,33,6,13,20,34,41],.plain true []),
  ([9,10,17,11,18,25,5,26,33,6,13,20,27,34],.plain true []),
  ([9,10,17,11,18,25,5,19,26,33,6,13,27,34],.plain true []),
  ([9,10,17,4,5,19,26,33,6,13,20,27,34,41],.plain true []),
  ([9,10,17,4,5,12,19,26,33,6,13,20,27,34],.plain true []),
  ([9,10,17,4,25,5,19,33,6,13,20,27,34,41],.plain true []),
  ([9,10,17,4,25,5,19,26,33,6,13,27,34,41],.plain true []),
  ([9,10,17,4,25,5,19,26,33,6,13,20,34,41],.plain true []),
  ([9,10,17,4,25,5,12,19,6,13,20,27,34,41],.plain true []),
  ([9,10,17,4,25,5,12,19,33,6,13,20,34,41],.plain true []),
  ([9,10,17,4,25,5,12,19,33,6,13,20,27,41],.plain true []),
  ([9,10,17,4,25,5,12,19,33,6,13,20,27,34],.plain true []),
  ([9,10,17,4,18,25,5,19,26,33,6,13,27,41],.plain true []),
  ([9,10,17,4,18,25,5,12,26,6,13,20,34,41],.plain true []),
  ([9,10,17,4,18,25,5,12,26,6,13,20,27,41],.plain true []),
  ([9,10,17,4,18,25,5,12,26,33,6,13,20,27],.plain true []),
  ([9,3,17,4,11,25,5,12,19,33,6,13,20,27],.plain true [])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def nodes0 : List Node := part0_0 ++ (part0_1 ++ (part0_2 ++ (part0_3 ++ (part0_4 ++ (part0_5 ++ (part0_6 ++ (part0_7 ++ (part0_8))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok0_0 : part0_0.all (checkRule [] nodes0) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok0_1 : part0_1.all (checkRule [] nodes0) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok0_2 : part0_2.all (checkRule [] nodes0) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok0_3 : part0_3.all (checkRule [] nodes0) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok0_4 : part0_4.all (checkRule [] nodes0) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok0_5 : part0_5.all (checkRule [] nodes0) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok0_6 : part0_6.all (checkRule [] nodes0) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok0_7 : part0_7.all (checkRule [] nodes0) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok0_8 : part0_8.all (checkRule [] nodes0) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem checked0 : nodes0.all (checkRule [] nodes0) = true := by
  change (part0_0 ++ (part0_1 ++ (part0_2 ++ (part0_3 ++ (part0_4 ++ (part0_5 ++ (part0_6 ++ (part0_7 ++ (part0_8))))))))).all (checkRule [] nodes0) = true
  simp only [List.all_append,ok0_0,ok0_1,ok0_2,ok0_3,ok0_4,ok0_5,ok0_6,ok0_7,ok0_8,Bool.and_true]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
def finalCodes0 : List (List ℕ) := finals nodes0
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
def final0 : Finset Rows := models finalCodes0

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
theorem tree0 : Tree d0 final0 := by
  rw [show d0 = decode [] by decide +kernel]
  exact tree_ok [] nodes0 (by decide +kernel) checked0

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part1_0 : List Node := [
  ([2,9,3,10,17,4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.split 2 9 449218561 449216769),
  ([9,3,10,17,4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.split 3 10 449218562 449218563),
  ([9,10,17,4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.split 4 11 449218564 449218565),
  ([9,3,17,4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.split 4 11 448301061 447152389),
  ([9,10,17,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.split 5 12 449218566 449218567),
  ([9,10,17,4,18,25,5,12,19,26,33,6,13,20,27,34,41],.split 5 12 441878535 449218568),
  ([9,10,17,11,18,25,12,19,26,33,6,13,20,27,34,41],.split 6 13 449218569 449218570),
  ([9,10,17,11,18,25,5,19,26,33,6,13,20,27,34,41],.split 6 13 390498314 449218571),
  ([9,10,17,4,18,25,5,19,26,33,6,13,20,27,34,41],.split 6 13 317097995 164331787),
  ([9,10,17,11,18,25,12,19,26,33,13,20,27,34,41],.plain true [449218572,449103884,449218575,447154188,448301071,447154191,424101900,432703503,424101903,423184399,180848652,248285199,180848655,179931151,164333583]),
  ([9,10,17,11,18,25,12,19,26,33,6,20,27,34,41],.plain true [449218573,449103885,449218576,447154189,448301072,447154192,424101901,432703504,424101904,423184400,180848652,449218579,449103891,447154195,424101907]),
  ([9,10,17,11,18,25,5,19,26,33,6,20,27,34,41],.plain true [449218574,449103886,449218577,447154190,448301073,447154193,424101901,449218580,449103892,447154196,189220877,390498324,390383636,388433940,164331794]),
  ([10,17,11,18,25,12,19,26,33,13,20,27,34,41],.plain true [449218581,449218583,448301077,448301079,449218587,432703509,432703511,441878555,432703515,248285205,248285207,317098011,248285211,240945179]),
  ([10,17,11,18,25,12,19,26,33,6,20,27,34,41],.plain true [449218582,449218584,448301078,448301080,449218588,432703510,432703512,441878556,432703516,248285205,248283418,449218590,448301086,432703518]),
  ([10,17,11,18,25,5,19,26,33,6,20,27,34,41],.plain true [317096214,449218585,314343702,448301081,449218589,432703510,299663641,449218591,448301087,256542742,240943385,390498335,389580831,240943389]),
  ([9,10,11,18,25,12,19,26,33,13,20,27,34,41],.plain true [449218583,449103895,447154203,449218592,449103904,425134107,441878560,433391648,449218595,182913051,317098016,249890848,390498339,317098019]),
  ([9,10,11,18,25,12,19,26,33,6,20,27,34,41],.plain true [449218584,449103896,447154204,449218593,449103905,425134108,441878561,433391649,449218596,182913051,449218597,449103909,449218598,441878566]),
  ([9,10,11,18,25,5,19,26,33,6,20,27,34,41],.plain true [449218585,449103897,447154205,449218594,449103906,425134108,449218599,449103911,449218600,190253084,390498343,390383655,390498344,449218601]),
  ([9,10,4,18,25,5,19,26,33,6,20,27,34,41],.plain true [449218586,449103898,447154205,449218602,449103914,425134109,441878570,441763882,289112361,182913053,317098026,316983338,171671849,164331817])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part1_1 : List Node := [
  ([9,10,17,11,18,25,12,19,26,33,6,27,34,41],.plain true [248283418,449103902,449218597,447268894,448301093,447154214,424331294,432703525,425134118,423299110,181192727,449218603,448301099,432703531]),
  ([9,10,17,11,18,25,5,26,33,6,20,27,34,41],.plain true [299663641,449103903,449218599,447268895,448301095,447154216,424331288,449218604,448301100,189450270,449218605,449218606,448301102,224198954]),
  ([17,11,18,25,12,19,26,33,13,20,27,34,41],.plain true [449218607,449218609,449218611,449103923,441878577,441878579,441763891,449218614,317098033,317098035,316983347,390498358,317098038]),
  ([17,11,18,25,12,19,26,33,6,20,27,34,41],.plain true [449218608,449218610,449218612,449103924,441878578,441878580,441763892,449218615,317098033,317096245,316981557,449218616,441878584]),
  ([10,11,18,25,12,19,26,33,13,20,27,34,41],.plain true [449218607,448301107,449218617,449218620,433621043,441878585,441878588,449218623,250120243,317098041,317098044,390498367,317098047]),
  ([10,11,18,25,12,19,26,33,6,20,27,34,41],.plain true [449218608,448301108,449218618,449218621,433621044,441878586,441878589,449218624,250120243,449218625,449218626,449218627,441878595]),
  ([10,11,18,25,5,19,26,33,6,20,27,34,41],.plain true [317096240,448301109,449218619,449218622,433621044,449218628,449218629,449218630,257460276,390498372,390498373,390498374,449218631]),
  ([10,4,18,25,5,19,26,33,6,20,27,34,41],.plain true [449216815,448301109,314343745,449218632,433621045,365723969,441878600,449218633,250120245,248283457,317098056,390498377,317098057]),
  ([10,17,11,18,12,19,26,33,13,20,27,34,41],.plain true [449103923,449218620,447268915,448301116,432703542,432703551,449218634,448301130,256542774,256542783,390498378,322603082,449218636]),
  ([10,17,11,18,12,19,26,33,6,20,27,34,41],.plain true [449103924,449218621,447268916,448301117,432703543,432703552,449218635,448301131,256542774,256541001,449218637,448301133,449218638]),
  ([10,17,11,18,5,19,26,33,6,20,27,34,41],.plain true [449103925,449218622,447268917,448301118,432703543,299663687,449218639,448301135,256542775,240943431,390498383,389580879,449218640]),
  ([10,17,11,18,25,12,19,26,33,6,20,34,41],.plain true [316981557,449218626,448301112,448301123,449218637,433621048,433621059,441878605,432703566,183027763,250118472,449218641,441878609]),
  ([10,17,11,18,25,5,19,33,6,20,27,34,41],.plain true [375701812,449218629,373063992,448301126,449218639,425248820,300581189,449218642,257460280,241860934,241860946,449218643,300581199])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part1_2 : List Node := [
  ([9,10,11,25,12,19,26,33,13,20,27,34,41],.plain true [449218617,449103932,447268924,449218644,424331338,449218647,449218649,448301145,189450314,390498391,390498393,389580889,449218651]),
  ([9,10,11,25,12,19,26,33,6,20,27,34,41],.plain true [449218618,449103933,447268925,449218645,424331339,449218648,449218650,448301146,189450314,449218652,449218653,448301149,449218654]),
  ([9,10,11,25,5,19,26,33,6,20,27,34,41],.plain true [449218619,449103934,447268926,449218646,424331339,449218655,449218656,448301152,189450315,390498399,390498400,389580896,449218657]),
  ([9,10,11,18,25,12,19,26,13,20,27,34,41],.plain true [449218623,449103935,430524479,448301145,438782041,423184447,424331353,424101977,182913100,317098075,249890907,237733979,223053915]),
  ([9,10,11,18,25,12,19,26,6,20,27,34,41],.plain true [449218624,449103936,430524480,448301146,438782042,423184448,424331354,424101978,182913100,449218658,449103970,430524514,423184482]),
  ([9,10,11,18,25,12,19,26,33,6,27,34,41],.plain true [449218625,449103938,447268941,449218652,449103965,425248845,441878620,441763933,449218658,183027772,449218659,449218660,441878628]),
  ([9,10,11,18,25,12,19,26,33,6,20,27,41],.plain true [449218627,449103939,254361929,448301149,448071773,425134158,441878622,433391710,430524514,188303423,449218660,449103972,449218661]),
  ([9,10,11,18,25,5,26,33,6,20,27,34,41],.plain true [449218628,449103941,447268943,449218655,449103968,425248829,449218662,449218663,190367821,449218664,449218665,449218666,449218667]),
  ([9,10,11,18,25,5,19,26,6,20,27,34,41],.plain true [449218630,449103942,296452423,448301152,448071776,423184448,449218663,449103975,190253134,390498410,390383722,449218668,449218669]),
  ([9,10,11,18,25,5,19,26,33,6,20,27,34],.plain true [449218631,449103943,447154256,449218657,449103969,225001801,449218667,449103979,449218669,166281545,390498411,390383723,390498413]),
  ([9,10,4,25,5,19,26,33,6,20,27,34,41],.plain true [314343745,449103944,447268926,449218670,425248847,449218671,449218672,296567147,190367823,390498415,390498416,237846891,164446573]),
  ([9,10,17,11,18,25,12,19,26,33,6,34,41],.plain true [250118472,249889096,449218659,447154257,448301156,448071780,425134161,433621092,433391716,423184485,182913081,449218673,441878641]),
  ([9,10,17,11,18,25,5,33,6,20,27,34,41],.plain true [300581189,300237125,449218662,447154258,448301159,448071783,425134138,449218674,190253137,449218675,449103987,449218676,225001839])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part1_3 : List Node := [
  ([9,10,17,11,18,25,5,26,33,6,27,34,41],.plain true [240943419,241516882,449218664,237846866,448301160,447154284,424331330,449218675,448301171,189450306,390498419,389580915,165478766]),
  ([9,10,17,11,18,25,5,26,33,6,20,34,41],.plain true [300581190,241516870,449218665,447268947,448301162,389351530,425248835,449103987,448301172,190253123,390498419,388434036,166281584]),
  ([11,18,25,12,19,26,33,13,20,27,34,41],.plain true []),
  ([11,18,25,12,19,26,33,6,20,27,34,41],.plain true []),
  ([17,18,25,12,19,26,33,13,20,27,34,41],.plain true []),
  ([17,18,25,12,19,26,33,6,20,27,34,41],.plain true []),
  ([17,11,25,12,19,26,33,13,20,27,34,41],.plain true []),
  ([17,11,25,12,19,26,33,6,20,27,34,41],.plain true []),
  ([17,11,25,5,19,26,33,6,20,27,34,41],.plain true []),
  ([17,11,18,25,12,19,26,13,20,27,34,41],.plain true []),
  ([17,11,18,25,12,19,26,6,20,27,34,41],.plain true []),
  ([17,11,18,25,12,19,26,33,6,20,27,41],.plain true []),
  ([10,11,25,12,19,26,33,13,20,27,34,41],.plain true []),
  ([10,11,25,12,19,26,33,6,20,27,34,41],.plain true []),
  ([10,11,25,5,19,26,33,6,20,27,34,41],.plain true []),
  ([10,11,18,12,19,26,33,13,20,27,34,41],.plain true []),
  ([10,11,18,12,19,26,33,6,20,27,34,41],.plain true []),
  ([10,11,18,5,19,26,33,6,20,27,34,41],.plain true []),
  ([10,11,18,25,12,19,26,13,20,27,34,41],.plain true []),
  ([10,11,18,25,12,19,26,6,20,27,34,41],.plain true []),
  ([10,11,18,25,12,19,26,33,6,27,34,41],.plain true []),
  ([10,11,18,25,12,19,26,33,6,20,34,41],.plain true []),
  ([10,11,18,25,12,19,26,33,6,20,27,41],.plain true []),
  ([10,11,18,25,5,26,33,6,20,27,34,41],.plain true []),
  ([10,11,18,25,5,19,33,6,20,27,34,41],.plain true []),
  ([10,11,18,25,5,19,26,6,20,27,34,41],.plain true []),
  ([10,11,18,25,5,19,26,33,6,20,27,34],.plain true []),
  ([10,4,18,5,19,26,33,6,20,27,34,41],.plain true []),
  ([10,4,18,25,5,19,26,6,20,27,34,41],.plain true []),
  ([10,17,11,18,12,19,33,13,20,27,34,41],.plain true []),
  ([10,17,11,18,12,19,33,6,20,27,34,41],.plain true []),
  ([10,17,11,18,12,19,26,33,13,20,27,34],.plain true []),
  ([10,17,11,18,12,19,26,33,6,20,34,41],.plain true []),
  ([10,17,11,18,12,19,26,33,6,20,27,34],.plain true []),
  ([10,17,11,18,5,19,33,6,20,27,34,41],.plain true []),
  ([10,17,11,18,5,19,26,33,6,20,27,34],.plain true []),
  ([10,17,11,18,25,12,19,26,33,6,20,41],.plain true []),
  ([10,17,11,18,25,5,19,6,20,27,34,41],.plain true []),
  ([10,17,11,18,25,5,19,33,6,20,27,41],.plain true []),
  ([9,10,11,12,19,26,33,13,20,27,34,41],.plain true []),
  ([9,10,11,12,19,26,33,6,20,27,34,41],.plain true []),
  ([9,10,11,5,19,26,33,6,20,27,34,41],.plain true []),
  ([9,10,11,25,12,26,33,13,20,27,34,41],.plain true []),
  ([9,10,11,25,12,26,33,6,20,27,34,41],.plain true []),
  ([9,10,11,25,12,19,33,13,20,27,34,41],.plain true []),
  ([9,10,11,25,12,19,33,6,20,27,34,41],.plain true []),
  ([9,10,11,25,12,19,26,33,13,20,27,34],.plain true []),
  ([9,10,11,25,12,19,26,33,6,27,34,41],.plain true []),
  ([9,10,11,25,12,19,26,33,6,20,34,41],.plain true []),
  ([9,10,11,25,12,19,26,33,6,20,27,34],.plain true []),
  ([9,10,11,25,5,26,33,6,20,27,34,41],.plain true []),
  ([9,10,11,25,5,19,33,6,20,27,34,41],.plain true []),
  ([9,10,11,25,5,19,26,33,6,20,27,34],.plain true []),
  ([9,10,11,18,25,12,19,26,6,27,34,41],.plain true []),
  ([9,10,11,18,25,12,19,26,33,6,34,41],.plain true []),
  ([9,10,11,18,25,12,19,26,33,6,27,41],.plain true []),
  ([9,10,11,18,25,12,19,26,33,6,20,27],.plain true []),
  ([9,10,11,18,25,5,33,6,20,27,34,41],.plain true []),
  ([9,10,11,18,25,5,26,6,20,27,34,41],.plain true []),
  ([9,10,11,18,25,5,26,33,6,27,34,41],.plain true []),
  ([9,10,11,18,25,5,26,33,6,20,34,41],.plain true []),
  ([9,10,11,18,25,5,26,33,6,20,27,41],.plain true []),
  ([9,10,11,18,25,5,26,33,6,20,27,34],.plain true []),
  ([9,10,11,18,25,5,19,26,6,20,27,41],.plain true []),
  ([9,10,11,18,25,5,19,26,6,20,27,34],.plain true []),
  ([9,10,4,5,19,26,33,6,20,27,34,41],.plain true []),
  ([9,10,4,25,5,26,33,6,20,27,34,41],.plain true []),
  ([9,10,4,25,5,19,33,6,20,27,34,41],.plain true []),
  ([9,10,17,11,18,25,12,19,26,33,6,41],.plain true []),
  ([9,10,17,11,18,25,5,6,20,27,34,41],.plain true []),
  ([9,10,17,11,18,25,5,33,6,27,34,41],.plain true []),
  ([9,10,17,11,18,25,5,33,6,20,27,41],.plain true [])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def nodes1 : List Node := part1_0 ++ (part1_1 ++ (part1_2 ++ (part1_3)))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok1_0 : part1_0.all (checkRule [1] nodes1) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok1_1 : part1_1.all (checkRule [1] nodes1) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok1_2 : part1_2.all (checkRule [1] nodes1) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok1_3 : part1_3.all (checkRule [1] nodes1) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem checked1 : nodes1.all (checkRule [1] nodes1) = true := by
  change (part1_0 ++ (part1_1 ++ (part1_2 ++ (part1_3)))).all (checkRule [1] nodes1) = true
  simp only [List.all_append,ok1_0,ok1_1,ok1_2,ok1_3,Bool.and_true]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
def finalCodes1 : List (List ℕ) := finals nodes1
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
def final1 : Finset Rows := models finalCodes1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
theorem tree1 : Tree d1 final1 := by
  rw [show d1 = decode [1] by decide +kernel]
  exact tree_ok [1] nodes1 (by decide +kernel) checked1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part2_0 : List Node := [
  ([2,9,3,10,4,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.split 4 11 449218561 449216769),
  ([2,9,3,10,11,18,25,5,12,19,26,33,6,13,20,27,34,41],.split 5 12 449218562 449218563),
  ([2,9,3,10,11,18,25,12,19,26,33,6,13,20,27,34,41],.split 6 13 449218564 449218565),
  ([2,9,3,10,11,18,25,5,19,26,33,6,13,20,27,34,41],.split 6 13 390498309 317096197),
  ([2,9,3,10,11,18,25,12,19,26,33,13,20,27,34,41],.split 18 25 449218566 449103878),
  ([2,9,3,10,11,18,25,12,19,26,33,6,20,27,34,41],.split 18 25 449218567 449103879),
  ([2,9,3,10,11,25,12,19,26,33,13,20,27,34,41],.split 19 26 449218568 449218570),
  ([2,9,3,10,11,25,12,19,26,33,6,20,27,34,41],.split 19 26 449218569 449218571),
  ([2,9,3,10,11,25,12,26,33,13,20,27,34,41],.split 20 27 449218572 449218573),
  ([2,9,3,10,11,25,12,26,33,6,20,27,34,41],.split 20 27 448928269 449218574),
  ([2,9,3,10,11,25,12,19,33,13,20,27,34,41],.split 20 27 390498317 316983309),
  ([2,9,3,10,11,25,12,19,33,6,20,27,34,41],.split 20 27 449218575 441763855),
  ([2,9,3,10,11,25,12,26,33,13,27,34,41],.split 2 9 449218576 448926485),
  ([2,9,3,10,11,25,12,26,33,13,20,34,41],.split 2 9 449218577 448926487),
  ([2,9,3,10,11,25,12,26,33,6,20,34,41],.split 2 9 449218578 448926486),
  ([2,9,3,10,11,25,12,19,33,6,27,34,41],.split 2 9 449218579 324145940),
  ([9,3,10,11,25,12,26,33,13,27,34,41],.split 3 10 448928280 449218589),
  ([9,3,10,11,25,12,26,33,13,20,34,41],.split 3 10 448928282 449218590),
  ([9,3,10,11,25,12,26,33,6,20,34,41],.split 3 10 448928283 449218591),
  ([9,3,10,11,25,12,19,33,6,27,34,41],.split 3 10 390208028 449218593),
  ([9,3,10,11,25,12,19,33,6,20,34,41],.split 3 10 375413276 449218594),
  ([9,3,10,11,18,12,19,33,13,20,34,41],.split 3 10 448813592 449218595),
  ([9,3,10,11,18,12,19,33,6,27,34,41],.split 3 10 448813595 449218596),
  ([9,3,10,11,18,12,19,33,6,20,34,41],.split 3 10 448813593 316691232),
  ([3,10,11,25,12,26,33,13,27,34,41],.split 3 10 449218597 448926508),
  ([3,10,11,25,12,26,33,13,20,34,41],.split 3 10 449218598 448926510),
  ([3,10,11,25,12,26,33,6,27,34,41],.split 3 10 448928294 316805928),
  ([3,10,11,25,12,26,33,6,20,34,41],.split 3 10 449218599 448926509),
  ([3,10,11,25,12,19,33,6,27,34,41],.split 3 10 449218601 324145962),
  ([9,3,11,25,12,26,33,13,27,34,41],.plain true [448926508,449103916,449218610,448928306,441878578,441588274,449218620,317098034,316807730,390498364,317098044]),
  ([9,3,11,25,12,26,33,13,20,34,41],.plain true [448926510,316983336,449218611,448928308,441878579,441588276,449218621,316981563,316807730,449218623,441878591]),
  ([9,3,11,25,12,26,33,6,20,34,41],.plain true [448926509,449103917,449218613,448928309,441878581,441588277,449218622,316981563,316691259,449218624,441878592]),
  ([9,3,11,25,12,19,33,13,20,34,41],.plain true [448926512,316983334,449218614,448928313,375701818,441588276,449218625,316981562,324147764,390498369,449218628]),
  ([9,3,11,25,12,19,33,6,27,34,41],.plain true [324145962,441763882,449218615,390208055,375701816,441588275,449218626,324438067,316691256,390208066,449218629]),
  ([9,3,11,25,12,19,33,6,20,34,41],.plain true [324436271,441763881,449218616,448928314,375701813,441588277,449218627,316981562,316691256,449218630,316691267]),
  ([9,3,11,18,12,19,33,13,20,34,41],.plain true [449216817,449103909,449102137,448928313,441762105,441588281,449218631,316981561,316807737,390498375,317098055]),
  ([9,3,11,18,12,19,33,6,27,34,41],.plain true [317096235,449103911,390381879,390208055,375701815,375527991,449218632,317098038,316691254,449218633,441878601]),
  ([10,11,25,12,26,33,13,27,34,41],.plain true []),
  ([10,11,25,12,26,33,13,20,34,41],.plain true [])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part2_1 : List Node := [
  ([10,11,25,12,26,33,6,20,34,41],.plain true []),
  ([10,11,25,12,19,33,13,20,34,41],.plain true []),
  ([10,11,25,12,19,33,6,27,34,41],.plain true []),
  ([10,11,25,12,19,33,6,20,34,41],.plain true []),
  ([10,11,25,5,19,33,6,20,34,41],.plain true []),
  ([10,11,18,12,19,33,13,20,34,41],.plain true []),
  ([10,11,18,12,19,33,6,27,34,41],.plain true []),
  ([10,11,18,12,19,33,6,20,34,41],.plain true []),
  ([10,11,18,5,26,33,6,20,34,41],.plain true []),
  ([10,11,18,5,19,33,6,20,34,41],.plain true []),
  ([10,4,18,5,19,33,6,20,34,41],.plain true []),
  ([9,3,25,12,26,33,13,27,34,41],.plain true []),
  ([9,3,25,12,26,33,13,20,34,41],.plain true []),
  ([9,3,25,12,26,33,6,27,34,41],.plain true []),
  ([9,3,25,12,26,33,6,20,34,41],.plain true []),
  ([9,3,25,12,19,33,13,20,34,41],.plain true []),
  ([9,3,25,12,19,33,6,27,34,41],.plain true []),
  ([9,3,25,12,19,33,6,20,34,41],.plain true []),
  ([9,3,25,5,26,33,6,27,34,41],.plain true []),
  ([9,3,25,5,26,33,6,20,34,41],.plain true []),
  ([9,3,25,5,19,33,6,20,34,41],.plain true []),
  ([9,3,11,25,12,26,13,27,34,41],.plain true []),
  ([9,3,11,25,12,26,13,20,34,41],.plain true []),
  ([9,3,11,25,12,26,6,20,34,41],.plain true []),
  ([9,3,11,25,12,26,33,13,20,41],.plain true []),
  ([9,3,11,25,12,26,33,6,20,41],.plain true []),
  ([9,3,11,25,12,19,13,20,34,41],.plain true []),
  ([9,3,11,25,12,19,6,27,34,41],.plain true []),
  ([9,3,11,25,12,19,6,20,34,41],.plain true []),
  ([9,3,11,25,12,19,33,13,20,34],.plain true []),
  ([9,3,11,25,12,19,33,6,27,34],.plain true []),
  ([9,3,11,25,12,19,33,6,20,41],.plain true []),
  ([9,3,11,18,12,19,13,20,34,41],.plain true []),
  ([9,3,11,18,12,19,6,27,34,41],.plain true []),
  ([9,3,11,18,12,19,33,6,27,41],.plain true [])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def nodes2 : List Node := part2_0 ++ (part2_1)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok2_0 : part2_0.all (checkRule [1,17] nodes2) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok2_1 : part2_1.all (checkRule [1,17] nodes2) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem checked2 : nodes2.all (checkRule [1,17] nodes2) = true := by
  change (part2_0 ++ (part2_1)).all (checkRule [1,17] nodes2) = true
  simp only [List.all_append,ok2_0,ok2_1,Bool.and_true]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
def finalCodes2 : List (List ℕ) := finals nodes2
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
def final2 : Finset Rows := models finalCodes2

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
theorem tree2 : Tree d2 final2 := by
  rw [show d2 = decode [1,17] by decide +kernel]
  exact tree_ok [1,17] nodes2 (by decide +kernel) checked2

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part3_0 : List Node := [
  ([2,9,3,10,4,11,18,25,5,12,19,26,6,13,20,27,34,41],.split 6 13 449218561 449216769),
  ([2,9,3,10,4,11,18,25,5,12,19,26,13,20,27,34,41],.split 20 27 449218562 449103874),
  ([2,9,3,10,4,11,18,25,5,12,19,26,13,27,34,41],.split 34 41 449218563 441878531),
  ([2,9,3,10,4,11,18,25,5,12,19,26,13,27,41],.split 2 9 449218564 448926469),
  ([9,3,10,4,11,18,25,5,12,19,26,13,27,41],.split 3 10 448928262 449218567),
  ([9,3,10,4,11,18,25,5,12,19,26,13,20,41],.split 3 10 448813574 449218568),
  ([3,10,4,11,18,25,5,12,19,26,13,27,41],.split 3 10 449218569 448926474),
  ([9,3,4,11,18,25,5,12,19,26,13,27,41],.split 4 11 449218571 449102094),
  ([9,3,4,11,18,25,5,12,19,26,13,20,41],.split 4 11 449218572 449102093),
  ([10,4,11,18,25,5,12,19,26,13,27,41],.split 4 11 449218575 449218577),
  ([10,4,11,18,25,5,12,19,26,13,20,41],.split 4 11 449218576 449218578),
  ([9,3,11,18,25,5,12,19,26,13,27,41],.split 5 12 411769363 449218583),
  ([9,3,11,18,25,5,12,19,26,13,20,41],.split 5 12 411769364 430639128),
  ([9,3,11,18,25,5,12,19,26,6,27,41],.split 5 12 411769365 423182617),
  ([9,3,11,18,25,5,12,19,26,6,20,41],.split 5 12 411769366 441762072),
  ([10,11,18,25,5,12,19,26,13,27,41],.split 5 12 449218586 449218588),
  ([10,11,18,25,5,12,19,26,13,20,41],.split 5 12 449218587 449218590),
  ([10,4,18,25,5,12,19,26,13,27,41],.split 5 12 441878557 449218596),
  ([10,4,18,25,5,12,19,26,13,20,41],.split 5 12 441878559 449218597),
  ([3,10,4,11,25,5,12,19,13,27,41],.split 3 10 448928284 448926494),
  ([3,10,4,11,25,5,12,19,13,27,34],.split 3 10 448928285 448926495),
  ([3,10,4,11,25,5,12,19,13,20,41],.split 3 10 448928288 448926498),
  ([3,10,4,11,25,5,12,19,13,20,34],.split 3 10 448928289 448926499),
  ([9,3,11,18,25,5,19,26,13,27,41],.split 18 25 449218598 449218601),
  ([9,3,11,18,25,5,19,26,13,27,34],.split 18 25 449218599 449218602),
  ([9,3,11,18,25,5,19,26,13,20,34],.split 18 25 449218600 449218603),
  ([10,11,18,25,12,19,26,13,27,41],.split 18 25 449218604 449218614),
  ([10,11,18,25,12,19,26,13,20,41],.split 18 25 449218605 449218615),
  ([10,11,18,25,5,19,26,13,27,41],.split 18 25 449218606 449218616),
  ([10,11,18,25,5,19,26,13,27,34],.split 18 25 449218607 449218617),
  ([10,11,18,25,5,19,26,13,20,41],.split 18 25 449218608 449218618),
  ([10,11,18,25,5,19,26,13,20,34],.split 18 25 449218609 449218619),
  ([10,11,18,25,5,19,26,6,27,41],.split 18 25 449218610 449218620),
  ([10,11,18,25,5,19,26,6,27,34],.split 18 25 449218611 449218621),
  ([10,11,18,25,5,19,26,6,20,41],.split 18 25 449218612 449218622),
  ([10,11,18,25,5,19,26,6,20,34],.split 18 25 449218613 449218623),
  ([10,4,18,25,5,19,26,13,27,41],.split 18 25 448928320 449218626),
  ([10,4,18,25,5,19,26,13,20,41],.split 18 25 448928321 449218627),
  ([9,3,11,25,5,19,26,13,27,41],.split 19 26 411479108 449218634),
  ([9,3,11,25,5,19,26,13,27,34],.split 19 26 411479111 449218635),
  ([9,3,11,25,5,19,26,13,20,34],.split 19 26 411479112 404022603),
  ([9,3,11,18,5,19,26,13,27,41],.split 19 26 449218636 404022601),
  ([9,3,11,18,5,19,26,13,27,34],.split 19 26 422718540 404022598),
  ([9,3,11,18,5,19,26,13,20,34],.split 19 26 449218637 404022597),
  ([10,11,25,12,19,26,13,27,41],.split 19 26 449218638 449218640),
  ([10,11,25,12,19,26,13,20,41],.split 19 26 449218639 449218642),
  ([10,11,25,5,19,26,13,27,41],.split 19 26 448928336 449218648),
  ([10,11,25,5,19,26,13,27,34],.split 19 26 448928337 449218649),
  ([10,11,25,5,19,26,13,20,41],.split 19 26 448928340 449218650),
  ([10,11,25,5,19,26,13,20,34],.split 19 26 448928341 449218651),
  ([10,11,25,5,19,26,6,27,41],.split 19 26 448928338 448928346),
  ([10,11,25,5,19,26,6,27,34],.split 19 26 448928339 448928347),
  ([10,11,25,5,19,26,6,20,41],.split 19 26 448928342 449218652),
  ([10,11,25,5,19,26,6,20,34],.split 19 26 448928343 449218653),
  ([10,11,18,12,19,26,13,27,41],.split 19 26 441878609 449218654),
  ([10,11,18,12,19,26,13,20,41],.split 19 26 441878611 449218655),
  ([10,11,18,5,19,26,13,27,41],.split 19 26 449218657 449218661),
  ([10,11,18,5,19,26,13,27,34],.split 19 26 441588321 449218662),
  ([10,11,18,5,19,26,13,20,41],.split 19 26 449218658 449218663),
  ([10,11,18,5,19,26,13,20,34],.split 19 26 449218659 449218664),
  ([10,11,18,5,19,26,6,27,41],.split 19 26 441588323 449218665)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def part3_1 : List Node := [
  ([10,11,18,5,19,26,6,27,34],.split 19 26 441588322 449218666),
  ([10,11,18,5,19,26,6,20,41],.split 19 26 449218660 449218667),
  ([10,11,18,5,19,26,6,20,34],.split 19 26 441588324 449218668),
  ([10,11,18,5,12,19,13,27,41],.split 5 12 449218654 449218661),
  ([10,11,18,5,12,19,6,27,41],.split 5 12 449218656 449218665),
  ([10,4,18,5,19,26,13,27,41],.split 19 26 441588326 449218669),
  ([10,4,18,5,19,26,13,20,41],.split 19 26 441588330 449218670),
  ([3,10,11,25,5,19,13,27,41],.split 3 10 449218648 448926562),
  ([3,10,11,25,5,19,13,27,34],.split 3 10 449218649 448926563),
  ([3,10,11,25,5,19,13,20,34],.split 3 10 449218651 441876836),
  ([3,10,11,25,5,19,6,27,41],.split 3 10 448928346 448926561),
  ([3,10,11,25,5,19,6,20,41],.split 3 10 449218652 441876835),
  ([3,10,11,25,5,19,6,20,34],.split 3 10 449218653 441876834),
  ([9,3,11,25,5,19,13,27,41],.plain true [448926562,449103970,411767650,411364450,423299170,422718562,449218671,448928367,411479151]),
  ([9,3,11,25,5,19,13,27,34],.plain true [448926563,449103971,411767652,411364452,423299169,422718561,449218672,448928368,411479151]),
  ([9,3,11,18,5,26,13,27,41],.plain true [441586523,449103962,411652955,411479128,423299162,404022621,449218673,429942130,404137330]),
  ([9,3,11,18,5,26,13,20,34],.plain true [441876828,449103961,411652956,411479132,423299161,404022617,423182705,422718577,411364465]),
  ([10,11,25,12,26,13,27,41],.split 11 12 0 0),
  ([10,11,25,12,26,13,20,41],.split 11 12 0 0),
  ([10,11,25,12,19,13,27,41],.split 11 12 0 0),
  ([10,11,25,12,19,13,27,34],.split 11 12 0 0),
  ([10,11,25,12,19,13,20,41],.split 11 12 0 0),
  ([10,11,25,12,19,13,20,34],.split 11 12 0 0),
  ([10,11,25,12,19,6,27,41],.split 11 12 0 0),
  ([10,11,25,12,19,6,27,34],.split 11 12 0 0),
  ([10,11,25,12,19,6,20,41],.split 11 12 0 0),
  ([10,11,25,12,19,6,20,34],.split 11 12 0 0),
  ([10,11,25,5,19,13,27,41],.plain true []),
  ([10,11,25,5,19,13,27,34],.plain true []),
  ([10,11,25,5,19,13,20,41],.plain true []),
  ([10,11,25,5,19,13,20,34],.plain true []),
  ([10,11,25,5,19,6,20,41],.plain true []),
  ([10,11,25,5,19,6,20,34],.plain true []),
  ([10,11,18,12,19,13,27,41],.split 11 12 0 0),
  ([10,11,18,12,19,13,20,41],.split 11 12 0 0),
  ([10,11,18,12,19,6,27,41],.split 11 12 0 0),
  ([10,11,18,5,26,13,27,41],.plain true []),
  ([10,11,18,5,26,13,20,41],.plain true []),
  ([10,11,18,5,26,13,20,34],.plain true []),
  ([10,11,18,5,26,6,20,41],.plain true []),
  ([10,11,18,5,19,13,27,41],.split 18 19 0 0),
  ([10,11,18,5,19,13,27,34],.split 18 19 0 0),
  ([10,11,18,5,19,13,20,41],.split 18 19 0 0),
  ([10,11,18,5,19,13,20,34],.split 18 19 0 0),
  ([10,11,18,5,19,6,27,41],.split 18 19 0 0),
  ([10,11,18,5,19,6,27,34],.split 18 19 0 0),
  ([10,11,18,5,19,6,20,41],.split 18 19 0 0),
  ([10,11,18,5,19,6,20,34],.split 18 19 0 0),
  ([10,4,18,5,19,13,27,41],.split 4 5 0 0),
  ([10,4,18,5,19,13,20,41],.split 4 5 0 0),
  ([9,3,11,25,5,19,27,41],.plain true []),
  ([9,3,11,25,5,19,27,34],.plain true []),
  ([9,3,11,18,5,26,27,41],.plain true []),
  ([9,3,11,18,5,26,27,34],.plain true [])]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private def nodes3 : List Node := part3_0 ++ (part3_1)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok3_0 : part3_0.all (checkRule [1,17,33] nodes3) = true := by decide +kernel
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem ok3_1 : part3_1.all (checkRule [1,17,33] nodes3) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem checked3 : nodes3.all (checkRule [1,17,33] nodes3) = true := by
  change (part3_0 ++ (part3_1)).all (checkRule [1,17,33] nodes3) = true
  simp only [List.all_append,ok3_0,ok3_1,Bool.and_true]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
def finalCodes3 : List (List ℕ) := finals nodes3
set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
def final3 : Finset Rows := models finalCodes3

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
theorem tree3 : Tree d3 final3 := by
  rw [show d3 = decode [1,17,33] by decide +kernel]
  exact tree_ok [1,17,33] nodes3 (by decide +kernel) checked3

end Pair21
end

section
namespace Pair21
open Finset SimpleGraph

def Capacity (P : Fin 21 → Row) : Prop :=
  ∀ I : Finset (Fin 21), (∀ i ∈ I, ∀ j ∈ I, ¬ Disjoint (P i) (P j)) →
    I.card ≤ (I.biUnion P).card

theorem counts_map {P : Fin 21 → Row} {D T : Rows} (h : Counts P D T)
    (σ : Equiv.Perm (Fin 7)) :
    Counts (fun i => (P i).map σ.toEmbedding) (renameRows σ D) (renameRows σ T) := by
  intro q hq
  obtain ⟨p,rfl⟩ := σ.finsetCongr.surjective q
  change p.map σ.toEmbedding ∈ pairs at hq
  have hp : p ∈ pairs := mem_powersetCard.mpr ⟨subset_univ _,
    by simpa using (mem_powersetCard.mp hq).2⟩
  have eq (i : Fin 21) : (P i).map σ.toEmbedding = p.map σ.toEmbedding ↔ P i = p :=
    σ.finsetCongr.injective.eq_iff
  have mem (U : Rows) : p.map σ.toEmbedding ∈ renameRows σ U ↔ p ∈ U :=
    ⟨fun h => by
      obtain ⟨t,ht,eq⟩ := mem_image.mp h
      exact σ.finsetCongr.injective eq ▸ ht,
     fun h => mem_image.mpr ⟨p,h,rfl⟩⟩
  change (univ.filter fun i => (P i).map σ.toEmbedding = p.map σ.toEmbedding).card =
      (if p.map σ.toEmbedding ∈ renameRows σ D then 2
       else if p.map σ.toEmbedding ∈ renameRows σ T then 1 else 0)
  simp only [eq,mem]
  exact h p hp

end Pair21
end

section
namespace Pair21
open Finset

theorem reindex {P Q : Fin 21 → Row}
    (eq : ∀ u : Row, (univ.filter fun i => P i = u).card =
      (univ.filter fun i => Q i = u).card) :
    ∃ σ : Equiv.Perm (Fin 21), ∀ i, P (σ i) = Q i := by
  let e (u : Row) : {i // Q i = u} ≃ {i // P i = u} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact (eq u).symm)
  refine ⟨(Equiv.sigmaFiberEquiv Q).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv P)), fun i => ?_⟩
  exact (e (Q i) ⟨i, rfl⟩).property

theorem relabel {P : Fin 21 → Row} {p : ℕ} (τ : Equiv.Perm (Fin 7))
    (eq : ∀ u : Row, (univ.filter fun i => P i = u).card =
      (univ.filter fun i => Unit21.rows p i = u.map τ.toEmbedding).card) :
    ∃ σ : Equiv.Perm (Fin 21), ∀ i, (P (σ i)).map τ.toEmbedding = Unit21.rows p i := by
  let Q := fun i => τ.finsetCongr.symm (Unit21.rows p i)
  have same (u : Row) : (univ.filter fun i => P i = u).card =
      (univ.filter fun i => Q i = u).card := by
    rw [eq u]
    exact congrArg card (filter_congr fun _ _ => τ.finsetCongr.symm_apply_eq.symm)
  obtain ⟨σ, hσ⟩ := reindex same
  exact ⟨σ, fun i => (τ.finsetCongr.symm_apply_eq.mp (hσ i).symm).symm⟩

end Pair21
end

section
namespace Pair21
open Finset

-- Within each skeleton we maximize the base-32 histogram, starting with
-- the smallest support. Each digit is a multiplicity, never above 21.
def number (p : Row) : ℕ := p.fold (· ||| ·) 0 (fun i => 2^i.val)
def rank (p : Row) : ℕ := 127 - number p

theorem number_bit (p : Row) (x : Fin 7) : (number p).testBit x.val = true ↔ x ∈ p := by
  unfold number
  induction p using Finset.induction_on with
  | empty => simp
  | @insert a p ha ih =>
    rw [fold_insert ha,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,mem_insert,Fin.val_inj]
    exact or_congr eq_comm Iff.rfl

theorem number_le : ∀ p : Row, number p ≤ 127 := by decide +kernel

theorem rank_inj : Function.Injective rank := by
  intro x y eq
  have ex := number_le x
  have ey := number_le y
  unfold rank at eq
  have same : number x = number y := by omega
  ext i
  rw [← number_bit,← number_bit,same]

def hist (P : Fin 21 → Row) : ℕ := ∑ i, 32 ^ rank (P i)

private theorem parts (P : Fin 21 → Row) (u : Row) (s : Finset (Fin 21)) :
    ∃ a b : ℕ, 32 * a ≤ s.card * 32^rank u ∧
      (∑ i ∈ s, 32^rank (P i)) =
        a + ((s.filter fun i => P i = u).card + 32*b) * 32^rank u := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨a,b,bound,eq⟩ := ih
    rw [card_insert_of_notMem hx,sum_insert hx,eq,filter_insert]
    have pos := Nat.pow_pos (n := rank u) (a := 32) (by decide)
    by_cases e : P x = u
    · have out : x ∉ s.filter (fun i => P i = u) := fun h => hx (mem_filter.mp h).1
      rw [if_pos e,card_insert_of_notMem out,e]
      refine ⟨a,b,?_,?_⟩
      · rw [Nat.add_mul,one_mul]
        omega
      · simp only [Nat.add_mul,one_mul]
        omega
    rw [if_neg e]
    rcases lt_or_gt_of_ne (fun h => e (rank_inj h) : rank (P x) ≠ rank u) with lt | gt
    · have small : 32 * 32 ^ rank (P x) ≤ 32 ^ rank u := by
        rw [Nat.mul_comm,← pow_succ]
        exact Nat.pow_le_pow_right (by decide) lt
      refine ⟨32^rank (P x) + a,b,?_,?_⟩
      · rw [Nat.mul_add,Nat.add_mul,one_mul]
        omega
      · omega
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show rank u + 1 ≤ rank (P x) from gt)
      refine ⟨a,b+32^d,?_,?_⟩
      · rw [Nat.add_mul,one_mul]
        omega
      · rw [hd,pow_add,pow_succ]
        simp only [Nat.mul_add,Nat.add_mul]
        rw [show 32^rank u * 32 * 32^d = 32 * 32^d * 32^rank u by
          rw [Nat.mul_assoc,Nat.mul_comm]]
        omega

theorem digit (P : Fin 21 → Row) (u : Row) :
    hist P / 32^rank u % 32 = (univ.filter fun i => P i = u).card := by
  obtain ⟨a,b,low,eq⟩ := parts P u univ
  rw [card_univ,Fintype.card_fin] at low
  have pos := Nat.pow_pos (n := rank u) (a := 32) (by decide)
  have sa : a < 32^rank u := by omega
  have sc : (univ.filter fun i => P i = u).card < 32 := by
    have h := card_le_univ (univ.filter fun i => P i = u)
    rw [Fintype.card_fin] at h
    omega
  rw [hist,eq,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt sa,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sc]

theorem hist_reindex {P Q : Fin 21 → Row} (h : hist P = hist Q) :
    ∃ σ : Equiv.Perm (Fin 21), ∀ i, P (σ i) = Q i := by
  apply reindex
  intro u
  rw [← digit,← digit,h]

def move (σ : Equiv.Perm (Fin 7)) (P : Fin 21 → Row) : Fin 21 → Row :=
  fun i => (P i).map σ.toEmbedding

end Pair21
end

section
namespace Pair21
open Finset

def Blocked (D T : Rows) (k : ℕ) (X W : Rows) : Prop :=
  W ⊆ D ∪ T ∧
  (∀ p ∈ W ∪ X, ∀ q ∈ W ∪ X, ¬ Disjoint p q) ∧
  ((W ∪ X).biUnion id).card < k + W.card + (W ∩ D).card

-- Count indices, so both vertices of every doubled support are retained.
private theorem count_copies {D T W : Rows} {P : Fin 21 → Row}
    (counts : Counts P D T) (inside : W ⊆ D ∪ T) (ok : W ⊆ pairs) :
    (univ.filter fun i => P i ∈ W).card = W.card + (W ∩ D).card := by
  let F := fun p : Row => univ.filter fun i => P i = p
  have pre : (univ.filter fun i => P i ∈ W) = W.biUnion F := by
    ext i
    simp [F]
  have dis : (W : Set Row).PairwiseDisjoint F := by
    intro a _ b _ ne
    exact disjoint_left.mpr fun _ ha hb =>
      ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have num : (∑ p ∈ W, (F p).card) = ∑ p ∈ W, (1 + if p ∈ D then 1 else 0 : ℕ) := by
    apply sum_congr rfl
    intro p hp
    dsimp [F]
    rw [counts p (ok hp)]
    by_cases hd : p ∈ D
    · simp [hd]
    · simp [hd, (mem_union.mp (inside hp)).resolve_left hd]
  have cut : W.filter (fun p => p ∈ D) = W ∩ D := by ext; simp
  rw [pre, card_biUnion dis, num, sum_add_distrib, ← sum_filter, cut]
  simp

theorem pair_bound {D T : Rows} {P : Fin 21 → Row} (counts : Counts P D T) :
    (univ.filter (fun i => (P i).card = 2)).card ≤ 2 * D.card + T.card := by
  let W := pairs ∩ (D ∪ T)
  have sub : (univ.filter fun i => (P i).card = 2) ⊆ univ.filter fun i => P i ∈ W := by
    intro i hi
    have hp : P i ∈ pairs := mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hi).2⟩
    refine mem_filter.mpr ⟨mem_univ _, mem_inter.mpr ⟨hp, ?_⟩⟩
    have pos : 0 < (univ.filter fun j => P j = P i).card :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    rw [counts _ hp] at pos
    by_contra h
    have hd : P i ∉ D := fun h' => h (mem_union_left _ h')
    have ht : P i ∉ T := fun h' => h (mem_union_right _ h')
    simp [hd, ht] at pos
  have count := card_le_card sub
  have within : W ⊆ D ∪ T := inter_subset_right
  rw [count_copies counts within inter_subset_left] at count
  have wc := (card_le_card within).trans (card_union_le D T)
  have dc : (W ∩ D).card ≤ D.card := card_le_card inter_subset_right
  omega

end Pair21
end

section
open Finset Singleton20
namespace Pair21.Trial.PackedOne

set_option maxHeartbeats 2000000 in
/-- Split off the added full support, the unique singleton and the pair
supports. Sort indices, not masks, so repeated triples retain their multiplicity. -/
theorem arrange (A : Fin 20 → Row)
    (bound : ∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3)
    (single : (univ.filter (fun i => (A i).card = 1)).card = 1)
    (k : ℕ) (three : (univ.filter (fun i => (A i).card = 3)).card = k)
    (σ : Equiv.Perm (Fin 7)) (s : List ℕ)
    (packed : ∀ f : ℕ → ℕ, (s.map f).sum = ∑ i ∈ univ.filter (fun i => (liftRows A i).card = 2),
      f (number ((liftRows A i).map σ.toEmbedding))) :
    ∃ a ∈ ([1,2,4,8,16,32,64] : List ℕ), ∃ E : List Row, E.length = k ∧
      E.Pairwise (fun p q => number p ≤ number q) ∧ (∀ p ∈ E, p.card = 3) ∧
      ∀ f : ℕ → ℕ, (((127 :: (s ++ [a])) ++ E.map number).map f).sum =
        ∑ i, f (number ((liftRows A i).map σ.toEmbedding)) := by
  let P := liftRows A
  let Q := fun i => (P i).map σ.toEmbedding
  let J := fun k => univ.filter (fun i => (P i).card = k)
  have counts : (J 1).card = 1 := (lift_size A 1 (by decide)).trans single
  obtain ⟨v,hv⟩ := card_eq_one.mp counts
  have one : (P v).card = 1 := (mem_filter.mp (show v ∈ J 1 by rw [hv]; simp)).2
  have bit : ∀ q : Row, q.card = 1 → number q ∈ ([1,2,4,8,16,32,64] : List ℕ) :=
    by decide +kernel
  have seven : J 7 = {0} := by
    ext i
    simp only [J,mem_filter,mem_univ,true_and,mem_singleton]
    cases i using Fin.cases with
    | zero => simp [P,liftRows]
    | succ i =>
      have := bound i
      simp [P,liftRows,show (A i).card ≠ 7 by omega]
  have m0 : number (Q 0) = 127 := by
    have all : Q 0 = univ := by
      change (univ : Row).map σ.toEmbedding = univ
      ext a
      simp
    rw [all]
    decide +kernel
  let le := fun i j => decide (number (Q i) ≤ number (Q j))
  let I := (J 3).toList.mergeSort le
  have perm : I.Perm (J 3).toList := List.mergeSort_perm _ _
  have nd : I.Nodup := perm.nodup_iff.mpr (nodup_toList _)
  have toJ : I.toFinset = J 3 := by ext i; rw [List.mem_toFinset,perm.mem_iff,mem_toList]
  refine ⟨number (Q v),bit _ (by simp [Q,one]),I.map Q,?_,?_,?_,?_⟩
  · rw [List.length_map, ← List.toFinset_card_of_nodup nd, toJ]
    exact (lift_size A 3 (by decide)).trans three
  · have tr : ∀ a b c, le a b = true → le b c = true → le a c = true := by
      simp only [le,decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    have total : ∀ a b, (le a b || le b a) = true := by
      simp only [le,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => le_total _ _
    have h := List.pairwise_mergeSort tr total (J 3).toList
    rw [List.pairwise_map]
    simpa only [le,decide_eq_true_eq] using h
  · intro q h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have := (mem_filter.mp (mem_toList.mp (perm.mem_iff.mp hi))).2
    simpa only [Q,card_map] using this
  · intro f
    let w := fun i => f (number (Q i))
    have split : (∑ i ∈ J 7, w i) + ((∑ i ∈ J 2, w i) + (∑ i ∈ J 1, w i)) +
        (∑ i ∈ J 3, w i) = ∑ i, w i := by
      simp only [J, sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have sizes : (P i).card = 7 ∨ 1 ≤ (P i).card ∧ (P i).card ≤ 3 := by
        cases i using Fin.cases with
        | zero => simp [P, liftRows]
        | succ i => exact Or.inr (bound i)
      split_ifs <;> omega
    have ep := List.sum_toFinset w nd
    rw [toJ] at ep
    have pairEq : (∑ i ∈ J 2, w i) = (s.map f).sum := (packed f).symm
    rw [seven,hv,sum_singleton,sum_singleton,ep,pairEq] at split
    have e0 : w 0 = f 127 := congrArg f m0
    rw [e0] at split
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
      List.sum_nil,add_zero,List.map_map]
    exact split

end Pair21.Trial.PackedOne
end

section
namespace Pair21.Trial
open Finset

def mask (m : ℕ) : Row := univ.filter fun i => m.testBit i.val

private def code (p : Row) : ℕ := p.fold (· ||| ·) 0 (fun i => 2^i.val)
private def packed (D : Rows) : ℕ := D.fold (· ||| ·) 0 (fun p => 2 ^ code p)
def marked (b i : ℕ) : Bool := decide (b / 2^i % 2 = 1)

private theorem mark_eq (m i : ℕ) : marked m i = m.testBit i := by
  rw [marked,Nat.testBit_eq_decide_div_mod_eq]

private theorem decode_code (p : Row) : mask (code p) = p := by
  ext x
  simp only [mask,mem_filter,mem_univ,true_and]
  unfold code
  induction p using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [fold_insert ha,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,mem_insert,Fin.val_inj]
    exact or_congr eq_comm Iff.rfl

private theorem packed_bit (D : Rows) (m : ℕ) :
    (packed D).testBit m = true ↔ ∃ p ∈ D, code p = m := by
  unfold packed
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [fold_insert ha,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih]
    simp only [mem_insert]
    grind

private theorem recover {D : Rows} {m : ℕ} (hit : (packed D).testBit m = true) :
    mask m ∈ D ∧ code (mask m) = m := by
  obtain ⟨p,hp,rfl⟩ := (packed_bit D m).mp hit
  rw [decode_code]
  exact ⟨hp,rfl⟩

private def allBits (ms : List ℕ) : ℕ := ms.foldr (· ||| ·) 0

private def vetoLabels (ms : List ℕ) : List (Fin 7) :=
  ([0,1,2,3,4,5,6] : List (Fin 7)).filter fun i => marked (allBits ms) i.val

private def deficit (ms : List ℕ) (k : ℕ) : Bool :=
  (ms.all fun a => ms.all fun b => (a &&& b) % 128 != 0) &&
    decide ((vetoLabels ms).length < k)

private theorem overlap {a b : ℕ} (h : (a &&& b) % 128 ≠ 0) :
    ¬ Disjoint (mask a) (mask b) := by
  intro hd
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  change ((a &&& b) % 2^7).testBit i = _
  rw [Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
  obtain ⟨lt,ha,hb⟩ := hit
  exact disjoint_left.mp hd (mem_filter.mpr ⟨mem_univ (⟨i,lt⟩ : Fin 7),ha⟩)
    (mem_filter.mpr ⟨mem_univ _,hb⟩)

private theorem union_le {ms : List ℕ} {Z : Rows}
    (cover : ∀ p ∈ Z, ∃ a ∈ ms, mask a = p) :
    (Z.biUnion id).card ≤ (vetoLabels ms).length := by
  apply le_trans _ (List.toFinset_card_le _)
  apply card_le_card
  intro x hx
  obtain ⟨p,hp,hx'⟩ := mem_biUnion.mp hx
  obtain ⟨a,ha,rfl⟩ := cover p hp
  have hit : a.testBit x.val = true := (mem_filter.mp hx').2
  have whole : ∀ x : Fin 7, x ∈ ([0,1,2,3,4,5,6] : List (Fin 7)) := by decide +kernel
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  refine ⟨whole x,?_⟩
  rw [mark_eq]
  clear cover
  induction ms with
  | nil => simp at ha
  | cons b bs ih =>
    change (b ||| allBits bs).testBit x.val = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp ha with rfl | h
    · exact Or.inl hit
    · exact Or.inr (ih h)

private theorem obstruct {ms : List ℕ} {k n : ℕ} {D T X W : Rows}
    (sub : W ⊆ D ∪ T)
    (cover : ∀ p ∈ W ∪ X, ∃ a ∈ ms, mask a = p)
    (bound : n ≤ k + W.card + (W ∩ D).card)
    (pass : deficit ms n = true) : Blocked D T k X W := by
  simp only [deficit,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,decide_eq_true_eq] at pass
  refine ⟨sub,?_,lt_of_le_of_lt (union_le cover) (lt_of_lt_of_le pass.2 bound)⟩
  intro p hp q hq
  obtain ⟨a,ha,rfl⟩ := cover p hp
  obtain ⟨b,hb,rfl⟩ := cover q hq
  exact overlap (pass.1 a ha b hb)

private def quick (d t k a b : ℕ) (ws : List ℕ) : Bool :=
  decide ws.Nodup && (ws.all fun v => marked (d ||| t) v) &&
    deficit (a :: b :: ws) (k + ws.length + (ws.filter (marked d)).length)

private theorem quick_ok {D T : Rows} {k a b : ℕ} {ws : List ℕ}
    (h : quick (packed D) (packed T) k a b ws = true) :
    ∃ W, Blocked D T k {mask a,mask b} W := by
  simp only [quick,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have hit (v) (hv : v ∈ ws) : mask v ∈ D ∪ T ∧ code (mask v) = v := by
    have hh := h.1.2 v hv
    rw [mark_eq,Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with hd | ht
    · exact ⟨mem_union_left _ (recover hd).1,(recover hd).2⟩
    · exact ⟨mem_union_right _ (recover ht).1,(recover ht).2⟩
  have inj (u) (hu : u ∈ ws) (v) (hv : v ∈ ws) (eq : mask u = mask v) : u = v := by
    rw [← (hit u hu).2,← (hit v hv).2,eq]
  let W := (ws.map mask).toFinset
  let ds := ws.filter (marked (packed D))
  have size : W.card = ws.length := by
    unfold W
    rw [List.toFinset_card_of_nodup (h.1.1.map_on inj),List.length_map]
  have more : ds.length ≤ (W ∩ D).card := by
    have nd : (ds.map mask).Nodup :=
      (h.1.1.filter _).map_on fun u hu v hv =>
        inj u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1
    have sub : (ds.map mask).toFinset ⊆ W ∩ D := by
      intro p hp
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      obtain ⟨hws,hD⟩ := List.mem_filter.mp hm
      rw [mark_eq] at hD
      exact mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hws,rfl⟩),
        (recover hD).1⟩
    simpa only [List.toFinset_card_of_nodup nd,List.length_map] using card_le_card sub
  refine ⟨W,obstruct ?_ ?_ ?_ h.2⟩
  · intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact (hit _ hv).1
  · intro p hp
    rcases mem_union.mp hp with hw | hx
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
      exact ⟨v,by simp [hv],rfl⟩
    · rcases mem_insert.mp hx with rfl | hp
      · exact ⟨a,by simp,rfl⟩
      · exact ⟨b,by simp,(mem_singleton.mp hp).symm⟩
  · rw [size]
    exact Nat.add_le_add le_rfl more


theorem cast_number (p : Row) : mask (number p) = p := decode_code p

abbrev Denials := List (ℕ × List ℕ)
def bans (w : Denials) : ℕ := w.foldr (fun z a => 2^z.1 ||| a) 0

private theorem ban_mem (w : Denials) (n : ℕ) :
    marked (bans w) n = true ↔ ∃ z ∈ w, z.1 = n := by
  rw [mark_eq]
  induction w with
  | nil => simp [bans]
  | cons y ys ih =>
    change (2^y.1 ||| bans ys).testBit n = true ↔ _
    rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    simp only [List.mem_cons]; grind

def singles (D T : Rows) (w : Denials) : Bool :=
  w.all fun d => quick (packed D) (packed T) 1 d.1 d.1 d.2

def doubles (D T : Rows) (x : ℕ) (w : Denials) : Bool :=
  w.all fun d => quick (packed D) (packed T) 2 x d.1 d.2

theorem ban1 {D T : Rows} {w : Denials} (ok : singles D T w = true)
    {p : Row} (bad : marked (bans w) (number p) = true) :
    ∃ W, Blocked D T 1 {p} W := by
  obtain ⟨z,hz,eq⟩ := (ban_mem w _).mp bad
  have h := quick_ok (List.all_eq_true.mp ok z hz)
  simpa [eq,cast_number] using h

theorem ban2 {D T : Rows} {w : Denials} {p q : Row}
    (ok : doubles D T (number p) w = true)
    (bad : marked (bans w) (number q) = true) :
    ∃ W, Blocked D T 2 {p,q} W := by
  obtain ⟨z,hz,eq⟩ := (ban_mem w _).mp bad
  have h := quick_ok (List.all_eq_true.mp ok z hz)
  simpa [eq,cast_number] using h

end Pair21.Trial
end

section
namespace Pair21.Trial
open Finset

structure Offer where
  key : ℕ
  fee : ℕ
  bad : ℕ

def first (options : List Offer) (budget bad : ℕ) : Bool :=
  decide (∀ p : Row, 3 ≤ p.card → p.card ≤ budget + 3 →
    marked bad (number p) = true ∨ (number p, p.card-3) ∈ options.map (fun a => (a.key,a.fee)))

def next (options : List Offer) (a : Offer) (b : ℕ) : List Offer :=
  options.filter (fun q => decide (a.key ≤ q.key) && decide (q.fee ≤ b) && !marked a.bad q.key)

def SafeOffer (D T : Rows) (a : Offer) : Prop :=
  ∃ w, a.bad = bans w ∧ doubles D T a.key w = true

def Feasible (D T : Rows) (E : List Row) : Prop :=
  E.Pairwise (fun p q => number p ≤ number q) ∧ (∀ p ∈ E, 3 ≤ p.card) ∧
  ∀ U : List Row, U.Sublist E → ∀ W, ¬ Blocked D T U.length U.toFinset W

private theorem room {E : List Row} (h : ∀ p ∈ E, 3 ≤ p.card) {b : ℕ}
    (budget : (E.map card).sum ≤ 3*E.length + b) :
    ∀ p ∈ E, p.card ≤ b + 3 := by
  have lo (F : List Row) (big : ∀ p ∈ F, 3 ≤ p.card) : 3*F.length ≤ (F.map card).sum := by
    induction F with
    | nil => simp
    | cons x xs ih =>
      have := big x List.mem_cons_self
      have := ih (fun q hq => big q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  induction E generalizing b with
  | nil => simp
  | cons x xs ih =>
    have tail (q) (hq : q ∈ xs) := h q (List.mem_cons_of_mem _ hq)
    have := lo _ tail
    have := h x List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons] at budget
    intro p hp
    rcases List.mem_cons.mp hp with rfl | mem
    · omega
    · exact ih tail (by omega) p mem

def Covered (opts : List Offer) (E : List Row) : Prop :=
  ∀ p ∈ E, ∃ a ∈ opts, a.key = number p ∧ a.fee = p.card - 3

theorem initial {D T : Rows} {E : List Row} {b : ℕ} {opts : List Offer} {v : Denials}
    (h : Feasible D T E) (budget : (E.map card).sum ≤ 3*E.length + b)
    (one : singles D T v = true) (allowed : first opts b (bans v) = true) :
    Covered opts E := by
  intro p hp
  have yes := of_decide_eq_true allowed p (h.2.1 p hp) (room h.2.1 budget p hp)
  rcases yes with bad | good
  · obtain ⟨W,w⟩ := ban1 one bad
    exact False.elim (h.2.2 [p] (List.singleton_sublist.mpr hp) W (by simpa using w))
  · obtain ⟨a,ha,u⟩ := List.mem_map.mp good
    exact ⟨a,ha,(Prod.mk.inj u)⟩

end Pair21.Trial
end

section
namespace Pair21.Trial
open Finset

def pack (xs : List ℕ) : ℕ := xs.foldl (fun m x => m * 128 + x) 0
def score (xs : List ℕ) : ℕ := (xs.map (fun x => 32^(127-x))).sum

theorem score_append (s t : List ℕ) : score (s ++ t) = score s + score t := by
  simp [score]

private theorem number_word : ∀ x : Fin 128,
    number (univ.filter fun i : Fin 7 => x.val.testBit i.val) = x.val := by
  decide +kernel

-- Appending a word puts it in the lowest block. All previous blocks move up one.
private theorem score_blocks (xs : List ℕ) (bound : ∀ x ∈ xs, x < 128) :
    (∑ i ∈ range xs.length, 32 ^ (127 - ((pack xs >>> (7 * i)) % 128))) = score xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [score]
  | append_singleton xs x ih =>
    have hx := bound x (by simp)
    have prev := ih (fun y hy => bound y (by simp [hy]))
    have add : pack (xs ++ [x]) = pack xs * 128 + x := by simp [pack]
    have low : (pack xs * 128 + x) % 128 = x := by omega
    have high : (pack xs * 128 + x) >>> 7 = pack xs := by
      rw [Nat.shiftRight_eq_div_pow]
      change (pack xs * 128 + x) / 128 = pack xs
      omega
    have step (i : ℕ) : (pack xs * 128 + x) >>> (7 * (i + 1)) = pack xs >>> (7 * i) := by
      rw [show 7 * (i + 1) = 7 + 7 * i by omega, Nat.shiftRight_add, high]
    rw [List.length_append, List.length_singleton, sum_range_succ', score_append, add]
    simp only [step, Nat.mul_zero, Nat.shiftRight_zero, low, prev]
    simp [score]

theorem pack_ok (xs : List ℕ) (len : xs.length = 21) (bound : ∀ x ∈ xs, x < 128) :
    hist (Unit21.rows (pack xs)) = score xs := by
  have h := score_blocks xs bound
  rw [len, Finset.sum_range] at h
  refine Eq.trans (b := ∑ i : Fin 21, 32 ^ (127 - Unit21.line 7 (pack xs) i)) ?_ h
  apply sum_congr rfl
  intro i _
  have line : number (Unit21.rows (pack xs) i) = Unit21.line 7 (pack xs) i :=
    number_word ⟨Unit21.line 7 (pack xs) i, Nat.mod_lt _ (by decide : 0 < 128)⟩
  rw [rank, line]

end Pair21.Trial
end

section
namespace Pair21.Trial
open Finset

def charge (p : Row) : ℕ := ∑ i ∈ p, 16^i.val
def capcode (f : Fin 7 → ℕ) : ℕ := ∑ i, f i * 16^i.val
def allowed (c : ℕ) : Bool := (c &&& 0x8888888 == 0)

private theorem next_digit {d x m : ℕ} (small : d ≤ 7) (ok : x &&& m = 0) :
    (d + x * 16) &&& (8 + m * 16) = 0 := by
  have low : d &&& 8 = 0 :=
    (show ∀ i : Fin 8, i.val &&& 8 = 0 by decide) ⟨d, by omega⟩
  have rem : ((d + x * 16) &&& (8 + m * 16)) % 2^4 = 0 := by
    rw [Nat.and_mod_two_pow, show (d + x * 16) % 2^4 = d by omega,
      show (8 + m * 16) % 2^4 = 8 by omega, low]
  have div : ((d + x * 16) &&& (8 + m * 16)) / 2^4 = 0 := by
    rw [Nat.and_div_two_pow, show (d + x * 16) / 2^4 = x by omega,
      show (8 + m * 16) / 2^4 = m by omega, ok]
  omega

private theorem split_digit {n : ℕ} (f : Fin (n+1) → ℕ) :
    (∑ i, f i * 16^i.val) = f 0 + (∑ i : Fin n, f i.succ * 16^i.val) * 16 := by
  rw [Fin.sum_univ_succ, sum_mul]
  simp [pow_succ, Nat.mul_assoc]

private theorem mask_ok {n : ℕ} (f : Fin n → ℕ) (h : ∀ i, f i ≤ 7) :
    (∑ i, f i * 16^i.val) &&& (∑ i : Fin n, 8 * 16^i.val) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [split_digit f, split_digit (fun _ : Fin (n+1) => 8)]
    exact next_digit (h 0) (ih (fun i => f i.succ) fun i => h i.succ)

theorem cap_ok (f : Fin 7 → ℕ) (h : ∀ i, f i ≤ 7) : allowed (capcode f) = true := by
  have mask : (∑ i : Fin 7, 8 * 16^i.val) = 0x8888888 := by decide +kernel
  rw [allowed, capcode, ← mask, mask_ok f h]
  rfl

theorem charge_add (f : Fin 7 → ℕ) (p : Row) :
    capcode (fun i => f i + if i ∈ p then 1 else 0) = capcode f + charge p := by
  simp only [capcode, charge, Nat.add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  simp

end Pair21.Trial
end

section
namespace Pair21.Trial
open Finset

def enough (c t : ℕ) : Bool :=
  ((c + (1+t)*0x1111111) &&& 0x8888888 == 0x8888888)

private theorem lower_digit {d x m : ℕ} (lo : 8 ≤ d) (hi : d < 16) (ok : x &&& m = m) :
    (d + x * 16) &&& (8 + m * 16) = 8 + m * 16 := by
  have low : d &&& 8 = 8 :=
    (show ∀ i : Fin 16, 8 ≤ i.val → i.val &&& 8 = 8 by decide) ⟨d, hi⟩ lo
  have rem : ((d + x * 16) &&& (8 + m * 16)) % 2^4 = 8 := by
    rw [Nat.and_mod_two_pow, show (d + x * 16) % 2^4 = d by omega,
      show (8 + m * 16) % 2^4 = 8 by omega, low]
  have div : ((d + x * 16) &&& (8 + m * 16)) / 2^4 = m := by
    rw [Nat.and_div_two_pow, show (d + x * 16) / 2^4 = x by omega,
      show (8 + m * 16) / 2^4 = m by omega, ok]
  omega

private theorem lower_mask {n : ℕ} (f : Fin n → ℕ) (h : ∀ i, 8 ≤ f i ∧ f i < 16) :
    (∑ i, f i * 16^i.val) &&& (∑ i : Fin n, 8 * 16^i.val) =
      ∑ i : Fin n, 8 * 16^i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    have split (g : Fin (n+1) → ℕ) :
        (∑ i, g i * 16^i.val) = g 0 + (∑ i : Fin n, g i.succ * 16^i.val) * 16 := by
      rw [Fin.sum_univ_succ, sum_mul]
      simp [pow_succ, Nat.mul_assoc]
    rw [split f, split (fun _ : Fin (n+1) => 8)]
    exact lower_digit (h 0).1 (h 0).2 (ih (fun i => f i.succ) fun i => h i.succ)

theorem enough_ok (f : Fin 7 → ℕ) (t : ℕ) (ht : t ≤ 7)
    (lo : ∀ i, 7 ≤ f i + t) (hi : ∀ i, f i ≤ 7) :
    enough (capcode f) t = true := by
  have ones : (∑ i : Fin 7, 16^i.val : ℕ) = 0x1111111 := by decide +kernel
  have mask : (∑ i : Fin 7, 8 * 16^i.val) = 0x8888888 := by decide +kernel
  have add : capcode f + (1+t)*0x1111111 = capcode (fun i => f i + (1+t)) := by
    simp only [capcode, Nat.add_mul, sum_add_distrib, ← mul_sum, ones]
  have good (i) : 8 ≤ f i + (1+t) ∧ f i + (1+t) < 16 := by
    have := lo i
    have := hi i
    omega
  rw [enough, add, capcode, ← mask, lower_mask _ good]
  exact beq_self_eq_true _

end Pair21.Trial
end

section
namespace Pair21.Trial
open Finset

def used (E : List Row) (i : Fin 7) : ℕ :=
  (E.map (fun p => if i ∈ p then 1 else 0)).sum

def RangeOK (f : Fin 7 → ℕ) (E : List Row) (b : ℕ) : Prop :=
  ∀ i, f i + used E i ≤ 7 ∧
    7 + (E.map Finset.card).sum ≤ f i + used E i + 3 * E.length + b

theorem used_le (E : List Row) (i : Fin 7) : used E i ≤ E.length := by
  unfold used
  induction E with
  | nil => simp
  | cons p E ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    split <;> omega

end Pair21.Trial
end

section
namespace Pair21.Trial
open Finset

-- A 28-bit row charge contains seven base-16 digits.
def costs : ℕ := 5192938755637557503302983818608432737304707994971445794450633718394976513636668808827579412481577353158406854133203147113559870733204976924935063088960950207278446747484686613102840219395417433915854809606162355921400523675867700948338919606075605590767249185785747771762284673780615395137797361743553051998694700025587444946364940846556678043761533634935134697739016640690568475945963123371803794027722559891745801238006038556283812144275690314495787962773881629663316875710233525688101340680068502485845401667792836634331178418423599784104114042058580747356899956224969515222252027113030568351925173349630957102989590890437029984844848114962340207427571161263214453296606689700302095993541780799613986311720773230585385864195401494517048068881614774831548471585429257625339113398897104820373285642935295102721653713320668341512726285869232080641207188966665125169560474012160439099943076448757466131510458616756041513728081731698564440868747504641384409737808220185715201627303511559718048477436274853244086234180976332374693346417605656003315324840200602066641839824062906368
def cost (x : ℕ) := (costs >>> (28*x)) % (2^28)
private theorem lookup : ∀ p : Row, cost (number p) = charge p := by decide +kernel

def explore : ℕ → ℕ → ℕ → ℕ → List Offer → List ℕ
  | 0, _, m, _, _ => [m]
  | k+1, b, m, acc, opts =>
    opts.flatMap fun a =>
      let d := b-a.fee
      let r := acc + cost a.key
      if allowed r && enough r (k+d) then
        explore k d (m*128+a.key) r (next opts a d)
      else []

private theorem consume {f : Fin 7 → ℕ} {p : Row} {E : List Row} {b d : ℕ}
    (h : RangeOK f (p::E) b) (hd : d = b - (p.card-3)) (hp : 3 ≤ p.card) :
    RangeOK (fun i => f i + if i ∈ p then 1 else 0) E d := by
  intro i
  have hi := h i
  simp only [used,List.map_cons,List.sum_cons,List.length_cons] at hi ⊢
  omega

private theorem permit {f : Fin 7 → ℕ} {E : List Row} {b : ℕ}
    (h : RangeOK f E b)
    (big : ∀ p ∈ E, 3 ≤ p.card) (small : E.length + b ≤ 7) :
    (allowed (capcode f) && enough (capcode f) (E.length+b)) = true := by
  have hi (i) : f i ≤ 7 := (Nat.le_add_right _ _).trans (h i).1
  have lowsum : 3*E.length ≤ (E.map card).sum := by
    clear small h
    induction E with
    | nil => simp
    | cons p E ih =>
      have a := big p List.mem_cons_self
      have z := ih (fun q hq => big q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  rw [cap_ok _ hi, Bool.true_and]
  apply enough_ok _ _ small _ hi
  intro i
  have h1 := (h i).2
  have h2 := used_le E i
  omega

private theorem room2 {E : List Row} (h : ∀ p ∈ E, 3 ≤ p.card) {b : ℕ}
    (budget : (E.map card).sum ≤ 3*E.length + b) :
    ∀ p ∈ E, p.card ≤ b + 3 := by
  have lo (F : List Row) (big : ∀ p ∈ F, 3 ≤ p.card) : 3*F.length ≤ (F.map card).sum := by
    induction F with
    | nil => simp
    | cons x xs ih =>
      have := big x List.mem_cons_self
      have := ih (fun q hq => big q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  induction E generalizing b with
  | nil => simp
  | cons x xs ih =>
    have tail (q) (hq : q ∈ xs) := h q (List.mem_cons_of_mem _ hq)
    have := lo _ tail
    have := h x List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons] at budget
    intro p hp
    rcases List.mem_cons.mp hp with rfl | mem
    · omega
    · exact ih tail (by omega) p mem

theorem explore_ok {D T : Rows} {E : List Row} {b : ℕ} {opts : List Offer}
    (h : Feasible D T E) (budget : (E.map card).sum ≤ 3*E.length + b)
    (safe : ∀ a ∈ opts, SafeOffer D T a) (covered : Covered opts E) (m : ℕ)
    {f : Fin 7 → ℕ} (limit : RangeOK f E b) (small : E.length + b ≤ 7) :
    (E.map number).foldl (fun s v => s*128+v) m ∈ explore E.length b m (capcode f) opts := by
  induction E generalizing b opts m f with
  | nil => simp [explore]
  | cons p E ih =>
    obtain ⟨a,ha,ka,fa⟩ := covered p List.mem_cons_self
    rw [List.length_cons,explore]
    apply List.mem_flatMap.mpr
    refine ⟨a,ha,?_⟩
    have hi := h.2.1 p List.mem_cons_self
    have tail : Feasible D T E :=
      ⟨(List.pairwise_cons.mp h.1).2,fun q hq => h.2.1 _ (List.mem_cons_of_mem _ hq),
        fun U hu => h.2.2 U (hu.cons _)⟩
    simp only [List.map_cons,List.sum_cons,List.length_cons] at budget
    have pay : (E.map card).sum ≤ 3 * E.length + (b-a.fee) := by omega
    have more : Covered (next opts a (b-a.fee)) E := by
      intro q hq
      obtain ⟨u,hu,ku,fu⟩ := covered q (List.mem_cons_of_mem _ hq)
      have bound := room2 tail.2.1 pay q hq
      refine ⟨u,List.mem_filter.mpr ⟨hu,?_⟩,ku,fu⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq,ku,ka,Bool.not_eq_true']
      refine ⟨⟨(List.pairwise_cons.mp h.1).1 _ hq,by omega⟩,?_⟩
      apply Bool.eq_false_iff.mpr
      intro bad
      obtain ⟨w,ew,ok⟩ := safe a ha
      rw [ew] at bad
      rw [ka] at ok
      obtain ⟨W,block⟩ := ban2 ok bad
      have sub : [p,q].Sublist (p::E) := (List.singleton_sublist.mpr hq).cons_cons p
      exact h.2.2 _ sub W (by simpa using block)
    have lower := consume limit (show b-a.fee = b-(p.card-3) by rw [fa]) hi
    have fewer : E.length + (b-a.fee) ≤ 7 := by simp only [List.length_cons] at small; omega
    have pass := permit lower tail.2.1 fewer
    have go := ih tail pay (fun u hu => safe _ (List.mem_filter.mp hu).1) more (m*128+number p) lower fewer
    rw [charge_add] at pass go
    simp only [List.map_cons,List.foldl_cons,ka,lookup,pass,if_true]
    exact go


end Pair21.Trial
end

section
/- Read each support from the seven-bit block specified by the parent.
Each negative clause excludes one triangle. A positive clause lists the
possible edges on a set that has fewer labels than vertices. If all
these edges were absent, the set would contradict Hall's inequality.
For each derived clause, assume all its literals false and propagate
units from earlier clauses to a contradiction. The last clause is empty. -/

namespace PackedOne

namespace Hard21
open SimpleGraph Finset

def hard : List ℕ := [178065052202335180536994960692462289072243073,178240043074137944062769145103081518355530113,178152930829744558684401142231822956327158145,178239957344124515270110249006817176400773505,178076622509125436287858965095719808264126849,178152845759152828469128089502005165180404097,178076621823742246009501560988762531443065217,178152845058192752547583546609763976164229505,178076621808002462331767787807360189617750401,178076621802810482385883017236180067464331649,178064368984337319608480823428592580100702593,178064368979145020138666225432467739330560385,178076622467424163365690868960617181852287361,178076621802850730292440235849561546214687105,178076621802810165473232923069168833020379521,178065392484701777135168131297437697269907841,178065137272926593858960769478763772838494593,178076621802804441160805940605574907936457089,178075255335574793992110690711526778026934657,178064366964447321853737799175992491584340353,178240042409523946170311208651177988215357825,178250931445265416201142036638615804798124417,178250846379865982825060998423494443185291649,178152845759152828449785276388171098385105281,178163734794894298480616104375608914967871873,178065392484701774503939904748632985430999425,178064541778784472235758142268878705190322561,178064626849376202470374008112530563132375425,178064366299832989717469255744624620904464769,178076621802810165473232923069168763755643265,178163734088741925719879546968671296417776001,178076621802810165473232960178829693288530305,178076621802810165473232969402201730143306113,178076621802810165473232932508713651712115073,178064366299833323961279862724088961444168065,178250846374673685966526170794963946856071553]

def Impossible (p : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin 21), G.CliqueFree 3 →
    (∀ i j, G.Adj i j → Disjoint (Unit21.rows p i) (Unit21.rows p j)) →
    (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion (Unit21.rows p)).card) → False

namespace Rup19

def Holds (a : ℕ → Bool) (i : ℕ) : Prop := a (i/2) = decide (i%2 = 0)

def Sat (a : ℕ → Bool) (c : List ℕ) : Prop := ∃ i ∈ c, Holds a i

-- Bit i means that literal i has been shown false under the current assumptions.
private def marked (m i : ℕ) : Bool := decide (m / 2^i % 2 = 1)
private def mark (m i : ℕ) : ℕ := m ||| 2^i
private def flip (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

private def Respects (a : ℕ → Bool) (m : ℕ) : Prop :=
  ∀ i, marked m i = true → ¬ Holds a i

private theorem step {a : ℕ → Bool} {m i : ℕ} (h : Respects a m) (e : ¬ Holds a i) :
    Respects a (mark m i) := by
  intro j hj
  have bit (n : ℕ) : marked n j = n.testBit j := by
    rw [marked,Nat.testBit_eq_decide_div_mod_eq]
  rw [bit,mark,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
  rcases hj with t | rfl
  · exact h _ ((bit m).trans t)
  · exact e

private theorem opposite {a : ℕ → Bool} {i : ℕ} (h : Holds a i) : ¬ Holds a (flip i) := by
  unfold Holds at *
  unfold flip
  split <;> rename_i b
  · rw [show (i+1)/2 = i/2 by omega,h,decide_eq_true b,
      decide_eq_false (show (i+1)%2 ≠ 0 by omega)]
    decide
  · rw [show (i-1)/2 = i/2 by omega,h,decide_eq_false b,
      decide_eq_true (show (i-1)%2 = 0 by omega)]
    decide

private theorem assume_neg {a : ℕ → Bool} (c : List ℕ) (notSat : ¬ Sat a c) :
    Respects a (c.foldl mark 0) := by
  suffices ∀ m, Respects a m → Respects a (c.foldl mark m) by
    apply this
    intro i hi
    simp [marked] at hi
  induction c with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    intro m good
    apply ih (fun ⟨i,h,p⟩ => notSat ⟨i,List.mem_cons_of_mem _ h,p⟩)
    exact step good (fun p => notSat ⟨x,by simp,p⟩)

abbrev DB := Array (List ℕ)

def Known (a : ℕ → Bool) (db : DB) (n : ℕ) : Prop :=
  ∀ i, i < n → Sat a (db[i]?.getD [])

-- Hints may only name earlier clauses. Ignore a hint unless it forces a
-- literal or all its literals have already been falsified.
private def propagate (db : DB) (n : ℕ) : List ℕ → ℕ → Bool
  | [], _ => false
  | j :: js, m =>
    if j < n then
      match (db[j]?.getD []).filter (fun x => !marked m x) with
      | [] => true
      | [x] => propagate db n js (mark m (flip x))
      | _ => propagate db n js m
    else false

private theorem forced {a : ℕ → Bool} {db : DB} {n : ℕ} (known : Known a db n)
    (js : List ℕ) (m : ℕ) (good : Respects a m) (pass : propagate db n js m = true) : False := by
  induction js generalizing m with
  | nil => simp [propagate] at pass
  | cons j js ih =>
    rw [propagate] at pass
    split at pass
    next h =>
      obtain ⟨v,hv,t⟩ := known j h
      have unmarked : marked m v = false := by
        cases hx : marked m v with
        | false => rfl
        | true => exact (good v hx t).elim
      have mem : v ∈ (db[j]?.getD []).filter (fun x => !marked m x) :=
        List.mem_filter.mpr ⟨hv, by simp [unmarked]⟩
      split at pass
      next eq => simp [eq] at mem
      next x eq =>
        rw [eq,List.mem_singleton] at mem
        subst x
        exact ih _ (step good (opposite t)) pass
      next => exact ih _ good pass
    next => contradiction

def verify (db : DB) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | n, js::rest =>
    propagate db n js ((db[n]?.getD []).foldl mark 0) && verify db (n+1) rest

theorem start {a : ℕ → Bool} {base : List (List ℕ)} (rest : List (List ℕ))
    (sat : ∀ c ∈ base, Sat a c) : Known a (base++rest).toArray base.length := by
  intro i hi
  simpa only [List.getElem?_toArray,List.getElem?_append_left hi,List.getElem?_eq_getElem hi,
    Option.getD_some] using sat base[i] (List.getElem_mem hi)

theorem extend {db : DB} {n : ℕ} {hints : List (List ℕ)}
    (pass : verify db n hints = true) {a : ℕ → Bool}
    (known : Known a db n) : Known a db (n + hints.length) := by
  induction hints generalizing n with
  | nil => exact known
  | cons js rest ih =>
    rw [verify,Bool.and_eq_true] at pass
    have now : Sat a (db[n]?.getD []) := Classical.byContradiction fun bad =>
      forced known js _ (assume_neg _ bad) pass.1
    rw [List.length_cons,show n + (rest.length + 1) = n + 1 + rest.length by omega]
    apply ih pass.2
    intro i hi
    rcases (show i = n ∨ i < n by omega) with rfl | lt
    · exact now
    · exact known i lt

theorem finish {db : DB} {n : ℕ} (empty : db[n]?.getD [] = [])
    {a : ℕ → Bool} (known : Known a db (n+1)) : False := by
  have last := known n (Nat.lt_succ_self _)
  simp [empty, Sat] at last

end Rup19

namespace Input18
open SimpleGraph Finset Rup19
variable {n : ℕ} [NeZero n]

-- Negative entries name three vertices and their edges ij, ik, jk.
-- Positive entries give a Hall witness and all possible edges.
def initial (neg : List (Fin n × Fin n × Fin n × ℕ × ℕ × ℕ))
    (pos : List (Finset (Fin n) × List ℕ)) : List (List ℕ) :=
  neg.map (fun (_,_,_,x,y,z) => [2*x+1,2*y+1,2*z+1]) ++
  pos.map (fun (_,xs) => xs.map (fun k => 2*k))

def inputOK (U : Fin n → Finset (Fin 7)) (E : Array (Fin n × Fin n))
    (neg : List (Fin n × Fin n × Fin n × ℕ × ℕ × ℕ))
    (pos : List (Finset (Fin n) × List ℕ)) : Bool :=
  neg.all (fun (i,j,k,x,y,z) => decide
    (E[x]? = some (i,j) ∧ E[y]? = some (i,k) ∧ E[z]? = some (j,k))) &&
  pos.all (fun (S,xs) => decide ((S.biUnion U).card < S.card) &&
    decide (∀ i ∈ S, ∀ j ∈ S, i < j → Disjoint (U i) (U j) →
        ∃ k ∈ xs, E[k]? = some (i,j)))

theorem initial_sound {U : Fin n → Finset (Fin 7)} {E : Array (Fin n × Fin n)}
    {neg : List (Fin n × Fin n × Fin n × ℕ × ℕ × ℕ)}
    {pos : List (Finset (Fin n) × List ℕ)} (ok : inputOK U E neg pos = true) :
    ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
      (∀ i j, G.Adj i j → Disjoint (U i) (U j)) →
      (∀ I : Finset (Fin n), Gᶜ.IsClique I → I.card ≤ (I.biUnion U).card) →
      ∃ a : ℕ → Bool, ∀ c ∈ initial neg pos, Rup19.Sat a c := by
  classical
  intro G tri apart hall
  let a := fun k : ℕ => decide (G.Adj (E[k]?.getD (0,0)).1 (E[k]?.getD (0,0)).2)
  have positive {x : ℕ} {i j : Fin n} (atx : E[x]? = some (i,j)) (h : G.Adj i j) :
      Holds a (2*x) := by
    rw [Holds, show 2*x/2 = x by omega, show 2*x%2 = 0 by omega]
    simp [a, atx, h]
  have negative {x : ℕ} {i j : Fin n} (atx : E[x]? = some (i,j)) (h : ¬ G.Adj i j) :
      Holds a (2*x+1) := by
    rw [Holds, show (2*x+1)/2 = x by omega, show (2*x+1)%2 = 1 by omega]
    simp [a, atx, h]
  refine ⟨a, ?_⟩
  intro c hc
  rw [inputOK, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at ok
  rw [initial, List.mem_append] at hc
  rcases hc with hn | hp
  · obtain ⟨⟨i,j,k,x,y,z⟩, mem, rfl⟩ := List.mem_map.mp hn
    have checked := ok.1 _ mem
    simp only [decide_eq_true_eq] at checked
    obtain ⟨hx,hy,hz⟩ := checked
    change Sat a [2*x+1,2*y+1,2*z+1]
    by_cases ij : G.Adj i j
    · by_cases ik : G.Adj i k
      · have jk : ¬ G.Adj j k := fun e =>
          tri {i,j,k} (is3Clique_triple_iff.mpr ⟨ij,ik,e⟩)
        exact ⟨_, by simp, negative hz jk⟩
      · exact ⟨_, by simp, negative hy ik⟩
    · exact ⟨_, by simp, negative hx ij⟩
  · obtain ⟨⟨S,xs⟩, mem, rfl⟩ := List.mem_map.mp hp
    have checked := ok.2 _ mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨small,possible⟩ := checked
    change Sat a (xs.map (fun k => 2*k))
    by_contra no
    have absent (i : Fin n) (hi : i ∈ S) (j : Fin n) (hj : j ∈ S) (lt : i < j) :
        ¬ G.Adj i j := by
      intro edge
      obtain ⟨k,hk,eq⟩ := possible i hi j hj lt (apart _ _ edge)
      exact no ⟨_, List.mem_map.mpr ⟨k,hk,rfl⟩, positive eq edge⟩
    apply (not_lt_of_ge (hall S ?_)) small
    intro i hi j hj ne
    refine ⟨ne, ?_⟩
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact absent _ hi _ hj lt
    · exact fun e => absent _ hj _ hi gt e.symm

end Input18

open SimpleGraph Finset Input18 Rup19

private def check (p : ℕ) (edges : Array (Fin 21 × Fin 21))
    (neg : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ))
    (pos : List (Finset (Fin 21) × List ℕ)) (extra hints : List (List ℕ)) : Bool :=
  let base := initial neg pos
  let db := (base ++ extra).toArray
  let n := base.length + hints.length
  inputOK (Unit21.rows p) edges neg pos &&
    verify db base.length hints && decide (0 < n) && (db[n-1]?.getD [] == [])

private theorem checked {p : ℕ} {edges : Array (Fin 21 × Fin 21)}
    {neg : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ)}
    {pos : List (Finset (Fin 21) × List ℕ)} {extra hints : List (List ℕ)}
    (ok : check p edges neg pos extra hints = true) : Impossible p := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨inputs,pass⟩,len⟩,empty⟩ := ok
  intro G tri apart hall
  obtain ⟨a,sat⟩ := initial_sound inputs G tri apart hall
  have known := extend pass (start extra sat)
  have bad := known _ (Nat.sub_lt len (by decide : 0 < 1))
  rw [empty] at bad
  simp [Sat] at bad

private def edges0 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,15),(0,16),(0,17),(0,18),(0,19),(1,6),(1,10),(1,11),(1,12),(1,13),(1,15),(1,16),(1,17),(1,18),(1,19),(2,5),(2,8),(2,9),(2,11),(2,12),(2,16),(2,17),(2,18),(2,19),(3,4),(3,7),(3,11),(3,12),(3,16),(3,17),(3,18),(3,19),(4,8),(4,9),(4,10),(4,12),(4,13),(4,15),(4,17),(4,19),(5,7),(5,10),(5,12),(5,13),(5,15),(5,17),(5,19),(6,7),(6,8),(6,9),(6,12),(6,14),(6,17),(6,19),(7,9),(7,10),(7,11),(7,15),(7,16),(7,19),(8,10),(8,11),(8,15),(8,16),(8,19),(9,15),(9,16),(9,17),(9,18),(10,14),(10,16),(10,17),(10,18),(11,14),(11,15),(11,17),(12,14),(12,15),(12,16),(13,14),(13,16)]
private def neg0 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,5,15,1,9,53),(0,6,12,2,7,59),(0,6,17,2,11,61),(0,8,11,3,6,70),(0,8,19,3,13,73),(1,6,17,14,21,61),(1,10,17,15,21,80),(1,12,16,17,20,87),(2,5,17,24,30,54),(2,8,11,25,27,70),(2,9,17,26,30,76),(2,11,17,27,30,84),(3,4,12,33,36,44),(3,7,11,34,35,65),(3,12,16,36,37,87),(4,8,10,41,43,69),(4,10,17,43,47,80),(5,7,15,49,53,66),(5,7,19,49,55,68),(5,10,17,50,54,80),(5,12,15,51,53,86),(7,9,16,63,67,75),(7,11,15,65,66,83),(8,10,16,69,72,79)]
private def pos0 : List (Finset (Fin 21) × List ℕ) :=
  [({0,2,4,6},[2]),({0,1,4,5,14},[1]),({1,4,5,14,16},[20]),({0,1,7,8,14},[3]),({1,7,8,14,17},[21]),({8,9,10,12,13},[69]),({3,9,10,12,13},[36]),({6,10,11,12,13},[59]),({6,15,16,17,18},[61]),({12,13,15,17,19},[86]),({10,13,15,17,19},[80]),({12,16,17,18,19},[87]),({11,16,17,18,19},[84]),({1,3,4,5,6},[14,33]),({1,2,4,5,6},[14,24]),({1,2,3,7,8},[25,34]),({1,2,3,9,10},[15,26]),({1,4,5,7,8},[41,49]),({1,7,8,9,12},[17,63]),({2,4,6,10,11},[27,43]),({4,7,16,17,18},[47,67]),({3,5,9,10,11},[35,50]),({3,5,6,15,16},[37,53]),({5,8,9,11,12},[51,70]),({5,8,16,17,18},[54,72]),({5,9,11,16,19},[55,75]),({8,9,12,17,19},[73,76]),({10,11,15,16,19},[79,83]),({0,2,7,15,17},[9,11,30,66]),({0,4,7,11,12},[6,7,44,65]),({0,7,12,17,19},[7,11,13,68])]
private def extra0 : List (List ℕ) := [[18,22,49,107,109,131,139,141,161],[]]
private def hints0 : List (List ℕ) := [[19,45,13,39,9,43,15,41,17,52,8],[36,35,34,33,32,31,30,29,28,27,26,25,24,14,46,20,47,7,42,6,40,5,38,37,12,3,2,1,53,0,55,48,23,51,22,52,11,43,16,44,21,49,15,41,18,54,10,50,4]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case0 : Impossible 178065052202335180536994960692462289072243073 :=
  checked (edges := edges0) (neg := neg0) (pos := pos0) (extra := extra0)
    (hints := hints0) (by decide +kernel)

private def edges1 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,19),(1,6),(1,8),(1,9),(1,11),(1,12),(1,13),(1,15),(1,16),(1,19),(2,5),(2,7),(2,9),(2,10),(2,12),(2,13),(2,14),(2,16),(2,19),(3,4),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,7),(4,8),(4,10),(4,11),(4,13),(4,14),(4,15),(4,19),(5,8),(5,11),(5,13),(5,15),(5,17),(5,18),(5,19),(6,7),(6,10),(6,13),(6,14),(6,17),(6,18),(6,19),(7,11),(7,12),(7,15),(7,16),(7,18),(8,10),(8,12),(8,14),(8,16),(8,18),(9,10),(9,11),(9,14),(9,15),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg1 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,5,11,1,7,49),(0,5,15,1,11,51),(0,6,10,2,6,56),(0,6,14,2,10,58),(0,7,15,3,11,64),(0,8,16,4,12,70),(0,10,15,6,11,77),(0,10,16,6,12,78),(0,11,14,7,10,80),(0,12,14,8,10,83),(0,12,15,8,11,84),(3,13,16,35,36,88),(5,13,15,50,51,87),(6,13,14,57,58,86),(7,11,16,62,65,81),(8,10,16,67,70,78),(8,12,14,68,69,83),(9,10,15,72,75,77),(9,11,14,73,74,80)]
private def pos1 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,4,5},[1]),({0,2,4,6},[2]),({7,10,13,14,19},[86]),({8,11,13,15,19},[87]),({9,12,13,16,19},[88]),({0,1,7,14,17},[3,10]),({0,1,10,14,18},[6,10]),({0,2,8,15,17},[4,11]),({0,2,11,15,18},[7,11]),({0,4,12,16,18},[8,12]),({5,6,10,11,12},[49,56]),({5,6,14,15,16},[51,58]),({3,6,14,15,16},[36,58]),({3,5,14,15,16},[36,51]),({3,8,10,11,13},[35,67]),({3,7,10,11,13},[35,62]),({3,7,8,14,15},[64,69]),({3,10,11,14,15},[77,80]),({5,9,10,12,13},[50,72]),({5,7,9,14,16},[65,74]),({5,10,12,14,16},[78,83]),({6,9,11,12,13},[57,73]),({6,8,11,12,13},[57,68]),({6,8,9,15,16},[70,75]),({6,11,12,15,16},[81,84])]
private def extra1 : List (List ℕ) := [[3,5,21,175,177],[]]
private def hints1 : List (List ℕ) := [[3,31,30,12,37,11,33,1,27,26,8,36,17,42,15,39,9,28,5],[23,22,21,20,19,44,25,24,2,29,0,27,6,36,4,35,1,32,30,13,41,40,18,38,16,39,11,34,14,43,10,28,7]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case1 : Impossible 178240043074137944062769145103081518355530113 :=
  checked (edges := edges1) (neg := neg1) (pos := pos1) (extra := extra1)
    (hints := hints1) (by decide +kernel)

private def edges2 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,19),(1,6),(1,8),(1,9),(1,11),(1,12),(1,13),(1,15),(1,16),(1,19),(2,5),(2,7),(2,9),(2,10),(2,12),(2,13),(2,14),(2,16),(2,19),(3,4),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,7),(4,8),(4,10),(4,11),(4,13),(4,14),(4,15),(4,16),(5,8),(5,11),(5,13),(5,15),(5,16),(5,17),(5,18),(6,7),(6,10),(6,13),(6,14),(6,16),(6,17),(6,18),(7,11),(7,12),(7,15),(7,18),(7,19),(8,10),(8,12),(8,14),(8,18),(8,19),(9,10),(9,11),(9,14),(9,15),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,16),(12,17),(13,14),(13,15)]
private def neg2 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,5,15,1,11,51),(0,6,10,2,6,56),(0,6,14,2,10,58),(0,7,15,3,11,64),(0,8,10,4,6,67),(0,8,14,4,10,69),(0,9,10,5,6,72),(0,11,14,7,10,80),(0,11,16,7,12,81),(0,13,14,9,10,87),(1,9,11,16,17,73),(2,10,16,26,30,78),(2,12,16,27,30,85),(3,12,16,34,36,85),(4,7,11,40,43,62),(4,11,16,43,47,81),(5,13,15,50,51,88),(6,10,16,56,59,78),(6,13,14,57,58,87),(7,12,15,63,64,84),(8,12,14,68,69,83),(9,10,15,72,75,77)]
private def pos2 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,4,5},[1]),({0,2,4,6},[2]),({2,8,15,16,17},[30]),({5,10,12,14,19},[83]),({6,11,12,15,19},[84]),({9,12,13,16,19},[85]),({1,2,3,10,11},[17,26]),({1,4,5,7,9},[16,40]),({0,1,7,14,17},[3,10]),({0,1,10,14,18},[6,10]),({2,4,6,11,12},[27,43]),({0,2,8,15,17},[4,11]),({0,2,11,15,18},[7,11]),({0,13,16,17,18},[9,12]),({3,6,10,11,12},[34,56]),({3,5,6,14,15},[51,58]),({7,8,10,11,13},[62,67]),({7,8,14,15,16},[64,69]),({3,8,14,15,16},[36,69]),({3,7,14,15,16},[36,64]),({3,10,11,14,15},[77,80]),({7,9,10,12,13},[63,72]),({5,7,10,12,13},[50,63]),({7,10,13,14,16},[78,87]),({8,9,11,12,13},[68,73]),({6,8,11,12,13},[57,68]),({6,8,9,15,16},[59,75]),({8,11,13,15,16},[81,88]),({0,4,9,16,17},[5,12,47])]
private def extra2 : List (List ℕ) := [[3,5,21,169,171],[]]
private def hints2 : List (List ℕ) := [[2,37,0,34,33,7,42,5,40,39,19,44,43,21,48,16,49,13,36,17,45,9,35,8],[27,26,25,24,23,22,12,32,51,31,30,1,36,13,41,40,20,47,46,19,44,43,6,3,34,33,4,38,14,29,10,28,11,45,18,37,16,49,15,50,8]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case2 : Impossible 178152930829744558684401142231822956327158145 :=
  checked (edges := edges2) (neg := neg2) (pos := pos2) (extra := extra2)
    (hints := hints2) (by decide +kernel)

private def edges3 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,14),(0,15),(0,17),(0,18),(0,19),(1,6),(1,8),(1,9),(1,11),(1,12),(1,15),(1,17),(1,18),(1,19),(2,5),(2,7),(2,9),(2,10),(2,12),(2,14),(2,17),(2,18),(2,19),(3,4),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,7),(4,8),(4,10),(4,11),(4,14),(4,15),(4,17),(4,18),(4,19),(5,8),(5,11),(5,13),(5,15),(5,17),(5,18),(5,19),(6,7),(6,10),(6,13),(6,14),(6,17),(6,18),(6,19),(7,11),(7,12),(7,15),(7,16),(7,18),(8,10),(8,12),(8,14),(8,16),(8,18),(9,10),(9,11),(9,14),(9,15),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15)]
private def neg3 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,12,0,8,34),(0,5,8,1,4,49),(0,5,11,1,7,50),(0,6,7,2,3,56),(0,6,10,2,6,57),(0,7,18,3,12,67),(0,8,18,4,12,72),(0,9,14,5,9,75),(0,9,15,5,10,76),(0,10,17,6,11,80),(0,11,17,7,11,83),(1,9,15,16,19,76),(1,11,17,17,20,83),(1,12,15,18,19,85),(2,5,17,23,29,53),(2,9,10,25,26,73),(2,9,14,25,28,75),(2,12,14,27,28,84),(3,4,18,32,38,47),(3,9,18,33,38,77),(3,12,17,34,37,86),(4,7,18,40,47,67),(4,8,18,41,47,72),(4,10,15,42,45,78),(4,11,14,43,44,81),(5,8,18,49,54,72),(5,11,17,50,53,83),(6,7,18,56,61,67),(6,10,17,57,60,80),(7,12,15,64,65,85)]
private def pos3 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3},[0]),({0,1,4,5,16},[1]),({1,4,5,14,16},[44]),({0,2,4,6,16},[2]),({2,4,6,15,16},[45]),({10,14,17,18,19},[80]),({7,14,17,18,19},[67]),({11,15,17,18,19},[83]),({8,15,17,18,19},[72]),({2,3,4,5,6},[23,32]),({1,2,3,10,11},[17,26]),({1,2,3,14,15},[19,28]),({1,4,5,7,9},[16,40]),({1,4,5,10,12},[18,42]),({0,1,7,10,13},[3,6]),({2,4,6,8,9},[25,41]),({2,4,6,11,12},[27,43]),({0,2,8,11,13},[4,7]),({0,4,9,12,13},[5,8]),({5,6,7,8,9},[49,56]),({3,5,7,8,9},[33,49]),({5,6,10,11,12},[50,57]),({3,6,10,11,12},[34,57]),({3,5,10,11,12},[34,50]),({3,7,14,15,17},[37,65]),({3,11,14,15,18},[38,81]),({3,10,14,15,18},[38,78]),({5,7,9,10,12},[64,73]),({5,7,9,14,17},[53,75]),({5,10,12,14,18},[54,84]),({6,8,9,15,17},[60,76]),({6,11,12,15,18},[61,85]),({9,12,17,18,19},[77,86]),({0,4,12,16,18},[8,12,47]),({0,1,7,14,17},[3,9,11,20]),({0,2,8,15,17},[4,10,11,29])]
private def extra3 : List (List ℕ) := [[3,5,25,135,145],[1,3,5,15,24,89,135,145,161,167],[]]
private def hints3 : List (List ℕ) := [[6,47,5,44,4,51,2],[10,2,53,51,28,60,4,44,3,49,25,59,1,0,63,48,22,45,21,42,11,41,17,46,24,55,18,39,16,58,14,65,8],[38,37,36,35,34,33,32,31,30,66,67,47,1,50,49,27,61,3,44,9,4,52,51,26,58,0,63,48,22,45,16,41,13,43,23,56,19,62,20,54,29,57,15,40,12,64,7]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case3 : Impossible 178239957344124515270110249006817176400773505 :=
  checked (edges := edges3) (neg := neg3) (pos := pos3) (extra := extra3)
    (hints := hints3) (by decide +kernel)

private def edges4 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,18),(1,6),(1,8),(1,9),(1,11),(1,12),(1,14),(1,15),(1,16),(1,18),(2,5),(2,7),(2,9),(2,10),(2,12),(2,13),(2,15),(2,16),(2,18),(3,4),(3,9),(3,12),(3,15),(3,16),(3,17),(3,18),(3,19),(4,7),(4,8),(4,10),(4,11),(4,13),(4,14),(4,16),(4,18),(5,8),(5,11),(5,14),(5,16),(5,17),(5,18),(5,19),(6,7),(6,10),(6,13),(6,16),(6,17),(6,18),(6,19),(7,11),(7,12),(7,14),(7,15),(7,18),(7,19),(8,10),(8,12),(8,15),(8,18),(8,19),(9,10),(9,11),(9,14),(9,18),(9,19),(10,14),(10,15),(10,16),(10,17),(11,15),(11,16),(11,17),(12,14),(12,16),(12,17),(13,14),(13,15)]
private def neg4 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,12,0,8,34),(0,3,15,0,11,35),(0,5,8,1,4,48),(0,5,11,1,7,49),(0,5,14,1,10,50),(0,7,14,3,10,64),(0,9,18,5,13,76),(0,10,14,6,10,78),(0,11,15,7,11,82),(0,12,14,8,10,85),(0,12,16,8,12,86),(1,6,16,14,21,58),(1,6,18,14,22,60),(2,5,16,23,30,51),(3,4,16,32,36,46),(3,4,18,32,38,47),(3,9,18,33,38,76),(3,12,16,34,36,86),(6,7,18,55,60,66),(6,10,16,56,58,80),(7,11,15,62,65,82),(7,12,14,63,64,85),(9,10,14,73,75,78)]
private def pos4 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3},[0]),({0,1,4,5},[1]),({2,8,14,16,17},[30]),({4,9,15,16,17},[46]),({4,12,15,18,19},[47]),({3,7,10,11,13},[62]),({5,9,10,12,13},[73]),({5,7,10,12,13},[63]),({2,3,4,5,6},[23,32]),({1,2,4,5,6},[14,23]),({0,2,8,14,17},[4,10]),({0,2,11,14,19},[7,10]),({0,4,9,15,17},[5,11]),({0,4,12,15,19},[8,11]),({5,6,7,8,9},[48,55]),({3,5,7,8,9},[33,48]),({5,6,10,11,12},[49,56]),({3,5,10,11,12},[34,49]),({3,5,6,14,15},[35,50]),({3,7,8,14,16},[36,64]),({3,10,11,14,18},[38,78]),({5,7,9,15,16},[51,65]),({7,10,13,16,18},[66,80]),({6,9,14,15,16},[58,75]),({11,12,14,15,18},[82,85]),({6,12,14,15,18},[60,85]),({6,11,14,15,18},[60,82]),({9,12,15,16,18},[76,86]),({0,1,7,16,17},[3,12,21]),({0,1,10,18,19},[6,13,22])]
private def extra4 : List (List ℕ) := [[1,3,21,61,93,95,125,147],[]]
private def hints4 : List (List ℕ) := [[4,41,1,36,35,9,48,47,20,44,13,32,31,15,43,22,46,14,42,12,11,7,52,6,50,10,51,5],[30,29,28,27,26,25,24,23,53,34,33,3,40,39,2,38,37,0,36,8,49,47,21,42,18,45,19,46,22,43,17,50,16]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case4 : Impossible 178076622509125436287858965095719808264126849 :=
  checked (edges := edges4) (neg := neg4) (pos := pos4) (extra := extra4)
    (hints := hints4) (by decide +kernel)

private def edges5 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,13),(0,14),(0,15),(0,16),(0,18),(0,19),(1,6),(1,8),(1,9),(1,11),(1,13),(1,15),(1,16),(1,18),(1,19),(2,5),(2,7),(2,9),(2,10),(2,13),(2,14),(2,16),(2,18),(2,19),(3,4),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,7),(4,8),(4,10),(4,11),(4,13),(4,14),(4,15),(4,16),(4,18),(5,8),(5,11),(5,13),(5,15),(5,16),(5,17),(5,18),(6,7),(6,10),(6,13),(6,14),(6,16),(6,17),(6,18),(7,11),(7,12),(7,15),(7,18),(7,19),(8,10),(8,12),(8,14),(8,18),(8,19),(9,10),(9,11),(9,14),(9,15),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,16),(13,14),(13,15)]
private def neg5 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,13,0,8,35),(0,5,13,1,8,51),(0,5,16,1,11,53),(0,6,13,2,8,58),(0,6,16,2,11,60),(0,6,18,2,12,62),(1,9,11,16,17,74),(1,11,16,17,20,82),(2,9,10,25,26,73),(2,10,16,26,29,79),(3,9,18,33,38,77),(4,7,11,40,43,63),(4,8,10,41,42,68),(5,8,18,49,55,71),(5,13,15,51,52,88),(6,7,18,56,62,66),(6,13,14,58,59,87),(9,10,15,73,76,78),(9,11,14,74,75,81)]
private def pos5 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3},[0]),({0,1,4,5,12},[1]),({1,4,5,10,12},[42]),({1,7,14,16,17},[20]),({0,2,4,6,12},[2]),({2,4,6,11,12},[43]),({2,8,15,16,17},[29]),({5,10,14,18,19},[55]),({6,11,15,18,19},[62]),({9,13,16,18,19},[77]),({1,2,3,10,11},[17,26]),({1,4,5,7,9},[16,40]),({2,4,6,8,9},[25,41]),({5,6,7,8,9},[49,56]),({3,6,7,8,9},[33,56]),({3,5,7,8,9},[33,49]),({3,5,6,14,15},[52,59]),({3,8,10,11,13},[35,68]),({3,7,10,11,13},[35,63]),({3,11,14,15,18},[38,81]),({3,10,14,15,18},[38,78]),({5,7,9,10,13},[51,73]),({5,7,9,14,16},[53,75]),({10,13,14,16,18},[79,87]),({7,13,14,16,18},[66,87]),({7,10,14,16,18},[66,79]),({6,8,9,11,13},[58,74]),({6,8,9,15,16},[60,76]),({11,13,15,16,18},[82,88]),({8,13,15,16,18},[71,88]),({8,11,15,16,18},[71,82]),({0,13,16,17,18},[8,11,12])]
private def extra5 : List (List ℕ) := [[1,3,5,17,85,87],[41,59,66,111,125],[103,111,117,125,164],[]]
private def hints5 : List (List ℕ) := [[3,45,1,40,0,37,36,12,31,11,30,8,29,6],[34,33,15,44,13,49,9,29,7],[49,47,14,35,16,43,15,32,13],[28,27,26,25,24,23,22,21,20,19,5,51,50,4,46,2,41,52,10,39,38,18,45,17,40,53,7,29,9,44,42,16,35,15,32,14,48,13]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case5 : Impossible 178152845759152828469128089502005165180404097 :=
  checked (edges := edges5) (neg := neg5) (pos := pos5) (extra := extra5)
    (hints := hints5) (by decide +kernel)

private def edges6 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(1,8),(1,9),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),(1,18),(2,5),(2,6),(2,9),(2,10),(2,12),(2,13),(2,15),(2,17),(2,18),(3,4),(3,9),(3,12),(3,13),(3,15),(3,17),(3,18),(3,19),(4,6),(4,8),(4,10),(4,11),(4,13),(4,14),(4,17),(4,18),(5,8),(5,11),(5,13),(5,14),(5,17),(5,18),(5,19),(6,11),(6,12),(6,14),(6,15),(6,16),(6,18),(6,19),(7,11),(7,12),(7,14),(7,15),(7,16),(7,18),(8,10),(8,12),(8,15),(8,18),(8,19),(9,10),(9,11),(9,14),(9,18),(9,19),(10,14),(10,15),(10,16),(10,17),(11,15),(11,17),(12,14),(12,17),(13,14),(13,15),(13,16)]
private def neg6 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,15,0,10,37),(0,5,14,1,9,52),(0,6,11,2,6,56),(0,6,12,2,7,57),(0,11,15,6,10,83),(0,12,14,7,9,85),(2,5,18,24,32,54),(3,4,18,33,39,48),(8,10,15,69,71,80),(9,10,14,74,76,79)]
private def pos6 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,6,7},[2]),({0,1,2,3,7},[0]),({0,1,4,5,7},[1]),({2,11,14,18,19},[32]),({4,12,15,18,19},[48]),({9,14,15,16,17},[76]),({8,14,15,16,17},[71]),({12,14,15,16,18},[85]),({11,14,15,16,18},[83]),({1,2,3,4,5},[24,33]),({0,2,11,14,19},[6,9]),({0,4,12,15,19},[7,10]),({3,5,14,15,16},[37,52]),({6,8,10,11,13},[56,69]),({3,10,11,14,18},[39,79]),({6,9,10,12,13},[57,74]),({5,10,12,15,18},[54,80])]
private def extra6 : List (List ℕ) := [[1,3,21,167],[]]
private def hints6 : List (List ℕ) := [[4,20,1,22,0],[18,17,16,15,14,13,12,11,10,27,21,5,20,3,25,9,24,7,19,6,26,8,23,2]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case6 : Impossible 178076621823742246009501560988762531443065217 :=
  checked (edges := edges6) (neg := neg6) (pos := pos6) (extra := extra6)
    (hints := hints6) (by decide +kernel)

private def edges7 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,17),(0,18),(0,19),(1,7),(1,9),(1,11),(1,12),(1,13),(1,15),(1,17),(1,18),(1,19),(2,5),(2,6),(2,9),(2,10),(2,12),(2,13),(2,14),(2,17),(2,18),(2,19),(3,4),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,6),(4,7),(4,10),(4,11),(4,13),(4,14),(4,15),(4,17),(4,18),(5,7),(5,8),(5,11),(5,13),(5,15),(5,17),(5,18),(6,11),(6,12),(6,15),(6,16),(6,18),(6,19),(7,10),(7,12),(7,14),(7,16),(7,18),(7,19),(8,10),(8,12),(8,14),(8,18),(8,19),(9,10),(9,11),(9,14),(9,15),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg7 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,9,0,4,34),(0,5,7,1,3,50),(0,5,18,1,12,56),(0,10,15,5,10,79),(0,11,14,6,9,82),(0,12,15,7,10,86),(0,13,15,8,10,89),(1,7,12,14,17,64),(1,7,18,14,21,67),(1,9,11,15,16,75),(1,9,18,15,21,78),(1,12,15,17,19,86),(2,10,17,26,30,81),(2,12,17,27,30,87),(2,13,14,28,29,88),(3,9,18,34,39,78),(4,6,18,41,49,61),(4,10,15,43,47,79),(4,11,14,44,46,82),(4,13,14,45,46,88)]
private def pos7 : List (Finset (Fin 21) × List ℕ) :=
  [({0,2,7,8},[3]),({0,1,2,3,8},[0]),({1,3,6,7,8},[14]),({0,1,4,5,16},[1]),({1,4,5,14,16},[46]),({2,7,8,11,13},[28]),({2,7,8,15,17},[30]),({4,12,16,18,19},[49]),({5,10,14,18,19},[56]),({11,12,15,18,19},[86]),({12,13,17,18,19},[87]),({9,13,17,18,19},[78]),({1,2,3,10,11},[16,26]),({1,2,3,14,15},[19,29]),({1,4,5,6,9},[15,41]),({1,4,5,10,12},[17,43]),({0,2,4,15,16},[10,47]),({3,5,6,7,9},[34,50]),({3,11,14,15,18},[39,82]),({3,10,14,15,18},[39,79]),({10,13,14,17,18},[81,88]),({6,13,14,17,18},[61,88]),({7,9,11,12,13},[64,75]),({7,13,15,17,18},[67,89]),({0,1,10,14,18},[5,9,12,21]),({0,2,4,11,12},[6,7,27,44]),({0,4,9,12,13},[4,7,8,45])]
private def extra7 : List (List ℕ) := [[8,21,24,29,54,88,93,99,157,159,165,173],[]]
private def hints7 : List (List ℕ) := [[5,45,4,3,44,10,34,16,41,19,46,8,43,6],[31,30,29,28,27,26,25,24,23,22,21,20,13,2,1,37,15,39,38,18,0,47,36,17,35,11,33,14,41,40,16,34,12,32,9,42,7]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case7 : Impossible 178152845058192752547583546609763976164229505 :=
  checked (edges := edges7) (neg := neg7) (pos := pos7) (extra := extra7)
    (hints := hints7) (by decide +kernel)

private def edges8 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,17),(0,18),(1,7),(1,8),(1,9),(1,11),(1,12),(1,13),(1,15),(1,17),(1,18),(2,5),(2,6),(2,8),(2,10),(2,12),(2,13),(2,14),(2,17),(2,18),(3,4),(3,8),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,6),(4,7),(4,10),(4,11),(4,13),(4,14),(4,15),(4,17),(4,18),(5,7),(5,11),(5,13),(5,15),(5,17),(5,18),(5,19),(6,11),(6,12),(6,15),(6,16),(6,18),(6,19),(7,10),(7,12),(7,14),(7,16),(7,18),(7,19),(8,10),(8,11),(8,14),(8,15),(8,18),(8,19),(9,10),(9,14),(9,18),(9,19),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg8 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,12,0,8,34),(0,5,11,1,7,50),(0,6,15,2,11,58),(0,8,15,4,11,71),(0,10,15,6,11,78),(0,12,14,8,10,84),(0,12,17,8,12,86),(1,7,18,14,22,66),(1,12,17,18,21,86),(2,5,18,23,31,54),(2,6,18,24,31,60),(3,4,18,32,38,48),(3,8,18,33,38,72),(4,10,17,42,47,80),(5,7,18,49,54,66),(5,11,17,50,53,83),(7,12,14,63,64,84),(8,11,14,69,70,81)]
private def pos8 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3},[0]),({0,1,4,5,16},[1]),({1,10,14,18,19},[22]),({2,11,15,18,19},[31]),({0,4,12,16,19},[8]),({4,12,16,18,19},[48]),({5,6,7,8,9},[49]),({3,6,7,8,9},[33]),({8,9,11,12,13},[69]),({7,9,11,12,13},[63]),({7,8,9,15,17},[71]),({1,2,3,4,5},[23,32]),({1,2,3,6,7},[14,24]),({1,4,5,10,12},[18,42]),({0,1,10,14,19},[6,10]),({0,2,11,15,19},[7,11]),({3,5,10,11,12},[34,50]),({6,7,14,15,17},[58,64]),({10,11,14,15,18},[78,81]),({3,11,14,15,18},[38,81]),({3,10,14,15,18},[38,78]),({5,6,8,14,17},[53,70]),({5,10,12,14,18},[54,84]),({6,10,14,17,18},[60,80]),({7,11,15,17,18},[66,83]),({8,12,13,17,18},[72,86]),({0,4,8,16,17},[4,12,47]),({0,1,6,14,17},[2,10,12,21])]
private def extra8 : List (List ℕ) := [[63,97,99,101,109,139],[]]
private def hints8 : List (List ℕ) := [[14,42,15,39,17,37,11,29,9],[28,27,26,25,24,23,22,21,20,19,18,0,34,1,33,3,46,40,16,35,5,32,4,38,36,17,39,15,42,12,43,7,30,10,41,6,44,13,31,8,45,2]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case8 : Impossible 178076621808002462331767787807360189617750401 :=
  checked (edges := edges8) (neg := neg8) (pos := pos8) (extra := extra8)
    (hints := hints8) (by decide +kernel)

private def edges9 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,15),(0,16),(0,17),(0,18),(1,7),(1,8),(1,9),(1,11),(1,12),(1,13),(1,15),(1,16),(1,17),(1,18),(2,5),(2,6),(2,8),(2,10),(2,12),(2,13),(2,16),(2,17),(2,18),(3,4),(3,8),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,6),(4,7),(4,10),(4,11),(4,13),(4,15),(4,17),(4,18),(5,7),(5,11),(5,13),(5,15),(5,17),(5,18),(5,19),(6,11),(6,12),(6,15),(6,16),(6,18),(6,19),(7,10),(7,12),(7,14),(7,16),(7,18),(7,19),(8,10),(8,11),(8,14),(8,15),(8,18),(8,19),(9,10),(9,14),(9,18),(9,19),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg9 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,8,0,4,34),(0,5,7,1,3,49),(0,6,12,2,8,57),(0,6,15,2,10,58),(0,6,16,2,11,59),(0,10,15,6,10,78),(0,10,16,6,11,79),(0,10,17,6,12,80),(0,13,16,9,11,89),(1,8,15,15,20,71),(1,11,16,17,21,82),(1,11,17,17,22,83),(1,12,15,18,20,85),(1,12,17,18,22,86),(2,5,18,24,32,54),(2,8,10,26,27,68),(2,8,18,26,32,72),(2,10,17,27,31,80),(3,4,13,33,36,45),(3,4,18,33,39,48),(3,8,18,34,39,72),(3,12,17,35,38,86),(4,6,18,41,48,60),(4,7,10,42,43,62),(4,7,18,42,48,66),(4,10,17,43,47,80),(5,7,18,49,54,66),(5,11,17,50,53,83),(6,11,16,56,59,82),(6,12,15,57,58,85),(7,10,16,62,65,79),(8,10,15,68,71,78)]
private def pos9 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3,14},[0]),({1,2,3,14,15},[20]),({0,1,4,5,14},[1]),({1,4,5,14,16},[21]),({0,1,10,14,19},[6]),({2,11,15,18,19},[32]),({4,12,16,18,19},[48]),({5,6,7,8,9},[49]),({3,6,7,8,9},[34]),({8,9,15,16,17},[71]),({7,9,15,16,17},[65]),({1,2,3,4,5},[24,33]),({1,2,3,10,11},[17,27]),({1,4,5,6,8},[15,41]),({1,4,5,10,12},[18,43]),({2,4,7,8,9},[26,42]),({0,4,12,16,19},[8,11]),({3,5,10,11,12},[35,50]),({6,7,10,11,13},[56,62]),({3,7,10,11,13},[36,62]),({3,6,7,15,17},[38,58]),({3,10,11,15,18},[39,78]),({6,8,10,12,13},[57,68]),({5,6,8,16,17},[53,59]),({5,10,12,16,18},[54,79]),({6,10,13,17,18},[60,80]),({11,12,15,16,18},[82,85]),({7,11,15,17,18},[66,83]),({12,13,16,17,18},[86,89]),({8,12,16,17,18},[72,86]),({0,1,6,14,17},[2,12,22]),({0,2,7,15,17},[3,10,12,31]),({0,4,8,12,13},[4,8,9,45]),({0,4,8,16,17},[4,11,12,47])]
private def extra9 : List (List ℕ) := [[8,13,21,24,41,43,65,69,97,131,161],[]]
private def hints9 : List (List ℕ) := [[5,53,20,61,19,43,14,56,30,50,6,65,48,25,46,13,62,12,58,28,55,10,44,3,52,21,49,27,59,24,47,15,54,2],[42,41,40,39,38,37,36,35,34,33,32,9,45,22,57,7,1,0,66,63,17,44,10,58,12,46,25,65,6,56,26,59,14,43,19,53,31,54,29,52,11,62,4,55,27,49,21,61,60,16,47,23,51,18,8,64,2]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case9 : Impossible 178076621802810482385883017236180067464331649 :=
  checked (edges := edges9) (neg := neg9) (pos := pos9) (extra := extra9)
    (hints := hints9) (by decide +kernel)

private def edges10 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,14),(0,15),(0,17),(0,18),(0,19),(1,7),(1,8),(1,10),(1,11),(1,12),(1,15),(1,17),(1,18),(1,19),(2,5),(2,6),(2,8),(2,9),(2,11),(2,12),(2,14),(2,18),(2,19),(3,4),(3,8),(3,11),(3,12),(3,13),(3,16),(3,18),(3,19),(4,6),(4,7),(4,9),(4,10),(4,12),(4,14),(4,15),(4,18),(4,19),(5,7),(5,10),(5,12),(5,13),(5,15),(5,18),(5,19),(6,10),(6,11),(6,15),(6,16),(6,17),(6,19),(7,9),(7,11),(7,14),(7,16),(7,19),(8,9),(8,10),(8,14),(8,15),(8,19),(9,15),(9,16),(9,17),(9,18),(10,14),(10,16),(10,18),(11,14),(11,15),(11,18),(12,14),(12,15),(12,16),(12,17),(13,14),(13,15),(13,17)]
private def neg10 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,8,0,4,33),(0,3,11,0,7,34),(0,5,7,1,3,49),(0,5,10,1,6,50),(0,5,15,1,10,53),(0,6,19,2,13,61),(0,7,9,3,5,62),(0,7,11,3,7,63),(0,7,14,3,9,64),(0,7,19,3,13,66),(0,8,10,4,6,68),(0,10,14,6,9,76),(0,10,18,6,12,78),(1,7,19,14,22,66),(1,10,18,16,21,78),(2,5,12,23,28,51),(2,6,19,24,31,61),(2,9,18,26,30,75),(3,4,12,32,35,44),(3,4,19,32,39,48),(4,12,14,44,45,82),(4,12,15,44,46,83),(5,7,19,49,55,66),(5,10,18,50,54,78),(6,11,15,57,58,80),(7,11,14,63,64,79),(8,9,15,67,70,72),(8,10,14,68,69,76)]
private def pos10 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3},[0]),({0,1,4,5,16},[1]),({1,4,5,14,16},[45]),({2,4,15,16,17},[46]),({2,7,10,12,13},[28]),({4,8,11,12,13},[44]),({3,5,14,15,17},[53]),({7,8,15,17,18},[70]),({10,11,15,17,19},[80]),({1,2,3,4,5},[23,32]),({1,2,3,6,7},[14,24]),({1,2,3,9,10},[16,26]),({0,2,7,10,13},[3,6]),({0,4,8,11,13},[4,7]),({3,5,6,7,8},[33,49]),({3,5,9,10,11},[34,50]),({3,7,9,10,12},[35,62]),({6,7,14,15,18},[58,64]),({9,10,14,15,19},[72,76]),({3,9,14,15,19},[39,72]),({6,8,9,11,12},[57,67]),({5,8,9,11,12},[51,67]),({5,6,9,11,12},[51,57]),({5,6,8,14,18},[54,69]),({5,9,11,14,19},[55,79]),({9,12,14,18,19},[75,82]),({6,12,14,18,19},[61,82]),({7,8,10,11,12},[63,68]),({10,12,15,18,19},[78,83]),({7,12,15,18,19},[66,83]),({0,4,11,16,19},[7,13,48]),({0,1,6,14,18},[2,9,12,21]),({0,1,9,14,19},[5,9,13,22]),({0,2,7,15,18},[3,10,12,30]),({0,2,10,15,19},[6,10,13,31])]
private def extra10 : List (List ℕ) := [[1,3,15,20,57,89,123,133,141,157,161],[]]
private def hints10 : List (List ℕ) := [[1,43,23,51,3,40,9,62,16,38,13,7,55,27,46,26,49,48,24,45,15,37,18,44,8,60,6],[36,35,34,33,32,31,30,29,28,21,57,56,20,54,53,4,63,41,0,42,22,52,2,40,12,61,17,39,14,10,55,25,45,24,50,48,26,47,46,15,37,19,58,11,59,5]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case10 : Impossible 178064368984337319608480823428592580100702593 :=
  checked (edges := edges10) (neg := neg10) (pos := pos10) (extra := extra10)
    (hints := hints10) (by decide +kernel)

private def edges11 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,7),(0,8),(0,9),(0,10),(0,11),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(0,19),(1,7),(1,8),(1,10),(1,11),(1,13),(1,15),(1,16),(1,17),(1,18),(1,19),(2,5),(2,8),(2,9),(2,11),(2,13),(2,14),(2,16),(2,18),(2,19),(3,4),(3,8),(3,11),(3,12),(3,13),(3,16),(3,18),(3,19),(4,5),(4,7),(4,9),(4,10),(4,13),(4,14),(4,15),(4,18),(4,19),(5,10),(5,11),(5,12),(5,15),(5,16),(5,17),(5,19),(6,10),(6,11),(6,15),(6,16),(6,17),(6,19),(7,9),(7,11),(7,12),(7,14),(7,16),(7,19),(8,9),(8,10),(8,14),(8,15),(8,19),(9,15),(9,16),(9,17),(9,18),(10,14),(10,16),(10,18),(11,14),(11,15),(11,18),(12,14),(12,15),(12,18),(13,14),(13,15),(13,16),(13,17)]
private def neg11 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,16,0,10,38),(0,3,19,0,13,40),(0,5,11,1,6,51),(0,8,9,3,4,69),(0,8,14,3,8,71),(0,10,14,5,8,78),(0,11,14,6,8,81),(0,11,15,6,9,82),(0,11,18,6,12,83),(1,7,16,14,20,67),(1,7,19,14,23,68),(1,8,15,15,19,72),(1,8,19,15,23,73),(1,11,18,17,22,83),(2,5,16,24,30,54),(2,5,19,24,32,56),(2,11,14,27,29,81),(3,13,16,37,38,89),(4,5,19,41,49,56),(4,9,18,43,48,77),(4,10,14,44,46,78),(4,13,14,45,46,87),(4,13,15,45,47,88),(5,10,16,50,54,79),(7,9,16,63,67,75),(8,9,15,69,72,74)]
private def pos11 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,5,6},[1]),({0,4,11,12},[6]),({0,1,2,3,6},[0]),({2,3,5,6,7},[24]),({1,3,5,6,7},[14]),({1,5,6,14,18},[22]),({4,8,11,12,13},[45]),({4,11,12,16,19},[49]),({3,14,15,16,17},[38]),({8,15,16,17,18},[72]),({7,15,16,17,18},[67]),({11,15,16,17,19},[82]),({10,15,16,17,19},[79]),({1,2,3,14,15},[19,29]),({0,1,4,6,8},[3,15]),({1,4,5,6,8},[15,41]),({1,4,9,11,12},[17,43]),({2,4,10,11,12},[27,44]),({2,4,15,16,17},[30,47]),({5,7,9,10,13},[50,63]),({3,7,9,10,13},[37,63]),({9,10,14,15,19},[74,78]),({3,9,14,15,19},[40,74]),({5,8,9,11,13},[51,69]),({5,8,14,16,18},[54,71]),({9,11,14,16,19},[75,81]),({9,13,14,18,19},[77,87]),({5,13,14,18,19},[56,87]),({5,9,14,18,19},[56,77]),({7,13,15,18,19},[68,88]),({11,13,16,18,19},[83,89]),({8,13,16,18,19},[73,89]),({0,1,4,14,16},[8,10,20,46]),({0,1,9,14,19},[4,8,13,23]),({0,2,10,15,19},[5,9,13,32]),({0,4,8,16,18},[3,10,12,48])]
private def extra11 : List (List ℕ) := [[8,13,26,29,49,91,109,135,159],[7,13,20,26,29,40,49,77,91,99,135,139,145,157,159],[6,13,17,18,20,26,45,49,77,135,157],[]]
private def hints11 : List (List ℕ) := [[23,45,24,51,14,44,22,55,10,59,6],[3,62,50,4,59,58,21,53,20,43,18,41,12,57,17,46,24,51,16,39,11],[6,51,24,46,17,56,13,42,8,61,19,54,15,60,5],[38,37,36,35,34,33,32,31,30,29,28,27,26,9,7,2,49,25,48,47,1,0,63,40,11,39,64,58,21,52,20,43,16,51,24,46,17,56,13,42,19,61,8]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case11 : Impossible 178064368979145020138666225432467739330560385 :=
  checked (edges := edges11) (neg := neg11) (pos := pos11) (extra := extra11)
    (hints := hints11) (by decide +kernel)

private def edges12 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,18),(1,5),(1,7),(1,8),(1,11),(1,12),(1,13),(1,15),(1,16),(1,18),(2,4),(2,6),(2,8),(2,10),(2,12),(2,13),(2,14),(2,16),(2,18),(3,8),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,7),(4,11),(4,13),(4,15),(4,17),(4,18),(4,19),(5,6),(5,10),(5,13),(5,14),(5,17),(5,18),(5,19),(6,11),(6,12),(6,15),(6,16),(6,18),(6,19),(7,10),(7,12),(7,14),(7,16),(7,18),(7,19),(8,10),(8,11),(8,14),(8,15),(8,18),(8,19),(9,10),(9,11),(9,14),(9,15),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg12 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,8,0,5,32),(0,3,16,0,12,36),(0,3,18,0,13,38),(0,4,7,1,4,40),(0,5,14,2,10,50),(0,6,12,3,8,55),(0,6,15,3,11,56),(0,6,18,3,13,58),(0,7,12,4,8,61),(0,7,14,4,10,62),(0,7,16,4,12,63),(0,7,18,4,13,64),(0,8,10,5,6,66),(0,8,11,5,7,67),(0,8,14,5,10,68),(0,8,15,5,11,69),(0,10,15,6,11,77),(0,10,16,6,12,78),(0,11,16,7,12,81),(0,12,15,8,11,84),(0,13,16,9,12,88),(1,5,18,14,22,52),(1,7,18,15,22,64),(1,8,11,16,17,67),(2,4,18,23,31,45),(2,6,18,24,31,58),(2,8,10,25,26,66),(2,8,18,25,31,70),(3,13,16,35,36,88),(4,7,18,40,45,64),(4,13,15,42,43,87),(5,13,14,49,50,86),(6,11,16,54,57,81),(6,12,15,55,56,84),(7,10,16,60,63,78),(7,12,14,61,62,83),(8,10,15,66,69,77),(8,11,14,67,68,80)]
private def pos12 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3},[0]),({1,4,6,8,9},[16]),({1,10,14,18,19},[22]),({2,5,7,8,9},[25]),({2,11,15,18,19},[31]),({1,2,3,4,5},[14,23]),({1,2,3,6,7},[15,24]),({1,2,3,10,11},[17,26]),({0,1,4,6,9},[1,3]),({0,1,6,14,17},[3,10]),({0,1,10,14,19},[6,10]),({0,2,5,7,9},[2,4]),({0,2,7,15,17},[4,11]),({0,2,11,15,19},[7,11]),({0,8,9,16,17},[5,12]),({0,13,17,18,19},[9,13]),({3,4,6,7,8},[32,40]),({4,5,14,15,16},[43,50]),({3,5,14,15,16},[36,50]),({3,4,14,15,16},[36,43]),({3,7,10,11,13},[35,60]),({3,6,10,11,13},[35,54]),({3,6,7,14,15},[56,62]),({10,11,14,15,18},[77,80]),({3,10,14,15,18},[38,77]),({6,8,10,12,13},[55,66]),({4,8,10,12,13},[42,66]),({4,6,10,12,13},[42,55]),({4,6,8,14,16},[57,68]),({10,12,14,16,18},[78,83]),({4,10,14,16,18},[45,78]),({6,10,13,14,18},[58,86]),({7,8,11,12,13},[61,67]),({5,8,11,12,13},[49,67]),({5,7,11,12,13},[49,61]),({5,7,8,15,16},[63,69]),({11,12,15,16,18},[81,84]),({5,12,15,16,18},[52,84]),({5,11,15,16,18},[52,81]),({7,11,13,15,18},[64,87]),({8,12,13,16,18},[70,88]),({0,8,9,12,13},[5,8,9]),({0,12,16,18,19},[8,12,13])]
private def extra12 : List (List ℕ) := [[1,21,25,177],[9,11,21,24,81,115,177],[1,21,33,51,177],[13,25,45,63,177],[]]
private def hints12 : List (List ℕ) := [[20,53,2,62,1,57,56,4,49,11,77,30,64,36,73,10],[9,60,3,46,6,51,13,71,70,8,80,11,77,7,69,31,56,55,30,65,33,74,32,59,28],[81,52,14,66,0,54,82,50,49,15,73,4,56,55,28,59,58,34,68,67,32,74,29,77,30,65,64,33,60,35,70,26,45,23],[20,17,68,67,24,43,21,76,75,18,51,19,79,16,61,12,64,63,33,60,35,72,70,37,66,32,59,28,57,56,31,69,30,77,25,44,22],[42,41,40,39,38,27,78,83,48,47,84,52,12,64,63,5,80,7,69,2,62,16,51,50,13,71,31,55,30,77,11]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case12 : Impossible 178076622467424163365690868960617181852287361 :=
  checked (edges := edges12) (neg := neg12) (pos := pos12) (extra := extra12)
    (hints := hints12) (by decide +kernel)

private def edges13 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,10),(0,11),(0,12),(0,13),(0,14),(0,16),(0,17),(0,18),(1,5),(1,7),(1,8),(1,11),(1,12),(1,13),(1,16),(1,17),(1,18),(2,4),(2,6),(2,8),(2,10),(2,12),(2,13),(2,14),(2,16),(2,17),(2,18),(3,8),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,7),(4,11),(4,13),(4,15),(4,17),(4,18),(4,19),(5,6),(5,10),(5,13),(5,14),(5,17),(5,18),(5,19),(6,11),(6,12),(6,15),(6,16),(6,18),(6,19),(7,10),(7,12),(7,14),(7,16),(7,18),(7,19),(8,10),(8,11),(8,14),(8,15),(8,18),(8,19),(9,10),(9,11),(9,14),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg13 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,8,0,5,33),(0,3,18,0,13,39),(0,8,11,5,7,68),(0,10,16,6,11,78),(0,10,17,6,12,79),(0,11,14,7,10,80),(0,11,16,7,11,81),(0,11,17,7,12,82),(0,12,14,8,10,83),(0,12,17,8,12,85),(0,13,14,9,10,86),(0,13,16,9,11,88),(1,5,18,14,22,53),(1,7,18,15,22,65),(2,4,18,23,32,46),(2,6,18,24,32,59),(2,8,14,25,29,69),(2,8,18,25,32,71),(3,12,17,35,38,85),(3,13,16,36,37,88),(4,7,18,41,46,65),(4,11,17,42,45,82),(5,10,17,49,52,79),(5,13,14,50,51,86),(6,11,16,55,58,81),(7,10,16,61,64,78),(7,12,14,62,63,83)]
private def pos13 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3,15},[0]),({1,2,3,14,15},[29]),({1,10,14,18,19},[22]),({2,5,7,8,9},[25]),({0,2,11,15,19},[7]),({2,11,15,18,19},[32]),({1,2,3,4,5},[14,23]),({1,2,3,6,7},[15,24]),({0,1,10,14,19},[6,10]),({3,4,6,7,8},[33,41]),({4,5,10,11,12},[42,49]),({3,5,10,11,12},[35,49]),({3,4,10,11,12},[35,42]),({3,4,5,14,16},[37,51]),({6,7,10,11,13},[55,61]),({3,7,10,11,13},[36,61]),({3,6,10,11,13},[36,55]),({3,6,7,14,17},[38,63]),({3,10,11,14,18},[39,80]),({6,8,14,16,17},[58,69]),({4,8,14,16,17},[45,69]),({10,12,14,16,18},[78,83]),({4,12,14,16,18},[46,83]),({4,10,14,16,18},[46,78]),({10,13,14,17,18},[79,86]),({6,13,14,17,18},[59,86]),({6,10,14,17,18},[59,79]),({7,8,11,12,13},[62,68]),({5,8,11,12,13},[50,68]),({5,7,8,16,17},[52,64]),({5,11,12,16,18},[53,81]),({7,11,13,17,18},[65,82]),({8,13,16,17,18},[71,88]),({8,12,16,17,18},[71,85]),({0,8,9,12,13},[5,8,9]),({0,8,9,16,17},[5,11,12]),({0,12,16,18,19},[8,11,13]),({0,13,17,18,19},[9,12,13])]
private def extra13 : List (List ℕ) := [[15,25,45,65,117,171,177],[1,15,21,24,45,65,91,117,177],[13,15,23,45,65],[45,65,83,91,93,101,117,125,171,177],[]]
private def hints13 : List (List ℕ) := [[9,7,58,13,34,15,53,52,4,35,10,61,2,55,54,23,40,19,43,42,24,57,12,33,14,50,49,26,44,25,56,22,38,18],[5,45,1,64,11,63,10,52,51,15,34,13,58,21,37,22,56,8,49,48,25,41,24,57,14,33,12],[6,57,12,33,14,50,3],[20,58,21,39,37,18,44,26,48,14,33,12,57,24,43,41,25,56,22,51,23,40,19],[32,31,30,29,28,27,17,60,59,16,47,46,65,66,35,67,62,2,55,54,0,36,68,50,49,26,44,18,39,38,21,58,13,34,15,53,52,23,40,22,56,25,42,19]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case13 : Impossible 178076621802850730292440235849561546214687105 :=
  checked (edges := edges13) (neg := neg13) (pos := pos13) (extra := extra13)
    (hints := hints13) (by decide +kernel)

private def edges14 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(1,5),(1,7),(1,9),(1,11),(1,12),(1,13),(1,15),(1,16),(1,17),(1,18),(2,3),(2,6),(2,9),(2,10),(2,12),(2,13),(2,14),(2,16),(2,17),(2,18),(3,7),(3,8),(3,11),(3,13),(3,15),(3,17),(3,18),(3,19),(4,7),(4,11),(4,13),(4,15),(4,17),(4,18),(5,6),(5,10),(5,13),(5,14),(5,17),(5,18),(5,19),(6,11),(6,12),(6,15),(6,16),(6,18),(6,19),(7,10),(7,12),(7,14),(7,16),(7,18),(7,19),(8,10),(8,12),(8,14),(8,16),(8,18),(9,10),(9,11),(9,14),(9,15),(9,18),(9,19),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg14 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,7,0,3,34),(0,3,11,0,6,36),(0,3,15,0,10,38),(0,3,18,0,13,40),(0,5,6,1,2,48),(0,5,18,1,13,53),(0,7,10,3,5,61),(0,7,14,3,9,63),(0,7,18,3,13,65),(0,10,17,5,12,80),(0,11,16,6,11,82),(0,12,15,7,10,85),(0,13,14,8,9,87),(1,5,18,14,23,53),(1,7,12,15,18,62),(1,7,16,15,21,64),(1,12,17,18,22,86),(1,13,16,19,21,89),(2,6,18,25,33,59),(2,9,18,26,33,76),(2,12,17,28,32,86),(2,13,16,29,31,89),(3,11,17,36,39,83),(3,13,15,37,38,88),(5,10,17,49,52,80),(5,13,14,50,51,87),(6,11,16,55,58,82),(6,12,15,56,57,85),(7,10,16,61,64,79),(7,12,14,62,63,84),(9,10,15,72,75,78),(9,11,14,73,74,81)]
private def pos14 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,3,4},[0]),({0,2,7,8},[3]),({1,3,4,10,12},[18]),({1,3,4,14,16},[21]),({1,10,14,18,19},[23]),({2,5,7,8,9},[26]),({2,7,8,11,13},[29]),({2,7,8,15,17},[32]),({2,11,15,18,19},[33]),({0,1,2,4,5},[1,14]),({0,1,2,6,8},[2,25]),({1,2,6,7,8},[15,25]),({0,1,10,14,19},[5,9]),({0,2,11,15,19},[6,10]),({3,5,6,7,9},[34,48]),({3,5,10,11,12},[36,49]),({3,5,14,15,16},[38,51]),({6,7,10,11,13},[55,61]),({6,7,14,15,17},[57,63]),({10,11,14,15,18},[78,81]),({6,9,10,12,13},[56,72]),({3,6,10,12,13},[37,56]),({6,9,14,16,17},[58,74]),({3,6,14,16,17},[39,58]),({3,12,14,16,18},[40,84]),({3,10,14,16,18},[40,79]),({10,13,14,17,18},[80,87]),({6,13,14,17,18},[59,87]),({6,10,14,17,18},[59,80]),({5,9,11,12,13},[50,73]),({5,7,11,12,13},[50,62]),({5,9,15,16,17},[52,75]),({5,7,15,16,17},[52,64]),({5,12,15,16,18},[53,85]),({5,11,15,16,18},[53,82]),({7,13,15,17,18},[65,88]),({7,11,15,17,18},[65,83]),({9,13,16,17,18},[76,89]),({9,12,16,17,18},[76,86]),({0,12,16,18,19},[7,11,13]),({0,13,17,18,19},[8,12,13]),({0,1,6,10,13},[2,5,8,19]),({0,1,6,14,17},[2,9,12,22]),({0,2,5,11,12},[1,6,7,28]),({0,2,5,15,16},[1,10,11,31])]
private def extra14 : List (List ℕ) := [[4,18,44,161],[3,7,38,44,67,97],[2,12,56,171],[99,103,118,159,165,169,171],[]]
private def hints14 : List (List ℕ) := [[74,44,9],[4,42,18,60,59,77,12,73,9,72,8,68,67,7,50,6,49,5,66,65,27,53,52,26,55,54,23,48,25,61,31,51,30,63,24,47,22],[75,45,11],[60,59,25,62,61,29,50,27,52,24,64,63,30,51,31,54,28,49,26],[40,39,38,37,36,35,34,33,32,19,70,69,21,20,17,16,0,46,78,41,13,66,65,79,10,76,11,71,3,57,56,2,48,1,47,80,18,43,15,64,24,58,25,62,14]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case14 : Impossible 178076621802810165473232923069168833020379521 :=
  checked (edges := edges14) (neg := neg14) (pos := pos14) (extra := extra14)
    (hints := hints14) (by decide +kernel)

private def edges15 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,8),(0,9),(0,10),(0,11),(0,12),(0,14),(0,15),(0,16),(0,17),(0,18),(0,19),(1,6),(1,10),(1,11),(1,12),(1,15),(1,16),(1,17),(1,18),(1,19),(2,5),(2,8),(2,9),(2,11),(2,12),(2,14),(2,16),(2,17),(2,19),(3,4),(3,7),(3,11),(3,12),(3,13),(3,16),(3,17),(3,19),(4,8),(4,9),(4,10),(4,12),(4,14),(4,15),(4,17),(4,19),(5,7),(5,10),(5,12),(5,13),(5,15),(5,17),(5,19),(6,7),(6,8),(6,9),(6,12),(6,13),(6,14),(6,17),(6,19),(7,9),(7,10),(7,11),(7,14),(7,15),(7,16),(7,19),(8,10),(8,11),(8,15),(8,16),(8,19),(9,15),(9,16),(9,17),(9,18),(10,14),(10,16),(10,17),(11,14),(11,15),(11,17),(12,14),(12,15),(12,16),(13,14),(13,15),(13,16)]
private def neg15 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,12,0,7,35),(0,3,16,0,10,37),(0,5,12,1,7,50),(0,5,15,1,9,52),(0,6,17,2,11,61),(0,8,10,3,5,70),(0,8,11,3,6,71),(0,8,15,3,9,72),(0,8,16,3,10,73),(0,8,19,3,13,74),(0,12,15,7,9,86),(0,12,16,7,10,87),(1,6,17,14,20,61),(2,5,17,23,30,53),(2,8,11,24,26,71),(2,8,19,24,31,74),(2,11,17,26,30,84),(3,4,17,32,38,46),(3,7,11,33,34,65),(3,7,16,33,37,68),(3,7,19,33,39,69),(4,8,10,40,42,70),(4,8,19,40,47,74),(4,10,17,42,46,81),(5,7,10,48,49,64),(5,7,15,48,52,67),(5,7,19,48,54,69),(6,9,17,57,61,77),(7,9,15,63,67,75),(7,9,16,63,68,76),(7,10,14,64,66,79),(7,11,14,65,66,82)]
private def pos15 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3},[0]),({0,1,4,5},[1]),({0,2,4,6},[2]),({0,7,12,13},[7]),({0,1,7,8,13},[3]),({7,8,9,12,13},[63]),({7,12,13,17,19},[69]),({6,15,16,17,18},[61]),({1,3,4,5,6},[14,32]),({1,2,4,5,6},[14,23]),({1,2,3,7,8},[24,33]),({1,4,5,7,8},[40,48]),({1,7,8,14,17},[20,66]),({2,4,6,10,11},[26,42]),({0,2,7,10,13},[5,64]),({0,4,7,11,13},[6,65]),({5,6,9,10,11},[49,57]),({3,6,9,10,11},[34,57]),({3,5,9,10,11},[34,49]),({3,5,14,15,16},[37,52]),({3,8,9,10,12},[35,70]),({3,8,14,15,17},[38,72]),({3,10,14,15,19},[39,79]),({3,9,14,15,19},[39,75]),({5,8,9,11,12},[50,71]),({5,8,14,16,17},[53,73]),({5,11,14,16,19},[54,82]),({5,9,14,16,19},[54,76]),({8,9,14,17,19},[74,77]),({10,12,15,17,19},[81,86]),({11,12,16,17,19},[84,87]),({0,2,7,15,17},[9,11,30,67]),({0,2,10,15,19},[5,9,13,31]),({0,4,7,16,17},[10,11,46,68]),({0,4,11,16,19},[6,10,13,47])]
private def extra15 : List (List ℕ) := [[18,22,53,127,139,143,169],[1,3,7,15,21,22,123,127,131,139,141,143],[20,22,67,75,77,123,129,139],[3,7,15,19,20,22,123,127,129,139,141,143],[7,10,18,49,123,129,141,143],[]]
private def hints15 : List (List ℕ) := [[16,63,28,55,20,42,14],[11,62,8,57,1,51,3,67,45,21,43,26,58,31,44,25,63,13,41,12],[20,54,30,44,19,65,17,40,12],[10,61,7,53,3,51,69,42,14,45,23,65,29,59,26,43,21],[14,45,21,43,24,48,27,60,15,64,9],[39,38,37,36,35,34,33,32,4,2,56,6,47,0,52,5,46,68,70,71,42,18,50,49,27,60,24,43,22,66,9]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case15 : Impossible 178065392484701777135168131297437697269907841 :=
  checked (edges := edges15) (neg := neg15) (pos := pos15) (extra := extra15)
    (hints := hints15) (by decide +kernel)

private def edges16 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,19),(1,6),(1,10),(1,11),(1,12),(1,13),(1,15),(1,16),(1,17),(1,19),(2,5),(2,8),(2,9),(2,11),(2,12),(2,14),(2,16),(2,17),(2,19),(3,4),(3,7),(3,11),(3,12),(3,16),(3,17),(3,18),(3,19),(4,8),(4,9),(4,10),(4,12),(4,13),(4,14),(4,15),(4,17),(4,19),(5,7),(5,10),(5,12),(5,13),(5,15),(5,17),(5,19),(6,7),(6,8),(6,9),(6,12),(6,14),(6,17),(6,19),(7,9),(7,10),(7,11),(7,14),(7,15),(7,16),(7,19),(8,10),(8,11),(8,15),(8,16),(8,19),(9,15),(9,16),(9,17),(9,18),(10,14),(10,16),(10,17),(10,18),(11,14),(11,15),(11,17),(12,14),(12,15),(12,16),(13,14),(13,16)]
private def neg16 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,16,0,11,36),(0,3,17,0,12,37),(0,5,15,1,10,53),(0,5,17,1,12,54),(0,6,9,2,4,58),(0,6,12,2,7,59),(0,6,14,2,9,60),(0,6,19,2,13,62),(0,8,10,3,5,70),(0,8,11,3,6,71),(0,8,15,3,10,72),(0,8,16,3,11,73),(0,8,19,3,13,74),(1,6,12,14,17,59),(1,6,19,14,22,62),(1,10,17,15,21,81),(1,11,15,16,19,84),(1,12,15,17,19,87),(2,5,17,23,30,54),(2,8,11,24,26,71),(2,8,19,24,31,74),(2,9,16,25,29,76),(2,11,14,26,28,83),(2,12,16,27,29,88),(3,4,12,32,35,43),(3,4,17,32,37,47),(3,7,11,33,34,65),(3,7,16,33,36,68),(3,7,19,33,39,69),(3,11,17,34,37,85),(3,12,16,35,36,88),(4,8,19,40,48,74),(4,9,17,41,47,77),(4,10,17,42,47,81),(4,12,15,43,46,87),(5,7,19,49,55,69),(5,10,17,50,54,81),(5,12,15,51,53,87),(6,12,14,59,60,86),(7,9,15,63,67,75),(7,9,16,63,68,76),(7,10,14,64,66,79),(8,10,16,70,73,80),(8,11,15,71,72,84)]
private def pos16 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3},[0]),({0,1,4,5},[1]),({0,1,7,8},[3]),({0,2,4,6},[2]),({8,9,10,12,13},[70]),({3,9,10,12,13},[35]),({6,10,11,12,13},[59]),({12,13,15,17,19},[87]),({10,13,15,17,19},[81]),({2,3,4,5,6},[23,32]),({1,3,4,5,6},[14,32]),({1,2,3,7,8},[24,33]),({1,2,3,9,10},[15,25]),({1,2,3,14,15},[19,28]),({1,4,5,7,8},[40,49]),({1,4,5,9,11},[16,41]),({1,7,8,9,12},[17,63]),({1,7,8,14,17},[21,66]),({2,4,6,10,11},[26,42]),({2,4,6,15,16},[29,46]),({2,7,10,12,13},[27,64]),({0,4,7,16,18},[11,68]),({0,4,7,17,18},[12,47]),({5,6,9,10,11},[50,58]),({3,5,9,10,11},[34,50]),({5,6,14,15,16},[53,60]),({3,6,14,15,16},[36,60]),({3,5,14,15,16},[36,53]),({3,8,14,15,17},[37,72]),({3,10,14,15,19},[39,79]),({3,9,14,15,19},[39,75]),({5,8,9,11,12},[51,71]),({5,8,14,16,17},[54,73]),({9,11,14,16,19},[76,83]),({5,11,14,16,19},[55,83]),({5,9,14,16,19},[55,76]),({9,12,14,17,19},[77,86]),({8,12,14,17,19},[74,86]),({10,11,15,16,19},[80,84]),({6,11,15,16,19},[62,84]),({6,10,15,16,19},[62,80]),({11,12,16,17,19},[85,88]),({0,1,9,14,19},[4,9,13,22]),({0,2,7,15,17},[10,12,30,67]),({0,2,10,15,19},[5,10,13,31]),({0,4,7,11,12},[6,7,43,65]),({0,4,11,16,19},[6,11,13,48]),({0,7,12,17,19},[7,12,13,69])]
private def extra16 : List (List ℕ) := [[1,3,5,7,10,25,119,141,175],[1,5,7,14,23,24,53,71,95,119,163,175],[3,7,21,53,71,95,119,137,141,163],[53,120,137,175],[]]
private def hints16 : List (List ℕ) := [[3,76,42,84,82,11,65,7,1,72,43,75,37,71,69,38,81,27,55,20,88,10],[11,76,36,68,67,4,0,71,70,38,81,80,37,75,32,59,19,55,26,12,91,28,74,73,9,89,34,63,24,54,53,18,13,60,39,87,10,72,29,85,23,64,41,61,15,56,21,77,22,57,16,83,14,86,6],[10,72,25,54,13,60,40,77,22,57,2,71,69,38,80,32,59,30,85,29,68,36,76,42,82,16],[70,69,37,75,27,55,19],[52,51,50,49,48,47,46,45,44,8,5,92,66,33,62,93,65,94,95,38,81,12,91,88,20,55,27,71,37,75,9,90,31,58,35,79,78,40,60,22,57,17]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case16 : Impossible 178065137272926593858960769478763772838494593 :=
  checked (edges := edges16) (neg := neg16) (pos := pos16) (extra := extra16)
    (hints := hints16) (by decide +kernel)

private def edges17 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(1,6),(1,9),(1,10),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),(1,18),(2,5),(2,7),(2,10),(2,11),(2,13),(2,14),(2,16),(2,17),(2,18),(3,4),(3,10),(3,13),(3,14),(3,16),(3,17),(3,18),(3,19),(4,7),(4,9),(4,11),(4,12),(4,14),(4,15),(4,17),(4,18),(5,9),(5,12),(5,14),(5,15),(5,17),(5,18),(5,19),(6,7),(6,8),(6,11),(6,14),(6,17),(6,18),(6,19),(7,12),(7,13),(7,15),(7,16),(7,18),(7,19),(8,12),(8,13),(8,15),(8,16),(8,18),(9,11),(9,13),(9,16),(9,18),(9,19),(10,11),(10,12),(10,15),(10,18),(10,19),(11,15),(11,16),(11,17),(12,16),(12,17),(13,15),(13,17),(14,15),(14,16)]
private def neg17 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,10,0,5,34),(0,3,16,0,11,37),(0,5,9,1,4,49),(0,5,15,1,10,52),(0,5,17,1,12,53),(0,6,7,2,3,56),(0,6,17,2,12,60),(0,7,16,3,11,66),(0,13,17,8,12,90),(1,6,14,14,19,59),(1,9,13,15,18,75),(1,10,12,16,17,80),(2,5,17,24,31,53),(2,7,13,25,28,64),(2,7,16,25,30,66),(2,10,18,26,32,82),(2,11,16,27,30,85),(2,11,17,27,31,86),(3,4,17,33,38,47),(3,4,18,33,39,48),(3,10,18,34,39,82),(3,14,16,36,37,92),(4,7,12,41,44,63),(4,7,15,41,46,65),(4,7,18,41,48,67),(4,9,18,42,48,77),(4,11,17,43,47,86),(4,12,17,44,47,88),(5,9,18,49,54,77),(5,12,17,50,53,88),(5,14,15,51,52,91),(6,11,17,58,60,86),(10,11,15,79,81,84)]
private def pos17 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,7,8},[3]),({0,2,4,6},[2]),({0,1,2,3,8},[0]),({2,3,7,8,9},[25]),({1,3,7,8,9},[15]),({0,1,4,5,8},[1]),({4,5,7,8,10},[41]),({1,5,7,8,10},[16]),({1,7,8,11,14},[19]),({2,12,15,18,19},[32]),({4,13,16,18,19},[48]),({1,3,4,5,6},[14,33]),({1,2,4,5,6},[14,24]),({1,2,3,11,12},[17,27]),({1,4,5,11,13},[18,43]),({2,4,6,9,10},[26,42]),({2,4,6,12,13},[28,44]),({2,4,6,15,16},[30,46]),({0,4,13,16,19},[8,11]),({5,6,7,9,10},[49,56]),({3,6,7,9,10},[34,56]),({5,6,11,12,13},[50,58]),({3,5,6,15,16},[37,52]),({3,7,11,12,14},[36,63]),({3,7,9,15,17},[38,65]),({3,11,12,15,18},[39,84]),({7,10,11,13,14},[64,79]),({5,10,11,13,14},[51,79]),({5,7,10,16,17},[53,66]),({5,11,13,16,18},[54,85]),({7,11,14,17,18},[67,86]),({9,10,12,13,14},[75,80]),({6,10,12,13,14},[59,80]),({6,9,12,13,14},[59,75]),({6,10,15,16,17},[60,81]),({9,14,15,17,18},[77,91]),({9,12,15,17,18},[77,88]),({13,14,16,17,18},[90,92]),({10,13,16,17,18},[82,90]),({0,2,9,15,17},[4,10,12,31]),({0,4,10,16,17},[5,11,12,47])]
private def extra17 : List (List ℕ) := [[3,5,7,25,51,65,69,83,97],[1,3,7,8,23,24,33,39,173],[]]
private def hints17 : List (List ℕ) := [[6,67,4,61,7,51,8,71,70,20,58,32,60,59,15,48,25,68,30,55,21,56,22,49,13],[7,61,1,55,3,72,17,46,12,45,11,65,9],[43,42,41,40,39,38,37,36,35,34,33,24,63,5,53,52,2,0,74,75,73,26,47,10,66,64,11,46,9,44,19,58,18,57,23,50,16,62,28,69,27,49,14,61,29,54,31,67,32,59,13]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case17 : Impossible 178076621802804441160805940605574907936457089 :=
  checked (edges := edges17) (neg := neg17) (pos := pos17) (extra := extra17)
    (hints := hints17) (by decide +kernel)

private def edges18 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,15),(0,16),(0,17),(0,18),(1,6),(1,8),(1,9),(1,11),(1,12),(1,13),(1,16),(1,17),(1,18),(2,5),(2,7),(2,9),(2,10),(2,12),(2,13),(2,15),(2,17),(2,18),(3,4),(3,9),(3,12),(3,13),(3,14),(3,17),(3,18),(3,19),(4,7),(4,8),(4,10),(4,11),(4,13),(4,15),(4,16),(4,18),(5,8),(5,11),(5,13),(5,14),(5,16),(5,18),(5,19),(6,7),(6,10),(6,13),(6,14),(6,15),(6,18),(6,19),(7,11),(7,12),(7,16),(7,17),(7,19),(8,10),(8,12),(8,15),(8,17),(8,19),(9,10),(9,11),(9,15),(9,16),(9,19),(10,16),(10,17),(10,18),(11,15),(11,17),(11,18),(12,15),(12,16),(12,18),(13,15),(13,16),(13,17),(14,15),(14,16),(14,17)]
private def neg18 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,5,11,1,7,49),(0,5,16,1,11,52),(0,6,10,2,6,56),(0,6,15,2,10,59),(0,7,11,3,7,62),(0,8,10,4,6,67),(0,10,16,6,11,77),(0,11,15,7,10,80),(1,6,13,14,19,57),(2,5,13,23,28,50),(2,13,17,28,30,88),(3,4,13,32,35,44),(3,12,18,34,38,85),(3,13,17,35,37,88),(4,13,16,44,46,87),(5,11,18,49,53,82),(7,11,17,62,65,81),(7,12,16,63,64,84),(8,10,17,67,70,78),(8,12,15,68,69,83),(9,10,16,72,75,77),(9,11,15,73,74,80)]
private def pos18 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,4,5},[1]),({0,2,4,6},[2]),({1,7,10,13,14},[19]),({2,8,11,13,14},[28]),({4,9,12,13,14},[44]),({2,3,4,5,6},[23,32]),({1,3,4,5,6},[14,32]),({0,1,7,10,14},[3,6]),({0,1,10,15,19},[6,10]),({2,4,6,16,17},[30,46]),({0,2,8,11,14},[4,7]),({0,2,11,16,19},[7,11]),({5,6,10,11,12},[49,56]),({3,6,10,11,12},[34,56]),({3,5,10,11,12},[34,49]),({5,6,15,16,17},[52,59]),({3,6,15,16,17},[37,59]),({7,8,10,11,13},[62,67]),({3,8,10,11,13},[35,67]),({3,7,10,11,13},[35,62]),({3,8,15,16,18},[38,69]),({3,7,15,16,18},[38,64]),({3,10,11,15,16},[77,80]),({5,9,10,12,13},[50,72]),({5,7,10,12,13},[50,63]),({7,9,15,17,18},[65,74]),({5,9,15,17,18},[53,74]),({5,10,12,15,17},[78,83]),({6,9,11,12,13},[57,73]),({6,8,11,12,13},[57,68]),({8,9,16,17,18},[70,75]),({6,11,12,16,17},[81,84]),({8,11,13,16,18},[82,87]),({9,12,13,17,18},[85,88])]
private def extra18 : List (List ℕ) := [[3,5,21,39,57,89],[]]
private def hints18 : List (List ℕ) := [[3,38,37,1,33,7,44,0,36,34,2,29,4,41,39,13,55,12,42,11,28,27,9,45,20,52,18,49,19,51,8],[26,25,24,23,22,56,30,2,35,34,0,33,32,6,44,5,40,39,11,28,27,9,46,8,50,21,48,47,16,53,17,43,15,54,14,31,12,55,10]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case18 : Impossible 178075255335574793992110690711526778026934657 :=
  checked (edges := edges18) (neg := neg18) (pos := pos18) (extra := extra18)
    (hints := hints18) (by decide +kernel)

private def edges19 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,15),(0,16),(0,18),(0,19),(1,6),(1,8),(1,9),(1,11),(1,12),(1,13),(1,16),(1,18),(1,19),(2,5),(2,7),(2,9),(2,10),(2,12),(2,13),(2,15),(2,18),(2,19),(3,4),(3,9),(3,12),(3,13),(3,14),(3,17),(3,18),(3,19),(4,7),(4,8),(4,10),(4,11),(4,13),(4,15),(4,16),(4,18),(4,19),(5,8),(5,11),(5,13),(5,14),(5,16),(5,18),(5,19),(6,7),(6,10),(6,13),(6,14),(6,15),(6,18),(6,19),(7,11),(7,12),(7,16),(7,17),(7,19),(8,10),(8,12),(8,15),(8,17),(8,19),(9,10),(9,11),(9,15),(9,16),(9,19),(10,16),(10,17),(10,18),(11,15),(11,17),(11,18),(12,15),(12,16),(12,18),(13,15),(13,16),(13,17),(14,15),(14,16)]
private def neg19 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,5,8,1,4,49),(0,5,11,1,7,50),(0,6,7,2,3,56),(0,6,10,2,6,57),(0,6,13,2,9,58),(0,7,11,3,7,63),(0,8,12,4,8,69),(0,8,19,4,13,72),(0,10,18,6,12,80),(0,11,18,7,12,83),(1,6,13,14,19,58),(1,8,12,15,18,69),(1,9,11,16,17,74),(2,5,13,23,28,51),(2,7,12,24,27,64),(2,9,10,25,26,73),(3,4,13,32,35,44),(3,4,19,32,39,48),(3,9,19,33,39,77),(3,12,18,34,38,86),(4,7,16,40,46,65),(4,7,19,40,48,67),(4,8,10,41,42,68),(4,8,19,41,48,72),(4,10,16,42,46,78),(4,11,15,43,45,81),(4,13,15,44,45,87),(4,13,16,44,46,88),(5,8,19,49,55,72),(6,10,18,57,61,80),(8,12,15,69,70,84),(9,10,16,73,76,78)]
private def pos19 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,4,5,17},[1]),({1,4,5,15,17},[45]),({1,7,10,13,14},[19]),({0,2,4,6,17},[2]),({2,4,6,16,17},[46]),({2,8,11,13,14},[28]),({4,9,12,13,14},[44]),({2,3,4,5,6},[23,32]),({1,3,4,5,6},[14,32]),({1,2,3,7,8},[15,24]),({1,2,3,10,11},[17,26]),({1,4,5,7,9},[16,40]),({1,4,5,10,12},[18,42]),({0,1,7,10,14},[3,6]),({2,4,6,8,9},[25,41]),({2,4,6,11,12},[27,43]),({0,2,8,11,14},[4,7]),({5,6,7,8,9},[49,56]),({3,5,7,8,9},[33,49]),({5,6,10,11,12},[50,57]),({3,5,10,11,12},[34,50]),({7,8,10,11,13},[63,68]),({3,7,10,11,13},[35,63]),({7,8,15,16,18},[65,70]),({3,7,15,16,18},[38,65]),({10,11,15,16,19},[78,81]),({3,11,15,16,19},[39,81]),({3,10,15,16,19},[39,78]),({7,9,10,12,13},[64,73]),({5,9,10,12,13},[51,73]),({5,7,10,12,13},[51,64]),({5,10,12,15,19},[55,84]),({10,13,15,18,19},[80,87]),({7,13,15,18,19},[67,87]),({6,9,11,12,13},[58,74]),({6,8,11,12,13},[58,69]),({6,8,9,16,18},[61,76]),({11,13,16,18,19},[83,88]),({8,13,16,18,19},[72,88]),({9,12,13,18,19},[77,86]),({0,4,12,17,19},[8,13,48]),({0,13,14,18,19},[9,12,13])]
private def extra19 : List (List ℕ) := [[3,5,25,161,167],[3,5,15,39,57,89,91,93,145,161],[]]
private def hints19 : List (List ℕ) := [[9,48,8,45,2,49,0],[1,52,51,29,68,3,45,5,54,53,16,40,39,13,62,61,31,59,57,25,47,14,41,10,67,66,11,44,22,46,15,42,12,43,20,56,55,30,63,28,50,19,71,18],[38,37,36,35,34,33,32,27,70,69,26,65,64,74,75,48,7,73,4,67,66,6,72,23,46,21,43,12,42,15,61,60,13,39,17,59,58,25,47,24,44,14,41,11]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case19 : Impossible 178064366964447321853737799175992491584340353 :=
  checked (edges := edges19) (neg := neg19) (pos := pos19) (extra := extra19)
    (hints := hints19) (by decide +kernel)

private def edges20 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,19),(1,6),(1,8),(1,9),(1,11),(1,12),(1,13),(1,15),(1,16),(1,17),(1,19),(2,5),(2,7),(2,9),(2,10),(2,12),(2,13),(2,14),(2,16),(2,17),(2,19),(3,4),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,7),(4,8),(4,10),(4,11),(4,13),(4,14),(4,15),(4,17),(4,19),(5,8),(5,11),(5,13),(5,15),(5,17),(5,18),(5,19),(6,7),(6,10),(6,13),(6,14),(6,17),(6,18),(6,19),(7,11),(7,12),(7,15),(7,16),(7,18),(8,10),(8,12),(8,14),(8,16),(8,18),(9,10),(9,11),(9,14),(9,15),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg20 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,5,11,1,7,53),(0,5,15,1,11,55),(0,6,10,2,6,60),(0,6,14,2,10,62),(0,10,15,6,11,81),(0,11,14,7,10,84),(3,12,17,37,40,89),(3,13,16,38,39,92),(5,11,17,53,56,86),(5,13,15,54,55,91),(6,10,17,60,63,83),(6,13,14,61,62,90),(7,11,16,66,69,85),(7,12,15,67,68,88),(9,10,15,76,79,81),(9,11,14,77,78,84)]
private def pos20 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,4,5},[1]),({0,2,4,6},[2]),({7,13,14,17,19},[90]),({7,10,14,17,19},[83]),({8,13,15,17,19},[91]),({8,11,15,17,19},[86]),({9,13,16,17,19},[92]),({9,12,16,17,19},[89]),({0,1,10,14,18},[6,10]),({0,2,11,15,18},[7,11]),({5,6,10,11,12},[53,60]),({3,6,10,11,12},[37,60]),({5,6,14,15,16},[55,62]),({3,6,14,15,16},[39,62]),({3,7,10,11,13},[38,66]),({3,7,14,15,17},[40,68]),({3,10,11,14,15},[81,84]),({5,9,10,12,13},[54,76]),({5,7,10,12,13},[54,67]),({5,9,14,16,17},[56,78]),({5,7,14,16,17},[56,69]),({6,9,11,12,13},[61,77]),({6,9,15,16,17},[63,79]),({6,11,12,15,16},[85,88])]
private def extra20 : List (List ℕ) := [[3,5,21,167,173,179,183,185],[]]
private def hints20 : List (List ℕ) := [[3,29,28,9,34,33,7,30,1,25,5,32,14,38,10,27,26,8,36,12,39,13,31,6],[23,22,21,20,19,18,17,16,40,24,2,27,26,8,36,35,6,31,0,25,4,32,15,37,11,29,28,9,34,13,39,12,30,7]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case20 : Impossible 178240042409523946170311208651177988215357825 :=
  checked (edges := edges20) (neg := neg20) (pos := pos20) (extra := extra20)
    (hints := hints20) (by decide +kernel)

private def edges21 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(1,6),(1,8),(1,9),(1,11),(1,12),(1,13),(1,15),(1,16),(1,17),(2,5),(2,7),(2,9),(2,10),(2,12),(2,13),(2,14),(2,16),(2,17),(3,4),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,7),(4,8),(4,10),(4,11),(4,13),(4,14),(4,15),(4,17),(5,8),(5,11),(5,13),(5,15),(5,17),(5,18),(5,19),(6,7),(6,10),(6,13),(6,14),(6,17),(6,18),(6,19),(7,11),(7,12),(7,15),(7,16),(7,18),(8,10),(8,12),(8,14),(8,16),(8,18),(9,10),(9,11),(9,14),(9,15),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg21 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,12,0,8,34),(0,3,16,0,12,36),(0,5,11,1,7,49),(0,5,15,1,11,51),(0,6,10,2,6,56),(0,6,14,2,10,58)]
private def pos21 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3},[0]),({0,1,4,5},[1]),({0,2,4,6},[2]),({0,1,10,14,18},[6,10]),({0,2,11,15,18},[7,11]),({0,4,12,16,18},[8,12]),({5,6,10,11,12},[49,56]),({3,6,10,11,12},[34,56]),({3,5,10,11,12},[34,49]),({5,6,14,15,16},[51,58]),({3,6,14,15,16},[36,58]),({3,5,14,15,16},[36,51])]
private def extra21 : List (List ℕ) := [[1,3,116],[]]
private def hints21 : List (List ℕ) := [[16,15,3,10,2,14,1,11,0],[8,7,6,18,5,9,4,13,12,2,10,3,17,1,11,0]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case21 : Impossible 178250931445265416201142036638615804798124417 :=
  checked (edges := edges21) (neg := neg21) (pos := pos21) (extra := extra21)
    (hints := hints21) (by decide +kernel)

private def edges22 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,17),(0,18),(1,6),(1,8),(1,9),(1,11),(1,12),(1,13),(1,15),(1,17),(1,18),(2,5),(2,7),(2,9),(2,10),(2,12),(2,13),(2,14),(2,17),(2,18),(3,4),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,7),(4,8),(4,10),(4,11),(4,13),(4,14),(4,15),(4,17),(4,18),(5,8),(5,11),(5,13),(5,15),(5,17),(5,18),(5,19),(6,7),(6,10),(6,13),(6,14),(6,17),(6,18),(6,19),(7,11),(7,12),(7,15),(7,16),(7,18),(8,10),(8,12),(8,14),(8,16),(8,18),(9,10),(9,11),(9,14),(9,15),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg22 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,13,0,9,35),(0,3,17,0,12,37),(0,3,18,0,13,38),(0,5,8,1,4,49),(0,5,13,1,9,51),(0,5,17,1,12,53),(0,5,18,1,13,54),(0,6,7,2,3,56),(0,6,13,2,9,58),(0,6,17,2,12,60),(0,6,18,2,13,61),(0,7,12,3,8,64),(0,8,12,4,8,69),(0,8,14,4,10,70),(0,9,10,5,6,73),(0,9,11,5,7,74),(0,9,14,5,10,75),(0,10,15,6,11,78),(0,11,14,7,10,81),(0,12,14,8,10,84),(0,13,14,9,10,87),(0,13,15,9,11,88),(1,8,12,15,18,69),(1,8,18,15,22,72),(1,9,11,16,17,74),(1,9,15,16,20,76),(1,9,18,16,22,77),(1,11,17,17,21,83),(1,12,15,18,20,85),(1,12,17,18,21,86),(2,5,17,23,30,53),(2,7,12,24,27,64),(2,7,18,24,31,67),(2,9,10,25,26,73),(2,9,14,25,29,75),(2,9,18,25,31,77),(2,10,17,26,30,80),(2,12,14,27,29,84),(2,12,17,27,30,86),(3,4,17,32,37,47),(3,9,18,33,38,77),(3,12,17,34,37,86),(4,7,11,40,43,63),(4,7,15,40,46,65),(4,7,18,40,48,67),(4,8,10,41,42,68),(4,8,14,41,45,70),(4,8,18,41,48,72),(4,10,15,42,46,78),(4,10,17,42,47,80),(4,11,14,43,45,81),(4,11,17,43,47,83),(5,8,18,49,54,72),(5,11,17,50,53,83),(6,7,18,56,61,67),(6,10,17,57,60,80),(7,12,15,64,65,85),(8,12,14,69,70,84),(9,10,15,73,76,78),(9,11,14,74,75,81)]
private def pos22 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3},[0]),({0,1,4,5,16},[1]),({1,4,5,14,16},[45]),({0,2,4,6,16},[2]),({2,4,6,15,16},[46]),({2,3,4,5,6},[23,32]),({1,2,3,7,8},[15,24]),({1,2,3,10,11},[17,26]),({1,2,3,14,15},[20,29]),({1,4,5,7,9},[16,40]),({1,4,5,10,12},[18,42]),({2,4,6,8,9},[25,41]),({2,4,6,11,12},[27,43]),({5,6,7,8,9},[49,56]),({3,6,7,8,9},[33,56]),({3,5,7,8,9},[33,49]),({5,6,10,11,12},[50,57]),({3,6,10,11,12},[34,57]),({3,5,10,11,12},[34,50]),({3,8,10,11,13},[35,68]),({3,7,10,11,13},[35,63]),({7,8,14,15,17},[65,70]),({3,8,14,15,17},[37,70]),({3,7,14,15,17},[37,65]),({10,11,14,15,18},[78,81]),({3,11,14,15,18},[38,81]),({3,10,14,15,18},[38,78]),({7,9,10,12,13},[64,73]),({5,9,10,12,13},[51,73]),({5,7,10,12,13},[51,64]),({5,7,9,14,17},[53,75]),({5,10,12,14,18},[54,84]),({7,13,14,17,18},[67,87]),({7,10,14,17,18},[67,80]),({8,9,11,12,13},[69,74]),({6,9,11,12,13},[58,74]),({6,8,11,12,13},[58,69]),({6,8,9,15,17},[60,76]),({6,11,12,15,18},[61,85]),({11,13,15,17,18},[83,88]),({8,13,15,17,18},[72,88]),({8,11,15,17,18},[72,83]),({9,12,13,17,18},[77,86]),({0,4,9,16,17},[5,12,47]),({0,4,12,16,18},[8,13,48]),({0,13,17,18,19},[9,12,13]),({0,1,7,14,17},[3,10,12,21]),({0,1,10,14,18},[6,10,13,22]),({0,2,8,15,17},[4,11,12,30]),({0,2,11,15,18},[7,11,13,31])]
private def extra22 : List (List ℕ) := [[1,3,5,25,91,93],[3,5,19,33,51],[3,5,24,51,93,131,141],[1,3,27,59,91],[75,77,107,109,112],[75,77,107,109,121,123],[11,19,26,33,49,75,109,121,123,147,149,151],[75,77,98,121,123],[19,24,26,33,49,75,77,87,99,109,121,123,147,149],[8,17,24,26,33,37,53,77,123,129,157,169],[3,5,19,24,26,59,75,91,93,129,137,139,147,149,169],[19,24,26,59,61,75,77,91,93,99,109,121,123,139,147,149],[3,19,24,26,59,75,77,91,93,99,109,123,139,147,149],[3,19,24,26,59,75,77,91,93,109,123,129,139,147,149],[76,91,93,129,139],[6,19,24,26,35,51,75,107,144,163],[1,3,5,24,59,75,91,93],[1,5,27,41,93],[19,24,26,61,75,77,93,99,109,123,127,139,147,149,167,173],[8,19,24,26,75,77,91,93,99,109,123,127,129,139,147,149],[3,5,19,24,26,75,77,91,93,99,123,127,129,137,139,147,149],[3,5,19,24,26,75,77,91,93,123,127,129,137,139,147,149],[1,3,5,24,75,91,93],[]]
private def hints22 : List (List ℕ) := [[9,97,5,90,1,83,82,46,71,43,69,34,68,25],[8,95,24,67,33,88,4],[43,69,111,105,10,98,56,87,33,67,24,94,57,91,6],[6,91,37,72,50,85,2],[74,73,52,101,53,78,41,102,40],[114,54,93,55,77,76,53,101,52,75,41,102,40],[16,15,14,107,26,102,41,77,55,93,54,73,52,100,32,109,21],[75,73,54,93,55,77,41,102,40],[115,90,116,103,52,101,51],[19,11,106,29,102,40,74,54,93,36,108,26,107,17],[57,81,56,98,43,69,111,71,45,70,37,72,50,85,84,58,97,24,67,22,66,117,3,119,104,47,101,100,51,103,21,108,36,93,32,109,15],[115,90,59,84,48,70,34,71,46,81,43,69,24,67,36,93,54,74,40,102,38,72,118,66,22],[52,101,100,21,3,108,121,97,58,84,59,90,114,54,93,53,78,41,102,36,67,30,65,39,103,24,69,43,81,46,71,35,109,15],[122,117,97,75,73,58,84,59,90,54,93,92,50,72,40,102,41,78,53,101,31,66,23,22,70,49,103,20,107,14],[86,85,50,72,48,70,31,66,22],[101,100,53,78,41,102,35,27,106,21,109,18],[113,105,8,96,95,4,89,88,0,80,79,120,91,124,123,98,56,81,46,71,111,69,42,72,34,90,114,33,67,31,66,22,70,48,84,7,125,52,75,40,102,41,78,53,99,38,23,21,108,13,107,14,103,49,93,44,104,12],[10,98,28,70,48,86,2],[41,78,53,90,59,84,58,97,48,70,38,72,42,69,118,66,22],[52,101,100,21,108,128,102,40,74,54,93,36,67,24,69,43,81,46,71,42,72,35,109,31,66,22,70,49,103,15],[3,129,91,57,81,43,69,111,71,45,70,24,67,22,66,31,72,50,84,119,104,47,101,100,51,103,21,108,36,93,32,109,15],[130,117,97,75,73,58,84,59,90,54,93,92,50,72,40,102,41,78,53,101,31,66,23,22,70,49,103,20,107,14],[126,68,127,105,8,96,95,4,89,124,88,0,80,79,131,98,56,81,57,91,46,71,111,69,42,72,33,67,31,66,28,70,48,84,59,90,114,7,125,52,75,40,102,41,78,53,99,38,23,21,108,13,107,14,103,49,93,44,104,12],[64,63,62,61,60,110,132,83,82,112,71,46]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case22 : Impossible 178250846379865982825060998423494443185291649 :=
  checked (edges := edges22) (neg := neg22) (pos := pos22) (extra := extra22)
    (hints := hints22) (by decide +kernel)

private def edges23 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,18),(0,19),(1,6),(1,8),(1,9),(1,11),(1,12),(1,13),(1,15),(1,16),(1,18),(1,19),(2,5),(2,7),(2,9),(2,10),(2,12),(2,13),(2,14),(2,16),(2,18),(2,19),(3,4),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,7),(4,8),(4,10),(4,11),(4,13),(4,14),(4,15),(4,16),(4,18),(5,8),(5,11),(5,13),(5,15),(5,16),(5,17),(5,18),(6,7),(6,10),(6,13),(6,14),(6,16),(6,17),(6,18),(7,11),(7,12),(7,15),(7,18),(7,19),(8,10),(8,12),(8,14),(8,18),(8,19),(9,10),(9,11),(9,14),(9,15),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,16),(12,17),(13,14),(13,15)]
private def neg23 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,5,8,1,4,52),(0,5,15,1,11,55),(0,6,7,2,3,59),(0,6,14,2,10,62),(0,6,18,2,13,65),(0,8,14,4,10,73),(0,10,15,6,11,81),(1,9,18,17,23,80),(1,11,16,18,22,85),(1,12,16,19,22,89),(2,9,10,27,28,76),(2,10,16,28,32,82),(2,12,16,29,32,89),(3,9,18,36,41,80),(3,12,16,37,39,89),(4,7,11,43,46,66),(4,8,10,44,45,71),(5,8,18,52,58,74),(5,13,15,54,55,92),(6,7,18,59,65,69),(6,10,16,60,63,82),(6,13,14,61,62,91),(7,12,15,67,68,88),(8,12,14,72,73,87),(9,10,15,76,79,81)]
private def pos23 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,4,5},[1]),({0,2,4,6},[2]),({1,7,14,16,17},[22]),({2,8,15,16,17},[32]),({10,12,14,18,19},[87]),({5,10,14,18,19},[58]),({11,12,15,18,19},[88]),({6,11,15,18,19},[65]),({12,13,16,18,19},[89]),({9,13,16,18,19},[80]),({1,2,3,10,11},[18,28]),({1,4,5,7,9},[17,43]),({1,4,5,10,12},[19,45]),({0,1,7,14,17},[3,10]),({2,4,6,8,9},[27,44]),({2,4,6,11,12},[29,46]),({0,2,8,15,17},[4,11]),({5,6,7,8,9},[52,59]),({3,6,7,8,9},[36,59]),({3,5,7,8,9},[36,52]),({3,6,10,11,12},[37,60]),({3,5,6,14,15},[55,62]),({7,8,10,11,13},[66,71]),({7,8,14,15,16},[68,73]),({3,8,14,15,16},[39,73]),({3,10,14,15,18},[41,81]),({7,9,10,12,13},[67,76]),({5,9,10,12,13},[54,76]),({5,7,10,12,13},[54,67]),({10,13,14,16,18},[82,91]),({7,10,14,16,18},[69,82]),({6,8,11,12,13},[61,72]),({6,8,9,15,16},[63,79]),({8,13,15,16,18},[74,92]),({8,11,15,16,18},[74,85]),({0,1,10,14,18},[6,10,13,23])]
private def extra23 : List (List ℕ) := [[3,5,21,117,131,161,177,179],[]]
private def hints23 : List (List ℕ) := [[3,46,1,41,5,49,48,22,53,51,18,58,17,44,42,19,55,14,45,20,57,24,50,13],[34,33,32,31,30,29,28,27,26,25,12,40,9,37,4,61,38,2,43,42,17,59,58,13,50,8,35,11,54,0,41,6,60,7,36,15,47,16,39,10,52,51,22,48,23,56,21,46,18]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case23 : Impossible 178152845759152828449785276388171098385105281 :=
  checked (edges := edges23) (neg := neg23) (pos := pos23) (extra := extra23)
    (hints := hints23) (by decide +kernel)

private def edges24 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,18),(1,6),(1,8),(1,9),(1,11),(1,12),(1,13),(1,15),(1,16),(1,18),(2,5),(2,7),(2,9),(2,10),(2,12),(2,13),(2,14),(2,16),(2,18),(3,4),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,7),(4,8),(4,10),(4,11),(4,13),(4,14),(4,15),(4,16),(4,18),(5,8),(5,11),(5,13),(5,15),(5,16),(5,17),(5,18),(6,7),(6,10),(6,13),(6,14),(6,16),(6,17),(6,18),(7,11),(7,12),(7,15),(7,18),(7,19),(8,10),(8,12),(8,14),(8,18),(8,19),(9,10),(9,11),(9,14),(9,15),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,16),(12,17),(13,14),(13,15)]
private def neg24 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,9,0,5,33),(0,3,16,0,12,36),(0,5,8,1,4,49),(0,5,15,1,11,52),(0,6,7,2,3,56),(0,6,13,2,9,58),(0,6,14,2,10,59),(0,7,15,3,11,65),(0,8,14,4,10,70),(0,8,18,4,13,71),(1,6,16,14,21,60),(1,11,16,17,21,82),(1,12,16,18,21,86),(2,5,16,23,30,53),(2,10,16,26,30,79),(2,12,16,27,30,86),(3,4,16,32,36,47),(3,9,18,33,38,77),(4,10,16,42,47,79),(4,11,16,43,47,82),(5,8,18,49,55,71),(5,13,15,51,52,89),(6,13,14,58,59,88),(8,12,14,69,70,84),(9,10,15,73,76,78),(9,11,14,74,75,81)]
private def pos24 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3},[0]),({0,1,4,5},[1]),({0,2,4,6},[2]),({1,7,14,16,17},[21]),({2,8,15,16,17},[30]),({2,3,4,5,6},[23,32]),({1,3,4,5,6},[14,32]),({1,2,3,10,11},[17,26]),({1,4,5,10,12},[18,42]),({0,1,7,14,17},[3,10]),({2,4,6,11,12},[27,43]),({0,2,8,15,17},[4,11]),({5,6,7,8,9},[49,56]),({3,6,7,8,9},[33,56]),({3,5,7,8,9},[33,49]),({3,5,6,14,15},[52,59]),({7,8,14,15,16},[65,70]),({3,8,14,15,16},[36,70]),({3,7,14,15,16},[36,65]),({10,11,14,15,18},[78,81]),({3,11,14,15,18},[38,81]),({3,10,14,15,18},[38,78]),({5,9,10,12,13},[51,73]),({5,7,9,14,16},[53,75]),({5,10,12,14,18},[55,84]),({10,13,14,16,18},[79,88]),({8,9,11,12,13},[69,74]),({6,9,11,12,13},[58,74]),({6,8,11,12,13},[58,69]),({6,8,9,15,16},[60,76]),({11,13,15,16,18},[82,89]),({8,13,15,16,18},[71,89]),({8,11,15,16,18},[71,82]),({9,12,13,16,18},[77,86]),({0,4,9,16,17},[5,12,47]),({0,13,16,17,18},[9,12,13])]
private def extra24 : List (List ℕ) := [[61,67,95,105,153,162],[1,3,5,21,43,61],[43,61,67,95,119,151,165],[]]
private def hints24 : List (List ℕ) := [[46,45,24,48,21,56,19,36,17,59,15],[6,41,3,37,8,43,2,40,1,0,60,16,32,31,13,49,10,55,62,25,53,5,61,9,58,57,21,48,24,47,19,36,17,59,15],[19,36,15,59,17,46,25,53,22,51,14,33,11],[30,29,28,27,26,63,35,4,39,38,2,37,7,44,42,3,41,1,0,60,16,31,13,49,64,58,20,50,23,54,52,25,46,22,51,18,34,17,59,12]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case24 : Impossible 178163734794894298480616104375608914967871873 :=
  checked (edges := edges24) (neg := neg24) (pos := pos24) (extra := extra24)
    (hints := hints24) (by decide +kernel)

private def edges25 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,7),(0,8),(0,9),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(0,19),(1,7),(1,8),(1,11),(1,12),(1,13),(1,15),(1,16),(1,17),(1,18),(1,19),(2,5),(2,8),(2,9),(2,12),(2,13),(2,14),(2,16),(2,17),(2,19),(3,4),(3,6),(3,8),(3,12),(3,13),(3,16),(3,17),(3,19),(4,7),(4,9),(4,11),(4,13),(4,14),(4,15),(4,17),(4,19),(5,6),(5,7),(5,11),(5,13),(5,15),(5,17),(5,19),(6,9),(6,11),(6,12),(6,14),(6,15),(6,16),(6,19),(7,9),(7,10),(7,12),(7,14),(7,16),(7,19),(8,9),(8,10),(8,11),(8,14),(8,15),(8,19),(9,15),(9,16),(9,17),(9,18),(10,15),(10,16),(10,17),(10,18),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg25 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,17,0,11,39),(0,5,13,1,7,52),(0,5,17,1,11,54),(0,7,9,2,4,63),(0,7,16,2,10,67),(0,7,19,2,13,68),(0,8,9,3,4,69),(0,8,15,3,9,73),(0,8,19,3,13,74),(0,9,17,4,11,77),(0,11,14,5,8,83),(0,11,17,5,11,85),(0,12,14,6,8,86),(0,12,17,6,11,88),(1,7,12,14,17,65),(1,7,16,14,20,67),(1,7,19,14,23,68),(1,8,11,15,16,71),(1,8,15,15,19,73),(1,8,19,15,23,74),(1,11,17,16,21,85),(1,12,15,17,19,87),(1,13,15,18,19,90),(1,13,16,18,20,91),(2,8,14,25,29,72),(2,8,19,25,32,74),(2,9,16,26,30,76),(2,12,14,27,29,86),(2,12,17,27,31,88),(2,13,14,28,29,89),(2,13,16,28,30,91),(3,6,12,34,36,58),(3,6,16,34,38,61),(3,6,19,34,40,62),(3,12,17,36,39,88),(3,13,16,37,38,91),(4,7,14,41,45,66),(4,7,19,41,48,68),(4,9,15,42,46,75),(4,9,17,42,47,77),(4,11,14,43,45,83),(4,11,17,43,47,85),(4,13,15,44,46,90),(5,6,11,49,51,57),(5,6,15,49,53,60),(5,6,19,49,55,62),(5,11,17,51,54,85),(5,13,15,52,53,90),(6,11,14,57,59,83),(6,11,16,57,61,84),(6,12,14,58,59,86),(7,12,14,65,66,86),(8,11,14,71,72,83)]
private def pos25 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,9,10},[4]),({0,2,6,7},[2]),({0,4,6,8},[3]),({0,1,2,3,10},[0]),({2,3,9,10,11},[26]),({1,3,9,10,11},[16]),({0,1,4,5,10},[1]),({4,5,9,10,12},[42]),({1,5,9,10,12},[17]),({1,9,10,14,19},[23]),({8,15,16,17,18},[73]),({7,15,16,17,18},[67]),({1,2,3,6,7},[14,34]),({1,2,3,14,15},[19,29]),({1,4,5,6,8},[15,49]),({1,4,5,14,16},[20,45]),({0,1,6,10,13},[7,18]),({2,4,6,7,8},[25,41]),({2,6,7,11,13},[28,57]),({2,6,7,15,17},[31,60]),({4,6,8,12,13},[44,58]),({4,6,8,16,17},[47,61]),({3,5,9,11,12},[36,51]),({3,5,14,15,16},[38,53]),({3,7,9,11,13},[37,63]),({3,7,14,15,17},[39,66]),({9,11,14,15,19},[75,83]),({3,11,14,15,19},[40,83]),({3,9,14,15,19},[40,75]),({5,8,9,12,13},[52,69]),({5,8,14,16,17},[54,72]),({9,12,14,16,19},[76,86]),({5,12,14,16,19},[55,86]),({5,9,14,16,19},[55,76]),({9,13,14,17,19},[77,89]),({7,8,11,12,13},[65,71]),({11,12,15,16,19},[84,87]),({11,13,15,17,19},[85,90]),({7,13,15,17,19},[68,90]),({7,11,15,17,19},[68,85]),({12,13,16,17,19},[88,91]),({8,13,16,17,19},[74,91]),({8,12,16,17,19},[74,88]),({0,1,6,14,17},[8,11,21,59]),({0,2,4,11,12},[5,6,27,43]),({0,2,4,15,16},[9,10,30,46]),({0,2,11,15,19},[5,9,13,32]),({0,4,12,16,19},[6,10,13,48]),({0,6,13,17,19},[7,11,13,62])]
private def extra25 : List (List ℕ) := [[7,18,23,37,75,105,133,176],[7,12,20,37,75,105,145,170],[10,12,18,20,35,37,75,85,133,145,147,171,177,183],[1,3,7,9,18,20,23,35,37,47,53,75,85,105,135,147],[5,14,18,20,22,33,42,47,53,75,85,105,147,171,183],[5,7,14,18,20,22,33,35,47,53,75,85,105,135,147,171],[]]
private def hints25 : List (List ℕ) := [[95,93,35,76,47,90,23,68,36,70,25,11,99,8],[92,90,47,76,35,94,22,66,24,70,37,100,8],[35,76,23,68,36,70,24,66,21,89,18,67,44,72,28,97,41,74,49,71,40,79,38,98,30],[9,87,2,83,0,78,102,13,103,11,104,94,19,67,8,100,99,25,70,37,91,47,76,36,68,22,66,29,71,43,75,15,65,32,74,41,97,31,73,42,98,27,84,26],[35,76,47,91,16,65,5,101,33,81,80,38,98,30,71,48,96,26,86,84,45,67,19,95,18,66,17,88,51,78,34,75,46,83,24,70,37,100,12],[20,106,94,93,19,67,8,101,45,86,85,26,98,38,81,79,33,65,16,91,42,73,50,96,15,68,14,88,52,83,46,75,34,78,36,70,25,99,10],[64,63,62,61,60,59,58,57,56,55,54,53,7,6,82,4,3,77,1,69,105,107,92,90,47,76,35,94,22,66,19,67,16,65,32,74,39,87,29,71,43,75,31,73,42,98,26,86,45,101,8]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case25 : Impossible 178065392484701774503939904748632985430999425 :=
  checked (edges := edges25) (neg := neg25) (pos := pos25) (extra := extra25)
    (hints := hints25) (by decide +kernel)

private def edges26 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(0,19),(1,7),(1,8),(1,10),(1,11),(1,12),(1,13),(1,15),(1,16),(1,17),(1,19),(2,5),(2,8),(2,9),(2,11),(2,13),(2,14),(2,16),(2,17),(2,18),(2,19),(3,4),(3,6),(3,8),(3,11),(3,13),(3,16),(3,17),(3,19),(4,7),(4,9),(4,10),(4,13),(4,14),(4,15),(4,17),(4,18),(4,19),(5,6),(5,7),(5,10),(5,13),(5,15),(5,17),(5,19),(6,9),(6,10),(6,11),(6,12),(6,14),(6,15),(6,16),(6,19),(7,9),(7,11),(7,14),(7,16),(7,19),(8,9),(8,10),(8,14),(8,15),(8,19),(9,15),(9,16),(9,17),(10,14),(10,16),(10,17),(10,18),(11,14),(11,15),(11,17),(11,18),(12,14),(12,17),(12,18),(13,14),(13,15),(13,16)]
private def neg26 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,5,17,1,12,57),(0,7,11,2,6,68),(0,8,19,3,14,76),(0,13,16,8,11,93),(1,7,11,15,18,68),(1,7,16,15,22,70),(1,8,10,16,17,73),(1,8,15,16,21,75),(1,10,16,17,22,81),(1,11,15,18,21,85),(2,5,13,25,29,55),(2,5,17,25,32,57),(2,8,9,26,27,72),(2,8,14,26,30,74),(2,9,17,27,32,79),(2,13,14,29,30,91),(3,4,19,35,42,51),(3,6,19,36,42,66),(3,11,17,38,41,86),(4,7,19,43,51,71),(4,9,17,44,49,79),(4,13,14,46,47,91),(5,6,19,52,58,66),(5,10,17,54,57,82),(6,10,16,60,65,81),(6,11,15,61,64,85),(7,11,14,68,69,84),(8,10,14,73,74,80)]
private def pos26 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,4,5},[1]),({0,2,6,7},[2]),({0,4,6,8},[3]),({5,9,10,11,12},[54]),({3,9,10,11,12},[38]),({7,14,15,17,18},[69]),({3,14,15,17,18},[41]),({8,14,16,17,18},[74]),({5,14,16,17,18},[57]),({13,14,17,18,19},[91]),({9,14,17,18,19},[79]),({8,10,11,12,13},[73]),({7,10,11,12,13},[68]),({11,12,15,16,19},[85]),({10,12,15,16,19},[81]),({1,2,3,4,5},[25,35]),({1,2,3,6,7},[15,36]),({1,2,3,9,10},[17,27]),({1,2,3,14,15},[21,30]),({1,4,5,6,8},[16,52]),({1,4,5,9,11},[18,44]),({1,4,5,14,16},[22,47]),({2,4,6,7,8},[26,43]),({2,6,7,10,13},[29,60]),({2,6,7,15,17},[32,64]),({4,6,8,11,13},[46,61]),({4,6,8,16,17},[49,65]),({3,10,14,15,19},[42,80]),({5,8,9,11,13},[55,72]),({5,11,14,16,19},[58,84]),({7,8,15,16,17},[70,75]),({7,10,15,17,19},[71,82]),({11,13,16,17,19},[86,93]),({8,11,16,17,19},[76,86]),({0,4,11,16,19},[6,11,14,51]),({0,6,13,17,19},[8,12,14,66])]
private def extra26 : List (List ℕ) := [[85,117,133,137,147,159,163,171,183],[]]
private def hints26 : List (List ℕ) := [[22,47,17,44,6,45,14,52,25,53,21,49,5,58,7,46,15,51,24,54,20,48,4],[42,41,40,39,38,37,36,35,34,33,32,31,30,29,28,27,55,26,57,23,59,18,61,60,2,1,0,64,63,3,62,19,50,16,43,13,46,11,52,25,53,21,49,9,48,20,54,24,51,10,56,12,45,8]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case26 : Impossible 178064541778784472235758142268878705190322561 :=
  checked (edges := edges26) (neg := neg26) (pos := pos26) (extra := extra26)
    (hints := hints26) (by decide +kernel)

private def edges27 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,19),(1,7),(1,8),(1,10),(1,11),(1,12),(1,13),(1,15),(1,16),(1,17),(1,19),(2,5),(2,8),(2,9),(2,11),(2,13),(2,14),(2,16),(2,17),(2,19),(3,4),(3,6),(3,8),(3,11),(3,13),(3,16),(3,17),(3,19),(4,7),(4,9),(4,10),(4,13),(4,14),(4,15),(4,17),(4,19),(5,6),(5,7),(5,10),(5,13),(5,15),(5,17),(5,19),(6,9),(6,10),(6,11),(6,12),(6,14),(6,15),(6,16),(6,19),(7,9),(7,11),(7,14),(7,16),(7,19),(8,9),(8,10),(8,14),(8,15),(8,19),(9,15),(9,16),(9,17),(10,14),(10,16),(10,17),(10,18),(11,14),(11,15),(11,17),(11,18),(12,14),(12,17),(12,18),(13,14),(13,15),(13,16)]
private def neg27 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,16,0,11,38),(0,3,17,0,12,39),(0,3,19,0,13,40),(0,5,15,1,10,53),(0,5,17,1,12,54),(0,7,11,2,6,65),(0,7,14,2,9,66),(0,7,16,2,11,67),(0,7,19,2,13,68),(0,8,9,3,4,69),(0,8,10,3,5,70),(0,8,14,3,9,71),(0,8,15,3,10,72),(0,8,19,3,13,73),(0,9,15,4,10,74),(0,9,16,4,11,75),(0,13,15,8,10,89),(0,13,16,8,11,90),(1,7,11,14,17,65),(1,7,19,14,23,68),(1,8,10,15,16,70),(1,8,15,15,20,72),(1,8,19,15,23,73),(1,10,16,16,21,78),(1,10,17,16,22,79),(1,11,15,17,20,82),(1,11,17,17,22,83),(1,13,15,19,20,89),(1,13,16,19,21,90),(2,5,13,24,28,52),(2,5,17,24,31,54),(2,5,19,24,32,55),(2,8,9,25,26,69),(2,8,14,25,29,71),(2,8,19,25,32,73),(2,9,17,26,31,76),(2,11,14,27,29,81),(2,11,17,27,31,83),(2,13,14,28,29,88),(3,4,13,33,37,44),(3,4,17,33,39,47),(3,4,19,33,40,48),(3,6,11,34,36,58),(3,6,19,34,40,63),(3,11,17,36,39,83),(3,13,16,37,38,90),(4,7,9,41,42,64),(4,7,14,41,45,66),(4,7,19,41,48,68),(4,9,17,42,47,76),(4,10,14,43,45,77),(4,10,17,43,47,79),(4,13,14,44,45,88),(5,6,10,49,51,57),(5,6,15,49,53,61),(5,6,19,49,55,63),(5,10,17,51,54,79),(5,13,15,52,53,89),(6,9,15,56,61,74),(6,9,16,56,62,75),(6,10,16,57,62,78),(6,11,15,58,61,82),(7,9,16,64,67,75),(7,11,14,65,66,81),(8,9,15,69,72,74),(8,10,14,70,71,77)]
private def pos27 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3},[0]),({0,1,4,5},[1]),({0,2,6,7},[2]),({0,4,6,8},[3]),({5,9,10,11,12},[51]),({3,9,10,11,12},[36]),({8,10,11,12,13},[70]),({7,10,11,12,13},[65]),({11,12,15,16,19},[82]),({10,12,15,16,19},[78]),({1,2,3,4,5},[24,33]),({1,2,3,6,7},[14,34]),({1,2,3,9,10},[16,26]),({1,2,3,14,15},[20,29]),({1,4,5,6,8},[15,49]),({1,4,5,9,11},[17,42]),({1,4,5,14,16},[21,45]),({0,1,6,17,18},[12,22]),({2,4,6,7,8},[25,41]),({2,4,10,11,12},[27,43]),({2,6,7,10,13},[28,57]),({2,6,7,15,17},[31,61]),({4,6,8,11,13},[44,58]),({4,6,8,16,17},[47,62]),({3,5,14,15,16},[38,53]),({3,7,9,10,13},[37,64]),({3,7,14,15,17},[39,66]),({9,10,14,15,19},[74,77]),({3,10,14,15,19},[40,77]),({3,9,14,15,19},[40,74]),({5,8,9,11,13},[52,69]),({5,8,14,16,17},[54,71]),({9,11,14,16,19},[75,81]),({5,11,14,16,19},[55,81]),({5,9,14,16,19},[55,75]),({9,13,14,17,19},[76,88]),({7,8,15,16,17},[67,72]),({10,13,15,17,19},[79,89]),({7,13,15,17,19},[68,89]),({7,10,15,17,19},[68,79]),({11,13,16,17,19},[83,90]),({8,13,16,17,19},[73,90]),({8,11,16,17,19},[73,83]),({0,1,6,9,13},[4,8,19,56]),({0,1,9,14,19},[4,9,13,23]),({0,2,10,15,19},[5,10,13,32]),({0,4,11,16,19},[6,11,13,48]),({0,6,13,17,19},[8,12,13,63]),({2,3,7,15,17,18},[31,39]),({4,5,8,16,17,18},[47,54]),({4,5,8,14,16,18},[45,71]),({2,3,7,14,15,18},[29,66])]
private def extra27 : List (List ℕ) := [[9,10,12,26,81,111,149,151],[1,5,7,10,23,26,47,63,73,95,103,111,133,149,157,165],[1,3,5,7,10,12,25,73,103,131,141,157,165],[103,107,136,141,145],[7,23,24,26,63,65,103,131,137,141,159],[39,57,63,127,141,155,179,181],[8,23,24,26,63,67,73,79,141,145,155,157,179],[5,7,23,24,26,45,63,65,73,103,107,131,137,141,145,157],[67,79,83,89,103,107,127,131,145],[1,5,7,10,23,24,45,73,103,131,141,157,165],[5,7,27,63,103],[3,7,10,26,63,97,103,131,141,155],[10,12,18,26,49,63,73,81,95,97,103,131,137,143,149,157,165],[10,12,18,26,49,55,81,103,145,147,149],[10,24,26,49,99,103,131,177,179],[3,5,7,10,12,22,24,45,63,73,103,131,141,157,165],[7,10,24,26,51,59,103,111,141,147,151,181],[7,10,12,24,26,59,89,97,103,123,131,141,147,162,181],[87,103,159],[7,10,12,24,26,59,89,97,103,123,131,141,147,157,181],[10,12,18,26,97,103,111,123,141,147,151,159,181],[]]
private def hints27 : List (List ℕ) := [[15,112,41,76,31,111,14],[7,102,64,96,12,111,31,76,0,90,57,104,103,51,85,37,108,34,84,47,82,23,78,35,101,22,80,53,86,38,79,25,81,46,91,39,88,42,77,19],[4,97,65,94,93,11,2,1,92,63,99,98,114,118,110,115,119,112,41,76,31,111,12,102,62,91,3,90,45,107,106,37,85,51,105,48,84,33,79,25,81,49,101,22,80,53,86,29,96,32,78,23,82,52,88,42,77,19],[105,104,57,96,64,93,65,97,56],[56,115,97,65,94,51,85,37,106,17,113,43,77,19,11,110,15,100,98,63,92,40,76,31],[28,82,50,85,27,79,38,101,36,99,55,80,35,78,20],[44,106,40,89,60,86,17,113,123,109,59,100,98,55,80,21,79,38,101,36,85,50,82,35,78,23],[122,103,57,96,64,95,93,65,97,30,76,9,124,92,6,110,19,77,43,113,42,88,39,91,17,107,106,34,84,46,81,26],[40,115,56,103,57,96,64,95,43,77,39,91,46,81,18],[7,102,12,0,90,121,8,111,125,114,87,61,88,54,80,44,108,106,34,84,22,21,79,17,113,126,76,31,100,99,36,85,15,110,11,97,56,103,57,96,64,93,116,50],[13,108,37,85,8,105,56,115,51],[65,116,97,56,105,50,85,48,84,37,108,106,34,111,12,102,3,90,45,91,62,98,63,117,36],[48,84,33,117,79,63,99,98,118,110,25,81,49,101,19,77,42,88,52,82,23,78,32,96,29,86,53,80,22,108,107,37,85,51,103,57,90,45,91,62,102,21],[64,96,29,86,53,80,22,110,21,79,36,99,98,118],[53,86,38,117,63,99,55,113,31,111,16],[128,112,129,94,93,41,76,30,115,97,11,130,105,104,51,85,37,108,24,78,35,101,132,80,22,110,14,111,31,99,63,117,36],[34,111,33,97,56,103,16,113,55,80,20,78,32,96,57,90,45,91,62,102,12],[99,98,134,84,48,105,104,56,115,97,65,94,93,118,58,41,76,31,111,16,113,109,43,77,28,82,52,101,49,81,18],[56,115,51],[135,36,85,136,105,103,48,84,34,111,33,116,52,101,50,94,93,41,76,16,113,43,77,18,81,49,89,60,86,29,96,64,102,32,78,20,80,55,100,62,91,54,90,45],[136,85,56,97,65,94,93,118,110,41,76,131,102,62,91,45,90,54,80,22],[75,74,73,72,71,70,69,68,67,66,10,5,120,83,127,133,114,87,61,88,44,108,106,13,112,137,117,79,63,99,98,6,138,105,103,48,84,34,111,16,113,55,80,21,102,62,91,45,90,57,96,32,78,20]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case27 : Impossible 178064626849376202470374008112530563132375425 :=
  checked (edges := edges27) (neg := neg27) (pos := pos27) (extra := extra27)
    (hints := hints27) (by decide +kernel)

private def edges28 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,9),(0,10),(0,11),(0,12),(0,14),(0,15),(0,16),(0,17),(0,18),(0,19),(1,7),(1,9),(1,11),(1,12),(1,14),(1,16),(1,17),(1,18),(1,19),(2,5),(2,6),(2,9),(2,10),(2,12),(2,14),(2,15),(2,17),(2,18),(2,19),(3,4),(3,9),(3,12),(3,13),(3,14),(3,17),(3,18),(3,19),(4,6),(4,7),(4,10),(4,11),(4,14),(4,15),(4,16),(4,18),(4,19),(5,7),(5,8),(5,11),(5,14),(5,16),(5,18),(5,19),(6,11),(6,12),(6,13),(6,16),(6,17),(6,19),(7,10),(7,12),(7,13),(7,15),(7,17),(7,19),(8,10),(8,12),(8,15),(8,17),(8,19),(9,10),(9,11),(9,15),(9,16),(9,19),(10,16),(10,17),(10,18),(11,15),(11,17),(11,18),(12,15),(12,16),(12,18),(13,15),(13,16),(13,18),(14,15),(14,16),(14,17)]
private def neg28 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,9,0,4,34),(0,3,12,0,7,35),(0,5,7,1,3,50),(0,5,11,1,6,52),(1,7,12,14,17,64),(1,9,11,15,16,75),(1,11,17,16,20,83),(1,12,16,17,19,86),(2,5,14,23,28,53),(2,5,18,23,31,55),(2,9,10,25,26,74),(2,9,15,25,29,76),(2,10,18,26,31,81),(2,14,15,28,29,91),(3,4,14,33,37,45),(3,4,19,33,40,49),(4,6,11,41,44,57),(4,6,19,41,49,62),(4,14,15,45,46,91),(6,11,17,57,61,83),(9,11,15,75,76,82)]
private def pos28 : List (Finset (Fin 21) × List ℕ) :=
  [({0,2,7,8},[3]),({0,4,12,13},[7]),({0,1,2,3,8},[0]),({1,3,6,7,8},[14]),({0,1,4,5,13},[1]),({1,5,10,12,13},[17]),({2,7,8,11,14},[28]),({2,7,8,16,18},[31]),({4,9,12,13,14},[45]),({4,12,13,17,19},[49]),({1,2,3,4,5},[23,33]),({1,2,3,10,11},[16,26]),({1,2,3,15,16},[19,29]),({1,4,5,6,9},[15,41]),({1,4,5,15,17},[20,46]),({0,2,4,8,9},[4,25]),({0,2,4,11,13},[6,44]),({3,5,6,7,9},[34,50]),({3,5,10,11,12},[35,52]),({3,6,10,11,14},[37,57]),({3,11,15,16,19},[40,82]),({5,9,10,12,14},[53,74]),({6,9,15,17,18},[61,76]),({5,9,15,17,18},[55,76]),({10,14,15,18,19},[81,91]),({6,14,15,18,19},[62,91]),({7,9,11,12,14},[64,75]),({11,12,16,17,19},[83,86])]
private def extra28 : List (List ℕ) := [[67,91,99,151,167],[35,47,51,57,63,91,99,151],[]]
private def hints28 : List (List ℕ) := [[15,41,20,43,19,40,14],[9,44,11,33,8,42,10,32,7,48,6,35,18,46,17,34,5],[30,29,28,27,26,25,24,23,22,21,4,47,2,38,1,39,3,37,0,36,50,31,49,48,14,40,16,34,7,33,13,45,12,32,5]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case28 : Impossible 178064366299832989717469255744624620904464769 :=
  checked (edges := edges28) (neg := neg28) (pos := pos28) (extra := extra28)
    (hints := hints28) (by decide +kernel)

private def edges29 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(1,7),(1,9),(1,11),(1,12),(1,13),(1,15),(1,16),(1,17),(1,18),(2,5),(2,6),(2,9),(2,10),(2,12),(2,13),(2,14),(2,16),(2,17),(2,18),(3,4),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,6),(4,7),(4,10),(4,11),(4,13),(4,14),(4,15),(4,17),(4,18),(5,7),(5,8),(5,11),(5,13),(5,15),(5,17),(5,18),(5,19),(6,11),(6,12),(6,15),(6,16),(6,18),(6,19),(7,10),(7,12),(7,14),(7,16),(7,18),(7,19),(8,10),(8,12),(8,14),(8,16),(8,18),(9,10),(9,11),(9,14),(9,15),(9,18),(9,19),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg29 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,9,0,4,34),(0,3,12,0,7,35),(0,3,16,0,11,37),(0,5,7,1,3,50),(0,7,12,3,7,65),(0,10,16,5,11,82),(0,12,14,7,9,87),(0,12,17,7,12,89),(0,13,16,8,11,92),(1,7,16,14,20,67),(1,7,18,14,22,68),(1,11,16,16,20,85),(1,12,15,17,19,88),(2,5,13,23,28,53),(2,5,18,23,32,56),(2,6,18,24,32,62),(2,9,18,25,32,79),(2,10,17,26,31,83),(2,13,14,28,29,90),(3,4,18,33,39,49),(3,12,17,35,38,89),(4,10,17,43,48,83),(4,13,14,45,46,90),(5,11,17,52,55,86),(5,13,15,53,54,91),(6,11,16,58,61,85),(6,12,15,59,60,88),(7,10,16,64,67,82),(7,12,14,65,66,87),(9,10,15,75,78,81),(9,11,14,76,77,84)]
private def pos29 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,4,5},[1]),({0,2,7,8},[3]),({0,1,2,3,8},[0]),({2,3,6,7,8},[24]),({1,3,6,7,8},[14]),({1,10,14,18,19},[22]),({2,7,8,11,13},[28]),({2,7,8,15,17},[31]),({2,11,15,18,19},[32]),({4,12,16,18,19},[49]),({1,2,3,4,5},[23,33]),({1,2,3,10,11},[16,26]),({1,2,3,14,15},[19,29]),({1,4,5,10,12},[17,43]),({1,4,5,14,16},[20,46]),({0,1,10,14,19},[5,9]),({0,2,4,8,9},[4,25]),({0,4,12,16,19},[7,11]),({3,5,6,7,9},[34,50]),({3,5,10,11,12},[35,52]),({3,5,14,15,16},[37,54]),({6,7,10,11,13},[58,64]),({6,7,14,15,17},[60,66]),({3,6,14,15,17},[38,60]),({10,11,14,15,18},[81,84]),({3,11,14,15,18},[39,84]),({3,10,14,15,18},[39,81]),({5,9,10,12,13},[53,75]),({5,6,10,12,13},[53,59]),({5,9,14,16,17},[55,77]),({5,6,14,16,17},[55,61]),({5,12,14,16,18},[56,87]),({5,10,14,16,18},[56,82]),({6,13,14,17,18},[62,90]),({6,10,14,17,18},[62,83]),({7,9,11,12,13},[65,76]),({7,9,15,16,17},[67,78]),({11,12,15,16,18},[85,88]),({7,13,15,17,18},[68,91]),({7,11,15,17,18},[68,86]),({9,13,16,17,18},[79,92]),({9,12,16,17,18},[79,89]),({0,4,9,12,13},[4,7,8,45]),({0,4,9,16,17},[4,11,12,48])]
private def extra29 : List (List ℕ) := [[1,7,8,15,39,57,65,99,167,173,179],[]]
private def hints29 : List (List ℕ) := [[7,4,66,1,50,23,61,60,30,56,55,19,41,14,63,62,13,58,29,67,27,52,25,68,12,44,21,74,6,46,5],[40,39,38,37,36,35,34,33,32,31,15,65,64,18,43,17,42,10,70,69,3,49,0,47,16,72,71,75,48,8,73,22,45,11,68,9,67,2,51,24,59,58,29,57,55,26,54,53,20,50,23,60,30,66,28,62,19,41,14]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case29 : Impossible 178076621802810165473232923069168763755643265 :=
  checked (edges := edges29) (neg := neg29) (pos := pos29) (extra := extra29)
    (hints := hints29) (by decide +kernel)

private def edges30 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(1,7),(1,9),(1,11),(1,12),(1,13),(1,15),(1,16),(1,17),(1,18),(2,5),(2,6),(2,9),(2,10),(2,12),(2,13),(2,14),(2,16),(2,17),(2,18),(3,4),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,6),(4,7),(4,10),(4,11),(4,13),(4,14),(4,15),(4,17),(4,18),(5,7),(5,8),(5,11),(5,13),(5,15),(5,17),(5,18),(6,11),(6,12),(6,15),(6,16),(6,18),(6,19),(7,10),(7,12),(7,14),(7,16),(7,18),(7,19),(8,10),(8,12),(8,14),(8,16),(8,18),(9,10),(9,11),(9,14),(9,15),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg30 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,9,0,4,34),(0,3,12,0,7,35),(0,3,16,0,11,37),(0,5,7,1,3,50),(0,5,11,1,6,52),(0,5,13,1,8,53),(0,5,15,1,10,54),(0,5,17,1,12,55),(0,6,12,2,7,58),(0,6,16,2,11,60),(0,7,10,3,5,63),(0,7,12,3,7,64),(0,7,16,3,11,66),(0,7,18,3,13,67),(0,10,15,5,10,79),(0,10,16,5,11,80),(0,10,17,5,12,81),(0,11,14,6,9,82),(0,11,17,6,12,84),(0,12,14,7,9,85),(0,12,15,7,10,86),(0,12,17,7,12,87),(0,13,14,8,9,88),(0,13,16,8,11,90),(1,7,18,14,22,67),(1,9,11,15,16,75),(1,9,15,15,19,77),(1,11,16,16,20,83),(1,11,17,16,21,84),(1,12,15,17,19,86),(1,12,17,17,21,87),(1,13,15,18,19,89),(1,13,16,18,20,90),(2,5,13,23,28,53),(2,5,17,23,31,55),(2,6,12,24,27,58),(2,6,16,24,30,60),(2,9,10,25,26,74),(2,9,14,25,29,76),(2,9,18,25,32,78),(2,10,17,26,31,81),(2,13,14,28,29,88),(3,4,13,33,36,45),(3,4,17,33,38,48),(3,4,18,33,39,49),(3,9,18,34,39,78),(3,12,17,35,38,87),(3,13,16,36,37,90),(4,6,11,41,44,57),(4,6,15,41,47,59),(4,6,18,41,49,61),(4,10,17,43,48,81),(4,11,14,44,46,82),(4,13,14,45,46,88),(5,11,17,52,55,84),(5,13,15,53,54,89),(6,11,16,57,60,83),(6,12,15,58,59,86),(7,10,16,63,66,80),(7,12,14,64,65,85),(9,10,15,74,77,79),(9,11,14,75,76,82)]
private def pos30 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,4,5},[1]),({0,2,7,8},[3]),({0,1,2,3,8},[0]),({2,3,6,7,8},[24]),({1,3,6,7,8},[14]),({2,7,8,11,13},[28]),({2,7,8,15,17},[31]),({4,12,16,18,19},[49]),({1,2,3,4,5},[23,33]),({1,2,3,10,11},[16,26]),({1,2,3,14,15},[19,29]),({1,4,5,6,9},[15,41]),({1,4,5,10,12},[17,43]),({1,4,5,14,16},[20,46]),({0,2,4,8,9},[4,25]),({0,4,12,16,19},[7,11]),({3,5,6,7,9},[34,50]),({3,5,10,11,12},[35,52]),({3,5,14,15,16},[37,54]),({6,7,10,11,13},[57,63]),({3,7,10,11,13},[36,63]),({3,6,10,11,13},[36,57]),({6,7,14,15,17},[59,65]),({3,6,14,15,17},[38,59]),({10,11,14,15,18},[79,82]),({3,11,14,15,18},[39,82]),({3,10,14,15,18},[39,79]),({6,9,10,12,13},[58,74]),({5,9,10,12,13},[53,74]),({5,6,10,12,13},[53,58]),({6,9,14,16,17},[60,76]),({5,9,14,16,17},[55,76]),({5,6,14,16,17},[55,60]),({10,12,14,16,18},[80,85]),({10,13,14,17,18},[81,88]),({6,13,14,17,18},[61,88]),({6,10,14,17,18},[61,81]),({7,9,11,12,13},[64,75]),({7,9,15,16,17},[66,77]),({11,12,15,16,18},[83,86]),({11,13,15,17,18},[84,89]),({7,13,15,17,18},[67,89]),({7,11,15,17,18},[67,84]),({9,13,16,17,18},[78,90]),({9,12,16,17,18},[78,87]),({0,1,6,10,13},[2,5,8,18]),({0,1,6,14,17},[2,9,12,21]),({0,1,10,14,18},[5,9,13,22]),({0,2,4,11,12},[6,7,27,44]),({0,2,4,15,16},[10,11,30,47]),({0,2,11,15,18},[6,10,13,32]),({0,4,9,12,13},[4,7,8,45]),({0,4,9,16,17},[4,11,12,48])]
private def extra30 : List (List ℕ) := [[63,99,151,158],[7,8,15,24,26,44,51,57,60,67,99,121,149,151,159],[63,99,151,176],[7,8,12,15,29,51,57,60,63,99,105,111,121,133,149,151,159,163],[7,8,12,15,22,29,39,49,51,57,63,69,99,105,121,133,149,151,159,163],[63,99,120,151],[3,7,8,12,15,29,39,51,57,60,63,99,105,111,121,151,159],[1,3,7,8,15,29,49,51,57,63,69,99],[3,8,14,23,49,57,63,99,109,151,155],[57,99,155,162],[3,4,7,14,20,33,49,51,63,99,109,111,155],[3,4,8,14,33,49,67,83,99,109,155],[3,4,7,8,14,20,23,33,49,51,57,63,69,99,109,129,155],[]]
private def hints30 : List (List ℕ) := [[88,86,61,93,44,70,34],[60,100,37,71,25,73,50,98,97,41,72,12,114,51,74,43,85,49,111,29,101,56,81,58,95,19,109,14],[97,96,50,73,40,71,25],[54,104,34,70,24,13,116,21,106,39,112,20,101,56,81,58,95,19,109,16],[36,118,93,61,87,45,106,44,70,33,91,21,114,51,74,30,29,101,56,81,58,95,19,108,8],[94,92,61,87,44,70,34],[54,104,102,34,70,31,24,13,7,116,90,89,55,80,8,5,107,14,112,39,105,47,82,10],[11,99,1,79,4,115,117,41,72,120,36,121,93,61,87,44,70,33,90,60,100,37,71,25,73,50,98,119,12],[120,117,115,60,90,89,55,102,41,72,35,33,70,44,87,61,93,26,73,50,98,40,71,28,9,7,108,22,113,42,83,48,110,17],[98,96,50,73,41,72,26],[34,70,44,88,87,60,90,89,55,103,102,54,79,35,28,13,7,108,17,112,110,52,75,39,106,46,85,57,101,27],[44,88,87,60,90,89,55,102,35,28,5,113,42,83,48,110,18,108,17],[125,93,38,72,26,73,50,97,126,70,33,91,90,60,88,45,105,23,113,53,75,32,107,27,101,57,84,59,95,15],[69,68,67,66,65,64,63,62,3,78,0,76,122,77,12,100,2,80,6,123,99,124,40,71,127,9,94,92,38,72,34,70,44,88,87,60,90,89,55,103,35,26,73,50,97,24,13,5,113,53,75,42,83,48,110,27,101,57,84,59,95,17,109,15]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case30 : Impossible 178163734088741925719879546968671296417776001 :=
  checked (edges := edges30) (neg := neg30) (pos := pos30) (extra := extra30)
    (hints := hints30) (by decide +kernel)

private def edges31 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(1,7),(1,8),(1,9),(1,11),(1,12),(1,13),(1,15),(1,16),(1,17),(1,18),(2,5),(2,6),(2,8),(2,10),(2,12),(2,13),(2,14),(2,16),(2,17),(2,18),(3,4),(3,8),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,6),(4,7),(4,10),(4,11),(4,13),(4,14),(4,15),(4,17),(4,18),(5,7),(5,11),(5,13),(5,15),(5,17),(5,18),(5,19),(6,11),(6,12),(6,15),(6,16),(6,18),(6,19),(7,10),(7,12),(7,14),(7,16),(7,18),(7,19),(8,10),(8,11),(8,14),(8,15),(8,18),(8,19),(9,10),(9,14),(9,18),(9,19),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg31 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(2,5,18,25,34,57),(2,8,18,27,34,75),(3,4,18,35,41,51),(3,8,18,36,41,75),(3,12,17,37,40,89),(3,13,16,38,39,92),(4,7,18,44,51,69),(5,7,18,52,57,69),(5,11,17,53,56,86),(5,13,15,54,55,91),(6,11,16,59,62,85),(6,12,15,60,61,88),(7,10,16,65,68,82),(7,12,14,66,67,87),(8,10,15,71,74,81),(8,11,14,72,73,84)]
private def pos31 : List (Finset (Fin 21) × List ℕ) :=
  [({2,11,15,18,19},[34]),({4,12,16,18,19},[51]),({5,6,7,8,9},[52]),({3,6,7,8,9},[36]),({8,9,11,12,13},[72]),({7,9,11,12,13},[66]),({8,9,15,16,17},[74]),({7,9,15,16,17},[68]),({1,2,3,4,5},[25,35]),({2,4,7,8,9},[27,44]),({3,5,10,11,12},[37,53]),({3,5,14,15,16},[39,55]),({6,7,10,11,13},[59,65]),({3,7,10,11,13},[38,65]),({3,6,10,11,13},[38,59]),({6,7,14,15,17},[61,67]),({3,7,14,15,17},[40,67]),({3,6,14,15,17},[40,61]),({10,11,14,15,18},[81,84]),({3,11,14,15,18},[41,84]),({3,10,14,15,18},[41,81]),({6,8,10,12,13},[60,71]),({5,8,10,12,13},[54,71]),({5,6,10,12,13},[54,60]),({6,8,14,16,17},[62,73]),({5,8,14,16,17},[56,73]),({5,6,14,16,17},[56,62]),({10,12,14,16,18},[82,87]),({5,12,14,16,18},[57,87]),({5,10,14,16,18},[57,82]),({11,12,15,16,18},[85,88]),({11,13,15,17,18},[86,91]),({7,13,15,17,18},[69,91]),({7,11,15,17,18},[69,86]),({12,13,16,17,18},[89,92]),({8,13,16,17,18},[75,92]),({8,12,16,17,18},[75,89])]
private def extra31 : List (List ℕ) := [[69,73,103,133,137,149,168],[69,73,103,125,133,137,149,151,185],[105,113,122,133,179],[105,123,125,137,174,185],[69,73,103,105,113,125,133,137,149,185],[]]
private def hints31 : List (List ℕ) := [[35,34,14,38,37,3,52,51,2,24,0,45,44,13,32,31,12,29,28,11,46,10,42,5,27,9,47,8,26,4],[3,36,14,38,37,1,25,6,48,9,27,5,30,29,12,43,13,31,11,46,10],[33,31,13,44,7,49,8,26,4],[44,43,12,29,28,10,46,11,39,7,48,9,27,5],[54,52,55,56,13,32,4,26,8,49,47,7,45,12,29,28,10,46,11,39,9,27,5],[23,22,21,20,19,18,17,16,53,15,41,40,57,51,50,55,3,36,14,37,11,46,10,28,12,45,43,13,32,7,49,8,26,4]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case31 : Impossible 178076621802810165473232960178829693288530305 :=
  checked (edges := edges31) (neg := neg31) (pos := pos31) (extra := extra31)
    (hints := hints31) (by decide +kernel)

private def edges32 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(1,7),(1,8),(1,11),(1,12),(1,13),(1,15),(1,16),(1,17),(1,18),(2,5),(2,6),(2,8),(2,10),(2,12),(2,13),(2,14),(2,16),(2,17),(2,18),(3,4),(3,8),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,6),(4,7),(4,10),(4,11),(4,13),(4,14),(4,15),(4,17),(4,18),(5,7),(5,11),(5,13),(5,15),(5,17),(5,18),(5,19),(6,11),(6,12),(6,15),(6,16),(6,18),(6,19),(7,10),(7,12),(7,14),(7,16),(7,18),(7,19),(8,10),(8,11),(8,14),(8,15),(8,18),(8,19),(9,10),(9,14),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg32 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,12,0,7,35),(0,3,16,0,11,37),(0,5,11,1,6,51),(0,5,15,1,10,53),(0,7,18,3,13,67),(0,8,15,4,10,72),(0,8,18,4,13,73),(0,10,15,5,10,78),(0,11,16,6,11,82),(0,11,17,6,12,83),(0,12,14,7,9,84),(0,12,15,7,10,85),(0,12,17,7,12,86),(0,13,15,8,10,88),(0,13,16,8,11,89),(2,5,18,23,32,55),(2,8,18,25,32,73),(3,4,18,33,39,49),(3,12,17,35,38,86),(3,13,16,36,37,89),(4,7,18,42,49,67),(5,11,17,51,54,83),(5,13,15,52,53,88),(6,11,16,57,60,82),(6,12,15,58,59,85),(7,10,16,63,66,79)]
private def pos32 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3},[0]),({0,1,4,5},[1]),({2,11,15,18,19},[32]),({4,12,16,18,19},[49]),({1,2,3,4,5},[23,33]),({0,1,10,14,19},[5,9]),({0,2,4,7,9},[3,42]),({0,2,4,8,9},[4,25]),({2,4,7,8,9},[25,42]),({0,2,11,15,19},[6,10]),({0,4,12,16,19},[7,11]),({3,5,10,11,12},[35,51]),({3,5,14,15,16},[37,53]),({6,7,10,11,13},[57,63]),({3,7,10,11,13},[36,63]),({3,6,10,11,13},[36,57]),({3,6,14,15,17},[38,59]),({3,10,14,15,18},[39,78]),({5,6,10,12,13},[52,58]),({5,6,14,16,17},[54,60]),({10,12,14,16,18},[79,84]),({5,10,14,16,18},[55,79]),({7,8,15,16,17},[66,72]),({11,12,15,16,18},[82,85]),({11,13,15,17,18},[83,88]),({7,13,15,17,18},[67,88]),({7,11,15,17,18},[67,83]),({12,13,16,17,18},[86,89]),({8,13,16,17,18},[73,89]),({8,12,16,17,18},[73,86]),({0,13,17,18,19},[8,12,13])]
private def extra32 : List (List ℕ) := [[15,21,65,99,158],[65,75,99,103,126,165],[1,3,21,65,99],[13,23,65,71,99,107,135,171],[]]
private def hints32 : List (List ℕ) := [[47,46,15,30,17,43,10,31,7],[40,39,23,45,21,52,20,34,19,54,16],[3,38,1,36,11,49,0,37,57,58,25,48,5,33,16,55,54,19,41,23,45,21,52,50,20,32,13,12,56,4],[20,34,32,16,55,54,18,42,24,44,22,50,14,9,56,4],[29,28,27,26,59,35,2,37,0,36,8,49,1,38,60,52,51,22,44,24,42,18,55,53,16,33,14,9,56,6]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case32 : Impossible 178076621802810165473232969402201730143306113 :=
  checked (edges := edges32) (neg := neg32) (pos := pos32) (extra := extra32)
    (hints := hints32) (by decide +kernel)

private def edges33 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(1,5),(1,7),(1,8),(1,11),(1,12),(1,13),(1,15),(1,16),(1,17),(1,18),(2,4),(2,6),(2,8),(2,10),(2,12),(2,13),(2,14),(2,16),(2,17),(2,18),(3,8),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,7),(4,11),(4,13),(4,15),(4,17),(4,18),(4,19),(5,6),(5,10),(5,13),(5,14),(5,17),(5,18),(5,19),(6,11),(6,12),(6,15),(6,16),(6,18),(6,19),(7,10),(7,12),(7,14),(7,16),(7,18),(7,19),(8,10),(8,11),(8,14),(8,15),(8,18),(8,19),(9,10),(9,11),(9,14),(9,15),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg33 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,12,0,8,37),(0,3,13,0,9,38),(0,3,16,0,12,39),(0,3,17,0,13,40),(0,3,18,0,14,41),(0,4,7,1,4,43),(0,4,11,1,7,44),(0,4,15,1,11,46),(0,5,6,2,3,50),(0,5,10,2,6,51),(0,5,14,2,10,53),(0,6,11,3,7,57),(0,6,15,3,11,59),(0,7,10,4,6,63),(0,7,14,4,10,65),(0,8,11,5,7,70),(0,8,15,5,11,72),(0,10,15,6,11,80),(0,11,14,7,10,83),(0,11,17,7,13,85),(0,12,17,8,13,88),(0,13,14,9,10,89),(0,13,15,9,11,90),(1,8,11,17,18,70),(1,8,15,17,21,72),(2,8,10,27,28,69),(2,8,14,27,31,71),(2,8,18,27,34,73),(3,12,17,37,40,88),(3,13,16,38,39,91),(4,7,18,43,48,67),(4,11,17,44,47,85),(4,13,15,45,46,90),(5,6,18,50,55,61),(5,10,17,51,54,82),(5,13,14,52,53,89),(6,11,16,57,60,84),(6,12,15,58,59,87),(7,10,16,63,66,81),(7,12,14,64,65,86),(8,10,15,69,72,80),(8,11,14,70,71,83)]
private def pos33 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3},[0]),({1,4,6,8,9},[17]),({2,5,7,8,9},[27]),({2,11,15,18,19},[34]),({1,2,3,10,11},[18,28]),({1,2,3,14,15},[21,31]),({0,1,4,6,9},[1,3]),({0,1,10,14,19},[6,10]),({0,2,5,7,9},[2,4]),({0,2,11,15,19},[7,11]),({4,5,6,7,8},[43,50]),({4,5,10,11,12},[44,51]),({3,5,10,11,12},[37,51]),({3,4,10,11,12},[37,44]),({4,5,14,15,16},[46,53]),({3,5,14,15,16},[39,53]),({3,4,14,15,16},[39,46]),({6,7,10,11,13},[57,63]),({3,7,10,11,13},[38,63]),({3,6,10,11,13},[38,57]),({6,7,14,15,17},[59,65]),({3,7,14,15,17},[40,65]),({3,6,14,15,17},[40,59]),({10,11,14,15,18},[80,83]),({3,11,14,15,18},[41,83]),({3,10,14,15,18},[41,80]),({6,8,10,12,13},[58,69]),({4,8,10,12,13},[45,69]),({4,6,10,12,13},[45,58]),({6,8,14,16,17},[60,71]),({4,8,14,16,17},[47,71]),({4,6,14,16,17},[47,60]),({10,12,14,16,18},[81,86]),({4,12,14,16,18},[48,86]),({4,10,14,16,18},[48,81]),({10,13,14,17,18},[82,89]),({6,13,14,17,18},[61,89]),({6,10,14,17,18},[61,82]),({7,8,11,12,13},[64,70]),({5,8,11,12,13},[52,70]),({7,8,15,16,17},[66,72]),({5,8,15,16,17},[54,72]),({5,7,15,16,17},[54,66]),({5,12,15,16,18},[55,87]),({5,11,15,16,18},[55,84]),({11,13,15,17,18},[85,90]),({7,13,15,17,18},[67,90]),({7,11,15,17,18},[67,85]),({8,13,16,17,18},[73,91]),({8,12,16,17,18},[73,88]),({0,8,9,12,13},[5,8,9]),({0,8,9,16,17},[5,12,13]),({0,12,16,18,19},[8,12,14]),({0,13,17,18,19},[9,13,14])]
private def extra33 : List (List ℕ) := [[1,3,15,21,177,183],[1,3,21,35,55,177,183],[1,3,13,15,35,55,183],[1,3,35,55,177,183],[1,5,7,15,18,35,55,107,127,177],[1,7,15,35,55,177,183],[1,5,7,23,26,35,55,103,131,183],[]]
private def hints33 : List (List ℕ) := [[18,66,65,6,55,53,28,64,63,14,50,10,57,56,29,60,4,2,94,20,95,21,78,77,34,84,83,40,69,68,38,76,37,85,33,52,32,88,30],[96,51,7,58,56,10,50,14,63,62,28,54,5,52,3,2,93,16,83,34,79,77,35,81,33,85,37,68,25,46,23],[6,55,53,9,50,13,60,59,29,57,5,52,1,0,92,15,81,35,78,77,34,83,33,86,36,71,26,47,24],[97,49,98,51,17,67,65,7,58,56,29,61,60,13,50,9,54,53,28,63,4,2,94,20,95,22,88,87,31,73,72,41,81,80,39,75,36,86,35,78,33,52,30],[10,49,9,54,53,28,63,8,52,0,92,15,80,39,75,74,38,82,30,89,31,72,26,47,24],[11,61,59,29,58,57,1,100,50,13,49,18,66,65,14,63,62,28,54,4,95,19,89,87,32,70,69,40,83,82,38,76,37,85,34,79,33,52,30],[9,49,10,57,56,29,60,8,52,2,93,16,82,38,76,74,39,80,30,88,32,69,25,46,23],[45,44,43,42,27,91,90,99,48,101,51,12,64,62,28,55,54,3,102,50,14,49,17,67,65,13,60,59,29,57,4,95,22,88,87,31,73,72,41,81,80,39,75,36,86,35,78,33,52,30]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case33 : Impossible 178076621802810165473232932508713651712115073 :=
  checked (edges := edges33) (neg := neg33) (pos := pos33) (extra := extra33)
    (hints := hints33) (by decide +kernel)

private def edges34 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,15),(0,16),(0,17),(0,18),(0,19),(1,6),(1,8),(1,9),(1,11),(1,12),(1,13),(1,16),(1,17),(1,18),(1,19),(2,5),(2,7),(2,9),(2,10),(2,12),(2,13),(2,15),(2,17),(2,18),(2,19),(3,4),(3,9),(3,12),(3,13),(3,14),(3,17),(3,18),(3,19),(4,7),(4,8),(4,10),(4,11),(4,13),(4,15),(4,16),(4,18),(4,19),(5,8),(5,11),(5,13),(5,14),(5,16),(5,18),(5,19),(6,7),(6,10),(6,13),(6,14),(6,15),(6,18),(6,19),(7,11),(7,12),(7,16),(7,17),(7,19),(8,10),(8,12),(8,15),(8,17),(8,19),(9,10),(9,11),(9,15),(9,16),(9,19),(10,16),(10,17),(10,18),(11,15),(11,17),(11,18),(12,15),(12,16),(12,18),(13,15),(13,16),(13,17),(14,15),(14,16),(14,17)]
private def neg34 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,5,8,1,4,52),(0,5,11,1,7,53),(0,6,7,2,3,59),(0,6,10,2,6,60),(0,7,11,3,7,66),(0,7,12,3,8,67),(0,8,10,4,6,71),(0,8,12,4,8,72),(0,9,10,5,6,76),(0,9,11,5,7,77),(1,6,13,15,20,61),(2,5,13,25,30,54),(3,4,13,35,38,47)]
private def pos34 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,4,5},[1]),({0,2,4,6},[2]),({1,7,10,13,14},[20]),({2,8,11,13,14},[30]),({4,9,12,13,14},[47]),({2,3,4,5,6},[25,35]),({1,3,4,5,6},[15,35]),({0,1,7,10,14},[3,6]),({0,2,8,11,14},[4,7]),({0,4,9,12,14},[5,8]),({5,6,7,8,9},[52,59]),({5,6,10,11,12},[53,60]),({3,8,10,11,13},[38,71]),({3,7,10,11,13},[38,66]),({5,9,10,12,13},[54,76]),({5,7,10,12,13},[54,67]),({6,9,11,12,13},[61,77]),({6,8,11,12,13},[61,72])]
private def extra34 : List (List ℕ) := [[3,5,15,41,61,95],[]]
private def hints34 : List (List ℕ) := [[1,24,3,20,4,26,12,19,18,11,28,10,29,9,22,5],[17,16,15,14,13,31,21,0,23,2,20,6,25,12,19,18,11,27,10,30,8,22,7]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case34 : Impossible 178064366299833323961279862724088961444168065 :=
  checked (edges := edges34) (neg := neg34) (pos := pos34) (extra := extra34)
    (hints := hints34) (by decide +kernel)

private def edges35 : Array (Fin 21 × Fin 21) :=
  #[(0,3),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(0,16),(0,17),(0,18),(1,6),(1,8),(1,9),(1,11),(1,12),(1,13),(1,15),(1,16),(1,17),(1,18),(2,5),(2,7),(2,9),(2,10),(2,12),(2,13),(2,14),(2,16),(2,17),(2,18),(3,4),(3,9),(3,12),(3,13),(3,16),(3,17),(3,18),(3,19),(4,7),(4,8),(4,10),(4,11),(4,13),(4,14),(4,15),(4,17),(4,18),(5,8),(5,11),(5,13),(5,15),(5,17),(5,18),(5,19),(6,7),(6,10),(6,13),(6,14),(6,17),(6,18),(6,19),(7,11),(7,12),(7,15),(7,16),(7,18),(8,10),(8,12),(8,14),(8,16),(8,18),(9,10),(9,11),(9,14),(9,15),(9,18),(10,15),(10,16),(10,17),(11,14),(11,16),(11,17),(12,14),(12,15),(12,17),(13,14),(13,15),(13,16)]
private def neg35 : List (Fin 21 × Fin 21 × Fin 21 × ℕ × ℕ × ℕ) :=
  [(0,3,9,0,5,36),(0,3,12,0,8,37),(0,3,13,0,9,38),(0,3,16,0,12,39),(0,3,17,0,13,40),(0,3,18,0,14,41),(0,5,8,1,4,52),(0,5,11,1,7,53),(0,5,13,1,9,54),(0,5,15,1,11,55),(0,5,17,1,13,56),(0,5,18,1,14,57),(0,6,7,2,3,59),(0,6,10,2,6,60),(0,6,13,2,9,61),(0,6,14,2,10,62),(0,6,17,2,13,63),(0,6,18,2,14,64),(0,7,11,3,7,66),(0,7,18,3,14,70),(0,8,14,4,10,73),(0,8,16,4,12,74),(0,8,18,4,14,75),(0,9,10,5,6,76),(0,9,18,5,14,80),(0,10,17,6,13,83),(0,11,14,7,10,84),(0,11,17,7,13,86),(0,12,14,8,10,87),(0,13,14,9,10,90),(0,13,15,9,11,91),(0,13,16,9,12,92),(1,6,13,15,20,61),(1,6,18,15,24,64),(1,8,16,16,22,74),(1,8,18,16,24,75),(1,9,11,17,18,77),(1,9,15,17,21,79),(1,9,18,17,24,80),(1,12,15,19,21,88),(1,13,15,20,21,91),(1,13,16,20,22,92),(2,5,13,25,30,54),(2,5,17,25,33,56),(2,5,18,25,34,57),(2,7,12,26,29,67),(2,7,16,26,32,69),(2,7,18,26,34,70),(2,9,10,27,28,76),(2,9,18,27,34,80),(2,10,17,28,33,83),(2,12,14,29,31,87),(2,12,17,29,33,89),(2,13,14,30,31,90),(2,13,16,30,32,92),(3,4,17,35,40,50),(3,4,18,35,41,51),(3,9,18,36,41,80),(3,12,17,37,40,89),(3,13,16,38,39,92),(4,7,11,43,46,66),(4,7,15,43,49,68),(4,7,18,43,51,70),(4,8,14,44,48,73),(4,8,18,44,51,75),(4,10,15,45,49,81),(4,11,14,46,48,84),(4,11,17,46,50,86),(4,13,14,47,48,90),(5,8,18,52,57,75),(5,11,17,53,56,86),(5,13,15,54,55,91),(6,7,18,59,64,70),(6,10,17,60,63,83),(6,13,14,61,62,90),(7,11,16,66,69,85),(7,12,15,67,68,88),(8,10,16,71,74,82),(8,12,14,72,73,87),(9,10,15,76,79,81),(9,11,14,77,78,84)]
private def pos35 : List (Finset (Fin 21) × List ℕ) :=
  [({0,1,2,3},[0]),({0,1,4,5},[1]),({0,2,4,6},[2]),({2,3,4,5,6},[25,35]),({1,3,4,5,6},[15,35]),({1,2,4,5,6},[15,25]),({1,2,3,7,8},[16,26]),({1,2,3,10,11},[18,28]),({1,2,3,14,15},[21,31]),({1,4,5,7,9},[17,43]),({1,4,5,10,12},[19,45]),({1,4,5,14,16},[22,48]),({2,4,6,8,9},[27,44]),({2,4,6,11,12},[29,46]),({2,4,6,15,16},[32,49]),({5,6,7,8,9},[52,59]),({3,6,7,8,9},[36,59]),({3,5,7,8,9},[36,52]),({5,6,10,11,12},[53,60]),({3,6,10,11,12},[37,60]),({3,5,10,11,12},[37,53]),({5,6,14,15,16},[55,62]),({3,6,14,15,16},[39,62]),({3,5,14,15,16},[39,55]),({7,8,10,11,13},[66,71]),({3,8,10,11,13},[38,71]),({3,7,10,11,13},[38,66]),({7,8,14,15,17},[68,73]),({3,8,14,15,17},[40,73]),({3,7,14,15,17},[40,68]),({10,11,14,15,18},[81,84]),({3,11,14,15,18},[41,84]),({3,10,14,15,18},[41,81]),({7,9,10,12,13},[67,76]),({5,9,10,12,13},[54,76]),({5,7,10,12,13},[54,67]),({7,9,14,16,17},[69,78]),({5,9,14,16,17},[56,78]),({5,7,14,16,17},[56,69]),({10,12,14,16,18},[82,87]),({5,12,14,16,18},[57,87]),({5,10,14,16,18},[57,82]),({10,13,14,17,18},[83,90]),({7,13,14,17,18},[70,90]),({7,10,14,17,18},[70,83]),({8,9,11,12,13},[72,77]),({6,9,11,12,13},[61,77]),({6,8,11,12,13},[61,72]),({8,9,15,16,17},[74,79]),({6,9,15,16,17},[63,79]),({6,8,15,16,17},[63,74]),({11,12,15,16,18},[85,88]),({6,12,15,16,18},[64,88]),({6,11,15,16,18},[64,85]),({11,13,15,17,18},[86,91]),({8,13,15,17,18},[75,91]),({8,11,15,17,18},[75,86]),({12,13,16,17,18},[89,92]),({9,13,16,17,18},[80,92]),({9,12,16,17,18},[80,89]),({0,13,17,18,19},[9,13,14]),({0,1,7,10,13},[3,6,9,20]),({0,1,10,14,18},[6,10,14,24]),({0,2,8,11,13},[4,7,9,30]),({0,2,8,15,17},[4,11,13,33]),({0,2,11,15,18},[7,11,14,34]),({0,4,9,12,13},[5,8,9,47]),({0,4,9,16,17},[5,12,13,50]),({0,4,12,16,18},[8,12,14,51])]
private def extra35 : List (List ℕ) := [[3,9,21,75,83],[108,119,121,137,163],[6,12,21,31,80,105,111,119,121,163],[1,5,8,12,21,22,31,51,72,75,79,111,121,163],[111,126,137,141,143,163],[6,10,12,16,21,181,185],[1,3,5,15,21,22,24,79,111],[3,5,14,16,21,22,24,26,28,75,79,107,111,141],[107,111,134,163,165,171],[1,3,5,29,107,111],[1,3,5,13,14,21,22,24,79,111,141],[3,5,14,18,21,22,24,79,109,141,151,173,176],[1,3,5,14,21,22,24,79,111,141,152,163],[1,3,5,14,21,22,24,26,79,109,111,127,141,163],[5,21,26,79,127,135,141,146,149],[67,69,79,141,147,149,153],[1,3,5,12,14,21,22,24,79,111,141,163],[21,24,28,69,83,164],[3,5,28,79,83,109,111,141,165,169],[3,5,14,21,22,24,28,79,111,127,135,141,169],[1,3,5,14,21,22,24,79,111,141],[1,3,5,29,79,111,167],[1,3,5,21],[76,163,165,169,171,175,177],[77,81,106,123,127],[1,3,5,29,77,154,163,175,177],[1,3,5,29],[107,127,133,135,143,153,155,174],[107,108,127,133,135,143,145,153,155],[1,3,5,20,28,127,185],[1,3,5,14,20,28,81,107,149,159,175,185],[1,3,5,14,20,28,107,126,149,159,175,185],[1,3,5,20,28,107,126,149,159,185],[1,16,28,49,71,75,81,133,139,159,175,177,185],[1,16,28,49,75,133,139,149,159,175,185],[3,5,16,28,49,138,159,175,185],[1,3,5,16,28,49,75,126,149,159,175,185],[1,3,5,20,28,185],[5,20,28,129,133,152,161,175,177,179],[5,20,28,133,139,161,163,175,179],[1,3,5,20,28,139,161,163,175,179],[3,5,8,28,133,155,167,169,175,179],[3,5,8,20,28,119,133,139,169,175,179],[1,3,5,20,28,139,161,175,179],[1,3,5,20,28,161,175,179],[1,3,5,28,81,155,165,179],[108,115,133,137,155,161],[3,5,28,115,133,137,155,161],[1,3,5,28,115,155,161,165,179],[]]
private def hints35 : List (List ℕ) := [[20,109,58,140,57,98,6],[116,115,79,130,76,133,73,125,72],[110,109,151,71,136,69,121,78,128,32,142,29,124,123,73,130,79,114,76,133,72],[98,97,12,152,58,138,59,107,106,4,145,43,119,75,134,72,125,73,131,130,79,115,77,122,71,136,69],[131,130,79,115,114,77,122,76,133,72,96,71,136,69],[29,147,142,68,92,41],[26,112,111,7,101,99,13,5,1,149,56,85,84,150,153,57,140,139,59,107,106,58,110,18,0,155,124,154,123,73],[149,146,141,62,90,29,123,14,128,127,36,88,50,145,150,113,112,80,118,117,70,137,135,71,116,115,79,129,64,93,49,139,59,107,106,77,120,78,108,76,132,75],[116,114,79,129,77,105,75,119,71,135,70],[17,134,133,11,122,121,5,113,112,158,76,108,78,126,80,118,117,75,105,77,129,79,115,71,135,70],[13,100,99,1,159,157,149,146,62,90,25,123,29,16,131,130,37,89,53,144,150,113,112,79,115,71,136,135,70,118,80,126,64,93,49,139,59,106,154,108,78,120,77],[133,132,72,96,69,121,28,17,149,146,64,93,49,140,139,59,107,75,119,117,70,101,58,109,78,126,80,112,150,144,56,84,42],[115,114,71,136,135,8,161,76,110,108,20,144,4,141,159,101,99,58,140,138,59,107,106,54,95,65,91,39,89,53,123,73,131,77,122,120,78,126,69,98,96,72,134,75,117,80,112,57],[71,136,135,8,161,141,159,99,73,123,22,145,144,53,89,39,91,65,95,54,139,138,52,94,67,148,24],[109,108,76,133,132,72,96,17,141,29,123,73,100,99,58,138,59,107,106,77,122,75,119,70,137,69],[47,87,34,92,63,93,49,140,139,59,107,106,77,120,78,126,52,94,60,90,48,88,36],[162,79,130,129,16,163,116,164,20,145,165,146,159,101,99,73,123,29,144,53,89,19,142,40,136,17,134,133,76,110,58,140,138,59,107,106,77,122,120,78,126,75,117,80,112,69,98,57],[122,120,44,84,56,149,28],[71,136,135,8,141,16,131,77,106,105,59,139,138,57,98,97,72,134,75,119,117,80,126,70,101,69,121,78,109,58],[16,141,29,123,73,100,99,157,28,121,14,127,80,118,117,70,137,69,96,72,134,133,76,110,75,107,59,138,58],[160,166,113,111,5,146,167,168,116,169,131,77,106,105,59,139,138,57,98,97,72,134,133,76,110,108,75,119,117,80,126,78,121,69,137,70,101,58],[159,101,99,73,131,130,17,134,133,11,122,121,77,106,105,75,117,59,138,58,110,109,78,126,80,111,79,114,76],[15,103,102,9,3,156,170,125,124,29,171,146,141,16,131,130,10,119,4,110,109,20,144,53,89,37,90,61,95,54,139,49,93,63,92,46,87,34],[107,106,77,129,79,114,76,108,78,126,80,117,75],[101,99,73,123,74,103,59,138,58],[127,126,78,109,108,76,114,79,130,174,159,104,102,74,123,73,100,59,138,58],[17,134,133,11,122,121,5,113,112,173,175,80,117,75,105,77,131,129,79,114,76,110,108,78,128,174,159,104,102,74,123,73,100,59,138,58],[121,120,77,129,79,113,111,80,118,117,75,134,132,76,110,70,137,69,98,96,72,125,73,100,58,140,57],[177,78,109,108,76,132,75,119,117,80,112,111,79,129,77,122,70,137,69,98,96,151,100,58,140,57],[16,141,31,14,128,127,8,116,115,2,107,106,178,101,99,73,125,13,143,1,149,62,90,38,140,58,110,109,78,120,77,129,79,111,80,117,76,132,75],[4,141,31,14,128,127,78,108,8,116,115,79,111,80,118,117,76,133,132,75,105,77,122,70,135,30,146,44,86,84,55,148,33,143,23],[180,110,109,78,128,126,14,141,10,119,118,80,111,79,114,76,132,75,107,105,59,104,154,124,103,74],[7,181,121,120,77,106,105,59,104,103,9,146,44,86,2,141,10,119,118,75,134,33,143,25,125,123,74,127,80,111,79,115,72,96,71,136,69],[58,140,38,90,60,94,51,89,39,91,4,141,31,149,62,124,56,113,79,115,114,76,108,78,128,74,102,71,136,65,95,46,87,35],[75,134,132,33,86,85,183,110,109,78,128,76,116,114,79,113,56,149,42,31,141,21,144,27,137,135,71,104,102,74,124,72,96,69,122,77,106,59],[119,117,10,141,31,149,14,128,127,80,112,111,79,114,78,108,76,133,56,85,33],[185,184,107,105,59,104,103,2,141,10,118,4,110,109,78,128,126,80,111,154,124,74],[179,131,130,182,101,99,13,143,1,186,121,120,77,106,105,59,104,103,9,2,141,10,119,118,75,134,33,86,44,146,27,137,135,71,115,79,111,80,127,74,124,72,96,69],[115,114,76,110,108,78,128,126,58,101,100,13,143,38,90,60,94,45,87,35,137,136,71,102,74,124,72,97,70,118,80,112,57],[75,134,132,188,79,130,16,141,14,128,127,78,109,108,58,101,100,73,125,72,97,57,112,80,118,70,137,13,143,38,90,61,95,46,87,35],[189,107,105,2,141,16,131,130,79,115,114,77,122,10,118,4,110,109,78,128,126,80,112,76,133,57,98,97,72,124,74,102,71,136,69],[80,118,10,141,14,128,78,109,58,101,70,135,30,145,52,94,60,90,50,88,36],[75,134,132,72,125,124,191,127,126,78,109,108,76,116,74,102,71,136,135,58,100,73,130,14,141,27,144,53,89,37,90,61,95,46,87,35,143,25],[190,113,111,57,98,97,12,6,192,107,105,2,141,16,131,77,122,69,136,10,118,80,126,78,109,108,58,100,13,143,142,40,89,51,94,66,92,38,90,61,95,46,87,34],[193,119,117,10,141,14,128,127,80,112,111,78,109,108,58,100,57,97,151,8],[58,101,4,141,14,128,8,116,115,2,107,106,178,131,77],[116,76,132,75,119,117,80,112,111,57,98,97,151,99,70,137,69],[196,8,141,16,130,10,119,118,80,111,79,114,76,132,75],[195,110,197,105,77,131,129,16,141,8,116,115,79,113,111,80,118,76,133,57,98,97,72,125,73,99,70,137,69],[83,82,81,172,176,187,139,138,194,121,120,198,127,14,141,16,131,130,77,105,10,119,75,134,132,4,110,76,116,114,79,113,57,98,97,72,124,74,102,71,136,69]]
set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
private theorem case35 : Impossible 178250846374673685966526170794963946856071553 :=
  checked (edges := edges35) (neg := neg35) (pos := pos35) (extra := extra35)
    (hints := hints35) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 70000000 in
theorem all : ∀ p ∈ hard, Impossible p := by
  intro p hp
  simp only [hard, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case0
  · exact case1
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case11
  · exact case12
  · exact case13
  · exact case14
  · exact case15
  · exact case16
  · exact case17
  · exact case18
  · exact case19
  · exact case20
  · exact case21
  · exact case22
  · exact case23
  · exact case24
  · exact case25
  · exact case26
  · exact case27
  · exact case28
  · exact case29
  · exact case30
  · exact case31
  · exact case32
  · exact case33
  · exact case34
  · exact case35

end Hard21

end PackedOne
end

section
/- Put the universal row first, then the pair rows, then the singleton.
   Only the remaining supports need to be searched. The level with no
   remaining supports still checks its one terminal, regardless of charge. -/

namespace Pair21.Trial.PackedOne

open Finset SimpleGraph

private def hardLabel (perm : ℕ) (i : Fin 7) : Fin 7 :=
  ⟨((perm >>> (3*i.val)) % 8) % 7, Nat.mod_lt _ (by decide)⟩

def hardCheck (p target perm : ℕ) : Bool :=
  if inj : ∀ i j, hardLabel perm i = hardLabel perm j → i = j then
    let e : Fin 7 ↪ Fin 7 := ⟨hardLabel perm, fun {i j} => inj i j⟩
    decide (target ∈ PackedOne.Hard21.hard ∧
      hist (fun i => (Unit21.rows p i).map e) = hist (Unit21.rows target))
  else false

theorem hard_ok {p target perm : ℕ} (ok : hardCheck p target perm = true) :
    Unit21.Impossible p := by
  unfold hardCheck at ok
  split at ok
  case isFalse => contradiction
  rename_i inj
  obtain ⟨mem, same⟩ := of_decide_eq_true ok
  let τ := Equiv.ofBijective (hardLabel perm)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun {i j} => inj i j, rfl⟩)
  have eq : hist (move τ (Unit21.rows p)) = hist (Unit21.rows target) := same
  obtain ⟨σ, align⟩ := hist_reindex eq
  unfold move at align
  intro G tri apart hall
  apply PackedOne.Hard21.all target mem (G.comap σ)
    (CliqueFree.comap (SimpleGraph.Embedding.comap σ.toEmbedding G).isContained tri)
  · intro i j e
    rw [← align i, ← align j]
    exact (disjoint_map _).mpr (apart _ _ e)
  · intro I free
    have independent : Gᶜ.IsClique (I.map σ.toEmbedding) := by
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact ⟨ne, (free hi hj (fun eq => ne (congrArg σ eq))).2⟩
    have moved : ((I.map σ.toEmbedding).biUnion (Unit21.rows p)).map τ.toEmbedding =
        I.biUnion (Unit21.rows target) := by
      ext a
      simp only [mem_map_equiv, mem_biUnion]
      constructor
      · rintro ⟨v,hv,ha⟩
        refine ⟨σ.symm v,hv,?_⟩
        rw [← align, Equiv.apply_symm_apply]
        exact mem_map_equiv.mpr ha
      · rintro ⟨i,hi,ha⟩
        refine ⟨σ i,by simpa using hi,?_⟩
        rw [← align] at ha
        exact mem_map_equiv.mp ha
    have h := hall _ independent
    rw [card_map, ← card_map τ.toEmbedding, moved] at h
    exact h

-- Odd certificates name a permutation to a residual profile, even
-- certificates give an ordinary local propagation trace.
def audit (p c : ℕ) : Bool :=
  if c % 2 = 1 then hardCheck p (c >>> 22) ((c >>> 1) % (2^21))
  else Unit21.check p (c >>> 1)

def mixed : List ℕ → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | p::ps, c::cs => audit p c && mixed ps cs

theorem mixed_ok {ps cs : List ℕ} (ok : mixed ps cs = true) :
    ∀ p ∈ ps, Unit21.Impossible p := by
  induction ps generalizing cs with
  | nil => simp
  | cons x xs ih =>
    cases cs with
    | nil => simp [mixed] at ok
    | cons y ys =>
      rw [mixed,Bool.and_eq_true] at ok
      intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · have a := ok.1
        rw [audit] at a
        split at a
        · exact hard_ok a
        · exact Unit21.sound a
      exact ih ok.2 p h

def bits : List ℕ := [1,2,4,8,16,32,64]

private def stock : List Offer := [⟨7,0,0⟩,⟨11,0,0⟩,⟨13,0,0⟩,⟨14,0,0⟩,⟨15,1,0⟩,⟨19,0,0⟩,⟨21,0,0⟩,⟨22,0,0⟩,⟨23,1,0⟩,⟨25,0,0⟩,⟨26,0,0⟩,⟨27,1,0⟩,⟨28,0,0⟩,⟨29,1,0⟩,⟨30,1,0⟩,⟨31,2,0⟩,⟨35,0,0⟩,⟨37,0,0⟩,⟨38,0,0⟩,⟨39,1,0⟩,⟨41,0,0⟩,⟨42,0,0⟩,⟨43,1,0⟩,⟨44,0,0⟩,⟨45,1,0⟩,⟨46,1,0⟩,⟨47,2,0⟩,⟨49,0,0⟩,⟨50,0,0⟩,⟨51,1,0⟩,⟨52,0,0⟩,⟨53,1,0⟩,⟨54,1,0⟩,⟨55,2,0⟩,⟨56,0,0⟩,⟨57,1,0⟩,⟨58,1,0⟩,⟨59,2,0⟩,⟨60,1,0⟩,⟨61,2,0⟩,⟨62,2,0⟩,⟨63,3,0⟩,⟨67,0,0⟩,⟨69,0,0⟩,⟨70,0,0⟩,⟨71,1,0⟩,⟨73,0,0⟩,⟨74,0,0⟩,⟨75,1,0⟩,⟨76,0,0⟩,⟨77,1,0⟩,⟨78,1,0⟩,⟨79,2,0⟩,⟨81,0,0⟩,⟨82,0,0⟩,⟨83,1,0⟩,⟨84,0,0⟩,⟨85,1,0⟩,⟨86,1,0⟩,⟨87,2,0⟩,⟨88,0,0⟩,⟨89,1,0⟩,⟨90,1,0⟩,⟨91,2,0⟩,⟨92,1,0⟩,⟨93,2,0⟩,⟨94,2,0⟩,⟨95,3,0⟩,⟨97,0,0⟩,⟨98,0,0⟩,⟨99,1,0⟩,⟨100,0,0⟩,⟨101,1,0⟩,⟨102,1,0⟩,⟨103,2,0⟩,⟨104,0,0⟩,⟨105,1,0⟩,⟨106,1,0⟩,⟨107,2,0⟩,⟨108,1,0⟩,⟨109,2,0⟩,⟨110,2,0⟩,⟨111,3,0⟩,⟨112,0,0⟩,⟨113,1,0⟩,⟨114,1,0⟩,⟨115,2,0⟩,⟨116,1,0⟩,⟨117,2,0⟩,⟨118,2,0⟩,⟨119,3,0⟩,⟨120,1,0⟩,⟨121,2,0⟩,⟨122,2,0⟩,⟨123,3,0⟩,⟨124,2,0⟩,⟨125,3,0⟩,⟨126,3,0⟩]

def offers (b : ℕ) : List Offer :=
  stock.filter fun q => decide (q.fee ≤ b)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
theorem first_ok : ∀ b : Fin 4, first (offers b.val) b.val 0 = true := by decide +kernel

theorem no_cuts (b : ℕ) : ∀ q ∈ offers b, q.bad = 0 := by
  have ok : stock.all (fun q => q.bad == 0) = true := by decide +kernel
  intro q h
  exact beq_iff_eq.mp (List.all_eq_true.mp ok q (List.mem_filter.mp h).1)

theorem safe (D T : Rows) (b : ℕ) : ∀ q ∈ offers b, SafeOffer D T q := by
  intro q h
  exact ⟨[], no_cuts b q h, rfl⟩

def run (s : List ℕ) (a : ℕ) : List ℕ :=
  let xs := 127 :: (s ++ [a])
  explore (19 - s.length) (s.length - 16) (pack xs) (xs.map cost).sum (offers (s.length - 16))

private def Good (s xs : List ℕ) : Prop :=
  ∀ a ∈ xs, ∀ p ∈ run s a, Unit21.Impossible p

private theorem proved {s xs cs : List ℕ} (h : mixed (xs.flatMap (run s)) cs = true) :
    Good s xs := by
  intro a ha p hp
  exact mixed_ok h p (List.mem_flatMap.mpr ⟨a,ha,hp⟩)

private theorem merge {s xs ys : List ℕ} (h : Good s xs) (g : Good s ys) :
    Good s (xs ++ ys) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (h a) (g a)

private theorem push {s : List ℕ} {ss : List (List ℕ)}
    (h : Good s bits) (g : ∀ t ∈ ss, Good t bits) :
    ∀ t ∈ s::ss, Good t bits := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | he
  · exact h
  · exact g t he

def s0 : List ℕ := [6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96]

private def cs0x0 : List ℕ := [15401757461942846156752093322,178563554984126619160439307036104768295567434]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done0x0 : Good s0 [1,2] :=
  proved (cs := cs0x0) (by decide +kernel)

private def cs0x1 : List ℕ := [178653389528991191806391992447161520428695594,3023378]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done0x1 : Good s0 [4,8] :=
  proved (cs := cs0x1) (by decide +kernel)

private def cs0x2 : List ℕ := [2220298,2105094]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done0x2 : Good s0 [16,32] :=
  proved (cs := cs0x2) (by decide +kernel)

private def cs0x3 : List ℕ := [2097406]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done0x3 : Good s0 [64] :=
  proved (cs := cs0x3) (by decide +kernel)

private theorem ready0 : Good s0 bits := (merge done0x0 (merge done0x1 (merge done0x2 done0x3)))

def s1 : List ℕ := [5,6,9,10,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96]

private def cs1x0 : List ℕ := [178563555067203408511398927145878117320556682,178563533716476151300584881810545526312042570]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done1x0 : Good s1 [1,2] :=
  proved (cs := cs1x0) (by decide +kernel)

private def cs1x1 : List ℕ := [178967810519110524297351704866734293032910890,178967778596861822218029477312747190374899738]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done1x1 : Good s1 [4,8] :=
  proved (cs := cs1x1) (by decide +kernel)

private def cs1x2 : List ℕ := [2220298,2105094]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done1x2 : Good s1 [16,32] :=
  proved (cs := cs1x2) (by decide +kernel)

private def cs1x3 : List ℕ := [2097406]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done1x3 : Good s1 [64] :=
  proved (cs := cs1x3) (by decide +kernel)

private theorem ready1 : Good s1 bits := (merge done1x0 (merge done1x1 (merge done1x2 done1x3)))

def s2 : List ℕ := [9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96]

private def cs2x0 : List ℕ := [30803514923885692313504186644,30798641441369124965202329748]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done2x0 : Good s2 [1,2] :=
  proved (cs := cs2x0) (by decide +kernel)

private def cs2x1 : List ℕ := [30796204700110841291051401300]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done2x1 : Good s2 [4,8] :=
  proved (cs := cs2x1) (by decide +kernel)

private def cs2x2 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done2x2 : Good s2 [16,32] :=
  proved (cs := cs2x2) (by decide +kernel)

private def cs2x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done2x3 : Good s2 [64] :=
  proved (cs := cs2x3) (by decide +kernel)

private theorem ready2 : Good s2 bits := (merge done2x0 (merge done2x1 (merge done2x2 done2x3)))

def s3 : List ℕ := [6,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96]

private def cs3x0 : List ℕ := [746856083828856110024091973343097227341119892388433,746856083828856110024091973343097227341119892386641,746856083828856110024091973343097227341119892386529,1835010,747638237952679339744144584270000462154208339718881,182857071611908158307654660484217351176716452]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done3x0 : Good s3 [1,2] :=
  proved (cs := cs3x0) (by decide +kernel)

private def cs3x1 : List ℕ := [185824333851453037281354258866786930954338404,187307943038966398526097521230947590162612324]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done3x1 : Good s3 [4,8] :=
  proved (cs := cs3x1) (by decide +kernel)

private def cs3x2 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done3x2 : Good s3 [16,32] :=
  proved (cs := cs3x2) (by decide +kernel)

private def cs3x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done3x3 : Good s3 [64] :=
  proved (cs := cs3x3) (by decide +kernel)

private theorem ready3 : Good s3 bits := (merge done3x0 (merge done3x1 (merge done3x2 done3x3)))

def s4 : List ℕ := [6,9,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96]

private def cs4x0 : List ℕ := [30798679220607232697293734164,30798679239053976771007480084,424119564019583600865272124230813841644526315249932,30798679220607232697293734164,30798679220607232697293734164,51229497256036068930319614100,51229497237589324856605868180,51229497237589324856605868180,427231008591192264283246135033507992250103539699852,51229497237589324856605868180]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done4x0 : Good s4 [1,2] :=
  proved (cs := cs4x0) (by decide +kernel)

private def cs4x1 : List ℕ := [185824333851453037281354258866786930954338404,193242470176523556898768299124034705761239140]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done4x1 : Good s4 [4,8] :=
  proved (cs := cs4x1) (by decide +kernel)

private def cs4x2 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done4x2 : Good s4 [16,32] :=
  proved (cs := cs4x2) (by decide +kernel)

private def cs4x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done4x3 : Good s4 [64] :=
  proved (cs := cs4x3) (by decide +kernel)

private theorem ready4 : Good s4 bits := (merge done4x0 (merge done4x1 (merge done4x2 done4x3)))

def s5 : List ℕ := [6,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80,96]

private def cs5x0 : List ℕ := [30798679220319002321141956884,30798679238765746394855702804,30798679238765746394855702804,1441794,30798679220319002321141956884,30798679220319011117234979094,30798679220319011117234979094,1097730,30798679220319002321141956884,598278,30798679220319002321141956884,30798679220319002321141956884,30798679220319002321141956884,30798679220319002321141956884,30798679220319002321141956884,30798679220319002321141956884,91180729421388542072720079450240450724,91159317852012737105945690894229340308,191085111207117919790680624532057489701634196,576965153271087252,178720595421156936060886590923089355630215316]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done5x0 : Good s5 [1,2] :=
  proved (cs := cs5x0) (by decide +kernel)

private def cs5x1 : List ℕ := [97247928300586488156072496459375837284,97226516731210683189802511061630337108,203629280381291395306566650693811016988377172,1153707380551204948,178900264510888616654143533931457956827643988,4613668163023274276,179664347422779350936376681980461878377316452,179664347422779350936376681980461878377316452,1097730,179663836999228969528681486918550730724999268]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done5x1 : Good s5 [4,8] :=
  proved (cs := cs5x1) (by decide +kernel)

private def cs5x2 : List ℕ := [4613667441468309780,179664328792813775831731503250764458432151636,179664328792813775831731503250764458432151636,1441794,179663818369263394424036308188853310779834452]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done5x2 : Good s5 [16,32] :=
  proved (cs := cs5x2) (by decide +kernel)

private def cs5x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done5x3 : Good s5 [64] :=
  proved (cs := cs5x3) (by decide +kernel)

private theorem ready5 : Good s5 bits := (merge done5x0 (merge done5x1 (merge done5x2 done5x3)))

def s6 : List ℕ := [5,6,9,10,17,18,20,24,33,34,36,40,65,66,68,72,80,96]

private def cs6x0 : List ℕ := [180635707656029045066972427260579020808651044,573442,172034,72561342170792228,179243239976823551818492731430543678419042580,527362,133634,4972002326872356,179242559412089709941565804681328814882558220,180629582573424468174630086517643187295621388,72455789054267660,179241198282622026187711951182898675459297548,36284588099637516,179238476023686658680004240727133970004709644,85137868582004963246369817918009573652,85137868582004963246369817918009573652,180635685059149947592047423992496207666741412,1130498,335874,72560173939556516,179243233330673392073802466352175264550650004,1053698,266754,4970898520146084,179242552765939550196875539602960401014196364,180629559976545370699705083249561404945991820,72454620823160972,179241191636471866443021686104530467749365900,36284244502251660,179238469377536498935313977378148019205048460,85137858401184852345810484805542903956,85137858401184852345810484805542903956]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done6x0 : Good s6 [1,2] :=
  proved (cs := cs6x0) (by decide +kernel)

private def cs6x1 : List ℕ := [187324297860231606738234347022004387488202948,290000761680036036,335874,172034,181750450093199995860334638630483332601757780,19749438604443844,266754,133634,181749769528466153983407711881268469065319500,289472996098180172,144793689837798476,85336473936846324087700890601570451540,187293672447208722276522643307333363181814860,181740241622192367706430737392259314168628300,181729352586450897675599907098415538418746444,85336473936846324087700890601570451540,187324265626444944586839752183792657630363812,289999095232331940,1130498,573442,181750433810141825780760639238753851357012020,19747788262867108,1053698,527362,181749753245407983903833712489538987820581420,289471329650868780,144792848024207916,85336458715131969531380797608759926836,187293640213422060125128048469123265411940908,181740225339134197626856738000530640377741868,181729336303392727596025909436069121538130476,85336458715131969531380797608759926836]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done6x1 : Good s6 [4,8] :=
  proved (cs := cs6x1) (by decide +kernel)

private def cs6x2 : List ℕ := [4613667510187753620,1154760592431546516,4613245297722662964,2306838170324443188,101040886419299810725430217323560583252,345694433684171735135175836945874392272896148,1053698,527362,256496874811039454005941553411002956173557844,266754,133634,256494152552104086498233846414143502027857972,345669933353753427565806473974139201479778356,256488708034233351482818432420424559242518580,256477818998491881451987604288308604630474804,101040886419299810725430217323560583252,4613667349126449292,1154760447476369548,4613245136661381676,2306838073687671340,101040885082324214119463053982659773516,345694430568792728696813454709706150375327884,1130498,573442,256496872941811247957807001172860936753513548,335874,172034,256494150682875880450099294176001482607821356,345669930238374421127444091737971056218997292,256488706165005145434683880182282572034736684,256477817129263675403853052185274606243807788,101040885082324214119463053982659773516]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done6x2 : Good s6 [16,32] :=
  proved (cs := cs6x2) (by decide +kernel)

private def cs6x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done6x3 : Good s6 [64] :=
  proved (cs := cs6x3) (by decide +kernel)

private theorem ready6 : Good s6 bits := (merge done6x0 (merge done6x1 (merge done6x2 done6x3)))

def s7 : List ℕ := [10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96]

private def cs7x0 : List ℕ := [902,746901755755022700740285838494119611185484140278609,746901755755022700740285838494119611185484140278497,747592922838435925517920983690470440683628187513569,747638594764602516234114848841492824527992435405537,61597282882738249930404659496]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done7x0 : Good s7 [1,2] :=
  proved (cs := cs7x0) (by decide +kernel)

private def cs7x1 : List ℕ := [61592409400221682582102802600,902]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done7x1 : Good s7 [4,8] :=
  proved (cs := cs7x1) (by decide +kernel)

private def cs7x2 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done7x2 : Good s7 [16,32] :=
  proved (cs := cs7x2) (by decide +kernel)

private def cs7x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done7x3 : Good s7 [64] :=
  proved (cs := cs7x3) (by decide +kernel)

private theorem ready7 : Good s7 bits := (merge done7x0 (merge done7x1 (merge done7x2 done7x3)))

def s8 : List ℕ := [9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80,96]

private def cs8x0 : List ℕ := [1835014,229382,61597358440638004642283913768,61597358440638004642283913768,61597358440638004642283913768,61597358477531492789711405608,61597358477531492789711405608,61597358440638013438376935978,61597358440638013438376935978,61597358440638004642283913768,61597358440638004642283913768,61597358440638004642283913768,1835014,229382,61592447179171559938042429736,61592447179171559938042429736,61592447179171559938042429736,61592447216065048085469921576,61592447179171568734135451946,61592447179171559938042429736,61592447179171568734135451946,61592447179171559938042429736,61592447216065048085469921576,61592447179171559938042429736]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done8x0 : Good s8 [1,2] :=
  proved (cs := cs8x0) (by decide +kernel)

private def cs8x1 : List ℕ := [1835014,229382,61589991548438337585921687720,61589991548438337585921687720,61589991548438337585921687720,61589991548438337585921687720,61589991548438346382014709930,61589991548438346382014709930,61589991548438337585921687720,61589991585331825733349179560,61589991585331825733349179560,61589991548438337585921687720,902,229382,229382,229382,229382]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done8x1 : Good s8 [4,8] :=
  proved (cs := cs8x1) (by decide +kernel)

private def cs8x2 : List ℕ := [902,1835014,1835014,1835014,1835014]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done8x2 : Good s8 [16,32] :=
  proved (cs := cs8x2) (by decide +kernel)

private def cs8x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done8x3 : Good s8 [64] :=
  proved (cs := cs8x3) (by decide +kernel)

private theorem ready8 : Good s8 bits := (merge done8x0 (merge done8x1 (merge done8x2 done8x3)))

def s9 : List ℕ := [6,10,12,18,20,24,33,34,36,40,48,65,66,68,72,80,96]

private def cs9x0 : List ℕ := [746907487134013888285042781753027704230731099828961,746907487134013888285042781753027704230731099829857,746907487134013888285042781753027704230731099830081]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done9x0 : Good s9 [1,2] :=
  proved (cs := cs9x0) (by decide +kernel)

private def cs9x1 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done9x1 : Good s9 [4,8] :=
  proved (cs := cs9x1) (by decide +kernel)

private def cs9x2 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done9x2 : Good s9 [16,32] :=
  proved (cs := cs9x2) (by decide +kernel)

private def cs9x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done9x3 : Good s9 [64] :=
  proved (cs := cs9x3) (by decide +kernel)

private theorem ready9 : Good s9 bits := (merge done9x0 (merge done9x1 (merge done9x2 done9x3)))

def s10 : List ℕ := [6,10,12,17,20,24,33,34,36,40,48,65,66,68,72,80,96]

private def cs10x0 : List ℕ := [1835014,3561859987768569564036144091928564443927883862929064472,746907487133989878778532999905725258657513715479265,747227193578997744978248183896011590641040621205089,747272865505164335694442049047033974485404869097057,3561859622393154785460718987100133922158184254893212184,746907487133989878778532999905725258657513715480161,747227193578997744978248183896011590641040621204193,747272865505164335694442049047033974485404869096161,746856086616449259840419866035062011422165080634081,1835012,747638237974457411227084645931656437029841505252065,122875333755457879020591907144,122875333718564408465350459724,5193245620874115988058433651016]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done10x0 : Good s10 [1,2] :=
  proved (cs := cs10x0) (by decide +kernel)

private def cs10x1 : List ℕ := [226603800617209424318245744227753513579511976,273992884164086998489154552659617799523565672]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done10x1 : Good s10 [4,8] :=
  proved (cs := cs10x1) (by decide +kernel)

private def cs10x2 : List ℕ := [1835014]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done10x2 : Good s10 [16,32] :=
  proved (cs := cs10x2) (by decide +kernel)

private def cs10x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done10x3 : Good s10 [64] :=
  proved (cs := cs10x3) (by decide +kernel)

private theorem ready10 : Good s10 bits := (merge done10x0 (merge done10x1 (merge done10x2 done10x3)))

def s11 : List ℕ := [6,10,12,17,18,20,24,33,34,36,40,65,66,68,72,80,96]

private def cs11x0 : List ℕ := [746907487134013888285042742160706822495349569704673,746907487134013888285042742160706822495349569647329,139786,746907487134013888285042897809906097878855813067489,746907487134013888285042936495532325546989403665121,746907487134013888285042742160706822495349569705569,746907487134013888285042742160706822495349569648225,139786,746907487134013888285042897809906097878855813068385,746907487134013888285042936495532325546989403666017,746907487134013888285042742160706822495349569705793,746907487134013888285042742160706822495349569648449,139786,746907487134013888285042897809906097878855813068609,746907487134013888285042936495532325546989403666241,139786,139786,746856083828854708103940169246702025958080199162449,746856083828854708103940169246702025958080199160657,265218,747272862543346614014593663368885893250263552841537,746856083828854708103940169246702025958080199162561,746856083828854708103940169246702025958080199160545,529410,747272862543346614014593663368885893250263552841313,1146884,747272862543346614014593663368885893250263552783073,746856083828854708103940169246702025958080199161665,746856083828854708103940169246702025958080199161441,1054722,747272862543346614014593663368885893250263552840417,606212,747272862543346614014593663368885893250263552783969,311300,747272862543346614014593663368885893250263552784193,182852988223667366400293602701159693379703064,96497006628563375778235623429023731992,97164216774890087945197357043478958360]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done11x0 : Good s11 [1,2] :=
  proved (cs := cs11x0) (by decide +kernel)

private def cs11x1 : List ℕ := [185814805945341510358577787090010295878289560,107213907344576539920428434386866669720,109215537783549422869854710319737211032,187295692873919504095613342457312566025651288,129190303798325197855873413491449660504,130524724090971368638337955809864975448]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done11x1 : Good s11 [4,8] :=
  proved (cs := cs11x1) (by decide +kernel)

private def cs11x2 : List ℕ := [4615646665485976104,2309521047424205352,1156035974388646440,4615646472212324888,2309520886362808856,1156035877751759384]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done11x2 : Good s11 [16,32] :=
  proved (cs := cs11x2) (by decide +kernel)

private def cs11x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done11x3 : Good s11 [64] :=
  proved (cs := cs11x3) (by decide +kernel)

private theorem ready11 : Good s11 bits := (merge done11x0 (merge done11x1 (merge done11x2 done11x3)))

def s12 : List ℕ := [6,9,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96]

private def cs12x0 : List ℕ := [249712873285936266646248166205435745668170178,61592522774829493925804507688,61592522774829493925804507688,454,61592522737936005778377015848,102449323105515218628218323240,285412554367462228473091919264983100162572994,710,102449323087068474554504577320,102449323068621730480790831400]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done12x0 : Good s12 [1,2] :=
  proved (cs := cs12x0) (by decide +kernel)

private def cs12x1 : List ℕ := [184153365698044071996899262632,838,285412554367462228473091919264983100162572994,184153365679597327923185516712,184153365661150583849471770792,902,347556671830233736642474049640,347556671830233736642474049640,249712873285936266646248166205435745668170178,347556671811786992568760303720]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done12x1 : Good s12 [4,8] :=
  proved (cs := cs12x1) (by decide +kernel)

private def cs12x2 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done12x2 : Good s12 [16,32] :=
  proved (cs := cs12x2) (by decide +kernel)

private def cs12x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done12x3 : Good s12 [64] :=
  proved (cs := cs12x3) (by decide +kernel)

private theorem ready12 : Good s12 bits := (merge done12x0 (merge done12x1 (merge done12x2 done12x3)))

def s13 : List ℕ := [6,9,12,17,18,24,33,34,36,40,48,65,66,68,72,80,96]

private def cs13x0 : List ℕ := [61592522737359545026073461288,61592522737359545026073461288,695147023467880568839290880552,695147023467880568839290880552,61592522737359545026073461288,61592522774253033173500953128,427326589585604981125956687703971318871967041339928,392250500112816473130575998245842035332120729109016,61592522737359553822166483498,61592522737359545026073461288,61592522737359545026073461288,61592522737359545026073461288,102449323105226988252066545960,450747029231370440379714555081147718631438,688130,102449323105226988252066545960,102449323105226988252066545960,102449323068333500104639054120,102449323068333508900732076330,688134,1122570,102449323068333500104639054120,102449323105226988252066545960,102449323068333500104639054120]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done13x0 : Good s13 [1,2] :=
  proved (cs := cs13x0) (by decide +kernel)

private def cs13x1 : List ℕ := [899919753570752742830168891111283841302542,204579376347122041260817514696,688130,204579376347122041260817514696,204579376347122041260817514696,229382,204579376310228553113390022856,204579376328675297187103768776,204579376310228553113390022856,204579376310228570705576067276,1314956,204579376310228553113390022856,902,180293870175590740068625951173280034044543080,579426478777958600,180293870175590740068625951173280034044543080,91244489394438820420969685116390736072]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done13x1 : Good s13 [4,8] :=
  proved (cs := cs13x1) (by decide +kernel)

private def cs13x2 : List ℕ := [902,2309512423129809192,180743026907648311022449709061686572619956328,180743026907648311022449709061686572619956328,107366571140185823984513885437530538280]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done13x2 : Good s13 [16,32] :=
  proved (cs := cs13x2) (by decide +kernel)

private def cs13x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done13x3 : Good s13 [64] :=
  proved (cs := cs13x3) (by decide +kernel)

private theorem ready13 : Good s13 bits := (merge done13x0 (merge done13x1 (merge done13x2 done13x3)))

def s14 : List ℕ := [6,9,12,17,18,20,24,33,34,36,40,65,66,68,72,80,96]

private def cs14x0 : List ℕ := [338892281575331762389261492760,338892281575331762389261492760,338892281575331762389261492760,72560380106252824,338930967201559430522852090392,1146882,1054722,338892281612225268128866640408,338892281612225268128866640408,338892281612225268128866640408,338892281612225268128866640408,338892281593778506462975238680,1838913160339421483826371982024899039339034,139786,338892281575331762389261492760,338892281575331762389261492760,338892281575331762389261492760,1054722,3367938482695677477143903369944900120,265218,338892281612225250536688984600,338892281612225250536688984600,1146884,664074,1146884,1146884,338892281575331762389261492760,1054722,876375347728089651315680436230947368,1664688588475861376451867050851036943098394,1054722,338892281575331762389261492760,1054722,311300,1838913160339421483826371982024899039339034,671746,533506,676854294695522518279441617176,676854294695522518279441617176,676854294695522518279441617176,676854294658629012539836469528,676854294658629012539836469528,676854294658629012539836469528,144900445553299736,676892980284856680673427067160,676854294677075756613550215448,3673734956583060564908416355059112435781914,676854294658629012539836469528,69898,676854294658629012539836469528,676854294695522518279441617176,676854294658629012539836469528,6735142995459895552634366579642994968,533506,265218,676854294695522500687263961368,1751286558858059763678563228243263784,533506,3063948955080902396061078042576168048136474,676854294658629012539836469528,533506,533506,671748,671748,1118474,671748,4370633244200748732358971189134101879722264,676854294658629012539836469528,311300,3673734956583060564908416355059112435781914]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done14x0 : Good s14 [1,2] :=
  proved (cs := cs14x0) (by decide +kernel)

private def cs14x1 : List ℕ := [212998,13318,185814805945341510358577787090010295878289560,289578583582574744,88612003760713729904719040844061999496,378046540831427514219676597094848187880870563023000,533506,19503150155432136,180264086080827649531422914754134536873838744,671748,289798485908390088,180265617351478793754508499939867979830821032,229382,14342,578933863208715352,193219330975735192437453292362961864773076056,92153141027767630690421346279159759432,381940072537108229742395642567470643404395035755608,38923830479290568,1054722,182120666674738208004399144170324901484299352,579435240511242440,1146884,182122197945389352227484729356058344441266280]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done14x1 : Good s14 [4,8] :=
  proved (cs := cs14x1) (by decide +kernel)

private def cs14x2 : List ℕ := [2309512388770070824,14342,533506,4615646665485976104,4615646665485976104,13318,2309521184863093032,1054722,2309521184863093032,2308958234909638824,4613676340648886376,15366,2309512098859716888,229382,671746,4615646472212324888,4615646472212324888,212998,2309520894952739096,1146882,2309520894952739096,2308957944999315608,4613676147375342680,245766]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done14x2 : Good s14 [16,32] :=
  proved (cs := cs14x2) (by decide +kernel)

private def cs14x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done14x3 : Good s14 [64] :=
  proved (cs := cs14x3) (by decide +kernel)

private theorem ready14 : Good s14 bits := (merge done14x0 (merge done14x1 (merge done14x2 done14x3)))

def s15 : List ℕ := [6,9,10,12,17,18,20,33,34,36,48,65,66,68,72,80,96]

private def cs15x0 : List ℕ := [5005133713244744,381503290625671124260258236701759265736051653708897451873811874966351605066958872516799551563909596116149331734284154773951790511252578840,55879309236910892877208462551344545309440001299923544576876829894700052083350315841769436432558219731634253330682465944656351500877963800,19458,5005133713244748,746860387960154602645144233773368123409963537822545,381502891361235170862918496527442007814058227951538921897749942145058364688438717259001960812331796208885044630665822778735195929872179736,55878948789850657171276760683414173719140317305850287383743786473811200444840098204872190060294683392631105151658269697231969069150773784,37890,5005133713244748,746860387960154602645144233773368123409963537822433,598538,598538,74250,1441796,598538,5005133713244744,461299227156244661386664832032682655828874787555791972401827843630088057424866031656829144812688038250422808,482245320130342776656381138943185192795771514761068219862480723841243710894527076919222622259786976352805400,598538,1054722,598540,598540,598540,482245602012279933067042892449308345029400892903615115423862978544187011255202136820561155824996824259764762,598538,10437097407856267072767726171222258268094221892053451142191031454535750899327902728,746859317524385104329014591267856807471589226140497,746859317524385104329014591267856807471589226083041,461299508081259625704758868625836034226803414608232256805279302956837131553260583935270667241119103080997402,598538,10437097351317113819964008726286744432655466838745986675019383993717137409476469768,746859317524385104329014591267856807471589226140385,746859317524385104329014591267856807471589226083153,598538,377658396361247088719501004898771072975367506497816,377658396361247088719501004898771072975367506497816,74754,5005056403571016,180070837597888455320059933491042147150860568,91183413354699246579760434035768197416,91182683187953911798409732984919822616,598534,577387365744513304,180079004374694557843183057940666979488633112,577466530581741864,180080535645345702066268643126400422445613352]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done15x0 : Good s15 [1,2] :=
  proved (cs := cs15x0) (by decide +kernel)

private def cs15x1 : List ℕ := [380969611008324915643199701616579135148867645868184,380969611008324915643199701616579135148867645868184,74754,5005017748734152,181638858744660139759529157911680690956535960,97253208382326460077431519451333804200,97252478215581125296080818400485443736,598534,1154411068001355928,181657914557207712313483110925766801615751320,1154490232838570152,181659445827858856536568696111500244572717224,4615647283961659978,4615647283961659978,74754,4615647283961659976,4615647283961659976,917580,917580,74754,19458,917580,917580,917580,74754,37890,917580,74754,74754,541389669547711632382592129368819611254108667313093345999037526143769812688830472,7448282156278376439786473994107341864727197714271987567147736193404887517991857735478937385712737499266542087078951282898118959599938830536,309771820600434408043406080327648819244020075378397387314579060187318065354626338621444638813867339535220938,746859317524385104329014591267856807471589226357161,541389613008578599529233370107763910739603082231580917345738474716276062244175880,6703998947697782261857944641755951928889940767577318386496922216123733591312949004657092821026686545418121703743801916104845355777234436296,309771820600434408043157418710370270145940939127452883547868415428832985959143181935284686517346316331385032,746859317524385104329014591267856807471589226357049,1097732,746860387960154602645144233773368123409963538039097,7448282156278487497145090658430454871160297999772674266176114052141436813193947237171509390853492994126257181355376225565165321553107353800,6703998947697874809640609129730301918353052881231240732626211715616676520510543610982220307976543214278590504881442392038764479834967113928,1054722,746860387960154602645144233773368123409963538096441,295721618036970132236880482618010193931973315815781896519890347722583258998033803430554412212455524834345160,746859317524385104329014591267856807471589226299705,295721618036970132236911565319359411902391658527152371526914090184582320369662258235804438210644439703093452,746859317524385104329014591267856807471589226299817]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done15x1 : Good s15 [4,8] :=
  proved (cs := cs15x1) (by decide +kernel)

private def cs15x2 : List ℕ := [4615646562406695464,917574,38922868406370472,179703121003574219508431177833088587921375400,128193368540415076648137977245638591544,85678822075497980077744128010519330984,39485818359808296,179703121003574219508431177833088587921375400,128198560837273611475685442983303316536,85684014372356514905372658506848567592,1441796,179702100156473456693040787709266292616741032,4615646472212324888,917574,291194816283281560,188241486154354407433654173230494507843192984,132264777482717991962583907917478495288,89750231849696601791965603324376385688,291757766236705048,188241486154354407433654173230494507843192984,132269969779576526790131373625078449208,89755424146555136619594133820705607960,1441796,188239104177785960864409929608242485465712792]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done15x2 : Good s15 [16,32] :=
  proved (cs := cs15x2) (by decide +kernel)

private def cs15x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done15x3 : Good s15 [64] :=
  proved (cs := cs15x3) (by decide +kernel)

private theorem ready15 : Good s15 bits := (merge done15x0 (merge done15x1 (merge done15x2 done15x3)))

def s16 : List ℕ := [6,9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]

private def cs16x0 : List ℕ := [30682622378529503659983700248,30682622378529503659983700248,30682622378529503659983700248,30682622378529503659983700248,30682622378529503659983700248,18946,16466,7457231375493523253322554429718889298224734697314667638022224917878712325921233701282775484747902431575555957565565803425867197645080,30682622415422991807411192088,746860387960154591608973158246810325325182613555025,37378,32914,7812133268298090741598508214259726246748955944744640572954539195729558477579086850508740329749990520237959645795810235253333965209880,30682622415422991807411192088,746860387960154591608973158246810325325182613554913,73994,73994,8458,1441796,73994,30682622378529503659983700248,134146,131170,5904535606402758236576925472127086117112364772568507622941587091041330232637430789929719937956693142125927720465264300966242628469020,30682622378529521252169744668,746860387960154591608973158246810325325182613533521,267266,262306,5948898345389328059925845919200473455087790687696625313851725927910554645725091425104551935167723737043364685466208316919471203746076,30682622378529521252169744668,746860387960154591608973158246810325325182613533409,598282,598282,8458,1097732,598282,30682622378529503659983700248,1054722,1048770,598284,598284,598284,5715999770713337585992985223590511008847092874048949695614652703230952099460197406135964169169597030105077743574873327308809720365336,5683767470149625731950533486644394481173170033506885512862267431421672427916058144572958750875752723820405062941609641049710005387546,8458,746856819840922827036329319150927028694590679699281,746857176652846003526299583722419391068374775385937,746857176652846003526299583722419391068374775837409,5710454238296754330385454555878961857915554877183789825748026045886883504106402586904917252800645979823362908892508965537731127083288,5683593987826992212694959935162101660881253714135689390719075069460479792652501722096763164268528546294098943475048262208433378361626,8458,746856819840922827036329319150927028694590679699169,746857176652846003526299583722419391068374775385825,746857176652846003526299583722419391068374775837521,8458,131170,16466,30682622415423009399588847896,746860387960154591608973158246810325325182614458193,262306,32914,30682622415423009399588847896,746860387960154591608973158246810325325182614458081,598282,73994,1054724,598282,30682622378529503659983700248,1048770,32914,16466,598284,267268,73994,16466,267268,16466,134148,73994,32914,134148,32914,73994,1048770,262306,131170,73996,37380,598282,131170,37380,131170,18948,598282,262306,18948,262306,598282,146002777228343692837482416007788005761036,140558259357608677421478126478521008726028,1048770,30721308004757171793574297880,1048770,746860387960154591608973158246810325325182613081825,746860387960154591608973158246810325325182613081937]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done16x0 : Good s16 [1] :=
  proved (cs := cs16x0) (by decide +kernel)

private def cs16x1 : List ℕ := [74242,65810,178720595421319195415087093635322940435234968,81427645031547032,85863979697603079083817084793924092072,533506,524578,178720595421319195415087093635322940435234968,585901172041449640,90494866113474479672206020948894187672,91200207189851466842664827605117567176,91139846738870999474946429170445484184,598278,81427645031547032,85799725023971447591252306621831872664,576973949372498072,85137691110996186963417561835077927064,524578,65810,576965153279475864,91117292699391738813971731241860333768,533508,598278,16466,533508,65810,65810,74244,598278,131170,74244,524578,524578,592243966859055624,91137412849718561274495555500291162264,74242,65810,178900264511050876008344036643691541632663640,162773913300910168,86614266593661361675554273561938100328,533506,524578,178900264511050876008344036643691541632663640,1171650598576193640,95897450994779967819610937586155012184,97267406069049412926017244575598379208,97207045618068945558884313856127025240,598278,162773913300910168,86464339021862677712337598975911673944,1153716176652615768,85140284684510002658447471710824317016,524578,65810,1153707380559593560,97101414828853127655267660271073624264,533508,598278,32914,533508,65810,65810,74244,598278,262306,74244,524578,524578,1177711918417201672,97202015580487239944619174937808093272]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done16x1 : Good s16 [2,4] :=
  proved (cs := cs16x1) (by decide +kernel)

private def cs16x2 : List ℕ := [74242,65810,4613676959124685096,4613676959124685096,4613676959124685096,4674748232977884168,4613668163031662888,268687525830690044873707758823152859965031466,4630554198470164584,128120196261734983860830192004753522856,4674748232977884168,4613668163031662888,268507856740955789363771281744882503581697066,4630554198470164584,128034523363569159204373970863763095656,1097732,85338243577157987205529393821990912104,4613668163031662888,65810,16466,4674757029070906376,4613668163031662888,65810,32914,4674757029070906376,65810,65810,74244,74244,1048770,74244,37380,4613668163031662888,18948,4613668163031662888,533506,524578,4613676237569720600,4613676237569720600,4613676237569720600,4674747511422919176,4613667441476698392,268687511873787205672248836875834097328521754,4630553716359970904,128120189606565096698879640996853874840,4674747511422919176,4613667441476698392,268507842784052950163370169889726781991223834,4630553716359970904,128034516708399272042927823014129057880,1441796,85338239130476303557967117231287451736,4613667441476698392,524578,131170,4674756307515941384,4613667441476698392,524578,262306,4674756307515941384,524578,524578,533508,533508,1048770,533508,267268,4613667441476698392,134148,4613667441476698392]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done16x2 : Good s16 [8,16] :=
  proved (cs := cs16x2) (by decide +kernel)

private def cs16x3 : List ℕ := [5116108980803936776,524578,65810,5116108980803936776,5116108980803936776,5116100184710914568,8646931088662864904,65810,16466,8646931088662864904,5116100184710914568,8646931088662864904,65810,32914,8646931088662864904,65810,65810,5116108980803936776,524578,131170,5116108980803936776,5116108980803936776,524578,262306,5116108980803936776,524578,524578,342874510635819664714820086580177193459000844,330330341461646189196478429766266343701620236,1048770,105673874223609639610688483550048569864,5980798457844091400,157513781290839285467375960238583728648,5980798457844091400,163495307271871406896028559961403462152,5116108968321679640,533506,74242,5116108968321679640,5116108968321679640,5116100172228657432,8646931076180607272,74242,18946,8646931076180607272,5116100172228657432,8646931076180607272,74242,37378,8646931076180607272,74242,74242,5116108968321679640,533506,134146,5116108968321679640,5116108968321679640,533506,267266,5116108968321679640,533506,533506,342874510394377688100269373580573628491104572,330330341220204212581946015936783902769676604,1054722,105673874127669259117279246228010319960,5980798447442215000,157513781175710779467556961029426528344,5980798447442215000,163495307156742900896200835027968229528]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done16x3 : Good s16 [32,64] :=
  proved (cs := cs16x3) (by decide +kernel)

private theorem ready16 : Good s16 bits := (merge done16x0 (merge done16x1 (merge done16x2 done16x3)))

def s17 : List ℕ := [12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96]

private def cs17x0 : List ℕ := [747592925626029075334248876382435224764673375761121,747592925626029075334248876382435224764673375761037]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done17x0 : Good s17 [1,2] :=
  proved (cs := cs17x0) (by decide +kernel)

private def cs17x1 : List ℕ := [1670,1804]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done17x1 : Good s17 [4,8] :=
  proved (cs := cs17x1) (by decide +kernel)

private def cs17x2 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done17x2 : Good s17 [16,32] :=
  proved (cs := cs17x2) (by decide +kernel)

private def cs17x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done17x3 : Good s17 [64] :=
  proved (cs := cs17x3) (by decide +kernel)

private theorem ready17 : Good s17 bits := (merge done17x0 (merge done17x1 (merge done17x2 done17x3)))

def s18 : List ℕ := [10,12,18,20,24,33,34,36,40,48,65,66,68,72,80,96]

private def cs18x0 : List ℕ := [1804,746907489921607038101370674444992488311776288077409,746907489921607038101370674444992488311776288077633]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done18x0 : Good s18 [1,2] :=
  proved (cs := cs18x0) (by decide +kernel)

private def cs18x1 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done18x1 : Good s18 [4,8] :=
  proved (cs := cs18x1) (by decide +kernel)

private def cs18x2 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done18x2 : Good s18 [16,32] :=
  proved (cs := cs18x2) (by decide +kernel)

private def cs18x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done18x3 : Good s18 [64] :=
  proved (cs := cs18x3) (by decide +kernel)

private theorem ready18 : Good s18 bits := (merge done18x0 (merge done18x1 (merge done18x2 done18x3)))

def s19 : List ℕ := [10,12,17,20,24,33,34,36,40,48,65,66,68,72,80,96]

private def cs19x0 : List ℕ := [1804,747227550390920921468218448467503953014824716890849,7123719975537139128072288183857128869409014856051360816,1804,14235457094867904627427908811463769318236953562593641008,747227550390920921468218448467503953014824716897933]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done19x0 : Good s19 [1,2] :=
  proved (cs := cs19x0) (by decide +kernel)

private def cs19x1 : List ℕ := [123179983097164905547995152720,393230]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done19x1 : Good s19 [4,8] :=
  proved (cs := cs19x1) (by decide +kernel)

private def cs19x2 : List ℕ := [1572878]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done19x2 : Good s19 [16,32] :=
  proved (cs := cs19x2) (by decide +kernel)

private def cs19x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done19x3 : Good s19 [64] :=
  proved (cs := cs19x3) (by decide +kernel)

private theorem ready19 : Good s19 bits := (merge done19x0 (merge done19x1 (merge done19x2 done19x3)))

def s20 : List ℕ := [10,12,17,18,20,33,34,36,40,48,65,66,68,72,80,96]

private def cs20x0 : List ℕ := [8149527972620284860936976443032485443290958076728780507520435551955802918175999254365232,16234915902063769253119738434303745419163525696536198235498682361431967886483624321647664,747592566048290830895484497850289310246469915802193,746907490096514853923912008736837974681460300528209,817669558559189589944920179588,981072732481411757691319616388,123184894358343119876084859472,123184894432130096170939843152,1420]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done20x0 : Good s20 [1,2] :=
  proved (cs := cs20x0) (by decide +kernel)

private def cs20x1 : List ℕ := [123179983096876675171843375440,1676,123179983133770163319270867280,458766,458762,458762]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done20x1 : Good s20 [4,8] :=
  proved (cs := cs20x1) (by decide +kernel)

private def cs20x2 : List ℕ := [1572878]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done20x2 : Good s20 [16,32] :=
  proved (cs := cs20x2) (by decide +kernel)

private def cs20x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done20x3 : Good s20 [64] :=
  proved (cs := cs20x3) (by decide +kernel)

private theorem ready20 : Good s20 bits := (merge done20x0 (merge done20x1 (merge done20x2 done20x3)))

def s21 : List ℕ := [10,12,17,18,20,24,33,34,36,40,65,66,68,72,80,96]

private def cs21x0 : List ℕ := [1804,11899012416657427901590942984054981139645488,5953598901814791067999002247467794991957040,279570,530434,1058818,458764,28682,28682,28682,12485586947656167576579530510495916269357752140848,12485592174215206768737674296167537812158994727986,24954023139560650710480365200500026582294033613872,24954033592859504264165649452836891337604378674226,173285015242230732588994889811148765187904871339964716946132600626622842327405991834044013321089137959828400915506,346513442719841691826555461390017517526146662233998064867319999924328206440933517071132789660514460784870201246770,677783354224807881076377657904,458764,28682,677783354298594892555587953200,22538,360460]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done21x0 : Good s21 [1,2] :=
  proved (cs := cs21x0) (by decide +kernel)

private def cs21x1 : List ℕ := [677777914056295757699392475440,458764,28682,425996,26634,677777914130082769178602770736,28686,28682,28682]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done21x1 : Good s21 [4,8] :=
  proved (cs := cs21x1) (by decide +kernel)

private def cs21x2 : List ℕ := [28686,28682,28682,458766,458762,458762]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done21x2 : Good s21 [16,32] :=
  proved (cs := cs21x2) (by decide +kernel)

private def cs21x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done21x3 : Good s21 [64] :=
  proved (cs := cs21x3) (by decide +kernel)

private theorem ready21 : Good s21 bits := (merge done21x0 (merge done21x1 (merge done21x2 done21x3)))

def s22 : List ℕ := [9,10,12,17,18,20,33,34,36,48,65,66,68,72,80,96]

private def cs22x0 : List ℕ := [1835020,35494685876139735880285898687536,35494683455928067456997240357936,38914,11422473479212288468386828125264,10312659931743169654531907666992,75778,5713093715796678876643434038352,5157877910390446334047474959408,148498,5812035039378057958401168958438515002065968,3002675947289322143503569909423591225574448,1197074,1197076,563531941281164874490426343092095228707920,933747027280613783018103682995404333515856,1835020,35494690716565380821533730021936,35494683455930375551667755033136,38914,22841233081601409657285260673616,20622224654469680309806137614896,74258,149506,11430777481976603770628724435133797146567216,598546,3002700205710396325935927288089025817092656,563556199702239057451688767838930084102736,598548,1674201457700585783034720787548857398526544,5713093791354580882055078412880,5157878590411510348352839492144]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done22x0 : Good s22 [1,2] :=
  proved (cs := cs22x0) (by decide +kernel)

private def cs22x1 : List ℕ := [1835020,35494690716566534868868987359536,35494685876143198022291670700336,37138,75778,149506,299282,11430789611187140861844903124466514442326320,5812071427009669232049705026436666889343280,933783414912225057459997320115656616608080,1674213586911122874515351999922274826223952,299284,22841233119380360659991082860880,20622224994480212316958819881264,11422473592549141476504294687056,10312660951774765675989954466096,1804,38914,75778,149506,229388,229388,229388,28682,28682,28682,1835160,1835160,1835160,1835160,786584,786584]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done22x1 : Good s22 [4,8] :=
  proved (cs := cs22x1) (by decide +kernel)

private def cs22x2 : List ℕ := [1835022,1835022,1835022,1835148,1835148,1835148,1835022,1835022,1835022,1835148,1835148,1835148]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done22x2 : Good s22 [16,32] :=
  proved (cs := cs22x2) (by decide +kernel)

private def cs22x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done22x3 : Good s22 [64] :=
  proved (cs := cs22x3) (by decide +kernel)

private theorem ready22 : Good s22 bits := (merge done22x0 (merge done22x1 (merge done22x2 done22x3)))

def s23 : List ℕ := [9,10,12,17,18,20,33,34,36,40,48,65,66,68,72,80]

private def cs23x0 : List ℕ := [1835020,229388,36935577985478191049236874922116171099022971083053597264,36935577985478191047741498499936725145396400913524982352,28684,32930,65826,262338,524610,906,11415664799552637847477780873776,32930,37892,5708760916216751374838838460976,65826,74756,11415669040273624002626357035600,5708763041316544398550864233040,16914,32930,65826,147986,458,74756,37892,262338,268292,524610,534532,262338,524610,1196562,426,534532,268292,1196568,5800070740877386755882028145521570724609552298093109735195184,5800243528171562239284977426413625266063987042973790012310066,9114366664654187580673598863251814784176587293861374255563312,9114455164735268256355522871410659713262810356325466364838450,1835020,229388,61551287610636530839608587036234073075221890240197689680,61551287610636530835122457769695735214342179731611844944,28684,32930,131618,262338,1049154,906,22829472641784617515276616925488,32930,37892,22829481113745972321627304100176,8466,5708763116874733509400825692496,32930,74002,131618,148484,714,37892,5708760991776958097359789687088,131618,148484,262338,268292,262338,598290,1049154,1067012,682,268292,1049154,1067012,5800442752605028325169527786928810430714636148700868379738418,5800098325892119992931258422835912114699619421402522722566448,598296,15742986097222522467305970576026644293400724408707316283670832,15743077662296146376381164121919913772311106088755897437323570]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done23x0 : Good s23 [1,2] :=
  proved (cs := cs23x0) (by decide +kernel)

private def cs23x1 : List ℕ := [1835020,229388,73859142423215700733299066671113578109694779649241120976,73859142423215700730308313826754686202441639310183891152,28684,65826,131618,524610,1049154,906,4242,22829481151525066877052284829904,11415669153610907668901299224784,37010,65826,131618,148484,74756,842,22829472679564720876537092538544,65826,74756,11415664912892947931259207712944,131618,148484,299154,524610,1049154,1067012,534532,810,524610,534532,1049154,1067012,9114754001385467385182348412183437460238784014916083915980978,9114408042176287436247444279223326869311687978825493736620208,15743177274512879419323439302177506354636430641619436621037746,15742999889729889085830585714683814988445757970362022777356464,299160,908,229388,229388,229388,32930,65826,131618,906,906,906,180563224936986263969421764806671682637660242,180563224936986263969421764806670583126556754,180203886757512603121441012885796250245136466,180203886757512603121441012885794600978481234,179485188798620649576885366566335674706034770,179485188798620649576885366566335124950483026]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done23x1 : Good s23 [4,8] :=
  proved (cs := cs23x1) (by decide +kernel)

private def cs23x2 : List ℕ := [908,1835020,1835020,1835020,262338,524610,1049154,906,906,906,180563187677055113753793698396971787389861938,180563187677055113753793698396971649950974002,180203849497585889682913746287807428953210930,180203849497585889682913746287807222794879026,179485170147885877131411560990296899449946162,179485170147885877131411560990296830730502194,908,32930,65826,131618,262338,524610,1049154,906,906,906,253672189305255969623167254742032720756495380,303848887601904803197185576315889492611314708,253672189305255969623167254742032712166564884,328937225950256904061976686716692057657717780,303848887601904803197185576315889466841523220,328937225950256904061976686716692040477856788]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done23x2 : Good s23 [16,32] :=
  proved (cs := cs23x2) (by decide +kernel)

private def cs23x3 : List ℕ := [908,37890,74754,148482,268290,534530,1067010,28682,28682,28682,253672188902852847958212113703194285400130228,303848886877579276302997925627675805342499252,253672188902852847958212113703194285131694900,328937225225931300415506600317449886408638900,303848886877579276302997925627675804537193268,328937225225931300415506600317449885871768244]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done23x3 : Good s23 [64] :=
  proved (cs := cs23x3) (by decide +kernel)

private theorem ready23 : Good s23 bits := (merge done23x0 (merge done23x1 (merge done23x2 done23x3)))

def s24 : List ℕ := [6,10,12,18,20,24,34,36,40,48,65,66,68,72,80,96]

private def cs24x0 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done24x0 : Good s24 [1,2] :=
  proved (cs := cs24x0) (by decide +kernel)

private def cs24x1 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done24x1 : Good s24 [4,8] :=
  proved (cs := cs24x1) (by decide +kernel)

private def cs24x2 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done24x2 : Good s24 [16,32] :=
  proved (cs := cs24x2) (by decide +kernel)

private def cs24x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done24x3 : Good s24 [64] :=
  proved (cs := cs24x3) (by decide +kernel)

private theorem ready24 : Good s24 bits := (merge done24x0 (merge done24x1 (merge done24x2 done24x3)))

def s25 : List ℕ := [6,10,12,18,20,24,33,36,40,48,65,66,68,72,80,96]

private def cs25x0 : List ℕ := [1835020,1245196,746907487134184029468503250984759391534446983934689,688140,746907487134184029468503250984759391534446983935585,746907487134184029468503250984759391534446983949921]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done25x0 : Good s25 [1,2] :=
  proved (cs := cs25x0) (by decide +kernel)

private def cs25x1 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done25x1 : Good s25 [4,8] :=
  proved (cs := cs25x1) (by decide +kernel)

private def cs25x2 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done25x2 : Good s25 [16,32] :=
  proved (cs := cs25x2) (by decide +kernel)

private def cs25x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done25x3 : Good s25 [64] :=
  proved (cs := cs25x3) (by decide +kernel)

private theorem ready25 : Good s25 bits := (merge done25x0 (merge done25x1 (merge done25x2 done25x3)))

def s26 : List ℕ := [6,10,12,18,20,24,33,34,36,40,48,65,66,68,72,80]

private def cs26x0 : List ℕ := [16914,746907487134013888285042742160707113012709907133153,746907487134013888285042742160707113012709907140321,16914,746907487134013888285042742160707113012709907134049,746907487134013888285042742160707113012709907142113,16914,746907487134013888285042742160707113012709907134273,746907487134013888285042742160707113012709907142449,746907487134013888285042742160707113012709907148385,746907487134013888285042742160707113012709907149281,746907487134013888285042742160707113012709907148609,746907487134013888285042742160707113012709907149617,746907487134013888285042742160707113012709907151297,746907487134013888285042742160707113012709907151409]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done26x0 : Good s26 [1,2] :=
  proved (cs := cs26x0) (by decide +kernel)

private def cs26x1 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done26x1 : Good s26 [4,8] :=
  proved (cs := cs26x1) (by decide +kernel)

private def cs26x2 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done26x2 : Good s26 [16,32] :=
  proved (cs := cs26x2) (by decide +kernel)

private def cs26x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done26x3 : Good s26 [64] :=
  proved (cs := cs26x3) (by decide +kernel)

private theorem ready26 : Good s26 bits := (merge done26x0 (merge done26x1 (merge done26x2 done26x3)))

def s27 : List ℕ := [6,10,12,17,24,33,34,36,40,48,65,66,68,72,80,96]

private def cs27x0 : List ℕ := [3773662935348346961931618695452316551980221859396,2266489371850853327534068711713613659163022460228,8358700703383880898,747227193578997745059377822310618272336829626348257,747227193578997745059377822310618272336829626348369,1835016,245740996102052995799548691088,1350,5315879169426451607888419357328]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done27x0 : Good s27 [1,2] :=
  proved (cs := cs27x0) (by decide +kernel)

private def cs27x1 : List ℕ := [409149081286534241784607015312,10549889655523850459860290503056,1606,180744404112795449881784043685063546894352592]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done27x1 : Good s27 [4,8] :=
  proved (cs := cs27x1) (by decide +kernel)

private def cs27x2 : List ℕ := [198738,1835020,1835020]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done27x2 : Good s27 [16,32] :=
  proved (cs := cs27x2) (by decide +kernel)

private def cs27x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done27x3 : Good s27 [64] :=
  proved (cs := cs27x3) (by decide +kernel)

private theorem ready27 : Good s27 bits := (merge done27x0 (merge done27x1 (merge done27x2 done27x3)))

def s28 : List ℕ := [6,10,12,17,20,24,33,36,40,48,65,66,68,72,80,96]

private def cs28x0 : List ℕ := [1835020,874827801320461184786296771732104990925855106755433657752634416,829808427674267910348066487662710614803065128568746309723374642,437640219606359134458628709495330090429816275818966087341458480,415117978579791723877985895881786487054402980859109716883686450,148502,149506,155320661307950268858789010931411611320167356462821954925626000,20312757170532622673075084289124742164432899754891626557211280,129509218972040237557896243493953691232238595521420587421926040,16998447454248455229769787307517594823616369643381326059405976,149510]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done28x0 : Good s28 [1,2] :=
  proved (cs := cs28x0) (by decide +kernel)

private def cs28x1 : List ℕ := [149510,149510]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done28x1 : Good s28 [4,8] :=
  proved (cs := cs28x1) (by decide +kernel)

private def cs28x2 : List ℕ := [1835020,1835020]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done28x2 : Good s28 [16,32] :=
  proved (cs := cs28x2) (by decide +kernel)

private def cs28x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done28x3 : Good s28 [64] :=
  proved (cs := cs28x3) (by decide +kernel)

private theorem ready28 : Good s28 bits := (merge done28x0 (merge done28x1 (merge done28x2 done28x3)))

def s29 : List ℕ := [6,10,12,17,20,24,33,34,40,48,65,66,68,72,80,96]

private def cs29x0 : List ℕ := [38914,1835020,1835020,148498,61534862718260647528040425600514013065596695914181235332085394430960902509031033096660884407344,536578,2988244788240946528588076090388045696300815598349819116802426405968,2989111103235385425354774864341678738465997210399437016051543458864,58797152634357995630526677577985094263145430544141074940722374921821058967345743031340506301490,360452,1834645434482416325658083737376612128138172612242085351053334012905492,3891128829892315138,2161764680551524356,1740232964800676824782240372576008652800163803223387116470104097966098,1835016,1835016,149506,5157894098867732407834332111408,22684828287352601022271391536548147136307226,149510,5157894098793945431539477127728,229388]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done29x0 : Good s29 [1,2] :=
  proved (cs := cs29x0) (by decide +kernel)

private def cs29x1 : List ℕ := [149506,47449387963570872297525559133742419263160348,10788664367556509969077090976080,10788664367482722992782235992400,28682,26630,149506,4936007520197554192,387817482717741786926193337413083290914306910064816]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done29x1 : Good s29 [4,8] :=
  proved (cs := cs29x1) (by decide +kernel)

private def cs29x2 : List ℕ := [1804,1835020,1835020,1804,1835020,1835020]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done29x2 : Good s29 [16,32] :=
  proved (cs := cs29x2) (by decide +kernel)

private def cs29x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done29x3 : Good s29 [64] :=
  proved (cs := cs29x3) (by decide +kernel)

private theorem ready29 : Good s29 bits := (merge done29x0 (merge done29x1 (merge done29x2 done29x3)))

def s30 : List ℕ := [6,10,12,17,20,24,33,34,36,40,65,66,68,72,80,96]

private def cs30x0 : List ℕ := [746907487155791959767982959471562072754488978600673,185486774990268817891036499914257378383880632345832111224538785287349811484444900012348706543239215085274160,148498,746907487155791959767982959471562072754488978601569,112094782086780264146664087551478535772879458101482189332868298507938097130118719104178696708315862404187184,148498,746856095088481956983129551629839573086697289315041,148502,268290,534530,747227190638958094781339859879519484281532470424289,1060866,747227190638958094781339859879519484281532470425185,148506,209228436269195111452573092763332683298100013971264200329659076,207621485197233314982861396943842269608182326223993224681227080,126898638993815864541473931920,126898638920028923430991037080,5197036812318214476630344598160,5192595105522469589279676834352,5195070985598725500720786711088,229452]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done30x0 : Good s30 [1,2] :=
  proved (cs := cs30x0) (by decide +kernel)

private def cs30x1 : List ℕ := [108109144382504875637549774693646729616,1612,381948640205356147547651006098356100811007100719408,130794289357438682953855122060949586320,1612,388182858127074429583431299164819108086518086895792]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done30x1 : Good s30 [4,8] :=
  proved (cs := cs30x1) (by decide +kernel)

private def cs30x2 : List ℕ := [1835020,157680282807297301281992344967776622261352647206739835269404146543646938930614617771722531149640360628781084,28682,79414640340859168382715532564657747879367205789695423134880119194845252607480294117174268306170851958620188,26634,1159149894414500948,4619604726974006320,2313197664000295984,229390]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done30x2 : Good s30 [16,32] :=
  proved (cs := cs30x2) (by decide +kernel)

private def cs30x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done30x3 : Good s30 [64] :=
  proved (cs := cs30x3) (by decide +kernel)

private theorem ready30 : Good s30 bits := (merge done30x0 (merge done30x1 (merge done30x2 done30x3)))

def s31 : List ℕ := [6,10,12,17,20,24,33,34,36,40,48,65,66,68,72,80]

private def cs31x0 : List ℕ := [1835020,746907487134015217513038682725779001685916093985505,746907487221809397406636435261410640681774213182177,16914,32866,3890597776209645587646404648186014157762370106960805780183532227938255766064,147986,524610,1155519814326386275605982153609658682499461279364922624923111170828912444432,906,746907487134015217513038682725779001685916093986401,746907487221809397406636435261410640681774213183073,16914,65698,1961200727551756565637113810284809712592321219987687265349905817043382436400,147986,1048962,1042440685437483737016529351779896530364467113666480720127216363240150942736,842,20936024663291667539218714599312118418036170096589158410760193572787484468858164306754884323135980938071947765483922301180809316273515266612,156459048439926688983802519554102398368459135173478633520680186169068128228281499929258622970874692144,155399732621828692196643497639832978336401808126305840841962239510128845316776028384365872171958010418,147990,147990,147990,262338,524610,1060868,1048962,534532,147994,524610,534532,210659615844997258658828841803671632543475044253950535201325666,1131555997143996340409477526680194504289521401167192564990711765608958001938,1048962,1060868,210659615844997258656035804135984569635367665476151681367540386,1018478651191753006386458456296330718451359395213321987265923455514172195602,16918,5193168249769234639565334511952,131618,148484,5193168249695447698454851617112,131618,148484,122759276913668397951619694928,131618,148484,5193163395104965767000439653226,5193168249695404032507233960874,3933098542617071594974718897877892109539519858567269712345385155428688,3893922370116366792024057986107435144814074021050286193777263296119122,3933098542617071594974717470630879968313480677208227012065112309104976,3893922370116366789030904060101438674292808541933308019017049830850898]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done31x0 : Good s31 [1,2] :=
  proved (cs := cs31x0) (by decide +kernel)

private def cs31x1 : List ℕ := [179394354757377441298164889340284185228673200,131618,842,25612,810,107796337018909347183907667376284434608,179574002496387014511341219388647633026318448,131618,906,25612,810,130478885845418741678990018203151794288]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done31x1 : Good s31 [4,8] :=
  proved (cs := cs31x1) (by decide +kernel)

private def cs31x2 : List ℕ := [1835020,28684,906,26636,842,1156053669670683184,131618,5476432148267418640,906,3026472847171273744,842,806]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done31x2 : Good s31 [16,32] :=
  proved (cs := cs31x2) (by decide +kernel)

private def cs31x3 : List ℕ := [148482,5476432123302904368,28682,3026472826367509040,26634,25606]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done31x3 : Good s31 [64] :=
  proved (cs := cs31x3) (by decide +kernel)

private theorem ready31 : Good s31 bits := (merge done31x0 (merge done31x1 (merge done31x2 done31x3)))

def s32 : List ℕ := [6,10,12,17,18,20,24,33,34,36,40,65,66,68,72,96]

private def cs32x0 : List ℕ := [76992511502983728,139796,139794,153835214504731184,139796,139794,307520620508226096,139796,139794,8726,1122,2210,139802,746856095066703874547688303996301168945126746192465,746856095066703874547688303996301168945126746190673,139802,262338,746856095066703874547688303996301168945126745731921,746856095066703874547688303996301168945126745733713,4386,139802,746856095066703874547688303996301168945126746192577,746856095066703874547688303996301168945126746190561,139802,524610,746856095066703874547688303996301168945126745731809,746856095066703874547688303996301168945126745733825,139798,139798,139798,746856095066703874547688303996301168945126746191681,746856095066703874547688303996301168945126746191457,139802,1048962,746856095066703874547688303996301168945126745732705,746856095066703874547688303996301168945126745732929,139798,139798,139798,139798,8742,8738,96497736795463849817068569543659491632,96419771212947412793648570800520827184,97164946941790561984030303158114718000,97125923585713136172444974155835642160]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done32x0 : Good s32 [1,2] :=
  proved (cs := cs32x0) (by decide +kernel)

private def cs32x1 : List ℕ := [8742,8738,107214637511477013959261380501502429360,107058787476082554520251496159588124848,109216267950449896908687656434372970672,109177244594372471098264255585931233456,8742,8738,129191033965225671894706359606085420144,129035183929831212458006820773366334576,130525454257871842677170901924500735088,130447488675355405657223176844394628208]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done32x1 : Good s32 [4,8] :=
  proved (cs := cs32x1) (by decide +kernel)

private def cs32x2 : List ℕ := [8738,4615664257688797714,4674774002798043156,8738,2309538639627026962,2364426260085612564,8738,1156053566591468050,1202496937748733972,245784,245784,245784,245784,245784,245784,4615664064415146544,2309538478565630512,1156053469954581040,245772,245772,245772]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done32x2 : Good s32 [16,32] :=
  proved (cs := cs32x2) (by decide +kernel)

private def cs32x3 : List ℕ := [4674773797444788784,2364426088957878832,1202496835072041520,245772,245772,245772]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done32x3 : Good s32 [64] :=
  proved (cs := cs32x3) (by decide +kernel)

private theorem ready32 : Good s32 bits := (merge done32x0 (merge done32x1 (merge done32x2 done32x3)))

def s33 : List ℕ := [6,9,17,18,20,24,33,34,36,40,65,66,68,72,80,96]

private def cs33x0 : List ℕ := [145110864607855664,35126857376335818351454996496,35126573720887454442082289680,677779727518866234731820762160,1245188,1060866,677779727518866234731820762160,1245188,1060866,279570,14346,14346,803858,14346,229388,229388,1353698917979876433507058197040,819204,542722,289789895990321712,32651285432187073138615398416,32650718434884845039350984720,139794,1353698917942982927767453049392,22538,360460,22538,1188370,22538,360460,542722,819204]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done33x0 : Good s33 [1,2] :=
  proved (cs := cs33x0) (by decide +kernel)

private def cs33x1 : List ℕ := [2705529440879511693558926020912,819204,542722,69906,579146172048871728,2705529440842618187819320873264,425996,26634,26634,1118482,425996,26634,27700132099157741086845186064,27698998418147784607797358608,542722,819204,34962,5409186557630696139173752998064,5409186557630696139173752998064,1157857830812780720,458764,458764,559250,28682,28682,28682,1060866,1245188,1060866,1245188,17797820710733156170259253264,17795553662307742931644598288]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done33x1 : Good s33 [4,8] :=
  proved (cs := cs33x1) (by decide +kernel)

private def cs33x2 : List ℕ := [2313180668814819920,2312054768907911504,542722,1060866,4615646871661084880,4615646871661084880,2313180088994112048,2312054189087265072,819202,1245186,4615646485113997488,4615646485113997488]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done33x2 : Good s33 [16,32] :=
  proved (cs := cs33x2) (by decide +kernel)

private def cs33x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done33x3 : Good s33 [64] :=
  proved (cs := cs33x3) (by decide +kernel)

private theorem ready33 : Good s33 bits := (merge done33x0 (merge done33x1 (merge done33x2 done33x3)))

def s34 : List ℕ := [6,9,12,17,18,33,34,36,40,48,65,66,68,72,80,96]

private def cs34x0 : List ℕ := [123180209770864169683632915536,123180209844651145978487899216,5315870121259581296137998500546,1635398845527607906909378838978,123180209770864187275818959956,689170,204888974803608826895560409680,204888974729821850600705426000,3229865767242905152809171419586,204888974729821859396798448210,1131028,5315870876838578843389935092930]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done34x0 : Good s34 [1,2] :=
  proved (cs := cs34x0) (by decide +kernel)

private def cs34x1 : List ℕ := [409149081286534241784607015312,409149081212747274285845053842,409149081212747265489752031632,1635401490054099322357728937154,10876697004403100668729445384898,1319192,817664571810439894258636030354,817664571810439885462543008144,3229834448511903579477629731652,817664571884226861757397991824,790680,20772790282913718696093769925954]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done34x1 : Good s34 [4,8] :=
  proved (cs := cs34x1) (by decide +kernel)

private def cs34x2 : List ℕ := [981069011328347636027663385168,981069011328347644823756407378,10876590071177706544728774804356,20772677871740592354283556963716,981069011346794380101377131088,198738]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done34x2 : Good s34 [16,32] :=
  proved (cs := cs34x2) (by decide +kernel)

private def cs34x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done34x3 : Good s34 [64] :=
  proved (cs := cs34x3) (by decide +kernel)

private theorem ready34 : Good s34 bits := (merge done34x0 (merge done34x1 (merge done34x2 done34x3)))

def s35 : List ℕ := [6,9,12,17,18,24,33,34,36,48,65,66,68,72,80,96]

private def cs35x0 : List ℕ := [145110589729948720,555062366293190091495193445520,677778518517530226916415521840,677778518591317203211270505520,677778518591317203211270505520,1060866,75778,677778518591317203211270505520,1060866,148498,1315082,1060874,672786,1315082,3329350592391807007438148308002972664611890,4179360820951672834,125660698952512871633512366672,688132,125660698952512871633512366672,19573531801092688,125660698878725895338657382992,4437242745042072633138748588816,74258,149506,4179378413125134340,688140,1122836,1122834,125660698878725912930843427412,819340,125660698952512871633512366672,688132]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done35x0 : Good s35 [1,2] :=
  proved (cs := cs35x0) (by decide +kernel)

private def cs35x1 : List ℕ := [94574743654714460913411251339148154177632958221106374646250202627158190729224068193763996440777286807574006514387779612,688132,8839816013261599734980998709994049251780842762569056938853403517183637126399285183934599844362981680,1676,75778,149506,266514,38995305194324368,1319031326513624082311312052528,1315090,229388,1041844872949374797142855733270541671228936283835871639367216258077287840875428058835315408014257342859995574973779377230188848,38995305194324376,10481020192654377103885682610480,1315096,688132,1804,66835739718939248494755976742168033700753304339162613427879600206635828068906540406088752990463314430410495370826874908,75778,149506,1819246785885406531116012050236808713852648130901369942083936534369299096649317161451234487623106849589914653274436229887197392,582390762143220112,378200485676015203148621709520,28682,28682,28682,1060866,43843270181979192534755057267897918168389826776959626394152322632614965690185422742535463511907139792,1060866,819352,21566154274453548013077183627472,582390762143220120]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done35x1 : Good s35 [4,8] :=
  proved (cs := cs35x1) (by decide +kernel)

private def cs35x2 : List ℕ := [2313180393936847440,1314830,2311060535518431344,1060866,2313197986122891856,78962840626594384,4619604726974006320,4619604726974006320,688130,4615356214044264560,819214,583506736380387888]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done35x2 : Good s35 [16,32] :=
  proved (cs := cs35x2) (by decide +kernel)

private def cs35x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done35x3 : Good s35 [64] :=
  proved (cs := cs35x3) (by decide +kernel)

private theorem ready35 : Good s35 bits := (merge done35x0 (merge done35x1 (merge done35x2 done35x3)))

def s36 : List ℕ := [6,9,12,17,18,24,33,34,36,40,48,65,66,68,72,80]

private def cs36x0 : List ℕ := [153554534088704560,153554534088704560,695185709167895248452108550704,695185709167895248452108550704,32866,695104701694903455859844580266,65826,262338,695108337915365742490113016778,906,695108337989226888479782339120,1060868,1048962,1122566,1122566,1122566,1314954,695108337915439929777113399860,16914,3754022986309217480315374557802310681100848,65826,147986,458,74756,3078902770348097850354581585076182107423282,1314950,1314950,1060868,1048962,262338,3405573842582097265566364695454586488619568,672274,426,3068013734606627819523753597075415571235378,268292,1048966,1048962,1060868,1048962,1060868,102178523832313810943586926896,32151033556232938589126582911905751457433787601889503873248322521505016508648334089015013274677939224908593580049963339709572864846107821134823458328206071306691695875886537313211414391143351293154754588,688132,110303296732189991436043450943630647290658913266524555716067556,32866,542724,131618,262338,524866,906,102255895010982170915913138480,102178523758526834648731943216,102217209384754502782322540848,3783084679829403610985683495206396074079100714735381538240127476703506,8466,1122580,7340042655078699176735935349484671837152845921903641584964800512708272259346,74002,131618,1122578,714,7257891161579446543529245489937149899396912935913511381772801572926286536724,102255895084769147210768122160,131618,148484,262338,268292,262338,21516,524866,1122578,682,268292,524866,542724,1122578,1122580,26586795717862942677614515562117631979222710878608,2882545865515720962407856668976,2882546007149819875780965958418]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done36x0 : Good s36 [1,2] :=
  proved (cs := cs36x0) (by decide +kernel)

private def cs36x1 : List ℕ := [30315148312919518710279932891775114565693890146326014450038237861477629770154901964462583213184037004433288994192405614603180015643018928363318689557865909817557403417575068957131959147837273235522846748,204308577074208863952337895632,688132,416349594999758070213471512878521467322808216259817330536759842,32866,65826,131618,148484,524866,906,4242,204463319505332560191845302480,204463319542226048339272794320,26636,65826,131618,1314962,74756,842,4762331178178527439460053300426280885194073012292861414969279326982290,65826,74756,1314968,131618,148484,266386,7344127833451987388617357320079751217727352560344966194955662287163639464082,524866,1314962,7275669418184740366674534911191535594923499314161426421268493600155166314516,810,204308577000421887657482911952,204347262626649555791073509584,524866,542724,1314962,1314964,10508873834112010406798502658706,10508873701922644318012731293904,96927254628065744105343328263462238526131961594256,908,191353903705217600770341885880283666313381970,579435274887758032,650920817936334960,28684,65826,131618,906,906,906,1048962,1060868,1048962,1060868,579426478794735824,671055379807082512]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done36x1 : Good s36 [4,8] :=
  proved (cs := cs36x1) (by decide +kernel)

private def cs36x2 : List ℕ := [908,2309521219239608624,225164359682474420787635732672162644793295922,2380442985553756272,262338,28684,524866,906,906,906,1048962,1060868,1048962,1060868,2422955634854011920,2309512423146586416,32866,3314668056130692112,65826,131618,262338,4179358609060283408,524866,906,906,906,1048962,3314685648316736528,1048962,4179376201246327824,3314668056130692112,4179358609060283408]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done36x2 : Good s36 [16,32] :=
  proved (cs := cs36x2) (by decide +kernel)

private def cs36x3 : List ℕ := [35842,3314668018683937072,74754,148482,268290,4179358596578017840,542722,28682,28682,28682,1060866,3314685610869981488,1060866,4179376188764062256,3314668018683937072,4179358596578017840]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done36x3 : Good s36 [64] :=
  proved (cs := cs36x3) (by decide +kernel)

private theorem ready36 : Good s36 bits := (merge done36x0 (merge done36x1 (merge done36x2 done36x3)))

def s37 : List ℕ := [6,9,12,17,18,20,24,33,34,36,40,65,66,68,72,96]

private def cs37x0 : List ℕ := [76993611006222896,76993611006222896,77002407099245104,1146884,746858960712463257067040111612237348904865411335905,746858960712463257067040111612237348904865411794657,4390,76993611014611504,139796,139794,1122,2210,4386,1054724,3368668649673522805325673899180958256,265220,262338,3368587520035108198643978110175814192,1048962,4386,27597295536695843376247717904624111579053147910460668097451338841656419626704690640990442210173359338037808,28672652981022293473473478946199162043076923815050991028230069758081598124725927290105920683100575574794800,1118474,8722,1146888,1048970,139794,139796,664082,1146888,1118470,1118470,2995903901938102830605652245449611887403187838843965239911062239376272098882561459618384,5114552748043374494329113936464,139794,1048962,23800725158365942501733305141981879681950258,3170714592858080193714675497868810567479045603487519171447335973277727910922508032279122,311304,311304,671748,746858960712463257067040111612237348904865411339405,746858960712463257067040111612237348904865411798157,153837276080640304,153837276080640304,153846072173662512,153837276089028912,69906,69908,8742,1122,2210,8738,6735873162437740880816137108879053104,533508,265220,262338,524866,6735792032799326274134441319873909040,4370,8738,2995900233706290383751843428440964466820462608226428657139050400555829207539935142216080,69906,5094746311878025587909146444176,25281636677663210099462915264834485761347890,524866,3170718357488733015265918122102657930148525645546940001301146991313969582535797923381650,664070,664070,664070,671752,69906,524874,1118482,69908,671752,27561459257718227572520965115825153663654823992389966874625846254676918760698086069308890305672030351003952,28099277963906979496224329202651141056235391368680743919058718853297328683358849422019089909315783570231600,311304,311304]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done37x0 : Good s37 [1,2] :=
  proved (cs := cs37x0) (by decide +kernel)

private def cs37x1 : List ℕ := [213004,307522613364656304,307531409457678512,1122,4386,8738,76992855091972272,533508,19582315009409232,19573518916387024,524866,77001651184994480,671752,671752,185405786540627061033842689600745758214357016,87909907870035323132669551293762928664,229388,614901087593301104,614892291500278896,2210,4386,8738,153835523733980272,39002995333267664,1054724,1048962,38994199240245456,153844319827002480,192401972730715616956535582033313095712784408,90747488912752947407918745385473687576,1146888,1146888]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done37x1 : Good s37 [4,8] :=
  proved (cs := cs37x1) (by decide +kernel)

private def cs37x2 : List ℕ := [8070505714021974032,1122,4386,8738,14348,533508,4615664257688797714,4674774002798043156,524866,906,2210,4386,8738,13324,2309538777065914642,1054724,1048962,2364426397524496404,842,4386,3857960957038302634940314572159316393542364675515123011711224765812160514131935256,3806086094441221290610537370921929186936116400560146339674895608220962175469142040,8738,7621203814625031250975656046339304967870281934194197280419023350094184814108327960,7606382404019706175620815331684332101056190185022760864508792202275772242390532120,262338,245784,524866,1048962,245784,265220,245784,245784,524866,533508,1048962,1054724,114712,114712,806,229388,671748,4615664064415146544,213004,2309538487155560752,1146884,2308975537202137264,4613693739578164336,262338,245772,524866,1048962,245772,245772,245772,245772]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done37x2 : Good s37 [16,32] :=
  proved (cs := cs37x2) (by decide +kernel)

private def cs37x3 : List ℕ := [229388,671748,4674773797444788784,213004,2364426089494745392,1146884,2355418890240002224,4643248600053187696,265218,245772,533506,1054722,245772,245772,245772,245772]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done37x3 : Good s37 [64] :=
  proved (cs := cs37x3) (by decide +kernel)

private theorem ready37 : Good s37 bits := (merge done37x0 (merge done37x1 (merge done37x2 done37x3)))

def s38 : List ℕ := [3,3,6,10,12,18,20,24,34,36,40,48,66,68,72,80,96]

private def cs38x0 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done38x0 : Good s38 [1,2] :=
  proved (cs := cs38x0) (by decide +kernel)

private def cs38x1 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done38x1 : Good s38 [4,8] :=
  proved (cs := cs38x1) (by decide +kernel)

private def cs38x2 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done38x2 : Good s38 [16,32] :=
  proved (cs := cs38x2) (by decide +kernel)

private def cs38x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done38x3 : Good s38 [64] :=
  proved (cs := cs38x3) (by decide +kernel)

private theorem ready38 : Good s38 bits := (merge done38x0 (merge done38x1 (merge done38x2 done38x3)))

def s39 : List ℕ := [3,3,6,10,12,18,20,24,34,36,40,48,65,68,72,80,96]

private def cs39x0 : List ℕ := [1609730,1573130,1573130,562,1966084,1708034,1573130,1573130,1106,1867780,1839106,1573130,1573130,2194,1736708,1573130,1573130,1573130,1573130,8290,1839108,1573130,1573130,16546,1708036,1573130,1573130,1573130,1573130,65730,1609732,1573130,1573130,1573130,1573130]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done39x0 : Good s39 [1,2] :=
  proved (cs := cs39x0) (by decide +kernel)

private def cs39x1 : List ℕ := [1736708,1708036,1609732,1867780,1839108,1609732]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done39x1 : Good s39 [4,8] :=
  proved (cs := cs39x1) (by decide +kernel)

private def cs39x2 : List ℕ := [1966084,1839108,1708036,1966084,1867780,1736708]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done39x2 : Good s39 [16,32] :=
  proved (cs := cs39x2) (by decide +kernel)

private def cs39x3 : List ℕ := [1609730,1708034,1839106]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done39x3 : Good s39 [64] :=
  proved (cs := cs39x3) (by decide +kernel)

private theorem ready39 : Good s39 bits := (merge done39x0 (merge done39x1 (merge done39x2 done39x3)))

def s40 : List ℕ := [3,3,6,10,12,18,20,24,33,36,40,48,65,68,72,80,96]

private def cs40x0 : List ℕ := [9730,8290,1106,562,1577228,18946,16546,2194,562,1577228,1966084,1966084,1577218,562,1966084,1577226,1577226,4362,562,1577226,562,68610,65730,2194,1106,1577228,1867780,1867780,1577218,1106,1867780,1577226,1577226,4362,1106,1577226,1106,1736708,1736708,1577218,2194,1736708,1577226,1577226,4362,2194,1577226,2194,528650,528650,4362,1577218,528650,1577218,4362,65730,16546,8290,528652,1577228,1577228,8290,1577228,1577226,1577226,8290,1577224,8290,1577228,1577228,16546,1577228,1577226,1577226,16546,1577224,16546,528650,1577226,68612,1577226,1577224,1577226,1577228,1577228,65730,1577228,1577226,1577226,65730,1577224,65730,528650,1577226,18948,1577226,1577224,1577226,528650,1577226,9732,1577226,1577224,1577226,528650]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done40x0 : Good s40 [1] :=
  proved (cs := cs40x0) (by decide +kernel)

private def cs40x1 : List ℕ := [1966084,1966084,4370,562,1966084,1867780,1867780,4370,1106,1867780,1736708,1736708,4370,2194,1736708,4370,4370,1998856,1998856,8290,1998856,1998856,1998856,16546,1998856,68612,1998856,1998856,1998856,65730,1998856,18948,1998856,9732,1998856,1998852,1998852,1577222,562,1998852,1998852,1998852,1577222,1106,1998852,1736710,1736710,4370,1577218,1577218,4370,4370,1577222,1577222,8290,1577220,1577222,86757526323285457397715835553337837720,146587543066904728,90744077347916251036399669055689066648,581334749927180440,86756390508347652904172094507265820824,1577222,90765982350288194840675956565859109016,581325953834158232,86775861621567158507997508347281541272,146596339159926936,90763548461135756640225082895704787096,1577218,1577218]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done40x1 : Good s40 [2,4] :=
  proved (cs := cs40x1) (by decide +kernel)

private def cs40x2 : List ℕ := [1998852,1998852,1577222,562,1998852,1998852,1998852,1577222,2194,1998852,1867782,1867782,4370,1577218,1577218,4370,4370,1577222,1577222,16546,1577220,1577222,87092426776903428294728041989431886936,146587251009127512,96395892478431410910014581913398805592,1162580576834683992,87091290961965623801184300943359870040,1577222,96459335855671633335359645773534856280,1162571780741661784,87149704301624140612264225885176988760,146596047102149720,96454305818089927721094506855215924312,1577218,1577218,1998852,1998852,1577222,1106,1998852,1998852,1998852,1577222,2194,1998852,1966086,1966086,4370,1577218,1577218,4370,4370,1577222,1577222,65730,1577220,1577222,93096020019584322740216428266946298424,581325352538735160,98410500807329073516368261018407666232,1162580267597038136,93093586130431884539765554596791976504,1577222,98454473071349790337887911038527996472,1162571471504015928,93132528356870895747020065698593374776,581334148631757368,98449443033768084723622772120209064504,1577218,1577218]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done40x2 : Good s40 [8,16] :=
  proved (cs := cs40x2) (by decide +kernel)

private def cs40x3 : List ℕ := [1736710,1998852,1998852,8290,1998852,1867782,1998852,1998852,16546,1998852,1966086,1966086,1966084,1966084,1966084,1998852,1998852,1998852,1998852,65730,1998852,1867782,1867780,1867780,1867780,311300,1998852,1736710,1736708,1736708,1736708,172036,1998852,1577218,4096006,1736710,1998852,1998852,9730,1998852,1867782,1998852,1998852,18946,1998852,1966086,1966086,1966084,1966084,1966084,1998852,1998852,1998852,1998852,68610,1998852,1867782,1867780,1867780,1867780,311300,1998852,1736710,1736708,1736708,1736708,172036,1998852,1577218,4096006]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done40x3 : Good s40 [32,64] :=
  proved (cs := cs40x3) (by decide +kernel)

private theorem ready40 : Good s40 bits := (merge done40x0 (merge done40x1 (merge done40x2 done40x3)))

def s41 : List ℕ := [3,3,10,12,18,20,24,34,36,40,48,66,68,72,80,96]

private def cs41x0 : List ℕ := [1581570,1638914,131466,1835522,33098,4390]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done41x0 : Good s41 [1,2] :=
  proved (cs := cs41x0) (by decide +kernel)

private def cs41x1 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done41x1 : Good s41 [4,8] :=
  proved (cs := cs41x1) (by decide +kernel)

private def cs41x2 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done41x2 : Good s41 [16,32] :=
  proved (cs := cs41x2) (by decide +kernel)

private def cs41x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done41x3 : Good s41 [64] :=
  proved (cs := cs41x3) (by decide +kernel)

private theorem ready41 : Good s41 bits := (merge done41x0 (merge done41x1 (merge done41x2 done41x3)))

def s42 : List ℕ := [3,3,10,12,18,20,24,34,36,40,48,65,68,72,80,96]

private def cs42x0 : List ℕ := [1122,2210,4386,1573402,16578,33090,1573402,131458,1573402,524826,4386,33090,1573402,4386,180236,1573394,33090,137228,1573394,1646596,1573402,1573402,1573394,1573394,1573394,131458,1573402,131458,37900,1573394,1843204,1573402,1573402,1573394,1573394,1900552,1573394,1573398,1573398,1573398,180236,137228,906,37900,842,806]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done42x0 : Good s42 [1,2] :=
  proved (cs := cs42x0) (by decide +kernel)

private def cs42x1 : List ℕ := [1900556,1843212,1646604,1908744,1908744,1646604,1908740,1908740,1646598,1908744,1843212,1908740,1843206,1900556,1900554,1638412,1581068,1573386,806,842,1573378]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done42x1 : Good s42 [4,8] :=
  proved (cs := cs42x1) (by decide +kernel)

private def cs42x2 : List ℕ := [1835020,1581068,1573386,806,906,1573378,1835020,1638412,1573386,838,906,1573378]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done42x2 : Good s42 [16,32] :=
  proved (cs := cs42x2) (by decide +kernel)

private def cs42x3 : List ℕ := [1646602,1843210,1581066,37894,137226,1908738]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done42x3 : Good s42 [64] :=
  proved (cs := cs42x3) (by decide +kernel)

private theorem ready42 : Good s42 bits := (merge done42x0 (merge done42x1 (merge done42x2 done42x3)))

def s43 : List ℕ := [3,3,10,12,18,20,24,33,36,40,48,65,68,72,80,96]

private def cs43x0 : List ℕ := [1122,2210,4386,1581578,16578,33090,137220,131458,37892,1573386,4386,33090,37892,1581570,1581584,1581584,4386,1581570,8722,33090,1581588,1581586,131466,1581586,533010,131458,137220,1581584,1581584,131458,1581588,1581586,33098,1581586,533010,4390,1581588,1581586,533012,533010,1122,2210,4386,1581578,16578,33090,137220,131458,37892,1581578,4386,33090,37892,4386,1581570,8738,33090,1900562,1900560,1900560,906,1900562,8738,1900568,1900568,131458,137220,131458,1900562,1900560,1900560,842,1900562,1900568,1900568,1900552,1900552,806,1581574,1581574]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done43x0 : Good s43 [1,2] :=
  proved (cs := cs43x0) (by decide +kernel)

private def cs43x1 : List ℕ := [1122,2210,1581578,1581578,16578,341092828870092560403764613424,341092828870092560403764613424,360899869499095493759712891184,360899869499095493759712891184,1581578,4370,1581578,1581578,37138,1900554,1900552,1900552,1900556,1581578,1581574,1581572,1581570,1581574,1581574,1581574,168210,1900554,1900552,1900552,1900556,1581578,1581572,1581570,1581574,1581574,1900556,1900554,1581574,1581574,8742,1122,4386,1581578,1581578,33090,1581580,1581068,1573386,1581578,1581578,1900552,1900552,1581572,1581570,1581574,1581574]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done43x1 : Good s43 [4,8] :=
  proved (cs := cs43x1) (by decide +kernel)

private def cs43x2 : List ℕ := [2210,4386,1581578,1581578,131458,1581580,1581068,1573386,1581578,1581578,1900552,1900552,1581572,1581570,1581574,1581574,16578,33090,1835020,1900556,131458,1638412,1900556,1573386,1581578,1581578,1900552,1900556,1900548,1581570,1900556,1581570]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done43x2 : Good s43 [16,32] :=
  proved (cs := cs43x2) (by decide +kernel)

private def cs43x3 : List ℕ := [19458,37890,1835020,1900556,137218,1638412,1900556,1581066,1581578,1581578,1900552,1900556,1900548,1581570,1900556,1581570]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done43x3 : Good s43 [64] :=
  proved (cs := cs43x3) (by decide +kernel)

private theorem ready43 : Good s43 bits := (merge done43x0 (merge done43x1 (merge done43x2 done43x3)))

def s44 : List ℕ := [3,3,6,10,18,20,24,34,36,40,48,66,68,72,80,96]

private def cs44x0 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done44x0 : Good s44 [1,2] :=
  proved (cs := cs44x0) (by decide +kernel)

private def cs44x1 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done44x1 : Good s44 [4,8] :=
  proved (cs := cs44x1) (by decide +kernel)

private def cs44x2 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done44x2 : Good s44 [16,32] :=
  proved (cs := cs44x2) (by decide +kernel)

private def cs44x3 : List ℕ := []
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done44x3 : Good s44 [64] :=
  proved (cs := cs44x3) (by decide +kernel)

private theorem ready44 : Good s44 bits := (merge done44x0 (merge done44x1 (merge done44x2 done44x3)))

def s45 : List ℕ := [3,3,6,10,18,20,24,34,36,40,48,65,68,72,80,96]

private def cs45x0 : List ℕ := [1122,2210,4386,1573394,16578,33090,1573394,906,1573402,1573402,1712132,1573394,1843204,1573394,1573394,1573394]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done45x0 : Good s45 [1,2] :=
  proved (cs := cs45x0) (by decide +kernel)

private def cs45x1 : List ℕ := [1769476,1712132,906,678,714,19468,1900548,1843204,906,37900,842,806]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done45x1 : Good s45 [4,8] :=
  proved (cs := cs45x1) (by decide +kernel)

private def cs45x2 : List ℕ := [910,906,906,910,906,906]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done45x2 : Good s45 [16,32] :=
  proved (cs := cs45x2) (by decide +kernel)

private def cs45x3 : List ℕ := [1646594,1712130,1843202]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done45x3 : Good s45 [64] :=
  proved (cs := cs45x3) (by decide +kernel)

private theorem ready45 : Good s45 bits := (merge done45x0 (merge done45x1 (merge done45x2 done45x3)))

def s46 : List ℕ := [3,3,6,10,18,20,24,33,36,40,48,65,68,72,80,96]

private def cs46x0 : List ℕ := [2210,16578,19460,4386,33090,37892,1122,2210,4386,1581570,16578,33090,14348,906,1966090,1966090,2210,4386,8722,16578,33090,1581586,1581588,1581586,1581586,422,1900552,1900552,1581588,1581586,1769480,1769480,1581588,1581586,458,1581588,1581586,1581588,1581586,533010,1122,2210,4386,8738,16578,33090,14348,906,906,906,1900552,1900552,1769480,1769480,2031632,2031632]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done46x0 : Good s46 [1,2] :=
  proved (cs := cs46x0) (by decide +kernel)

private def cs46x1 : List ℕ := [2210,16578,19460,1122,2210,4370,1581578,16578,37138,2031624,2031624,1581578,19460,2210,1581570,8738,16578,14348,1966092,1966090,906,1966090,8738,2031624,2031624,2031624,2031624,1900552,1900552,678,1769484,1769482,714,299282,1769484,1769482,213000,213000,1581574,1581574,1122,2194,4386,1581578,18578,33090,2031624,2031624,37892,1581578,4386,33090,37892,4386,1581570,8738,33090,14348,1966092,1966090,906,1966090,8738,2031624,2031624,2031624,2031624,1900556,149650,1900556,1900554,842,1900554,360456,360456,1769480,1769480,806,1581574,1581574]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done46x1 : Good s46 [4,8] :=
  proved (cs := cs46x1) (by decide +kernel)

private def cs46x2 : List ℕ := [2210,2031624,2031624,4386,2031624,2031624,1581570,8738,906,1966090,906,1966090,906,1966090,2031624,2031624,16578,1769484,2031624,33090,1900556,2031624,908,917516,906,1966090,906,1966090,906,1966090,1900556,1769484]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done46x2 : Good s46 [16,32] :=
  proved (cs := cs46x2) (by decide +kernel)

private def cs46x3 : List ℕ := [19458,1769484,2031624,37890,1900556,2031624,908,917516,14346,1966090,14346,1966090,14346,1966090,1900556,1769484]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done46x3 : Good s46 [64] :=
  proved (cs := cs46x3) (by decide +kernel)

private theorem ready46 : Good s46 bits := (merge done46x0 (merge done46x1 (merge done46x2 done46x3)))

def s47 : List ℕ := [3,3,6,10,17,20,24,33,36,40,48,65,68,72,80,96]

private def cs47x0 : List ℕ := [1122,2210,4386,1581570,16578,33090,1638914,1646596,1966090,1966090,1647120,1647120,1647120,1647120,1647120,1647120,2210,16578,19460,4386,33090,37892,1122,2210,4386,1581570,16578,33090,1638914,906,1966090,1966090,2210,4386,8738,16578,33090,66114,1647108,37892,19460,422,1966100,1966098,1966104,1966104,1966100,1966098,1966104,1966104,458,1966098,1966100,1966098,1966100,1966098]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done47x0 : Good s47 [1,2] :=
  proved (cs := cs47x0) (by decide +kernel)

private def cs47x1 : List ℕ := [149638,149638,149638,1122,2210,4370,1581578,16578,37138,1638922,1646604,1573386,1966090,1581570,1638914,1966090,2210,1581570,8738,16578,1638914,66114,1966090,1646596,1966090,1647112,1647112,2214,299288,299288,299284,299282,1647108,16586,299284,299282,149644,1647106,1647108,1647106,1122,2194,4386,1581578,18578,33090,1638922,1646604,1966090,1573386,299270,299270,299270,1581570,1638914,1966090,4386,1581570,8738,33090,1638914,66114,1966090,1646596,1966090,1647112,1647112,149650,149652,1647108,149650,299276,33098,149652,1647106,4390,149656,149656,1647108,1647106]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done47x1 : Good s47 [4,8] :=
  proved (cs := cs47x1) (by decide +kernel)

private def cs47x2 : List ℕ := [2210,1966092,1966090,4386,1966092,1966090,1581570,4063246,4063246,8738,1966092,1966090,1966092,1966090,1966092,1966090,16578,1966092,1966090,33090,1966092,1966090,1638914,4063246,4063246,66114,1966092,1966090,1966092,1966090,1966092,1966090]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done47x2 : Good s47 [16,32] :=
  proved (cs := cs47x2) (by decide +kernel)

private def cs47x3 : List ℕ := [19458,1966092,1966090,37890,1966092,1966090,1646594,4063246,4063246,1647106,1966092,1966090,1966092,1966090,1966092,1966090]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done47x3 : Good s47 [64] :=
  proved (cs := cs47x3) (by decide +kernel)

private theorem ready47 : Good s47 bits := (merge done47x0 (merge done47x1 (merge done47x2 done47x3)))

def s48 : List ℕ := [3,3,6,10,12,18,20,24,34,36,40,48,65,72,80,96]

private def cs48x0 : List ℕ := [610,1573140,1573138,1186,1573140,1573138,1573140,1573142,8386,1573140,1573138,1573140,1573142,1573140,1573142,278]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done48x0 : Good s48 [1,2] :=
  proved (cs := cs48x0) (by decide +kernel)

private def cs48x1 : List ℕ := [486,486,1736712,486,1708040,1609736,1867784,1839112,366]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done48x1 : Good s48 [4,8] :=
  proved (cs := cs48x1) (by decide +kernel)

private def cs48x2 : List ℕ := [1966088,1839112,430,1966088,1867784,462]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done48x2 : Good s48 [16,32] :=
  proved (cs := cs48x2) (by decide +kernel)

private def cs48x3 : List ℕ := [498,498,1609732,498,1708036,1839108]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done48x3 : Good s48 [64] :=
  proved (cs := cs48x3) (by decide +kernel)

private theorem ready48 : Good s48 bits := (merge done48x0 (merge done48x1 (merge done48x2 done48x3)))

def s49 : List ℕ := [3,3,6,10,12,18,20,24,33,40,48,65,68,72,80,96]

private def cs49x0 : List ℕ := [1122,2210,11268,358,1122,1966088,1577474,1122,1577492,4626,422,2210,1867784,1577474,2210,1577492,4626,1736712,806,528916,1577478,4626,16706,65922,8386,16706,1577496,65922,1577496,11268,16706,1577490,65922,1577490,1577490,1577496,1577490,1577492,1577490,528914,1122,1966088,4642,2210,1867784,4642,806,806,8386,16706,1998864,65922,1998864,810,1998864,1998864]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done49x0 : Good s49 [1,2] :=
  proved (cs := cs49x0) (by decide +kernel)

private def cs49x1 : List ℕ := [7206,7206,7206,1122,1998856,1577482,1122,1577478,4642,614,2210,1998856,1577482,2210,1577478,4642,678,1736716,1577478,4642,806,4646,8386,16658,1577482,82194,1577482,1577482,613343732451787088,15938560075949845166413668368,613343732451787088,15938560075512714218344374288,1577482,3331300877180057099818284106064,3331300877180057099818284106064,344338,3735533637971738806209700610916020890123335664112615357887022184284498,1577482,3735533637968600258335162623787792171892878368307511804420140015042898,1577478,1122,1998856,1577482,806,1867788,1577478,4642,806,16706,1577482,812,1576972,1226396231727587536,810,1577482,1373634032826330128]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done49x1 : Good s49 [4,8] :=
  proved (cs := cs49x1) (by decide +kernel)

private def cs49x2 : List ℕ := [2210,1998856,1577482,806,1966092,1577478,4642,806,65922,1577482,812,1576972,1442850179580436688,810,1577482,2026655669557406736,1074,3122,1736716,1577482,8386,16706,1998856,65922,1998856,1577482,1867788,16706,1998856,1966092,1577474,7218,16706,1966088,1966092,1966090,906,1966090,7218,1998856,7220,65922,1998856,65922,1867784,1867788,1867786,842,1867786,311304,7220,1736712,1736712,806,1577478,1577478]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done49x2 : Good s49 [16,32] :=
  proved (cs := cs49x2) (by decide +kernel)

private def cs49x3 : List ℕ := [11266,1998856,1998856,1998856,1966092,1966088,1966092,1998856,1998856,1867788,1867784,1867788,311304,1576966,806,1577478]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
private theorem done49x3 : Good s49 [64] :=
  proved (cs := cs49x3) (by decide +kernel)

private theorem ready49 : Good s49 bits := (merge done49x0 (merge done49x1 (merge done49x2 done49x3)))

def bases : List (List ℕ) := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 60000000 in
theorem checked : ∀ s ∈ bases, ∀ a ∈ bits, ∀ p ∈ run s a, Unit21.Impossible p := by
  unfold bases
  refine push ready0 ?_
  refine push ready1 ?_
  refine push ready2 ?_
  refine push ready3 ?_
  refine push ready4 ?_
  refine push ready5 ?_
  refine push ready6 ?_
  refine push ready7 ?_
  refine push ready8 ?_
  refine push ready9 ?_
  refine push ready10 ?_
  refine push ready11 ?_
  refine push ready12 ?_
  refine push ready13 ?_
  refine push ready14 ?_
  refine push ready15 ?_
  refine push ready16 ?_
  refine push ready17 ?_
  refine push ready18 ?_
  refine push ready19 ?_
  refine push ready20 ?_
  refine push ready21 ?_
  refine push ready22 ?_
  refine push ready23 ?_
  refine push ready24 ?_
  refine push ready25 ?_
  refine push ready26 ?_
  refine push ready27 ?_
  refine push ready28 ?_
  refine push ready29 ?_
  refine push ready30 ?_
  refine push ready31 ?_
  refine push ready32 ?_
  refine push ready33 ?_
  refine push ready34 ?_
  refine push ready35 ?_
  refine push ready36 ?_
  refine push ready37 ?_
  refine push ready38 ?_
  refine push ready39 ?_
  refine push ready40 ?_
  refine push ready41 ?_
  refine push ready42 ?_
  refine push ready43 ?_
  refine push ready44 ?_
  refine push ready45 ?_
  refine push ready46 ?_
  refine push ready47 ?_
  refine push ready48 ?_
  refine push ready49 ?_
  simp

end Pair21.Trial.PackedOne
end

section
-- The table keeps all fifty shapes with sixteen to nineteen pairs.
namespace Pair21.Trial.PackedOne
open Finset Skeleton

private def repeated0 : List Row := []
private def repeated1 : List Row := [{0,1}]
private def repeated2 : List Row := [{0,1},{2,3}]
private def repeated3 : List Row := [{0,1},{2,3},{4,5}]

private def test16 (d : List Row) (u : List ℕ) : Bool :=
  decide (2 * d.length + u.length < 16) ||
  decide ((u.map row).Nodup ∧ Disjoint d.toFinset (decode u) ∧
    d.toFinset ∪ decode u ⊆ pairs ∧ ((d ++ d) ++ u.map row).map number ∈ bases)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem filtered0 : finalCodes0.all (test16 repeated0) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem filtered1 : finalCodes1.all (test16 repeated1) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem filtered2 : finalCodes2.all (test16 repeated2) = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 60000000 in
private theorem filtered3 : finalCodes3.all (test16 repeated3) = true := by decide +kernel

private theorem choose_tree (D : Rows) (std : D ∈ standard) :
    ∃ (us : List (List ℕ)) (d : List Row), Tree D (models us) ∧ D = d.toFinset ∧
      d.Nodup ∧ us.all (test16 d) = true := by
  simp only [standard, mem_insert, mem_singleton] at std
  rcases std with rfl | rfl | rfl | rfl
  · exact ⟨finalCodes0,repeated0,tree0,by decide +kernel,by decide +kernel,filtered0⟩
  · exact ⟨finalCodes1,repeated1,tree1,by decide +kernel,by decide +kernel,filtered1⟩
  · exact ⟨finalCodes2,repeated2,tree2,by decide +kernel,by decide +kernel,filtered2⟩
  · exact ⟨finalCodes3,repeated3,tree3,by decide +kernel,by decide +kernel,filtered3⟩

private theorem multiplicity16 (P : Fin 21 → Row) (cap : Capacity P) (p : Row) (hp : p.card = 2) :
    (univ.filter (fun i => P i = p)).card ≤ 2 := by
  let I := univ.filter fun i => P i = p
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < p.card by omega)
  have hit : ∀ i ∈ I, ∀ j ∈ I, ¬ Disjoint (P i) (P j) := by
    intro i hi j hj h
    rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2] at h
    exact disjoint_left.mp h ha ha
  have sub : I.biUnion P ⊆ p := by
    intro y hy
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
    rwa [(mem_filter.mp hi).2] at h
  exact ((cap I hit).trans (card_le_card sub)).trans_eq hp

-- Weigh doubletons by their fibres, retaining the second copy of each repeated pair.
private theorem strong_weigh_pairs {D T : Rows} {P : Fin 21 → Row}
    (counts : Counts P D T) (ok : D ∪ T ⊆ pairs) (f : Row → ℕ) :
    (∑ i ∈ univ.filter (fun i => (P i).card = 2), f (P i)) =
      ∑ p ∈ D ∪ T, (if p ∈ D then 2 else 1) * f p := by
  let s := univ.filter fun i => (P i).card = 2
  have inside (i) (hi : i ∈ s) : P i ∈ D ∪ T := by
    have hp : P i ∈ pairs := mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hi).2⟩
    have pos : 0 < (univ.filter fun j => P j = P i).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    rw [counts _ hp] at pos
    by_contra bad
    simp only [mem_union,not_or] at bad
    simp [bad.1,bad.2] at pos
  rw [← sum_fiberwise_of_maps_to inside (fun i => f (P i))]
  apply sum_congr rfl
  intro p hp
  have two := (mem_powersetCard.mp (ok hp)).2
  have eq : (s.filter (fun i => P i = p)) = univ.filter (fun i => P i = p) := by
    ext i
    simp only [s,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun e => ⟨by rw [e,two],e⟩⟩
  rw [eq]
  calc
    _ = ∑ _ ∈ univ.filter (fun i => P i = p), f p := by
      apply sum_congr rfl
      exact fun i h => congrArg f (mem_filter.mp h).2
    _ = _ := by
      rw [sum_const,smul_eq_mul,counts _ (ok hp)]
      by_cases h : p ∈ D
      · simp [h]
      · simp [h,(mem_union.mp hp).resolve_left h]

private theorem list_weight {d v : List Row} {Q : Fin 21 → Row}
    (counts : Counts Q d.toFinset v.toFinset) (hd : d.Nodup) (hv : v.Nodup)
    (sep : Disjoint d.toFinset v.toFinset) (ok : d.toFinset ∪ v.toFinset ⊆ pairs)
    (f : ℕ → ℕ) :
    ((((d ++ d) ++ v).map number).map f).sum =
      ∑ i ∈ univ.filter (fun i => (Q i).card = 2), f (number (Q i)) := by
  let g := f ∘ number
  have h := strong_weigh_pairs counts ok g
  have twice :
      (∑ p ∈ d.toFinset, (if p ∈ d.toFinset then 2 else 1) * g p) =
      ∑ p ∈ d.toFinset, (g p + g p) := by
    apply sum_congr rfl
    intro p hp
    simp [hp,two_mul]
  have once :
      (∑ p ∈ v.toFinset, (if p ∈ d.toFinset then 2 else 1) * g p) =
      ∑ p ∈ v.toFinset, g p := by
    apply sum_congr rfl
    intro p hp
    have out : p ∉ d.toFinset := fun a => disjoint_left.mp sep a hp
    simp [out]
  rw [sum_union sep, twice, once, sum_add_distrib] at h
  simp only [List.sum_toFinset g hd, List.sum_toFinset g hv] at h
  rw [List.map_map, List.map_append, List.map_append, List.sum_append, List.sum_append]
  exact h.symm

private theorem ones16 (s : List ℕ) : (s.map (fun _ => (1 : ℕ))).sum = s.length := by
  induction s with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_comm]

-- Any additive statistic of the pair masks can now be read from the normalized list.
-- The filter intentionally uses P before relabelling.
theorem normalize16 (P : Fin 21 → Row) (cap : Capacity P)
    (k : ℕ) (lower : 16 ≤ k) (upper : k ≤ 19)
    (num : (univ.filter (fun i => (P i).card = 2)).card = k) :
    ∃ σ : Equiv.Perm (Fin 7), ∃ s ∈ bases, s.length = k ∧
      ∀ f : ℕ → ℕ, (s.map f).sum =
        ∑ i ∈ univ.filter (fun i => (P i).card = 2), f (number ((P i).map σ.toEmbedding)) := by
  obtain ⟨σ,D,T,std,sub,good,lo,hi,cnt⟩ :=
    Pair21.start P cap (by omega) (by omega) (multiplicity16 P cap)
  obtain ⟨us,d,tree,ed,nd,checks⟩ := choose_tree D std
  obtain ⟨τ,fixD,mem⟩ := descend tree T sub good lo hi
  obtain ⟨u,hu,eu⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  let ρ := σ.trans τ
  let Q := fun i => (P i).map ρ.toEmbedding
  have cq : Counts Q d.toFinset (decode u) := by
    have h := counts_map cnt τ
    rw [fixD, ed, ← eu] at h
    simp only [Finset.map_map] at h
    exact h
  have bound := pair_bound cq
  have nq : (univ.filter (fun i => (Q i).card = 2)).card = k := by
    simpa only [Q,card_map] using num
  rw [nq] at bound
  have sizeD := List.toFinset_card_le d
  have sizeU : (decode u).card ≤ u.length := by
    simpa only [decode,List.length_map] using List.toFinset_card_le (u.map row)
  have h := List.all_eq_true.mp checks u hu
  simp only [test16,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨nu,sep,ok,live⟩ := h.resolve_left (by omega)
  let s := ((d ++ d) ++ u.map row).map number
  have weight : ∀ f : ℕ → ℕ, (s.map f).sum =
      ∑ i ∈ univ.filter (fun i => (P i).card = 2), f (number ((P i).map ρ.toEmbedding)) := by
    intro f
    have eq := list_weight (d := d) (v := u.map row) cq nd nu sep ok f
    simpa only [Q,card_map] using eq
  refine ⟨ρ,s,live,?_,weight⟩
  have len := weight (fun _ => 1)
  rw [ones16] at len
  simpa [num] using len

end Pair21.Trial.PackedOne
end

section
namespace Pair21.Trial.PackedOne

open Finset SimpleGraph

-- The prefix is fed to the fold from left to right. Reading blocks from
-- the least significant end reverses that order. pack_ok accounts for this.
def uses (xs : List ℕ) (i : Fin 7) : ℕ :=
  (xs.map fun n => if i ∈ mask n then 1 else 0).sum

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem base16 :
    ∀ s ∈ bases,
      (∀ n ∈ s, n < 128) ∧ (s.map (fun n => (mask n).card)).sum = 2 * s.length := by
  decide +kernel

private theorem single_ok : ∀ a ∈ bits, a < 128 ∧ (mask a).card = 1 := by
  decide +kernel

theorem singleton_bit : ∀ p : Row, p.card = 1 → number p ∈ bits := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem cost_mask : ∀ n : Fin 128, cost n.val = charge (mask n.val) := by
  decide +kernel

private theorem sum_uses (xs : List ℕ) :
    (∑ i, uses xs i) = (xs.map (fun n => (mask n).card)).sum := by
  induction xs with
  | nil => simp [uses]
  | cons x xs ih =>
    simp only [uses, List.map_cons, List.sum_cons] at ih ⊢
    rw [sum_add_distrib, ih, sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]

private theorem uses_append (xs : List ℕ) (E : List Row) (i : Fin 7) :
    uses (xs ++ E.map number) i = uses xs i + used E i := by
  simp only [uses, used, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, cast_number]

private theorem prefix_charge (xs : List ℕ) (small : ∀ x ∈ xs, x < 128) :
    capcode (uses xs) = (xs.map cost).sum := by
  induction xs with
  | nil => simp [capcode, uses]
  | cons x xs ih =>
    have e : uses (x :: xs) = (fun i => uses xs i + if i ∈ mask x then 1 else 0) := by
      funext i
      simp only [uses, List.map_cons, List.sum_cons, Nat.add_comm]
    have cx : cost x = charge (mask x) := cost_mask ⟨x, small x List.mem_cons_self⟩
    rw [e, charge_add, ih (fun y hy => small y (List.mem_cons_of_mem x hy)),
      List.map_cons, List.sum_cons, cx, Nat.add_comm]

private theorem prefix_bound {s : List ℕ} {a : ℕ}
    (hs : s ∈ bases) (ha : a ∈ bits) :
    ∀ x ∈ (127 :: (s ++ [a])), x < 128 := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · decide
  rcases List.mem_append.mp h with h | h
  · exact (base16 s hs).1 x h
  rw [List.mem_singleton.mp h]
  exact (single_ok a ha).1

private theorem triple_sum (E : List Row) (triples : ∀ p ∈ E, p.card = 3) :
    (E.map card).sum = 3 * E.length := by
  induction E with
  | nil => simp
  | cons p E ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, triples p List.mem_cons_self,
      ih (fun q hq => triples q (List.mem_cons_of_mem p hq))]
    omega

-- With empty denials it is enough to use the empty pair family. Every
-- nonempty sublist contains a triple and has length at most three.
private theorem triples_ok {E : List Row} (len : E.length ≤ 3)
    (sorted : E.Pairwise (fun p q => number p ≤ number q))
    (triples : ∀ p ∈ E, p.card = 3) : Feasible ∅ ∅ E := by
  refine ⟨sorted, fun p hp => (triples p hp).ge, ?_⟩
  rintro U sub W ⟨inside, _, bad⟩
  have empty : W = ∅ := by simpa using inside
  rw [empty] at bad
  simp only [empty_union, empty_inter, card_empty, Nat.add_zero] at bad
  have short : U.length ≤ 3 := sub.length_le.trans len
  cases U with
  | nil => simp at bad
  | cons p ps =>
    have hp : p ∈ p :: ps := List.mem_cons_self
    have inc : p ⊆ (p :: ps).toFinset.biUnion id := by
      intro i hi
      exact mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, hi⟩
    exact bad.not_ge (short.trans ((triples p (sub.subset hp)).ge.trans (card_le_card inc)))

-- The total shortfall from seven full columns is b. The other six
-- columns contribute at most 42, so each column has at least 7-b entries.
private theorem exact_range (xs : List ℕ) (E : List Row) (b : ℕ)
    (pre : (xs.map (fun n => (mask n).card)).sum + 3 * E.length + b = 49)
    (triples : ∀ p ∈ E, p.card = 3)
    (upper : ∀ i, uses (xs ++ E.map number) i ≤ 7) :
    RangeOK (uses xs) E b := by
  have tail := triple_sum E triples
  have total : (∑ i, uses (xs ++ E.map number) i) + b = 49 := by
    have e : (E.map number).map (fun n => (mask n).card) = E.map card := by
      simp only [List.map_map, Function.comp_def, cast_number]
    rw [sum_uses, List.map_append, List.sum_append, e, tail]
    exact pre
  intro i
  have others : (∑ j ∈ univ.erase i, uses (xs ++ E.map number) j) ≤ 42 := by
    calc
      _ ≤ ∑ _j ∈ univ.erase i, (7 : ℕ) := sum_le_sum fun j _ => upper j
      _ = 42 := by
        rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← add_sum_erase _ (uses (xs ++ E.map number)) (mem_univ i)] at total
  rw [← uses_append, tail]
  exact ⟨upper i, by omega⟩

theorem path16 (s : List ℕ) (hs : s ∈ bases) (n : 16 ≤ s.length ∧ s.length ≤ 19)
    (a : ℕ) (ha : a ∈ bits) (E : List Row) (len : E.length = 19 - s.length)
    (sorted : E.Pairwise (fun p q => number p ≤ number q))
    (triples : ∀ p ∈ E, p.card = 3)
    (upper : ∀ i, uses ((127 :: (s ++ [a])) ++ E.map number) i ≤ 7) :
    pack ((127 :: (s ++ [a])) ++ E.map number) ∈ run s a := by
  let xs := 127 :: (s ++ [a])
  let b := s.length - 16
  have pre : (xs.map (fun m => (mask m).card)).sum + 3 * E.length + b = 49 := by
    have full : (mask 127).card = 7 := by decide +kernel
    simp only [xs, List.map_cons, List.map_append, List.map_nil, List.sum_cons,
      List.sum_append, List.sum_nil, full, (base16 s hs).2, (single_ok a ha).2]
    omega
  have feas := triples_ok (E := E) (by omega) sorted triples
  have budget : (E.map card).sum ≤ 3 * E.length + b := by
    rw [triple_sum E triples]
    exact Nat.le_add_right _ _
  have init : first (offers b) b (bans []) = true := first_ok ⟨b, by omega⟩
  have cover := initial (v := []) feas budget rfl init
  have path := explore_ok feas budget (safe ∅ ∅ b) cover (pack xs)
    (exact_range xs E b pre triples upper) (by omega)
  rw [prefix_charge xs (prefix_bound hs ha), len] at path
  simpa only [run, b, xs, pack, List.foldl_append] using path

theorem impossible16 (s : List ℕ) (hs : s ∈ bases) (n : 16 ≤ s.length ∧ s.length ≤ 19)
    (a : ℕ) (ha : a ∈ bits) (E : List Row) (len : E.length = 19 - s.length)
    (sorted : E.Pairwise (fun p q => number p ≤ number q))
    (triples : ∀ p ∈ E, p.card = 3)
    (upper : ∀ i, uses ((127 :: (s ++ [a])) ++ E.map number) i ≤ 7) :
    Unit21.Impossible (pack ((127 :: (s ++ [a])) ++ E.map number)) :=
  checked s hs a ha _ (path16 s hs n a ha E len sorted triples upper)

-- A single equality of sums for arbitrary mask weights transports both
-- the seven column counts and the histogram. No row ordering is assumed.
theorem close16 (G : SimpleGraph (Fin 21)) (P : Fin 21 → Row)
    (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (τ : Equiv.Perm (Fin 7)) (s : List ℕ) (hs : s ∈ bases) (n : 16 ≤ s.length ∧ s.length ≤ 19)
    (a : ℕ) (ha : a ∈ bits) (E : List Row) (len : E.length = 19 - s.length)
    (sorted : E.Pairwise (fun p q => number p ≤ number q))
    (triples : ∀ p ∈ E, p.card = 3)
    (eq : ∀ f : ℕ → ℕ, (((127 :: (s ++ [a])) ++ E.map number).map f).sum =
      ∑ i, f (number ((P i).map τ.toEmbedding))) : False := by
  let xs := (127 :: (s ++ [a])) ++ E.map number
  have upper (y : Fin 7) : uses xs y ≤ 7 := by
    let I := univ.filter fun i => τ.symm y ∈ P i
    have independent : Gᶜ.IsClique I := by
      intro i hi j hj ne
      exact ⟨ne, fun e => disjoint_left.mp (apart i j e)
        (mem_filter.mp hi).2 (mem_filter.mp hj).2⟩
    have bound := (hall I independent).trans (card_le_univ _)
    rw [Fintype.card_fin] at bound
    have count : uses xs y = I.card := by
      unfold uses xs
      rw [eq]
      simp only [I, cast_number, mem_map_equiv, sum_boole, Nat.cast_id]
    exact count.trans_le bound
  have no : Unit21.Impossible (pack xs) := impossible16 s hs n a ha E len sorted triples upper
  have length : xs.length = 21 := by
    simp only [xs,List.length_append,List.length_cons,List.length_nil,List.length_map]
    omega
  have small : ∀ m ∈ xs, m < 128 := by
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · exact prefix_bound hs ha m h
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
    exact Nat.lt_succ_of_le (number_le p)
  have same : hist (move τ P) = hist (Unit21.rows (pack xs)) := by
    rw [pack_ok xs length small]
    exact (eq (fun m => 32 ^ (127 - m))).symm
  obtain ⟨σ, align⟩ := hist_reindex same
  unfold move at align
  apply no (G.comap σ)
    (CliqueFree.comap (SimpleGraph.Embedding.comap σ.toEmbedding G).isContained tri)
  · intro i j e
    rw [← align i, ← align j]
    exact (disjoint_map _).mpr (apart _ _ e)
  · intro I free
    have independent : Gᶜ.IsClique (I.map σ.toEmbedding) := by
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact ⟨ne, (free hi hj (fun e => ne (congrArg σ e))).2⟩
    have moved : ((I.map σ.toEmbedding).biUnion P).map τ.toEmbedding =
        I.biUnion (Unit21.rows (pack xs)) := by
      ext y
      simp only [mem_map_equiv, mem_biUnion]
      constructor
      · rintro ⟨v, hv, ha⟩
        refine ⟨σ.symm v, hv, ?_⟩
        rw [← align, Equiv.apply_symm_apply]
        exact mem_map_equiv.mpr ha
      · rintro ⟨i, hi, ha⟩
        refine ⟨σ i, by simpa using hi, ?_⟩
        rw [← align] at ha
        exact mem_map_equiv.mp ha
    have bound := hall _ independent
    rw [card_map, ← card_map τ.toEmbedding, moved] at bound
    exact bound

end Pair21.Trial.PackedOne
end

section
open Finset SimpleGraph Singleton20 Pair21 Pair21.Trial.PackedOne
open scoped Classical

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H2_R1.H2 := by
  intro F A tri noSeven sz apart cols hall _degree _cover _copies m δ pairs triples single
  have low : 16 ≤ m 2 := by omega
  have high : m 2 ≤ 19 := by omega
  have count3 : m 3 = 19 - m 2 := by omega
  obtain ⟨t,_,d,_,h,_,_,p⟩ := lift20 F A tri noSeven (fun i => (sz i).1) apart cols hall
  have cap : Capacity (liftRows A) := by
    intro I meet
    apply h
    intro i hi j hj ne
    exact ⟨ne, fun e => meet i hi j hj (d i j e)⟩
  obtain ⟨σ,s,hs,len,packed⟩ := normalize16 (liftRows A) cap (m 2) low high p
  obtain ⟨a,ha,E,l,order,degree,eq⟩ := arrange A sz single (19 - m 2) count3 σ s packed
  exact close16 _ _ t d h σ s hs ⟨by omega,by omega⟩ a ha E (by omega) order degree eq
end
