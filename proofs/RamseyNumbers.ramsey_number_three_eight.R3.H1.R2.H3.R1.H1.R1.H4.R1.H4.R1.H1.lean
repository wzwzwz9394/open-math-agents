import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

-- Credit: @lfzax
/- The doubletons form a four-cycle. Rename its vertices, classify the
triples by how they meet the cycle, and use the outer three column sums
to generate the possible completions. Permutations reduce these to 313
families. In each, add an isolated vertex with all seven labels. Every
independent set must still see at least its cardinality in labels, which
the finite edge searches below contradict. All lists of representatives,
permutations and search witnesses are checked in the kernel. -/

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8ea7b1ad51853f1dadfb8a090b6324e4ce1f151/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H2.R1.H2.lean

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
end

section
-- The extension of a partial relabelling adapts the argument of @OrcaWhisper.
open Finset
namespace Singleton20

private theorem cycle_other {a : Fin 7} {p : Finset (Fin 7)}
    (hp : p.card = 2) (ha : a ∈ p) : ∃ b, a ≠ b ∧ p = {a,b} := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp hp
  rcases mem_insert.mp ha with h | h
  · rw [h]
    exact ⟨y,ne,rfl⟩
  · rw [mem_singleton.mp h]
    exact ⟨x,ne.symm,pair_comm _ _⟩

/-- Choose one label a and its neighbours b,c. The fourth label d
cannot meet a and must have two neighbours, so it meets both b and c. -/
theorem cycle_name (U : Finset (Fin 7)) (P : Finset (Finset (Fin 7)))
    (four : U.card = 4) (count : P.card = 4)
    (size : ∀ p ∈ P, p.card = 2) (inside : ∀ p ∈ P, p ⊆ U)
    (deg : ∀ a ∈ U, (P.filter (fun p => a ∈ p)).card = 2) :
    ∃ a b c d : Fin 7, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      U = {a,b,c,d} ∧ P = {{a,b},{a,c},{b,d},{c,d}} := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨p,q,diff,star⟩ := card_eq_two.mp (deg a ha)
  have hp : p ∈ P ∧ a ∈ p := mem_filter.mp
    (show p ∈ P.filter (fun t => a ∈ t) by rw [star]; exact mem_insert_self _ _)
  have hq : q ∈ P ∧ a ∈ q := mem_filter.mp
    (show q ∈ P.filter (fun t => a ∈ t) by rw [star]; simp)
  obtain ⟨b,ab,rfl⟩ := cycle_other (size p hp.1) hp.2
  obtain ⟨c,ac,rfl⟩ := cycle_other (size q hq.1) hq.2
  have hb : b ∈ U := inside _ hp.1 (by simp)
  have hc : c ∈ U := inside _ hq.1 (by simp)
  have bc : b ≠ c := fun h => diff (by rw [h])
  have three : ({a,b,c} : Finset (Fin 7)).card = 3 :=
    card_triple_eq_three_iff.mpr ⟨ab,ac,bc⟩
  have lt : ({a,b,c} : Finset (Fin 7)).card < U.card := by omega
  obtain ⟨d,hd,out⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [mem_insert,mem_singleton,not_or] at out
  obtain ⟨da,db,dc⟩ := out
  have cover : U = {a,b,c,d} := by
    have sub : ({a,b,c,d} : Finset (Fin 7)) ⊆ U :=
      insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
    have all : ({a,b,c,d} : Finset (Fin 7)).card = 4 :=
      card_eq_four.mpr ⟨a,b,c,d,ab,ac,Ne.symm da,bc,Ne.symm db,Ne.symm dc,rfl⟩
    exact (eq_of_subset_of_card_le sub (four.trans all.symm).le).symm
  have avoid {t} (ht : t ∈ P) (dt : d ∈ t) : a ∉ t := by
    intro at'
    have h : t ∈ P.filter (fun p => a ∈ p) := mem_filter.mpr ⟨ht,at'⟩
    rw [star,mem_insert,mem_singleton] at h
    rcases h with e | e
    · rw [e,mem_insert,mem_singleton] at dt
      exact dt.elim da db
    · rw [e,mem_insert,mem_singleton] at dt
      exact dt.elim da dc
  have opposite : P.filter (fun p => d ∈ p) = {{b,d},{c,d}} := by
    refine eq_of_subset_of_card_le ?_ (card_le_two.trans (deg d hd).ge)
    intro t h
    obtain ⟨ht,dt⟩ := mem_filter.mp h
    obtain ⟨y,dy,ty⟩ := cycle_other (size t ht) dt
    have yt : y ∈ t := by simp [ty]
    have yu := inside t ht yt
    rw [cover] at yu
    simp only [mem_insert,mem_singleton] at yu
    rcases yu with ya | yb | yc | yd
    · exact (avoid ht dt (ya ▸ yt)).elim
    · rw [ty,yb,pair_comm d b]
      exact mem_insert_self _ _
    · rw [ty,yc,pair_comm d c]
      simp
    · exact (dy yd.symm).elim
  have dis : Disjoint (P.filter (fun p => a ∈ p)) (P.filter (fun p => d ∈ p)) := by
    refine disjoint_left.mpr fun t ht hu => ?_
    exact avoid (mem_filter.mp hu).1 (mem_filter.mp hu).2 (mem_filter.mp ht).2
  have both : P.filter (fun p => a ∈ p) ∪ P.filter (fun p => d ∈ p) = P := by
    apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    exact le_of_eq (by rw [card_union_of_disjoint dis,deg a ha,deg d hd,count])
  rw [star,opposite,insert_union,singleton_union] at both
  exact ⟨a,b,c,d,ab,ac,Ne.symm da,bc,Ne.symm db,Ne.symm dc,cover,both.symm⟩

theorem cycle_permutation {a b c d : Fin 7} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ σ : Equiv.Perm (Fin 7), σ a = 0 ∧ σ b = 1 ∧ σ c = 2 ∧ σ d = 3 := by
  have inj : Function.Injective (![a,b,c,d] : Fin 4 → Fin 7) := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair
    (![a,b,c,d] : Fin 4 → Fin 7) (Fin.castLE (by decide : 4 ≤ 7))
    inj (fun _ _ h => Fin.ext (congrArg (fun x : Fin 7 => x.val) h))
  exact ⟨σ,hs 0,hs 1,hs 2,hs 3⟩

theorem cycle_normalize (U : Finset (Fin 7)) (P : Finset (Finset (Fin 7)))
    (four : U.card = 4) (count : P.card = 4)
    (size : ∀ p ∈ P, p.card = 2) (inside : ∀ p ∈ P, p ⊆ U)
    (deg : ∀ a ∈ U, (P.filter (fun p => a ∈ p)).card = 2) :
    ∃ σ : Equiv.Perm (Fin 7), U.map σ.toEmbedding = {0,1,2,3} ∧
      P.image (fun p => p.map σ.toEmbedding) = {{0,1},{0,2},{1,3},{2,3}} := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,labels,pairs⟩ :=
    cycle_name U P four count size inside deg
  obtain ⟨σ,ha,hb,hc,hd⟩ := cycle_permutation ab ac ad bc bd cd
  exact ⟨σ,by simp [labels,ha,hb,hc,hd],by simp [pairs,ha,hb,hc,hd]⟩

end Singleton20
end

section
open Finset SimpleGraph Singleton20
namespace CycleSeven

/-- Distinct representative rows give distinct preimages in the lifted
family. Pull back the lifted graph along this embedding and transport
the Hall bound along the permutation of labels. -/
theorem family_transfer (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (x : Fin 7 → Fin 20) (tri : F.CliqueFree 3) (noSeven : Fᶜ.CliqueFree 7)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card)
    (single : ∀ a, A (x a) = {a}) (σ : Equiv.Perm (Fin 7)) (p : ℕ) :
    let P := (univ.filter (fun i => (A i).card = 2)).image A
    let T := (univ.filter (fun i => (A i).card = 3)).image A
    (∀ i, Unit21.rows p i ∈ insert univ
      (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        (P.image (fun q => q.map σ.toEmbedding)) ∪
        (T.image (fun t => t.map σ.toEmbedding)))) →
    Function.Injective (Unit21.rows p) → Unit21.Impossible p → False := by
  intro P T covered distinct impossible
  have pre (i : Fin 21) :
      ∃ j : Fin 21, (liftRows A j).map σ.toEmbedding = Unit21.rows p i := by
    have old {S : Finset (Fin 20)}
        (h : Unit21.rows p i ∈ (S.image A).image (fun t => t.map σ.toEmbedding)) :
        ∃ j : Fin 21, (liftRows A j).map σ.toEmbedding = Unit21.rows p i := by
      obtain ⟨t,ht,eq⟩ := mem_image.mp h
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      exact ⟨j.succ,eq⟩
    rcases mem_insert.mp (covered i) with full | rest
    · refine ⟨0,?_⟩
      rw [full]
      change (univ : Finset (Fin 7)).map σ.toEmbedding = univ
      exact eq_of_subset_of_card_le (subset_univ _) (le_of_eq (by rw [card_map]))
    rcases mem_union.mp rest with left | ht
    · rcases mem_union.mp left with hs | hp
      · obtain ⟨a,_,ha⟩ := mem_image.mp hs
        refine ⟨(x (σ.symm a)).succ,?_⟩
        change (A (x (σ.symm a))).map σ.toEmbedding = Unit21.rows p i
        rw [single,map_singleton]
        change ({σ (σ.symm a)} : Finset (Fin 7)) = Unit21.rows p i
        rw [Equiv.apply_symm_apply]
        exact ha
      · exact old hp
    · exact old ht
  let f := fun i => Classical.choose (pre i)
  have align (i) : (liftRows A (f i)).map σ.toEmbedding = Unit21.rows p i :=
    Classical.choose_spec (pre i)
  have inj : Function.Injective f := by
    intro i j h
    apply distinct
    rw [← align i,← align j,h]
  let e : Fin 21 ↪ Fin 21 := ⟨f,inj⟩
  have dis : ∀ i j, (liftGraph F).Adj i j → Disjoint (liftRows A i) (liftRows A j) := by
    intro i j edge
    cases i using Fin.cases with
    | zero => exact False.elim edge
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim edge
      | succ j => exact apart i j edge
  apply impossible ((liftGraph F).comap e)
    (CliqueFree.comap (SimpleGraph.Embedding.comap e (liftGraph F)).isContained (lift_tri F tri))
  · intro i j edge
    rw [← align i,← align j]
    exact (disjoint_map _).mpr (dis (f i) (f j) edge)
  · intro I free
    have independent : (liftGraph F)ᶜ.IsClique (I.map e) := by
      intro v hv w hw ne
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
      exact ⟨ne,(free hi hj (fun h => ne (congrArg e h))).2⟩
    have sub : ((I.map e).biUnion (liftRows A)).map σ.toEmbedding ⊆
        I.biUnion (Unit21.rows p) := by
      intro y hy
      obtain ⟨z,hz,zy⟩ := mem_map.mp hy
      obtain ⟨v,hv,zv⟩ := mem_biUnion.mp hz
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      rw [← align i]
      exact mem_map.mpr ⟨z,zv,zy⟩
    have lower := lift_hall F A noSeven hall (I.map e) independent
    have upper := card_le_card sub
    rw [card_map] at lower upper
    exact lower.trans upper

end CycleSeven
end

section
open Finset Singleton20
namespace CycleSeven

def U0 : Finset (Fin 7) := {0,1,2,3}
def P0 : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{2,3}}

/-- The remaining enumeration concerns only the nine triples. The
permutation in a certificate must preserve the four canonical pairs. -/
def FamilyCases : Prop :=
  ∀ T : Finset (Finset (Fin 7)), T.card = 9 →
    (∀ t ∈ T, t.card = 3) →
    (∀ a : Fin 7, (T.filter (fun t => a ∈ t)).card = if a ∈ U0 then 3 else 5) →
    (∀ t ∈ T, (t ∩ U0).card ≤ 2) →
    (let n := fun j : ℕ => (T.filter (fun t => (t ∩ U0).card = j)).card
     (n 0 = 0 ∧ n 1 = 6 ∧ n 2 = 3) ∨ (n 0 = 1 ∧ n 1 = 4 ∧ n 2 = 4)) →
    ∃ (p : ℕ) (τ : Equiv.Perm (Fin 7)),
      P0.image (fun q => q.map τ.toEmbedding) = P0 ∧
      (∀ i, Unit21.rows p i ∈ insert univ
        (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
          P0 ∪ (T.image (fun t => t.map τ.toEmbedding)))) ∧
      Function.Injective (Unit21.rows p) ∧ Unit21.Impossible p

private theorem image_compose (S : Finset (Finset (Fin 7))) (σ τ : Equiv.Perm (Fin 7)) :
    S.image (fun q => q.map (σ.trans τ).toEmbedding) =
      (S.image (fun q => q.map σ.toEmbedding)).image (fun q => q.map τ.toEmbedding) := by
  rw [image_image]
  apply image_congr
  intro q _
  simp only [Function.comp_apply,Finset.map_map]
  rfl

/-- Transfer the triple degrees through the cycle labelling. The pairs
use two slots on the cycle and none on the three outside labels. -/
private theorem triple_columns (U : Finset (Fin 7)) (P T : Finset (Finset (Fin 7)))
    (inside : ∀ q ∈ P, q ⊆ U)
    (deg : ∀ a ∈ U, (P.filter (fun q => a ∈ q)).card = 2)
    (balance : ∀ a, (P.filter (fun q => a ∈ q)).card +
      (T.filter (fun t => a ∈ t)).card = 5)
    (σ : Equiv.Perm (Fin 7)) (support : U.map σ.toEmbedding = U0) :
    ∀ a : Fin 7, ((T.image (fun t => t.map σ.toEmbedding)).filter (fun t => a ∈ t)).card =
      if a ∈ U0 then 3 else 5 := by
  intro a
  rw [filter_image,card_image_of_injective _ (map_injective σ.toEmbedding)]
  simp only [mem_map_equiv]
  have hit : a ∈ U0 ↔ σ.symm a ∈ U := by rw [← support,mem_map_equiv]
  have old := balance (σ.symm a)
  by_cases h : a ∈ U0
  · rw [if_pos h]
    rw [deg _ (hit.mp h)] at old
    omega
  · rw [if_neg h]
    have none : P.filter (fun q => σ.symm a ∈ q) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro q hq aq
      exact h (hit.mpr (inside q hq aq))
    rw [none,card_empty] at old
    omega

theorem normalize_family : FamilyCases →
    OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro check F A x tri noSeven _sz apart hall _degree _inj single _edges _few
    P T four nine balance span U n data
  obtain ⟨deg,inner,profile⟩ := data
  have size (q) (hq : q ∈ P) : q.card = 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp hi).2
  have inside (q) (hq : q ∈ P) : q ⊆ U := fun _ h => mem_biUnion.mpr ⟨q,hq,h⟩
  obtain ⟨σ,support,base⟩ := cycle_normalize U P span four size inside deg
  change U.map σ.toEmbedding = U0 at support
  change P.image (fun q => q.map σ.toEmbedding) = P0 at base
  let R := T.image (fun t => t.map σ.toEmbedding)
  have card : R.card = 9 := (card_image_of_injective _ (map_injective σ.toEmbedding)).trans nine
  have triples (t) (ht : t ∈ R) : t.card = 3 := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    rw [card_map]
    exact (mem_filter.mp hi).2
  have same (s : Finset (Fin 7)) :
      (s.map σ.toEmbedding ∩ U0).card = (s ∩ U).card := by
    rw [← support,← map_inter,card_map]
  have limit (t) (ht : t ∈ R) : (t ∩ U0).card ≤ 2 := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    rw [same]
    exact inner s hs
  have columns := triple_columns U P T inside deg balance σ support
  obtain ⟨p,τ,fixPairs,covered,distinct,impossible⟩ := check R card triples columns limit (by
    intro k
    have amount (j : ℕ) : k j = n j := by
      dsimp only [k,n,R]
      rw [filter_image,card_image_of_injective _ (map_injective σ.toEmbedding)]
      simp only [same]
    rw [amount 0,amount 1,amount 2]
    exact profile)
  have pairs : P.image (fun q => q.map (σ.trans τ).toEmbedding) = P0 := by
    rw [image_compose,base,fixPairs]
  have tails : T.image (fun t => t.map (σ.trans τ).toEmbedding) =
      R.image (fun t => t.map τ.toEmbedding) := image_compose T σ τ
  refine family_transfer F A x tri noSeven apart hall single (σ.trans τ) p ?_ distinct impossible
  rw [pairs,tails]
  exact covered

end CycleSeven
end

section
open Finset
namespace CycleSeven

def inside4 : Finset (Fin 7) := {0,1,2,3}
def outside3 : Finset (Fin 7) := {4,5,6}

def side (k : ℕ) : Finset (Finset (Fin 7)) :=
  ((univ : Finset (Fin 7)).powersetCard 3).filter fun t => (t ∩ inside4).card = k

theorem mem_side {t : Finset (Fin 7)} {k : ℕ} :
    t ∈ side k ↔ t.card = 3 ∧ (t ∩ inside4).card = k := by
  simp [side, mem_powersetCard]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem side_sizes : side 0 = {outside3} ∧ (side 1).card = 12 ∧ (side 2).card = 18 := by
  decide +kernel

theorem disjoint_sides {i j : ℕ} (ne : i ≠ j) : Disjoint (side i) (side j) :=
  disjoint_left.mpr fun _ hi hj =>
    ne ((mem_side.mp hi).2.symm.trans (mem_side.mp hj).2)

section

variable (T : Finset (Finset (Fin 7))) (nine : T.card = 9)
    (size : ∀ t ∈ T, t.card = 3) (bound : ∀ t ∈ T, (t ∩ inside4).card ≤ 2)
    (counts :
      let n := fun k : ℕ => (T.filter (fun t => (t ∩ inside4).card = k)).card
      (n 0 = 0 ∧ n 1 = 6 ∧ n 2 = 3) ∨ (n 0 = 1 ∧ n 1 = 4 ∧ n 2 = 4))

include nine size bound counts

/-- Separate the two nonzero intersection classes. The only triple
in the zero class, when present, is the complement of the four-cycle. -/
theorem split_sides :
    (∃ X ∈ (side 1).powersetCard 6, ∃ Y ∈ (side 2).powersetCard 3, T = X ∪ Y) ∨
    (∃ X ∈ (side 1).powersetCard 4, ∃ Y ∈ (side 2).powersetCard 4,
      T = insert outside3 (X ∪ Y)) := by
  let B := fun k : ℕ => T.filter fun t => (t ∩ inside4).card = k
  have sub (k : ℕ) : B k ⊆ side k := by
    intro t ht
    obtain ⟨h,eq⟩ := mem_filter.mp ht
    exact mem_side.mpr ⟨size t h,eq⟩
  have parts : T = B 0 ∪ (B 1 ∪ B 2) := by
    ext t
    simp only [B, mem_union, mem_filter]
    constructor
    · intro ht
      have := bound t ht
      have cut : (t ∩ inside4).card = 0 ∨ (t ∩ inside4).card = 1 ∨
          (t ∩ inside4).card = 2 := by omega
      rcases cut with h | h | h
      · exact .inl ⟨ht,h⟩
      · exact .inr (.inl ⟨ht,h⟩)
      · exact .inr (.inr ⟨ht,h⟩)
    · rintro (⟨ht,_⟩ | ⟨ht,_⟩ | ⟨ht,_⟩) <;> exact ht
  change ((B 0).card = 0 ∧ (B 1).card = 6 ∧ (B 2).card = 3) ∨
    ((B 0).card = 1 ∧ (B 1).card = 4 ∧ (B 2).card = 4) at counts
  rcases counts with ⟨z,hx,hy⟩ | ⟨z,hx,hy⟩
  · rw [card_eq_zero.mp z,empty_union] at parts
    exact .inl ⟨B 1,mem_powersetCard.mpr ⟨sub 1,hx⟩,
      B 2,mem_powersetCard.mpr ⟨sub 2,hy⟩,parts⟩
  · have zero : B 0 = {outside3} := by
      apply eq_of_subset_of_card_le
      · rw [← side_sizes.1]
        exact sub 0
      · rw [card_singleton,z]
    rw [zero,singleton_union] at parts
    exact .inr ⟨B 1,mem_powersetCard.mpr ⟨sub 1,hx⟩,
      B 2,mem_powersetCard.mpr ⟨sub 2,hy⟩,parts⟩

/-- A predicate checked on the two finite products applies to T.
Column conditions can be part of Q, so impossible loads need no certificate. -/
theorem cover_sides {Q : Finset (Finset (Fin 7)) → Prop}
    (plain : ∀ X ∈ (side 1).powersetCard 6, ∀ Y ∈ (side 2).powersetCard 3, Q (X ∪ Y))
    (extra : ∀ X ∈ (side 1).powersetCard 4, ∀ Y ∈ (side 2).powersetCard 4,
      Q (insert outside3 (X ∪ Y))) : Q T := by
  rcases split_sides T nine size bound counts with ⟨X,hx,Y,hy,eq⟩ | ⟨X,hx,Y,hy,eq⟩
  · rw [eq]
    exact plain X hx Y hy
  · rw [eq]
    exact extra X hx Y hy

end
end CycleSeven
end

section
open Finset
namespace CycleSeven

def Solved (T : Finset (Finset (Fin 7))) : Prop :=
    ∃ (p : ℕ) (τ : Equiv.Perm (Fin 7)),
      P0.image (fun q => q.map τ.toEmbedding) = P0 ∧
      (∀ i, Unit21.rows p i ∈ insert univ
        (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
          P0 ∪ (T.image (fun t => t.map τ.toEmbedding)))) ∧
      Function.Injective (Unit21.rows p) ∧ Unit21.Impossible p

def Cols (T : Finset (Finset (Fin 7))) : Prop :=
  ∀ a : Fin 7, (T.filter (fun t => a ∈ t)).card = if a ∈ U0 then 3 else 5

def Joined (z : ℕ) (X Y : Finset (Finset (Fin 7))) :=
  if z = 0 then X ∪ Y else insert outside3 (X ∪ Y)

def Ready (z : ℕ) (X : Finset (Finset (Fin 7))) : Prop :=
  ∀ Y ∈ (side 2).powersetCard (3 + z), Cols (Joined z X Y) → Solved (Joined z X Y)

/-- A witness for the renamed family pulls back by composing the
renaming with the permutation in the witness. -/
theorem pull_solved (T : Finset (Finset (Fin 7))) (σ : Equiv.Perm (Fin 7))
    (hp : P0.image (fun p => p.map σ.toEmbedding) = P0)
    (done : Solved (T.image fun t => t.map σ.toEmbedding)) : Solved T := by
  obtain ⟨p,τ,fixPairs,covered,distinct,impossible⟩ := done
  have compose (S : Finset (Finset (Fin 7))) :
      S.image (fun q => q.map (σ.trans τ).toEmbedding) =
        (S.image (fun q => q.map σ.toEmbedding)).image (fun q => q.map τ.toEmbedding) := by
    rw [image_image]
    apply image_congr
    intro q _
    simp only [Function.comp_apply,Finset.map_map]
    rfl
  refine ⟨p,σ.trans τ,?_,?_,distinct,impossible⟩
  · rw [compose,hp,fixPairs]
  · rw [compose T]
    exact covered

theorem push_cols (T : Finset (Finset (Fin 7))) (σ : Equiv.Perm (Fin 7))
    (hu : U0.map σ.toEmbedding = U0) (cols : Cols T) :
    Cols (T.image fun t => t.map σ.toEmbedding) := by
  intro a
  rw [filter_image,card_image_of_injective _ (map_injective σ.toEmbedding)]
  simp only [mem_map_equiv]
  have same : σ.symm a ∈ U0 ↔ a ∈ U0 := by
    rw [← mem_map_equiv (f := σ),hu]
  simpa only [same] using cols (σ.symm a)

private theorem push_side (σ : Equiv.Perm (Fin 7)) (hu : U0.map σ.toEmbedding = U0)
    {k : ℕ} {t : Finset (Fin 7)} (ht : t ∈ side k) : t.map σ.toEmbedding ∈ side k := by
  obtain ⟨sz,cut⟩ := mem_side.mp ht
  apply mem_side.mpr
  constructor
  · rw [card_map,sz]
  · change (t.map σ.toEmbedding ∩ U0).card = k
    rw [← hu,← map_inter,card_map]
    exact cut

/-- Only one triple misses the cycle. Thus it is fixed by every
permutation preserving the cycle labels. -/
private theorem fix_outside (σ : Equiv.Perm (Fin 7)) (hu : U0.map σ.toEmbedding = U0) :
    outside3.map σ.toEmbedding = outside3 := by
  have h : outside3 ∈ side 0 := by rw [side_sizes.1]; exact mem_singleton_self _
  have moved := push_side σ hu h
  rw [side_sizes.1] at moved
  exact mem_singleton.mp moved

theorem pull_ready (z : ℕ) (X : Finset (Finset (Fin 7))) (σ : Equiv.Perm (Fin 7))
    (hu : U0.map σ.toEmbedding = U0)
    (hp : P0.image (fun p => p.map σ.toEmbedding) = P0)
    (done : Ready z (X.image fun p => p.map σ.toEmbedding)) : Ready z X := by
  intro Y hy cols
  have allowed : (Y.image fun t => t.map σ.toEmbedding) ∈ (side 2).powersetCard (3 + z) := by
    obtain ⟨sub,count⟩ := mem_powersetCard.mp hy
    refine mem_powersetCard.mpr ⟨?_,(card_image_of_injective _ (map_injective σ.toEmbedding)).trans count⟩
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact push_side σ hu (sub hs)
  have join : (Joined z X Y).image (fun t => t.map σ.toEmbedding) =
      Joined z (X.image fun t => t.map σ.toEmbedding) (Y.image fun t => t.map σ.toEmbedding) := by
    by_cases hz : z = 0
    · simp only [Joined,if_pos hz,image_union]
    · simp only [Joined,if_neg hz,image_insert,image_union,fix_outside σ hu]
  have moved := push_cols _ σ hu cols
  apply pull_solved _ σ hp
  rw [join] at moved ⊢
  exact done _ allowed moved

theorem assemble
    (plain : ∀ X ∈ (side 1).powersetCard 6, Ready 0 X)
    (extra : ∀ X ∈ (side 1).powersetCard 4, Ready 1 X) : FamilyCases := by
  intro T nine size cols bound counts
  have finish : Cols T → Solved T :=
    cover_sides (Q := fun S => Cols S → Solved S) T nine size bound counts
      (fun X hx Y hy => plain X hx Y hy)
      (fun X hx Y hy => extra X hx Y hy)
  exact finish cols

end CycleSeven
end

section
noncomputable section
open Finset
namespace CycleSeven.Orbit

abbrev R := Finset (Fin 7)
abbrev S := Finset R

def pick : ℕ → List R → List (List R)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, p::ps => (pick k ps).map (p :: ·) ++ pick (k+1) ps

theorem pick_ok (xs : List R) (A : S) (k : ℕ)
    (sub : A ⊆ xs.toFinset) (hk : A.card = k) :
    ∃ ys ∈ pick k xs, ys.toFinset = A := by
  induction xs generalizing A k with
  | nil =>
    have eq : A = ∅ := subset_empty.mp (by simpa using sub)
    subst A
    simp at hk
    subst k
    exact ⟨[],by simp [pick],by simp⟩
  | cons p ps ih =>
    cases k with
    | zero =>
      exact ⟨[],by simp [pick],by rw [card_eq_zero.mp hk]; simp⟩
    | succ k =>
      rw [List.toFinset_cons] at sub
      by_cases yes : p ∈ A
      · have le : A.erase p ⊆ ps.toFinset := by
          intro a ha
          obtain ⟨ne,mem⟩ := mem_erase.mp ha
          exact (mem_insert.mp (sub mem)).resolve_left ne
        obtain ⟨ys,hy,eq⟩ := ih (A.erase p) k le (by rw [card_erase_of_mem yes,hk,Nat.succ_sub_one])
        refine ⟨p::ys,?_,by rw [List.toFinset_cons,eq,insert_erase yes]⟩
        rw [pick]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨ys,hy,rfl⟩)
      · have le : A ⊆ ps.toFinset := by
          intro a ha
          exact (mem_insert.mp (sub ha)).resolve_left (fun h => yes (h ▸ ha))
        obtain ⟨ys,hy,eq⟩ := ih A (k+1) le hk
        refine ⟨ys,?_,eq⟩
        rw [pick]
        exact List.mem_append_right _ hy

structure Sym where
  perm : Equiv.Perm (Fin 7)
  inner : U0.map perm.toEmbedding = U0
  edges : P0.image (fun p => p.map perm.toEmbedding) = P0

def decode (q : ℕ) (i : Fin 7) : Fin 7 :=
  ⟨((q >>> (3*i.val)) % 8) % 7, Nat.mod_lt _ (by decide)⟩

def bij (q : ℕ) (inj : ∀ i j, decode q i = decode q j → i = j) : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective (decode q)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun {i j} => inj i j,rfl⟩)

def shift (τ : Sym) (A : S) : S :=
  A.image (fun p => p.map τ.perm.toEmbedding)

def Reach (tab : List S) (X : S) : Prop := ∃ τ : Sym, shift τ X ∈ tab

def test (syms : List Sym) (tab : List S) (xs : List R) (w : ℕ) : Bool :=
  match syms[w % 64]?, tab[w / 64]? with
  | some τ, some a => decide (shift τ xs.toFinset = a)
  | _, _ => false

def traceOk (syms : List Sym) (tab : List S) : List (List R) → List ℕ → Bool
  | [],[] => true
  | xs::ls, w::ws => test syms tab xs w && traceOk syms tab ls ws
  | _,_ => false

theorem trace_sound (syms : List Sym) (tab : List S) {ls : List (List R)} {ws : List ℕ}
    (h : traceOk syms tab ls ws = true) : ∀ t ∈ ls, Reach tab t.toFinset := by
  induction ls generalizing ws with
  | nil => simp
  | cons xs ls ih =>
    cases ws with
    | nil => simp [traceOk] at h
    | cons w ws =>
      rw [traceOk, Bool.and_eq_true] at h
      intro t ht
      rcases List.mem_cons.mp ht with rfl|mem
      · have e := h.1
        unfold test at e
        split at e
        · rename_i τ a _ ea
          exact ⟨τ,(of_decide_eq_true e).symm ▸ List.mem_of_getElem? ea⟩
        · contradiction
      · exact ih h.2 t mem

end CycleSeven.Orbit
end
end

section
noncomputable section
open Finset
namespace CycleSeven.Orbit

def s0 : Sym :=
  ⟨bij 1754760 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s1 : Sym :=
  ⟨bij 1525384 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s2 : Sym :=
  ⟨bij 1726088 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s3 : Sym :=
  ⟨bij 1267336 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s4 : Sym :=
  ⟨bij 1468040 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s5 : Sym :=
  ⟨bij 1238664 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s6 : Sym :=
  ⟨bij 1754704 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s7 : Sym :=
  ⟨bij 1525328 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s8 : Sym :=
  ⟨bij 1726032 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s9 : Sym :=
  ⟨bij 1267280 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s10 : Sym :=
  ⟨bij 1467984 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s11 : Sym :=
  ⟨bij 1238608 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s12 : Sym :=
  ⟨bij 1754305 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s13 : Sym :=
  ⟨bij 1524929 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s14 : Sym :=
  ⟨bij 1725633 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s15 : Sym :=
  ⟨bij 1266881 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s16 : Sym :=
  ⟨bij 1467585 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s17 : Sym :=
  ⟨bij 1238209 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s18 : Sym :=
  ⟨bij 1754137 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s19 : Sym :=
  ⟨bij 1524761 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s20 : Sym :=
  ⟨bij 1725465 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s21 : Sym :=
  ⟨bij 1266713 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s22 : Sym :=
  ⟨bij 1467417 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s23 : Sym :=
  ⟨bij 1238041 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s24 : Sym :=
  ⟨bij 1753794 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s25 : Sym :=
  ⟨bij 1524418 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s26 : Sym :=
  ⟨bij 1725122 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s27 : Sym :=
  ⟨bij 1266370 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s28 : Sym :=
  ⟨bij 1467074 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s29 : Sym :=
  ⟨bij 1237698 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s30 : Sym :=
  ⟨bij 1753626 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s31 : Sym :=
  ⟨bij 1524250 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s32 : Sym :=
  ⟨bij 1724954 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s33 : Sym :=
  ⟨bij 1266202 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s34 : Sym :=
  ⟨bij 1466906 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s35 : Sym :=
  ⟨bij 1237530 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s36 : Sym :=
  ⟨bij 1753227 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s37 : Sym :=
  ⟨bij 1523851 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s38 : Sym :=
  ⟨bij 1724555 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s39 : Sym :=
  ⟨bij 1265803 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s40 : Sym :=
  ⟨bij 1466507 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s41 : Sym :=
  ⟨bij 1237131 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s42 : Sym :=
  ⟨bij 1753171 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s43 : Sym :=
  ⟨bij 1523795 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s44 : Sym :=
  ⟨bij 1724499 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s45 : Sym :=
  ⟨bij 1265747 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s46 : Sym :=
  ⟨bij 1466451 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def s47 : Sym :=
  ⟨bij 1237075 (by decide +kernel),by decide +kernel,by decide +kernel⟩

def symmetries : List Sym := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47]

def choices : List R := [{0,4,5},{1,4,5},{2,4,5},{3,4,5},{0,4,6},{1,4,6},{2,4,6},{3,4,6},{0,5,6},{1,5,6},{2,5,6},{3,5,6}]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 7000000 in
theorem choices_ok : choices.toFinset = side 1 := by decide +kernel

end CycleSeven.Orbit
end
end

section
noncomputable section
open Finset
namespace CycleSeven.Orbit

def xs0 : List S := [
    {{0,4,5},{1,4,5},{2,4,5},{3,4,5},{0,4,6},{1,4,6}},
    {{0,4,5},{1,4,5},{2,4,5},{3,4,5},{0,4,6},{3,4,6}},
    {{0,4,5},{1,4,5},{2,4,5},{3,4,5},{0,4,6},{0,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{3,4,5},{0,4,6},{1,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{3,4,5},{0,4,6},{3,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,4,6},{2,4,6}},
    {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,4,6},{3,4,6}},
    {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,4,6},{0,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,4,6},{1,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,4,6},{2,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,4,6},{3,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{3,4,6},{0,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{3,4,6},{1,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{3,4,6},{3,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,5,6},{2,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,5,6},{3,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{1,4,6},{2,4,6},{3,4,6}},
    {{0,4,5},{1,4,5},{2,4,5},{1,4,6},{2,4,6},{1,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{1,4,6},{2,4,6},{3,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{1,4,6},{3,4,6},{1,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{1,4,6},{3,4,6},{2,5,6}},
    {{0,4,5},{1,4,5},{2,4,5},{1,4,6},{3,4,6},{3,5,6}},
    {{0,4,5},{1,4,5},{0,4,6},{1,4,6},{0,5,6},{1,5,6}},
    {{0,4,5},{1,4,5},{0,4,6},{1,4,6},{0,5,6},{2,5,6}},
    {{0,4,5},{1,4,5},{0,4,6},{1,4,6},{0,5,6},{3,5,6}},
    {{0,4,5},{1,4,5},{0,4,6},{1,4,6},{2,5,6},{3,5,6}},
    {{0,4,5},{1,4,5},{0,4,6},{2,4,6},{0,5,6},{3,5,6}},
    {{0,4,5},{1,4,5},{0,4,6},{2,4,6},{1,5,6},{2,5,6}},
    {{0,4,5},{1,4,5},{0,4,6},{2,4,6},{1,5,6},{3,5,6}},
    {{0,4,5},{1,4,5},{0,4,6},{3,4,6},{0,5,6},{3,5,6}},
    {{0,4,5},{1,4,5},{0,4,6},{3,4,6},{1,5,6},{2,5,6}},
    {{0,4,5},{1,4,5},{0,4,6},{3,4,6},{2,5,6},{3,5,6}},
    {{0,4,5},{3,4,5},{0,4,6},{3,4,6},{0,5,6},{3,5,6}},
    {{0,4,5},{3,4,5},{0,4,6},{3,4,6},{1,5,6},{2,5,6}} ]

private def turns0 : List ℕ := [
    0,6,64,128,192,198,256,76,24,194,140,268,216,30,200,270,146,222,258,218,
    224,164,2,8,66,78,26,32,320,384,448,512,576,640,390,454,582,518,646,704,
    768,774,832,450,456,706,896,960,966,1024,898,1088,1094,1152,962,1216,1280,1344,514,584,
    770,1090,1218,1288,968,1286,1222,1350,578,520,776,1096,1282,1224,642,648,834,1154,1346,1352,
    322,386,392,1026,385,332,524,460,652,588,1036,1228,974,1356,1292,1100,910,1164,1112,526,
    1230,1102,782,602,1306,408,780,716,844,792,600,472,664,536,462,972,908,718,474,984,
    1304,986,1368,1240,654,1358,1166,846,666,1370,590,1294,1114,794,538,1242,388,334,1038,410,
    1,449,513,577,641,525,461,653,589,1408,1472,1536,1548,1484,1600,1235,1363,981,1299,1474,
    1481,1664,1728,1792,1799,1538,1666,1856,1920,1742,1984,452,528,1238,1384,1381,1253,1317,999,1550,
    1730,1922,1868,1678,1996,1486,1794,1740,1676,1499,1817,516,464,1366,1256,1602,1802,1986,1998,1820,
    1633,580,656,983,1320,644,592,1302,1001,4,391,1037,1234,1362,980,1298,338,530,658,466,
    594,1106,1170,916,1118,1236,532,1108,788,1312,608,414,786,850,722,798,1310,1374,992,1246,
    1364,660,1172,852,1376,672,606,670,478,542,978,468,914,724,990,480,1300,596,1120,800,
    1248,544,394,1040,340,416,7,455,583,519,647,1229,975,1357,1293,1475,1480,1665,1729,1793,
    1798,531,659,467,595,1478,1414,1542,1554,1606,1490,1668,1544,1862,1926,1990,1748,458,1232,534,
    1390,1387,1323,1259,1005,1732,1556,1928,1874,2002,1684,1796,1608,1992,2004,1627,1826,586,977,662,
    1326,1800,1492,1746,1682,1823,1505,522,1360,470,1262,650,1296,598,1007,10,65,705,769,775,
    833,1101,911,1165,1113,1539,1667,1857,1921,1743,1985,1107,1171,917,1119,1669,1545,1863,1927,1991,
    1749,1860,1866,2048,2112,1896,1902,708,1104,1110,872,869,805,811,741,1924,1930,2114,2127,1949,
    1955,1745,1994,1893,1947,1575,1703,772,913,1174,808,1988,1751,1899,1953,1705,1581,778,1168,919,
    814,836,1116,1122,744,68,129,193,199,257,451,457,707,897,961,967,527,1231,1103,783,
    603,1307,453,529,1239,1385,1237,533,1109,789,1313,609,459,1233,535,1391,709,1105,1111,873,
    132,1383,1389,871,1191,679,685,900,785,791,1193,964,605,1315,681,196,970,1309,611,687,
    202,260,1025,409,1380,1252,1316,998,415,1386,1322,1258,1004,868,804,810,740,1382,1388,870,
    1190,678,684,356,1188,1124,1130,934,676,548,612,484,1254,1324,806,1126,550,620,682,618,
    554,490,1318,1260,812,1132,614,556,996,1002,742,932,486,492,1028,412,418,358,77,899,
    1089,1095,1153,781,717,845,793,1551,1731,1923,1869,1679,1997,787,851,723,799,1733,1557,1929,
    1875,2003,1685,1925,1931,2115,2126,1948,1954,901,784,790,1192,1189,1125,1131,935,1872,1878,2124,
    2060,1884,1890,1681,2006,1945,1881,1563,1767,1092,720,854,1128,2000,1687,1951,1887,1769,1569,1098,
    848,726,1134,1156,796,802,937,80,25,963,1217,1281,1345,601,473,665,537,1487,1795,1741,
    1677,1498,1816,1311,1375,993,1247,1797,1609,1993,2005,1626,1827,1744,1995,1892,1946,1574,1702,965,
    604,1314,680,677,549,613,485,1680,2007,1944,1880,1562,1766,1496,1624,1572,1560,1432,1508,1220,
    476,1378,552,1818,1825,1700,1764,1510,1517,1284,668,995,616,1348,540,1250,488,28,195,141,
    269,217,515,585,771,1091,1219,1289,463,973,909,719,475,985,517,465,1367,1257,1365,661,
    1173,853,1377,673,587,976,663,1327,773,912,1175,809,197,1255,1325,807,1127,551,621,1093,
    721,855,1129,1221,477,1379,553,144,1291,988,675,623,272,220,31,969,1287,1223,1351,1305,
    987,1369,1241,1603,1803,1987,1999,1821,1632,607,671,479,543,1801,1493,1747,1683,1822,1504,1989,
    1750,1898,1952,1704,1580,971,1308,610,686,683,619,555,491,2001,1686,1950,1886,1768,1568,1819,
    1824,1701,1765,1511,1516,1290,989,674,622,1630,1502,1578,1566,1514,1438,1226,1372,482,558,1354,
    1244,546,494,34,201,271,147,223,579,521,777,1097,1283,1225,655,1359,1167,847,667,1371,
    581,657,982,1321,979,469,915,725,991,481,523,1361,471,1263,779,1169,918,815,203,1319,
    1261,813,1133,615,557,1099,849,727,1135,1285,669,994,617,273,1227,1373,483,559,150,226,
    259,219,225,165,643,649,835,1155,1347,1353,591,1295,1115,795,539,1243,645,593,1303,1000,
    1301,597,1121,801,1249,545,651,1297,599,1006,837,1117,1123,745,261,997,1003,743,933,487,
    493,1157,797,803,936,1349,541,1251,489,221,1355,1245,547,495,227,168,3,9,67,79,
    27,33,323,387,393,1027,389,335,1039,411,5,395,1041,341,417,11,69,1029,413,419,
    359,81,29,35 ]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem replay0 : traceOk symmetries xs0 (pick 6 choices) turns0 = true := by
  decide +kernel

theorem reach0 (A : S) (ha : A ∈ (side 1).powersetCard 6) : Reach xs0 A := by
  obtain ⟨le,card⟩ := mem_powersetCard.mp ha
  rw [← choices_ok] at le
  obtain ⟨r,hr,rfl⟩ := pick_ok choices A 6 le card
  exact trace_sound _ _ replay0 r hr

end CycleSeven.Orbit
end
end

section
noncomputable section
open Finset
namespace CycleSeven.Orbit

def xs1 : List S := [
    {{0,4,5},{1,4,5},{2,4,5},{3,4,5}},
    {{0,4,5},{1,4,5},{2,4,5},{0,4,6}},
    {{0,4,5},{1,4,5},{2,4,5},{1,4,6}},
    {{0,4,5},{1,4,5},{2,4,5},{3,4,6}},
    {{0,4,5},{1,4,5},{0,4,6},{1,4,6}},
    {{0,4,5},{1,4,5},{0,4,6},{2,4,6}},
    {{0,4,5},{1,4,5},{0,4,6},{3,4,6}},
    {{0,4,5},{1,4,5},{0,4,6},{0,5,6}},
    {{0,4,5},{1,4,5},{0,4,6},{1,5,6}},
    {{0,4,5},{1,4,5},{0,4,6},{2,5,6}},
    {{0,4,5},{1,4,5},{0,4,6},{3,5,6}},
    {{0,4,5},{1,4,5},{2,4,6},{3,4,6}},
    {{0,4,5},{1,4,5},{2,4,6},{2,5,6}},
    {{0,4,5},{1,4,5},{2,4,6},{3,5,6}},
    {{0,4,5},{3,4,5},{0,4,6},{3,4,6}},
    {{0,4,5},{3,4,5},{0,4,6},{0,5,6}},
    {{0,4,5},{3,4,5},{0,4,6},{1,5,6}},
    {{0,4,5},{3,4,5},{0,4,6},{3,5,6}},
    {{0,4,5},{3,4,5},{1,4,6},{2,4,6}},
    {{0,4,5},{3,4,5},{1,4,6},{1,5,6}},
    {{0,4,5},{3,4,5},{1,4,6},{2,5,6}} ]

private def turns1 : List ℕ := [
    0,64,128,134,192,66,130,136,194,140,76,204,152,142,78,206,154,256,320,384,
    448,512,576,640,396,332,514,460,652,588,704,578,654,768,832,642,590,834,780,258,
    322,386,398,334,706,146,210,82,158,148,212,84,160,321,262,390,454,582,518,646,
    402,710,584,774,660,838,338,520,658,466,594,648,840,596,786,324,264,392,404,712,
    340,385,391,896,960,1024,1030,1088,1152,421,1026,1216,1280,1062,427,1032,1282,1222,1068,1090,
    1060,1066,996,388,394,898,1154,424,430,65,141,449,513,577,641,147,455,583,519,647,
    961,1025,1031,1089,452,458,964,1232,796,802,229,1229,1039,1045,1293,793,603,857,679,516,
    586,1028,1041,605,866,799,863,609,685,580,522,1034,1047,860,611,644,650,1092,1296,681,
    687,68,144,150,232,228,164,170,100,230,166,172,102,397,403,1153,1228,1038,1044,1292,
    908,409,1036,972,1100,1048,415,1042,1102,978,1054,1294,1050,1056,1240,400,406,1156,910,412,
    418,333,711,420,792,602,856,678,408,280,600,472,664,536,356,858,666,804,614,676,
    538,612,484,336,714,422,410,282,358,129,77,515,461,653,589,211,585,775,661,839,
    1027,1217,1281,1063,517,587,1029,1040,604,867,165,1037,973,1101,1049,601,473,665,537,464,
    778,1220,976,476,814,865,811,673,621,656,663,1284,1104,668,675,592,842,1065,1052,540,
    623,132,80,214,168,705,339,426,798,862,608,684,414,357,864,810,672,620,286,606,
    670,478,542,682,618,544,490,708,342,428,416,360,288,135,205,579,655,769,833,83,
    521,659,467,595,1033,1283,1223,1069,581,523,1035,1046,861,610,171,1043,1103,979,1055,859,
    667,805,615,657,662,1285,1105,669,674,607,671,479,543,772,470,1226,982,808,482,836,
    598,1071,1058,617,546,138,208,86,174,193,153,643,591,835,781,159,649,841,597,787,
    1091,1061,1067,997,645,651,1093,1297,680,686,101,1295,1051,1057,1241,677,539,613,485,593,
    843,1064,1053,541,622,683,619,545,491,837,599,1070,1059,616,547,784,790,1000,1244,488,
    494,196,156,162,104,1,67,131,137,195,143,79,207,155,259,323,387,399,335,707,
    149,213,85,161,325,265,393,405,713,341,389,395,899,1155,425,431,69,145,151,233,
    231,167,173,103,401,407,1157,911,413,419,337,715,423,411,283,359,133,81,215,169,
    709,343,429,417,361,289,139,209,87,175,197,157,163,105,4 ]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem replay1 : traceOk symmetries xs1 (pick 4 choices) turns1 = true := by
  decide +kernel

theorem reach1 (A : S) (ha : A ∈ (side 1).powersetCard 4) : Reach xs1 A := by
  obtain ⟨le,card⟩ := mem_powersetCard.mp ha
  rw [← choices_ok] at le
  obtain ⟨r,hr,rfl⟩ := pick_ok choices A 4 le card
  exact trace_sound _ _ replay1 r hr

end CycleSeven.Orbit
end
end

section
open Finset
namespace CycleSeven

def bucket (a : Fin 7) : Finset (Finset (Fin 7)) :=
  (side 2).filter fun t => a ∈ t

def outerHits (S : Finset (Finset (Fin 7))) (a : Fin 7) : ℕ :=
  (S.filter (fun t => a ∈ t)).card

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem bucket_sizes :
    (bucket 4).card = 6 ∧ (bucket 5).card = 6 ∧ (bucket 6).card = 6 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem bucket_cover : side 2 = bucket 4 ∪ bucket 5 ∪ bucket 6 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem bucket_disjoint :
    Disjoint (bucket 4) (bucket 5) ∧ Disjoint (bucket 4) (bucket 6) ∧
    Disjoint (bucket 5) (bucket 6) := by
  decide +kernel

abbrev OuterChoices (Y : Finset (Finset (Fin 7))) (d : Fin 7 → ℕ) : Prop :=
  ∃ B4 ∈ (bucket 4).powersetCard (d 4),
  ∃ B5 ∈ (bucket 5).powersetCard (d 5),
  ∃ B6 ∈ (bucket 6).powersetCard (d 6), Y = B4 ∪ B5 ∪ B6

variable {X Y T : Finset (Finset (Fin 7))} {z : ℕ}

/-- Each two-inside triple belongs to the bucket of its unique outer label. -/
theorem outer_split (hy : Y ⊆ side 2) (d : Fin 7 → ℕ)
    (counts : ∀ a ∈ outside3, outerHits Y a = d a) : OuterChoices Y d := by
  let B := fun a : Fin 7 => Y.filter fun t => a ∈ t
  have pick (a : Fin 7) (ha : a ∈ outside3) : B a ∈ (bucket a).powersetCard (d a) := by
    refine mem_powersetCard.mpr ⟨?_,counts a ha⟩
    intro t ht
    obtain ⟨h,hit⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hy h,hit⟩
  refine ⟨B 4,pick 4 (by decide), B 5,pick 5 (by decide), B 6,pick 6 (by decide), ?_⟩
  ext t
  simp only [B, mem_union, mem_filter]
  constructor
  · intro ht
    have h := hy ht
    rw [bucket_cover] at h
    rcases mem_union.mp h with h | h
    · rcases mem_union.mp h with h | h
      · exact .inl (.inl ⟨ht,(mem_filter.mp h).2⟩)
      · exact .inl (.inr ⟨ht,(mem_filter.mp h).2⟩)
    · exact .inr ⟨ht,(mem_filter.mp h).2⟩
  · rintro ((⟨ht,_⟩ | ⟨ht,_⟩) | ⟨ht,_⟩) <;> exact ht

/-- Keep the capacity inequality as well as the truncated difference.
An overfull column of X already contradicts the column equation. -/
theorem outer_counts (hx : X ⊆ side 1) (hy : Y ⊆ side 2)
    (shape : (z = 0 ∧ T = X ∪ Y) ∨ (z = 1 ∧ T = insert outside3 (X ∪ Y)))
    (cols : ∀ a ∈ outside3, outerHits T a = 5) :
    ∀ a ∈ outside3, outerHits X a + outerHits Y a + z = 5 ∧
      outerHits X a + z ≤ 5 ∧ outerHits Y a = 5 - outerHits X a - z := by
  intro a ha
  have dis : Disjoint (X.filter (fun t => a ∈ t)) (Y.filter (fun t => a ∈ t)) := by
    refine disjoint_left.mpr ?_
    intro t h k
    exact disjoint_left.mp (disjoint_sides (by decide : 1 ≠ 2))
      (hx (mem_filter.mp h).1) (hy (mem_filter.mp k).1)
  have add : outerHits (X ∪ Y) a = outerHits X a + outerHits Y a := by
    have eq : (X ∪ Y).filter (fun t => a ∈ t) =
        X.filter (fun t => a ∈ t) ∪ Y.filter (fun t => a ∈ t) := by
      ext t
      simp only [mem_filter,mem_union]
      constructor
      · rintro ⟨h | h,hit⟩
        · exact .inl ⟨h,hit⟩
        · exact .inr ⟨h,hit⟩
      · rintro (⟨h,hit⟩ | ⟨h,hit⟩)
        · exact ⟨.inl h,hit⟩
        · exact ⟨.inr h,hit⟩
    unfold outerHits
    rw [eq,card_union_of_disjoint dis]
  have total := cols a ha
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [add] at total
    omega
  · have h0 : outside3 ∈ side 0 := by rw [side_sizes.1]; exact mem_singleton_self _
    have fresh : outside3 ∉ (X ∪ Y).filter (fun t => a ∈ t) := by
      intro h
      rcases mem_union.mp (mem_filter.mp h).1 with hit | hit
      · exact disjoint_left.mp (disjoint_sides (by decide : 0 ≠ 1)) h0 (hx hit)
      · exact disjoint_left.mp (disjoint_sides (by decide : 0 ≠ 2)) h0 (hy hit)
    have bump : outerHits (insert outside3 (X ∪ Y)) a = outerHits (X ∪ Y) a + 1 := by
      unfold outerHits
      rw [filter_insert,if_pos ha,card_insert_of_notMem fresh]
    rw [bump,add] at total
    omega

theorem outer_deck (hx : X ⊆ side 1) (hy : Y ⊆ side 2)
    (shape : (z = 0 ∧ T = X ∪ Y) ∨ (z = 1 ∧ T = insert outside3 (X ∪ Y)))
    (cols : ∀ a ∈ outside3, outerHits T a = 5) :
    (∀ a ∈ outside3, outerHits X a + z ≤ 5) ∧
      OuterChoices Y (fun a => 5 - outerHits X a - z) := by
  have h := outer_counts hx hy shape cols
  exact ⟨fun a ha => (h a ha).2.1, outer_split hy _ (fun a ha => (h a ha).2.2)⟩

end CycleSeven
end

section
noncomputable section
open Finset
namespace CycleSeven

-- Within each column, use increasing seven-bit masks.
def ordered4 : List (Finset (Fin 7)) :=
  [{0,1,4},{0,2,4},{1,2,4},{0,3,4},{1,3,4},{2,3,4}]

def ordered5 : List (Finset (Fin 7)) :=
  [{0,1,5},{0,2,5},{1,2,5},{0,3,5},{1,3,5},{2,3,5}]

def ordered6 : List (Finset (Fin 7)) :=
  [{0,1,6},{0,2,6},{1,2,6},{0,3,6},{1,3,6},{2,3,6}]

section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem ordered4_ok : ordered4.toFinset = bucket 4 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem ordered5_ok : ordered5.toFinset = bucket 5 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem ordered6_ok : ordered6.toFinset = bucket 6 := by decide +kernel

end

/-- The first outer label varies slowest. Check capacity before subtracting
so an overfull column gives no candidates. -/
def candidates (z : ℕ) (X : Finset (Finset (Fin 7))) : List (Finset (Finset (Fin 7))) :=
  if outerHits X 4 + z ≤ 5 ∧ outerHits X 5 + z ≤ 5 ∧ outerHits X 6 + z ≤ 5 then
    (Orbit.pick (5 - outerHits X 4 - z) ordered4).flatMap fun b4 =>
      (Orbit.pick (5 - outerHits X 5 - z) ordered5).flatMap fun b5 =>
        (Orbit.pick (5 - outerHits X 6 - z) ordered6).map fun b6 =>
          b4.toFinset ∪ b5.toFinset ∪ b6.toFinset
  else []

private theorem pick_bucket {xs : List (Finset (Fin 7))} {a : Fin 7}
    {B : Finset (Finset (Fin 7))} {k : ℕ}
    (table : xs.toFinset = bucket a) (h : B ∈ (bucket a).powersetCard k) :
    ∃ ys ∈ Orbit.pick k xs, ys.toFinset = B := by
  obtain ⟨sub,size⟩ := mem_powersetCard.mp h
  exact Orbit.pick_ok xs B k (by rw [table]; exact sub) size

theorem candidates_ok {X Y T : Finset (Finset (Fin 7))} {z : ℕ}
    (hx : X ⊆ side 1) (hy : Y ⊆ side 2)
    (shape : (z = 0 ∧ T = X ∪ Y) ∨ (z = 1 ∧ T = insert outside3 (X ∪ Y)))
    (cols : ∀ a ∈ outside3, outerHits T a = 5) :
    Y ∈ candidates z X := by
  obtain ⟨bound,B4,h4,B5,h5,B6,h6,eq⟩ := outer_deck hx hy shape cols
  obtain ⟨b4,p4,e4⟩ := pick_bucket ordered4_ok h4
  obtain ⟨b5,p5,e5⟩ := pick_bucket ordered5_ok h5
  obtain ⟨b6,p6,e6⟩ := pick_bucket ordered6_ok h6
  have pass := And.intro (bound 4 (by decide))
    (And.intro (bound 5 (by decide)) (bound 6 (by decide)))
  rw [candidates,if_pos pass]
  refine List.mem_flatMap.mpr ⟨b4,p4,?_⟩
  refine List.mem_flatMap.mpr ⟨b5,p5,?_⟩
  refine List.mem_map.mpr ⟨b6,p6,?_⟩
  change b4.toFinset ∪ b5.toFinset ∪ b6.toFinset = Y
  rw [e4,e5,e6,← eq]

end CycleSeven
end
end

section
noncomputable section
open Finset
namespace CycleSeven.Orbit

def allP : List ℕ := [
    157246248736036695830208615590008599171121663,157246248756643623987518712740739006477713919,157246238060963695932105104692199768801231359,
    146052143206771405991808441658485757307863551,157246239379807097999951322338945836423135743,157246069249008231247789245908703113197470207,
    157246242038261821919182839917158460280619519,157202515764498342694297679766565967427092991,157246248720541251805668796443463273364406783,
    157246238086722356128742726130612777934471679,146052143191316209873825868795437951827919359,146052140533022477580823336351215409277518335,
    146052143191477201500054853929428033135002111,157246237386247790406428408139769010817417727,157246242074323946194475509930936673067155967,
    157202515790257002890935301204978976560333311,146052149209344189939519162478667291888271871,157246248756764367707190451591231567458025983,
    157246248092190934633939818480175931820425727,157246248802968964434909185046384902590775807,146052149209183198313290177344677210581189119,
    157246077930320684019583611189847516327789055,157246248756603376080961466457241486150943231,157246248092029943007710833346185850513342975,
    157246238061003943838662350975697289128002047,146052143206811653898365687941983277634634239,146052058136220240576399879155681793868382719,
    157246239379847345906508568622443356749906431,157246069249048479154346492192200633524240895,157245984178457065832380683405899149757989375,
    157246242048686029717509627343016224914227711,157202515764538590600854926050063487753863679,157246242033110089879855315629475858453971455,
    157245986836911789751612200984111773615473151,157202430693947177278889117263762003987612159,146052058125916776497744830580316590215086591,
    157245982849310199685879417183787878482788863,146052140538214457526708106922395531430937087,146052055467623044204742298136094047664685567,
    157246239421061202221128762923904171363090943,146052058126077768123973815714306671522169343,157246238061245431278005828676682411088626175,
    157246238045669491440351516963142044628369919,157246242079596421953474773069111835874116095,157246242079475678233803034218619274893804031,
    157202430724857569514854262989857614947500543,146030280064818430153152829862501949707993599,157245984168153601753725634830533946104693247,
    157246242038382565638854578767651021260931583,157246071907583698886692502337408298035266047,157202430683643713200234068688396800334316031,
    157180652622545366855642067970582159827223039,146052143207053141337709165642968399595258367,140455093765348033644598113657731437341786623,
    157246239380088833345852046323428478710530559,157246069249289966593689969893185755484865023,157202513095941394229197345030475741550166527,
    157245984168314593379954619964524027411775999,157246242089899886032129821644477039527412223,157246071948797555201312696638869112648450559,
    157202515805752446915475120351524302367048191,157245986878125646066232395285572588228657663,157246242017775637481544481616920613954339327,
    157202515764780078040198403751048609714487807,157202515749204138202544092037508243254231551,157245986806001397515647055258016162655584767,
    157202430683804704826463053822386881641398783,157246248720540937368898817956873448986853887,157246248802968649998139206559795078213222911,
    146052149209182883876520198858087386203636223,157246077930320369582813632703257691950236159,157246248756603061644191487970651661773390335,
    157246248092029628570940854859596026135790079,157246237396349700515527246811056788459307519,157246067255166873871595629238453820926804479,
    146052143191193265096764280538816620204737023,146029509735658758404637596182448512415384063,146051287776150176591919499749532745615884799,
    140454323436188361896082879977678000049177087,157245982849189141529437699846705493124923903,157245984178416503489053458635811805053665791,
    157246242048645467374182402572928880209904127,157246242038261507482412861430568635903066623,157246071907462640730250785000325912677401087,
    157246242033069527536528090859388513749647871,157245986836871227408284976214024428911149567,157202430693906614935561892493674659283288575,
    157180652622424308699200350633499774469358079,146051288471674564244462503356771336917697023,146051289800902555077618219119057297601544703,
    146051289790517966312308721003517404539601407,146029511729419619967716720285702764032508415,146051289785325671929653971945747458008629759,
    146018622693678152412765970869025497247990271,146052143196385245042649051109996742358155775,157246238060961494874715255286070998158361087,
    157246238050577534982945714143710753851523583,146051288471755688931116952896946026326344191,146050948189551027269482702885730172568420863,
    146050948179166438504173204770190279506477567,146051288440764172008497357630675725957808639,146052143206769204934418592252356986664993279,
    157246239379804896942561472932817065780265471,157246069249006030190399396502574342554599935,157246069238622070298629855360214098247762431,
    157246242017491701078253908226309201024074239,157202515764496141636907830360437196784222719,157246071876308874434322290653706233491571199,
    157202515754112181745138289218076952477385215,146051289790599090998963170543692093948248575,146051289769992162841653073392961686641656319,
    146029511698509227731751574559607153072620031,140454325419645759380506955505567048013005311,146018622662767760176800825142929886288101887,
    146052058120643986301975588955551603030573567,157246238086722041691972747644022953556918783,146030280049242175878728539662371758870184447,
    157245982184696204269301559302644898140865023,146052140533022163144053357864625584899965439,146052055462430749822087549078324101133713919,
    146030277390948443585726007218149216319783423,157246069274766577007656888860526297953157631,146052058120885473741319066656536724991197695,
    140455093749771779370173823457601246503977471,157246237396631435861427970795539430746702335,157246067255448609217496353222936463214199295,
    157202426041892583422807460716285209820086783,157246242074404127570820024011341889343144447,157202515790256688454165322718389152182780415,
    157245986862629887604922597652437438044389887,146029169453454411179773324657822483035013631,146051287776150491028689478236122569993437695,
    146050777383754519645743205918574049071546879,146052143191314008816436019389309181185049087,146029169453455040053313281631002131790119423,
    146051287776151119902229435209302218748543487,140454323436189305206392815437447473181835775,146052058136219926139629900669091969490829823,
    157246239374655051523853819564673410218934783,146052055467622729767972319649504223287132671,157245984209367143631575850645404936340324863,
    157246242079475363797033055732029450516251135,157246069233552720693036694559065483339973119,157246242033190271256199829709881074729959935,
    157245986836991971127956715064516989891461631,157202515749042832139545128416928337569595903,157245986821416031290302403350976623431205375,
    146052058136461413578973378370077091451453951,157245984178698238834954182620294447341060607,157202428025349666470461557757584433406362111,
    157246242089859323688802596874389694823088639,157245986878205827442576909365977804504646143,157180652663758908733492283785453150062854655,
    157202430694188350281462616478157301570683391,157246071871400516454958114986547699890864639,157245986806001083078877076771426338278031871,
    157202430683804390389693075335797057263845887,146050948173974458558288434199010157353058815,146018622662768074613570803629519710665654783,
    140443436383904606262326184575479605606040063,146052058125914575440354981174187819572216319,146051288435572820936152544032675252559495679,
    146030280064816229095762980456373179065123327,157246069233550834072416823639526537074655743,157246242002036504960271335363261395544130047,
    157245986805838204832028220717897310705631743,157202430683641512142844219282268029691445759,146051289754416223003998761679421320181400063,
    157245986805717453742744685496625300716470783,146018620668925766557455455128721496253481471,146018620684340714768880781708271781406654975,
    146052143191195151717384151458355566470054399,146051287807060568827884645475628356575773183,146052058125795718341303113243234204857221631,
    157246238060963381495335126205609944423678463,146052149209062140156848460007594825223324159,146052143206771091555038463171895932930310655,
    146052058136179678233072654385594449164059135,146030280064697371996711112525419564350128639,157246239379806783563181343852356012045582847,
    157246069249007916811019267422113288819917311,157202515764498028257527701279976143049540095,146052058125793831720683242323695258591904255,
    157246238045385555037060943572530631698104831,146051288456178805783152705723636186733429247,146018621364531286266264704646914225972789759,
    146050948173974144121518455712420332975505919,146018281082326624604630454635698372214866431,146051289832013243536059660802871037062627839,
    157244876931495737355562529839349014122807807,140443435065060889757709988442143713606582783,157201661070896778170702681264205179559952895,
    146030280064695485376091241605880618084811263,157246069233430090352745084789033976094343679,157202515748920201799253518646896830323966463,
    157245986805717461112356481867404749725319679,146029511713923861506406922652567613848240639,140454325414453464997852206447797101482033663,
    137655843244472557649933896561869728698679807,157245218511936872927732900346580528196043263,157179884328641833893956898193136606674764287,
    157246237396389948422084493094554308786078207,146052054133203387862471790289217789204972031,157246248720420193649227079106380888006541823,
    146052143191315895437055890308848127450366463,146052058120724482115090081522546643684114943,157246237386086484343429444519189105132782079,
    157246067255287617591267368088946381907116543,146052143191476887063284875442838208757449215,157246237386247475969658429653179186439864831,
    157202511112483996744773269502586693586338303,157246237381055496023773659081999064286446079,157245982184857195895530544436634979447947775,
    157246242074323631757705531444346848689603071,157246242074283383851148285160849328362832383,146052143191233513003321526822314140531507711,
    146052058120642099681355718036012656765256191,157246237386004101909695081032655118213923327,157246237380812121963810310461474996060504575,
    146051287796757419185999575386852977300029951,146051287791565124803344826329083030769058303,146050947514552757524365325375637123542106623,
    146050947509360463141710576317867177011134975,140443434400447208777902109047590557642211839,157246238086720155071352876724484007291601407,
    157246238086639659258238384157488966638060031,157246238086599411351681137873991446311289343,146051288497714645350230870293077163960779263,
    157246237386084597722809573599650158867464703,157246067255285730970647497169407435641799167,157246069274764690387037017940987351687840255,
    157246069274643946667365279090494790707528191,157202515790254801833545451798850205917463039,157202515790174306020430959231855165263921663,
    157202515790134058113873712948357644937150975,146029511755459701073485087222008591075590655,137655841250631514710510258378210260805566975,
    157245216518216573707981001013413621283242495,157179882334921534674204998859969699761963519,157245984178456751395610704919309325380436479,
    157246242033109775443085337142886034076418559,157245986836911475314842222497521949237920255,157202430693946862842119138777172179610059263,
    157246248060998492615303970283007854195589631,146052058125916462060974852093726765837533695,157245982849309885249109438697198054105235967,
    146052058126077453687203837227716847144616447,157246238045669177003581538476552220250817023,157245982849470876875338423831188135412318719,
    157202426706506264402615340110838365784457727,157246248091908884851269116009103465155478015,157246077950806554020451991003495538276516351,
    146030280064818115716382851375912125330440703,157245984168153287316955656343944121727140351,157246071892007444612268212137278107197456895,
    157245986826608011236187173922156745584624127,157202430683643398763464090201806975956763135,157180652622545052418872089483992335449670143,
    146030280064979107342611836509902206637523455,140455093765347719207828135171141612964233727,157246239374896538963197297265658532179558911,
    157246069233713712319265679693055564647055871,157245984168314278943184641477934203034223103,157180649964251320125869557039769792899269119,
    157245984163122298997299870906754080880804351,157246071948676497044870979301786727290585599,157245986878125331629462416798982763851104767,
    157245986878085083722905170515485243524334079,157246242012583343098889732559150667423367679,157202515749203823765774113550918418876678655,
    157180652622706044045101074617982416756752895,157202430678612410443808304764616935110427135,146052058125834079627240488607192778918674943,
    157246238045425802943618189856028152024875519,146051288456179120219922684210226011110982143,146030280064735733282648487889378138411581951,
    157246069233470338259302331072531496421114367,157245984168070904883221292857410134808281599,157246071871157142394994766366023631664923135,
    157202515748960449705810764930394350650737151,157245986805757709018913728150902270052090367,157202430678369036383844956144092866884485631,
    146029511713924175943176901139157438225793535,146018622683375002770880900780250117972247039,146018622678182708388226151722480171441275391,
    157245211201307440306287944343578197945827839,140454325414453779434622184934386925859586559,140443436378712311879671435517709659075068415,
    157244870919102778644653694332362344187904511,157201655058503819459793845757218509625049599,157246238045506298756732682423023192678416895,
    157245982849307998628489567777659107839918591,146018622724910527901189086863101270822044159,157244876916040541237579956976301208642863615,
    157201661055441582052720108401157374080008703,157168993963794062535832107324435413319369215,157245984168151400696335785424405175461822975,
    157246071871237638208109258933018672318464511,157202515749040945518925257497389391304278527,137655843228896617812279584848329362238423551,
    157244870919103407518193651305541992943010303,157179884313186637775974325330088801194820095,146052143191193257727152484168037171195888127,
    146052058125793824351071445952915809583055359,157246238045385547667449147201751182689255935,157202515748920194429641722276117381315117567,
    146052058120642092311743921665233207756407295,157246237380812114594198514090695547051655679,157246238086599403982069341503211997302440447,
    157202515790134050744261916577578195928302079,146051287791483678310308601931539067974009343,146050777368176685817857226914715287337124351,
    140454323420611471378506836433588711447413247 ]

end CycleSeven.Orbit
end
end

section
noncomputable section
open Finset
namespace CycleSeven.Orbit

def AllImpossible : Prop := ∀ p ∈ allP, Unit21.Impossible p

instance (T : S) : Decidable (Cols T) := by
  unfold Cols
  infer_instance

private theorem line_eq {p : ℕ} {i j : Fin 21} (eq : Unit21.rows p i = Unit21.rows p j) :
    Unit21.line 7 p i = Unit21.line 7 p j := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 7
  · have h := Finset.ext_iff.mp eq (⟨k,hk⟩ : Fin 7)
    simp only [Unit21.rows,mem_filter,mem_univ,true_and] at h
    exact Bool.eq_iff_iff.mpr h
  · simp only [Unit21.line,Nat.testBit_mod_two_pow]
    simp [hk]

def cell (T : S) (n : ℕ) : Bool :=
  if n = 0 then decide (¬Cols T) else
  match symmetries[(n-1) % 64]?, allP[(n-1) / 64]? with
  | some τ, some p => decide (
      (∀ i, Unit21.rows p i ∈ insert univ
        (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
          P0 ∪ shift τ T)) ∧
      (∀ i j : Fin 21, Unit21.line 7 p i = Unit21.line 7 p j → i = j))
  | _, _ => false

theorem cell_ok (known : AllImpossible) (T : S) (n : ℕ)
    (ok : cell T n = true) (cols : Cols T) : Solved T := by
  unfold cell at ok
  split at ok
  · exact False.elim ((of_decide_eq_true ok) cols)
  · split at ok
    · rename_i τ p _ ep
      obtain ⟨cov,inj⟩ := of_decide_eq_true ok
      exact ⟨p,τ.perm,τ.edges,cov,fun {i j} eq => inj i j (line_eq eq),known p (List.mem_of_getElem? ep)⟩
    · contradiction

def checkCells (z : ℕ) (X : S) : List S → List ℕ → Bool
  | [],[] => true
  | Y::ys, w::ws => cell (Joined z X Y) w && checkCells z X ys ws
  | _,_ => false

theorem checkCells_sound (known : AllImpossible) (z : ℕ) (X : S)
    {ys : List S} {ws : List ℕ} (ok : checkCells z X ys ws = true) :
    ∀ Y ∈ ys, Cols (Joined z X Y) → Solved (Joined z X Y) := by
  induction ys generalizing ws with
  | nil => simp
  | cons Y ys ih =>
    cases ws with
    | nil => simp [checkCells] at ok
    | cons w ws =>
      rw [checkCells,Bool.and_eq_true] at ok
      intro t ht
      rcases List.mem_cons.mp ht with rfl|mem
      · exact cell_ok known _ w ok.1
      · exact ih ok.2 t mem

theorem row_ok (known : AllImpossible) (z : ℕ) (X : S) (ws : List ℕ)
    (ok : (decide ((z = 0 ∨ z = 1) ∧ X ⊆ side 1) &&
      checkCells z X (candidates z X) ws) = true) : Ready z X := by
  rw [Bool.and_eq_true] at ok
  obtain ⟨hz,hx⟩ := of_decide_eq_true ok.1
  intro Y hy col
  apply checkCells_sound known z X ok.2 Y _ col
  apply candidates_ok (T := Joined z X Y) hx (mem_powersetCard.mp hy).1
  · rcases hz with rfl|rfl
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  · have d : ∀ a ∈ outside3, a ∉ U0 := by decide +kernel
    intro a ha
    simpa only [outerHits,if_neg (d a ha)] using col a

end CycleSeven.Orbit
end
end

section
namespace CycleSeven

def direct : List (ℕ × ℕ) :=
  [ (157246248736036695830208615590008599171121663,12326),
    (157246248756643623987518712740739006477713919,12326),
    (157246238060963695932105104692199768801231359,12326),
    (146052143206771405991808441658485757307863551,12326),
    (157246239379807097999951322338945836423135743,12326),
    (157246069249008231247789245908703113197470207,12326),
    (157246242038261821919182839917158460280619519,12326),
    (157202515764498342694297679766565967427092991,12326),
    (157246248720541251805668796443463273364406783,12326),
    (157246238086722356128742726130612777934471679,12326),
    (146052143191316209873825868795437951827919359,12326),
    (146052140533022477580823336351215409277518335,12326),
    (146052143191477201500054853929428033135002111,12326),
    (157246237386247790406428408139769010817417727,12326),
    (157246242074323946194475509930936673067155967,12326),
    (157202515790257002890935301204978976560333311,12326),
    (146052149209344189939519162478667291888271871,12326),
    (157246248756764367707190451591231567458025983,12326),
    (157246248092190934633939818480175931820425727,12326),
    (157246248802968964434909185046384902590775807,12326),
    (146052149209183198313290177344677210581189119,12326),
    (157246077930320684019583611189847516327789055,12326),
    (157246248756603376080961466457241486150943231,12326),
    (157246248092029943007710833346185850513342975,12326),
    (157246238061003943838662350975697289128002047,12326),
    (146052143206811653898365687941983277634634239,12326),
    (146052058136220240576399879155681793868382719,12326),
    (157246239379847345906508568622443356749906431,12326),
    (157246069249048479154346492192200633524240895,12326),
    (157245984178457065832380683405899149757989375,12326),
    (157246242048686029717509627343016224914227711,12326),
    (157202515764538590600854926050063487753863679,12326),
    (157246242033110089879855315629475858453971455,12326),
    (157245986836911789751612200984111773615473151,12326),
    (157202430693947177278889117263762003987612159,12326),
    (146052058125916776497744830580316590215086591,12326),
    (157245982849310199685879417183787878482788863,12326),
    (146052140538214457526708106922395531430937087,12326),
    (146052055467623044204742298136094047664685567,12326),
    (157246239421061202221128762923904171363090943,12326),
    (146052058126077768123973815714306671522169343,12326),
    (157246238061245431278005828676682411088626175,12326),
    (157246238045669491440351516963142044628369919,12326),
    (157246242079596421953474773069111835874116095,12326),
    (157246242079475678233803034218619274893804031,12326),
    (157202430724857569514854262989857614947500543,12326),
    (146030280064818430153152829862501949707993599,12326),
    (157245984168153601753725634830533946104693247,12326),
    (157246242038382565638854578767651021260931583,12326),
    (157246071907583698886692502337408298035266047,12326),
    (157202430683643713200234068688396800334316031,12326),
    (157180652622545366855642067970582159827223039,12326),
    (146052143207053141337709165642968399595258367,12326),
    (140455093765348033644598113657731437341786623,12326),
    (157246239380088833345852046323428478710530559,12326),
    (157246069249289966593689969893185755484865023,12326),
    (157202513095941394229197345030475741550166527,12326),
    (157245984168314593379954619964524027411775999,12326),
    (157246242089899886032129821644477039527412223,12326),
    (157246071948797555201312696638869112648450559,12326),
    (157202515805752446915475120351524302367048191,12326),
    (157245986878125646066232395285572588228657663,12326),
    (157246242017775637481544481616920613954339327,12326),
    (157202515764780078040198403751048609714487807,12326),
    (157202515749204138202544092037508243254231551,12326),
    (157245986806001397515647055258016162655584767,12326),
    (157202430683804704826463053822386881641398783,12326),
    (157246248720540937368898817956873448986853887,18375260307701337320665180971826912702534),
    (157246248802968649998139206559795078213222911,272503091759181838),
    (146052149209182883876520198858087386203636223,18375260307701337320665180971826912702534),
    (157246077930320369582813632703257691950236159,18375260307701337320665180971826912702534),
    (157246248756603061644191487970651661773390335,18375260307701337320665180971826912702534),
    (157246248092029628570940854859596026135790079,18375260307701337320665180971826912702534),
    (157246237396349700515527246811056788459307519,606488),
    (157246067255166873871595629238453820926804479,606488),
    (146052143191193265096764280538816620204737023,32573907464651420283911508080690462818),
    (146029509735658758404637596182448512415384063,5489887544249688073774457720630177708244344286725955810579848996421937274734665353566180255683245100149367854652784923327986713817094),
    (146051287776150176591919499749532745615884799,5517503155184811540218184),
    (140454323436188361896082879977678000049177087,64143066501659146211185038126816952418),
    (157245982849189141529437699846705493124923903,606488),
    (157245984178416503489053458635811805053665791,606488),
    (157246242048645467374182402572928880209904127,53286),
    (157246242038261507482412861430568635903066623,53286),
    (157246071907462640730250785000325912677401087,53286),
    (157246242033069527536528090859388513749647871,61446),
    (157245986836871227408284976214024428911149567,61446),
    (157202430693906614935561892493674659283288575,27126347618862715361584439769343506300605964472946623733347747893988488565414210274612765274182),
    (157180652622424308699200350633499774469358079,12493970667886009218261630192726086),
    (146051288471674564244462503356771336917697023,28710),
    (146051289800902555077618219119057297601544703,28710),
    (146051289790517966312308721003517404539601407,28710),
    (146029511729419619967716720285702764032508415,28710),
    (146051289785325671929653971945747458008629759,9016210748998617104),
    (146018622693678152412765970869025497247990271,188677541499838532204057255110123140474774991580006195316846649929580942920826781415379521312970364754227206),
    (146052143196385245042649051109996742358155775,53286),
    (157246238060961494874715255286070998158361087,53286),
    (157246238050577534982945714143710753851523583,53286),
    (146051288471755688931116952896946026326344191,28710),
    (146050948189551027269482702885730172568420863,28710),
    (146050948179166438504173204770190279506477567,28710),
    (146051288440764172008497357630675725957808639,28710),
    (146052143206769204934418592252356986664993279,53286),
    (157246239379804896942561472932817065780265471,53286),
    (157246069249006030190399396502574342554599935,53286),
    (157246069238622070298629855360214098247762431,53286),
    (157246242017491701078253908226309201024074239,53286),
    (157202515764496141636907830360437196784222719,53286),
    (157246071876308874434322290653706233491571199,53286),
    (157202515754112181745138289218076952477385215,53286),
    (146051289790599090998963170543692093948248575,28710),
    (146051289769992162841653073392961686641656319,28710),
    (146029511698509227731751574559607153072620031,28710),
    (140454325419645759380506955505567048013005311,28710),
    (146018622662767760176800825142929886288101887,50723281159505833092019873226972813811194098050846203107982342114887471562998886094733744697350),
    (146052058120643986301975588955551603030573567,1958386813132818240326505431501802522154417036617073296971468915740430577734),
    (157246238086722041691972747644022953556918783,1442662913683526),
    (146030280049242175878728539662371758870184447,18062912794460630228835283466868749840337310248400501166360112914117304602222519966374501036102),
    (157245982184696204269301559302644898140865023,606488),
    (146052140533022163144053357864625584899965439,16923102482788242935886721271478611856520982123257955582701045446789312582),
    (146052055462430749822087549078324101133713919,16923102482788242935886721271478611856520982123257955582701045446789312582),
    (146030277390948443585726007218149216319783423,80815249486911177837865466272593387643121916092559366),
    (157246069274766577007656888860526297953157631,1442662913683526),
    (146052058120885473741319066656536724991197695,904698150397034728969876430499163658300746773079694111633201922146992253190190566121778907296061165502891988378295050852489253997054497795354694),
    (140455093749771779370173823457601246503977471,12493970668188240673165218766925894),
    (157246237396631435861427970795539430746702335,28754807478393842585936425094130255384080129556871164542419088715846),
    (157246067255448609217496353222936463214199295,66260712284808607912928004625013429152603843314011126226480017148581850109739413593221332627458),
    (157202426041892583422807460716285209820086783,12083201797494091564325388758407673429148743774278),
    (157246242074404127570820024011341889343144447,172858300636205173485603519207775370211073383601357765722649054516663121448474633160148983989331242724341500750111715398),
    (157202515790256688454165322718389152182780415,1442662913683526),
    (157245986862629887604922597652437438044389887,2033664),
    (146029169453454411179773324657822483035013631,80815247822715833123053946608318056145382443567706114),
    (146051287776150491028689478236122569993437695,984258551195501514573398320801343219168545066740528654163625006821382),
    (146050777383754519645743205918574049071546879,1687568),
    (146052143191314008816436019389309181185049087,1744912),
    (146029169453455040053313281631002131790119423,1425424),
    (146051287776151119902229435209302218748543487,1884176),
    (140454323436189305206392815437447473181835775,1425424),
    (146052058136219926139629900669091969490829823,69428170407603803252223554862405351356704349267752904167631695654982),
    (157246239374655051523853819564673410218934783,1361819613452374136255376773540884546587965133355866007825362349731910),
    (146052055467622729767972319649504223287132671,640361845507227176876781895994683718648065988186207432016740694645811044242826465390662),
    (157245984209367143631575850645404936340324863,1442662913683526),
    (157246242079475363797033055732029450516251135,60742270088502893060755615356576714457184547511507590579867565551014391878),
    (157246069233552720693036694559065483339973119,1201602518116416800231524037605262798493848542380751066166988838184327065670),
    (157246242033190271256199829709881074729959935,5855041302027679954088903285279819684948452700882927826399164139437426394545216965841069052392828685650309081487456233530269644082843715211685894),
    (157245986836991971127956715064516989891461631,80815249486911158564059527391313230537919542027415558),
    (157202515749042832139545128416928337569595903,5544807801396207491645318133497449934998868838958237728101118783918220259398),
    (157245986821416031290302403350976623431205375,2033664),
    (146052058136461413578973378370077091451453951,1802256),
    (157245984178698238834954182620294447341060607,28754807478393842585936436244502854649391700324730300866324963799110),
    (157202428025349666470461557757584433406362111,10075623103013579664894557301986920114749576158765880024663476918406015240050325091743548242079188575596614),
    (157246242089859323688802596874389694823088639,2033664),
    (157245986878205827442576909365977804504646143,28697980755429021530055058008534551133782309094047592802326951063115585377072864306166608926442100860399686),
    (157180652663758908733492283785453150062854655,1442662913683526),
    (157202430694188350281462616478157301570683391,30707865796672321282448970413881455553074042674270425987772208945985237062),
    (157246071871400516454958114986547699890864639,80815249486911198440250363831472564198565038397943810),
    (157245986806001083078877076771426338278031871,1211710419218235813239455021685604360198341011814712872686631406938960503443857257505035174615818341624041085739619856454),
    (157202430683804390389693075335797057263845887,3588686368554269102010441486547984425046605503412463169627248888474149749983817798),
    (146050948173974458558288434199010157353058815,1941520),
    (146018622662768074613570803629519710665654783,169481862091974771332039022312640780235555344335131053338630),
    (140443436383904606262326184575479605606040063,13477121364383697460801458229216148410891040361268394270002630468792261581160970407066203210913128158222008793285853344180953888155233232367395844),
    (146052058125914575440354981174187819572216319,1744912),
    (146051288435572820936152544032675252559495679,1884176),
    (146030280064816229095762980456373179065123327,1286160),
    (157246069233550834072416823639526537074655743,90408351316629808846155366410),
    (157246242002036504960271335363261395544130047,958480),
    (157245986805838204832028220717897310705631743,1028718132047325186534198264163875759324161743999849378088665123116933302146976656510982),
    (157202430683641512142844219282268029691445759,205080),
    (146051289754416223003998761679421320181400063,966672),
    (157245986805717453742744685496625300716470783,2007040),
    (146018620668925766557455455128721496253481471,2015232),
    (146018620684340714768880781708271781406654975,2033664) ]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 90000000 in
theorem checked : direct.all (fun e => Unit21.check e.1 e.2) = true := by
  decide +kernel

theorem impossible : ∀ p ∈ direct.map Prod.fst, Unit21.Impossible p := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  exact Unit21.sound (List.all_eq_true.mp checked e he)

end CycleSeven
end

section
/- A Hall witness requires at least one edge among its vertices.
When two vertices share a label or a known neighbor that edge is
impossible. Branch on every other pair with that edge added to the
known graph. A witness with no possible edge closes a branch. -/

namespace CycleSeven.Tree
open SimpleGraph Finset
open Unit21 (line rows)

private def vertices : List (Fin 21) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]

private def marked (b i : ℕ) : Bool := decide (b / 2 ^ i % 2 = 1)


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

private def markedVertices : List (Fin 21) → ℕ → List (Fin 21)
  | [], _ => []
  | i::is, a => if a%2 = 1 then i :: markedVertices is (a/2) else markedVertices is (a/2)

private def readNode (_p w : ℕ) : List (Fin 21) × ℕ :=
  (markedVertices vertices (w % 2097152), w >>> 21)

abbrev Edge := Fin 21 × Fin 21

-- Every possible edge must be refuted. Consume the subtrees left to right.
private def sweep (f : Edge → ℕ → Option ℕ) : List Edge → ℕ → Option ℕ
  | [], w => some w
  | e::es, w =>
    match f e w with
    | none => none
    | some q => sweep f es q

private theorem sweep_ok {f : Edge → ℕ → Option ℕ} {es : List Edge} {w out : ℕ}
    (ok : sweep f es w = some out) : ∀ e ∈ es, ∃ q r, f e q = some r := by
  induction es generalizing w with
  | nil => simp
  | cons x xs ih =>
    rw [sweep] at ok
    split at ok
    · contradiction
    rename_i q h
    intro e he
    rcases List.mem_cons.mp he with rfl | tail
    · exact ⟨w,q,h⟩
    · exact ih ok e tail

private def walk (p : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | k+1, w, m =>
    if (readNode p w).1.Nodup ∧ (labels p (readNode p w).1).length < (readNode p w).1.length then
      sweep (fun e q => walk p k q (addEdge m e.1 e.2))
        (pairs p m (readNode p w).1) (readNode p w).2
    else none

private theorem walk_sound (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (rows p i) (rows p j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion (rows p)).card)
    {k w out : ℕ} (kn : Known G m) (ok : walk p k w m = some out) : False := by
  induction k generalizing w m out with
  | zero => simp [walk] at ok
  | succ k ih =>
    rw [walk] at ok
    split at ok
    · rename_i test
      let s := (readNode p w).1
      have forced : ∃ e ∈ pairs p m s, G.Adj e.1 e.2 := by
        by_contra no
        have h := independent tri apart kn s (fun e he edge => no ⟨e,he,edge⟩)
        have bound := (hall _ h).trans (labels_bound p s)
        have nd : s.Nodup := test.1
        rw [List.toFinset_card_of_nodup nd] at bound
        exact (not_lt_of_ge bound) test.2
      obtain ⟨e,he,edge⟩ := forced
      obtain ⟨q,r,h⟩ := sweep_ok ok e he
      exact ih (add_sound kn edge) h
    · contradiction

def valid (x : ℕ × ℕ) : Bool := decide (walk x.1 64 x.2 0 = some 0)

theorem sound (x : ℕ × ℕ) (ok : valid x = true) : Unit21.Impossible x.1 := by
  intro G tri apart hall
  have pass : walk x.1 64 x.2 0 = some 0 := of_decide_eq_true ok
  exact walk_sound tri apart hall (fun _ _ h => by simp at h) pass


private theorem of_valid (xs : List (ℕ × ℕ)) (ok : xs.all valid = true) :
    ∀ p ∈ xs.map Prod.fst, Unit21.Impossible p := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  exact sound e (List.all_eq_true.mp ok e he)

def Excludes (xs : List ℕ) : Prop := ∀ p ∈ xs, Unit21.Impossible p

theorem append {xs ys : List ℕ} (a : Excludes xs) (b : Excludes ys) : Excludes (xs ++ ys) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (a p) (b p)

def b0 : List (ℕ × ℕ) :=
  [ (146052143191195151717384151458355566470054399,0x2650094220091130130010c40022c0018430004a8001b00013401823000523088205902200052610440000c400190),
    (146051287807060568827884645475628356575773183,0x828c080680009160001b0024c04906800930008c405031041460102c00049800462028188028b00001b00012a000630004d105180024c0806806410401a04400062c84084484600e04c000a4000a4640440003200d202),
    (146052058125795718341303113243234204857221631,0x994203200818401184240640082c00128440320604310008b000610c0012a0006c0004d00608c0019000052000520000c584410),
    (157246238060963381495335126205609944423678463,0x994008b00026500444a0619002930808854a51281146000cc50060b42184205243021a1021248849202064034104010c40013280116000c8180610c0012a06815000290001b000134000a4000640000c454094018233402400604cd0810),
    (146052149209062140156848460007594825223324159,0x132802192008b000c0b000134000a400c2180025406098000c80002900608c00062),
    (146052143206771091555038463171895932930310655,0x132805261030c82092418049004310082c004160040c40a2894082c03012218051060260082c0081880302909289460124008a400132800911008b000610c00190000950003600026800062018130005200608c000a4),
    (146052058136179678233072654385594449164059135,0x4b0464001b0001344d04afe20036102000190000a4000290000c403046),
    (146030280064697371996711112525419564350128639,0x1fc001),
    (157246239379806783563181343852356012045582847,0x4ca0210901090810540004ca004580030860009500036000268030460003100064000290000a4),
    (157246069249007916811019267422113288819917311,0x2650320d00849208289041500c084800994008b01282280308600095000360000c4001340182300064000290000a4),
    (157202515764498028257527701279976143049540095,0x5bc007e9003f2800),
    (146052058125793831720683242323695258591904255,0x94229128801130060490012c418184008b200883c0862018184004b1012844c40c4a029001107860610012c4c024802508860491225100116402188300a20044c00114800488800254000c60009a008a40088b0044c0022606014419880c044c004310008c400244400134000630004a8001b00014800031000640001485d006),
    (157246238045385555037060943572530631698104831,0x1ee001),
    (146051288456178805783152705723636186733429247,0x31c823ae011038230004d0001b051128f8408eb804462054000d80009a02c313f80023104a000310002900e04dee001000c8000523e9003ae401),
    (146018621364531286266264704646914225972789759,0x180c23e1203ba009304840004d0001b00012a8828826c214001b00013405862042241018400c42410c2120308018848024c0f8404d60460001488f404d7200fe20051e00ced201000a40006414e00c00062),
    (146050948173974144121518455712420332975505919,0x1ee001),
    (146018281082326624604630454635698372214866431,0xef001),
    (146051289832013243536059660802871037062627839,0x1148008a40024c0000c80005200014801062),
    (157244876931495737355562529839349014122807807,0x1148008a40024c0080c80005200014801062),
    (140443435065060889757709988442143713606582783,0x20a400438008290010e001092489068602090212200012a0006c0004d004981804248904c0004a80018c01242c0242602210001b00013401260601092241300012a0006328c12c0032180c04c7202eb900400291f880100052000189da400a7006),
    (157201661070896778170702681264205179559952895,0x1148008a40024c0080c80005200014801062),
    (146030280064695485376091241605880618084811263,0x22c13180508000630004d0001b00012ae6201f710059a00c5d006190880005200014800062),
    (157246069233430090352745084789033976094343679,0x4ec8065e4023f005) ]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 105000000 in
theorem ok0 : Excludes (b0.map Prod.fst) :=
  of_valid _ (by decide +kernel)

def b1 : List (ℕ × ℕ) :=
  [ (157202515748920201799253518646896830323966463,0x2c8912e84401a08c000c60009a16409c64260000d89d810fc2045742205902a068430c44a0001b000134000630004a8aa096044c0ee200a582565e402000a4000c85ec004000c400148fc400eec0041a04d3b201),
    (157245986805717461112356481867404749725319679,0x4908128440862004a1101121810c40044c08a86104230341200012220118800031800254000d8084600423018124096098000951541180018c00134000c80002900029000062),
    (146029511713923861506406922652567613848240639,0x503201b803da044000254000d8c0424750422a8240070460009a0048881e408ed201078030001895e008ef00103813000293e900200148),
    (140454325414453464997852206447797101482033663,0xfd001),
    (137655843244472557649933896561869728698679807,0x1af001),
    (157245218511936872927732900346580528196043263,0x1148008a40024c0000c80005200014801062),
    (157179884328641833893956898193136606674764287,0x1148008a40024c0080c80005200014801062),
    (157246237396389948422084493094554308786078207,0x132820640025108149800452010c110828800640c022c0018430004a81a054000d80009a00c11800320000a40181300018800290d0810),
    (146052054133203387862471790289217789204972031,0x2650c04846044250248010e00228c018c0108a30021440022c0114601030800610c0012a0006c0004d062045840900182300c098000c4000a4189010006400029184410),
    (157246248720420193649227079106380888006541823,0x132802192008b000c0b0001340184300064000254000a4000310182600608c00148),
    (146052143191315895437055890308848127450366463,0x1fc001),
    (146052058120724482115090081522546643684114943,0x4ca0088900450804340004ca0045800308600095000290001b000134018230001880032000148),
    (157246237386086484343429444519189105132782079,0x1328084240423412a250c089010510004ca00458003086000950003600026800190000a40002900608c00062),
    (157246067255287617591267368088946381907116543,0x1fc001),
    (146052143191476887063284875442838208757449215,0x994011092810914084820620042880089094044894180004ca0045800308600095000360002680014801823000290000c400190),
    (157246237386247475969658429653179186439864831,0x4fc006764032f201),
    (157202511112483996744773269502586693586338303,0x1fa001),
    (157246237381055496023773659081999064286446079,0x132810510004ca0045801082a08490004ca00884c10894482903022408918140a8010510021c000640c022c0c46000254a310a000132804380008b00089800308600095000290001b000134000310006400029003046),
    (157245982184857195895530544436634979447947775,0x10c110422423c1200f058078250780762c12b1e0180844858208000269f8800000a4000290000c403046),
    (157246242074323631757705531444346848689603071,0x13283502c501a0081901a0900042241a816280d01a9108a03406a442280d006a058602883211418112040c80d048001121010a106a058a0340021120089086a058a034002142340600303202064068240280d0008448602483022435221040c80d0480501a0010a105608600911004ca00458003086000950003600026800148000520006400608c00062),
    (157246242074283383851148285160849328362832383,0x2148010a40044c0000c80005200014801062),
    (146052143191233513003321526822314140531507711,0x132119a028417401ad0210c04c00009a0112112c128022900221201121010c80023242e8116a806374402013280118800488bb8006001340006337400800254000d8000c8688443b880200148ef000800290000c459042),
    (146052058120642099681355718036012656765256191,0x50148280a40044c0c304c3103101c1900012a000633020901a08c0013401896004ca00464801222011484ec8041a1840e058c70480004d00018c0012a0704c7e8007f1002001482c8110002900032000062),
    (157246237386004101909695081032655118213923327,0x1ee001) ]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 105000000 in
theorem ok1 : Excludes (b1.map Prod.fst) :=
  of_valid _ (by decide +kernel)

def b2 : List (ℕ × ℕ) :=
  [ (157246237380812121963810310461474996060504575,0x10e1040c800438440380180a21460d0022604a48801a184013280009500036000268000c600911008c4002588094420004f01111804590001340092100036008a30448c060288403800026501082a10c110004a8001b0023240009a04225120a40c08908070030304101a00022c80228c11230180a2100e004829004212810e100d0c204a110004d00018c0012a0006c3022401c0b100e006060810320101a000f04a02260008a400014800148000c8739003e500000062),
    (146051287796757419185999575386852977300029951,0x18e411e44081b4825da40280c80fa0049c4420001b000134105101409205e4096d201d7002cdc00c1e10800134aa024000360c12400012a00063639207e120210908d7200d50420000c4000a4fa4008005215410800190) ]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 105000000 in
theorem ok2 : Excludes (b2.map Prod.fst) :=
  of_valid _ (by decide +kernel)

def b3 : List (ℕ × ℕ) :=
  [ (146051287791565124803344826329083030769058303,0xe0600712400232000490905180828c00849020b1001ca51c881010c11144470e11081084a20580004889b0129445080386120a3002124010894416200119000244470a004904b015108048b00e440381801c49012412c0871007060511420a2094046400092120a30105180109204904b1c280004a30828c0205800048880484c828c0084902482580484c04640385000094610518040b000092120a3010518010920023200090984144040a90a4188248258e14000251841460102c0002444ca0d003861011c21505098e40880624520c40024440464002a2100909804a30012422058002c0992412c70a004146004225391020708208829004248021094512484146020a30021240109140844a6c209810c481092008425510c200e1840542202a110158800e18544508e7008144129941a0828c0384100828810518040b00009110421282124051248043121c4900e0600012223850024825b908200e0c0a228414412881600025184904b1c28010518010894384100090992412c712405421203830288a10086806414800490810c4871240381802482581c1814450804340501c0002445c841028825021a00211a40871000921021a00211a40868008469021c4002444012422058002c098e1400828c0e44081c20800490d10520012600004a862054000d80009a08288105180108944146004248390820510cc02320011c20025881084a10c11448468e1400828c0188911c22102112840b000128c04c0df910200b026414601c280021094109202886636025008c8070a004162004225008c8070a004146004248390820d80941051004212808c811211a3850020b100211281084a0844a102c0008c80130373850020a30021241c84102886651142002444046400842544846821128012c4205801c280105180708200121302c31041440828c00844a20a3002124010894084901c2210816011211a043882a0a13240689209c02a850c44881c18005422541420c4488a2198025180844a042480e110840b001889114433008e111211a0438802c3115050831122288660094628861001242289241c221201a0070884084250424806224470884806801c221021094109201889101542802588512480841a04212b910200871041460102c0004a30510cc05862004889b012802426e420801510a20a4020a204146020a3002124010894084901c2210816011211a043882a0a13240689209c02a850c44881c18005422541420c4488a2198025180844a042480e110840b001889114433008e111211a0438802c3115050831122288660094628861008680009211449201c90070884806801c221010d0070a00084250424822a2143112264148021c422423470a00414604484688160088a80e440802c0990518070a000842504248016188012220121314412b90821105200126001c11800268000d800095000318a24900868000911021a00a249051248043400048890190071840384103a02500484c0249802a1114412b90820311220586200031800268000d80009503c10a20a400e0c0072207204400248440b004146004245043085c8110058431c0480a22500012a0006c72204000268000c6388111c2083901201082a2898c04225016508055280714020a3004308470300806801c280220a4070220384101c4900e060070a0088290004908049800012a0006c0004d00488c025182894c1c20800484c0b28410c620150881c500828c03818004225201a0070a0088290144920e10401084ac06081c280220a4001242012600004d0001b00012a00063721040e2480311220586200031800268000d80009503c10a20a400e440e408802c8900248440b004146004245043085c8110058431c0480a22500012a0006c72204000268000c6388111c2083901200e600000520005200032000062) ]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 105000000 in
theorem ok3 : Excludes (b3.map Prod.fst) :=
  of_valid _ (by decide +kernel)

def b4 : List (ℕ × ℕ) :=
  [ (146050947514552757524365325375637123542106623,0x1ee001),
    (146050947509360463141710576317867177011134975,0x93000498008700061840424282124080c800438004242818610109202054000490818a1007046000630004d0001b0024c002a21021c00026506028401260009218c110900d0080680102a000490c6028401260021c00024843102a0006c0004d00018c0012a000520001880032000148),
    (140443434400447208777902109047590557642211839,0x82560018b0018610cd10881460602213010491a0950688500031a24130070460009a0003611624a20a20205800049080c5808704b2690c88608821121028c08d04a81c30b700499a0150702c41834c001b000134000630004abf8003ed001fc4003b4802b0220a5022000520001880032000148),
    (157246238086720155071352876724484007291601407,0x7d8007e9003f2801),
    (157246238086639659258238384157488966638060031,0x1604c0c84900004d008908ce091f4600203402218412b0492b01a0004a9d4031f0c010229800031800268560940006c02142081900ce1111052048190181820022900006c0004a80018c001345508c000290000c5ce401188117b800462405ce011000c800052062085f2801),
    (157246238086599411351681137873991446311289343,0x2148010a40044c0010c80005200014801062),
    (146051288497714645350230870293077163960779263,0x1148008a40024c0000c80005200014801062),
    (157246237386084597722809573599650158867464703,0x7b8007e9003f2801),
    (157246067255285730970647497169407435641799167,0x84480422404144002310084480424402112020a20011480004d002444044220222101108810d00012420114800036000254000c6000c80001880014800148),
    (157246069274764690387037017940987351687840255,0x21240088858070001188004888088846a0d04d08a64849188095454401980b029c0198035807000222144188010a20012228a910008a406204c0012a0006c0004d00244408490903402684c0d4131680c818813481a0008884085108a91033006ac05812a28000921008a40001b0c404a0009500031800291aa010aa80100064000148000622a8112a84415412055042),
    (157246069274643946667365279090494790707528191,0x2148010a40044c0010c80005200014801062),
    (157202515790254801833545451798850205917463039,0xc248061240c08c02a811000640aa084aa0905508800018800290000a4) ]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 105000000 in
theorem ok4 : Excludes (b4.map Prod.fst) :=
  of_valid _ (by decide +kernel)

def b5 : List (ℕ × ℕ) :=
  [ (157202515790174306020430959231855165263921663,0x85082a8435019006641968440189146512001089004484cb0424ec80656412085084a11262834280c8151220042681a0c232804951042181906882435422194480a03200cc832d088194024b4824154098d6092ae1116026002112008908085080604b5a0c02aa045406403502c25849060640550862a8131a49215c2228e11560260021120089080232406069004ca000254000d80009a008c400018c01222b42800c8a10d221455046022985449012c12996084640640114c128448c8510181905451032c1092b10999910b20262a248096034640645a1400645086910a2a8230114c328840c8098a89202580d22e04b69048e704095508b1c1234d4036406400c270a288404530b41800c8a132884194024640645a140254231aa110a89200114c128448aa510181905451032c10968108d10481a44280258951240b48245a0c006450994420b40845a140328048c80982a8232580d2d0c00012c4348852a826344500cc41226a2193540e9a8066910a009625a0c006450994420ca012320322aa045a2090b42804a846354221512404b01a154098061988e0950221202142010a44c80c828a2130130354221514400229854510008a6030320cb042454912d0211a2090a89205a412328441683001990605413c08a6194420b40845a140328048ae0915504c1a4428aa08c960346406405413d8098032284b41801a4428aa08d207000608d65088328048c80c89508c44188354221512404b01a5cc8049a0960c11acb0420c0c82d20919402495980a5089190130022c8a8a20321440606412a288a89202580d004591a2280cb0425a042344121690482682583046b284416830019906651082d021168500ca0122a8260d2214550264704ae39205542634904ab48240114c0aa08c3110a199062a944220c412b109a89206a844328048860374b01a008b2154230a249034885310311542308e4314724885c09cb209510620b48240c0c832c109207003488531031190190aa118011640114c1809801702701827489a02d0a006910a2a81330230180981aa110a6821c3d4052103fa2600188854418800609c022c84b01a3023029a08751042d14082122110190080c80a8c014ac426aa0458068004291320320a2884c04c0d508854510008a6168300191423013030c86194420ca012320322d0a01aa110a89200114c128448aa510a8a207312046064196084b4084688240d2214012c4a89205a412328441683001990605413c08a6194420b40845a140328048c80982a8232580d06426151240b4180004b10d2214aa098a8a200114c0606412a28826825c54912d0211a2090b482405413d80980c8510aa81103046b00d009422419906651082d021168500ca01254510008a60303209514413412f44121960848a9225a41232804968500191422b8245541306910a009625a0c0064508c04c0c32186510819019155022c7048c5c096d0a01aa110a89202580d0aa04c8e0955400fa5409ad0601a2090c034055408980981aa110a8920004b10d2214550461a8138c80d0d20958e48155098d2412ad20915144064288154118182658e481a882154490354221940244b01a289240d2214c904b620622a84611c8628e4910229830130244d01207003488532412d5423122680b42801a442802588a801fd104855408990190950260601b5a0c00025886910a9508c481c0354221512404b01a15409b44c00085220b81380c3319019051442602606a8442a288004530a8a200114c060641960848a9225a04234412151240b4824650882d06003320c0a8278114c32884168108b42806500915c122aa098348851541192c068c80c80a827b0130064509683003488515411a40e000c11aca110650091901912a118883106a8442a248096034b990093412c1823596084181905a4123280492b3014a1123202600459151440642880c0c8254511512404b01a008b234450196084b4084688242d20904d04b0608d650882d06003320cca2105a0422d0a01940245504c1a4428aa04c8e0955301a1541192c068c04c034825154098d22158e48155098d2412ad2090045302a8230c442866418aa510883104ac426a2481aa110ca012008b215423096034512481a442988188aa11847218a3924408a60c04c0913405a1400d221455026d130073900410a442b1196406400c270a28842b1190184e54510328840aa118602600114c2d060032284602606190c32884194024640645a140354221512400229825089154a2151440e62408c0c832c10968108d10481a44280258951240b4824650882d06003320c0a8278114c32884168108b428065009190130550464b01a0c84c2a248168300009621a44295413151440022980c0c82545104d04b8a9225a042344121690480a827b0130190a21550220608d601a01284483320cca2105a0422d0a0194024a8a200114c0606412a28826825e882432c10915244b4824650092d0a00322845704892446d541306910a009625a0c0064508c04c0c32186510819019155022c7048c5c096d0a01aa110a89202580d0aa04c8e0955400fa5409ad0601a2090c034055408980981aa110a8920004b10d2214550461a8138c80d0d20958e48155098d2412ad20916810888310321440aa08c0c132c7240d4410aa2481aa110ca0122580d1449206910a64825b10311542308e431472488114c18098122680903801a442992096aa118913405a1400d2214012c45400fe88242aa044c80c84a8130300dad0600012c4348854a846240e01aa110a89202580d0aa04da26000429100c3300603c08508022420049080018c001340006c0214212a10c69128d508854410b4412095086348940c8a12a2480c84505508c601a02a24803320cb42806512032c10968108aa8115a04232c10940640191826c830798843a2090b4220658212d2090303204b04a17408caa04d510421819068824354220a61142a8613214432884001328a8a200c48a2a2481a2300d5088544108606406a058aa81168824060641510425308a4cc9062e18201328d1180544108d40b1cc421b42200c0c835422169048ca0122a8461809800844802242021420b205596084b4084501900aa04d5104218190688243542206a0584b0921641286064055086a2861004ca300d01a23006204315409a80c819402460260021120089080232404284254218d22518a0d0d508854410b4412095086348940c8a10664195124064228731406d0a00084d0ca240658212d0211550224b04a1640ab2c1096810855068650090b2054aa0d0ca0125a1100646085902acb0422a834328049684401914254488344121690481819015409aa208430320d10486a8442a208430320d10485540892844933241191825448835422168440ca012154098d6092ae1116026002112008908085082c8152a83422c24830320cb0425a042328049406402a8136500918810c550263492402134220c4032114b422065009344120303202a8431a49200265180680b48244ec8055c2228e1155508c301300108900448401192030348001b0012220009a0003180025402290000310005200014800190) ]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 105000000 in
theorem ok5 : Excludes (b5.map Prod.fst) :=
  of_valid _ (by decide +kernel)

def b6 : List (ℕ × ℕ) :=
  [ (157202515790134058113873712948357644937150975,0x2148010a40044c0010c80005200014801062),
    (146029511755459701073485087222008591075590655,0x1148008a40024c0000c80005200014801062),
    (137655841250631514710510258378210260805566975,0x1ed001),
    (157245216518216573707981001013413621283242495,0x5f4006f24036d201),
    (157179882334921534674204998859969699761963519,0x1ed001),
    (157245984178456751395610704919309325380436479,0x149800442a5a08c99409fd8802aa0d005260311080002540d02a0006c0004d01a0940014801813000290000c403046),
    (157246242033109775443085337142886034076418559,0x21241e08805c884528308451a01082aca894302241722100a4c011468301241d1181885086024830224120a40448840221268140095184228d005260011210149809052035068011210149800a4c04829012a30972211e088074460621423c11009052020640682400a812831128018430004a8001b0001342a08a000640002900f0420003100c0980014803046),
    (157245986836911475314842222497521949237920255,0x1160004ca2d64024b04b2a0920c816002650022c09790080c21800254000d80009a00c11800290000a41908c000640000c40f042),
    (157202430693946862842119138777172179610059263,0xc0c40416000122218188082c00024845502748248103080128840a4c00526001148000254108900681500036000268030464a04a0001880014800190fa40000c09800291fc001),
    (157246248060998492615303970283007854195589631,0x132802192008b000610c060580009a00052000254030460003101826000320000a4),
    (146052058125916462060974852093726765837533695,0x994034c90149800442a0222501148010d000132800911008b000610c0012a000520003600026800062000a400c0980608c00190),
    (157245982849309885249109438697198054105235967,0x22c0009940111281a6480a4c00221501148010d0001328011600048880610c00190000950003600026803046000a40001880604c000a4),
    (146052058126077453687203837227716847144616447,0x1184201903008b000458020b0005a8c1450a825500118421058000c8180458008700206101030830092180890b488400c21800254000a40006c0004d0000c4c4404000c83102100029003046),
    (157246238045669177003581538476552220250817023,0xb046108a300212412304b8a81391825db822003026000952e046462054000d80009a000523b8021fc001000310006400608c000a4),
    (157245982849470876875338423831188135412318719,0x13280849226816181240448240f04a9a4c82c2084044c2c4280008b01702300132808448042242c300561a00b082104224043084448240f04a8ac12c211202184208448112090560960d3240226162140081840c05204d02c150490d2640228c008492150491340b00f2144f00cb024803c12a493252241200cc502112160822879088ac1641e4281e095249929120902112161802b0d0058410b38221f0803c4300058a54560960c31402261621400060b40132801903008b0128229fc001fc40080c21800254000a40006c0006400026803046ee20000c098000c400148),
    (157202426706506264402615340110838365784457727,0xc08842a092042491341a0c08244d04a8344a00610c0012a0006c00018bf100200134000c800c1180014800148),
    (157246248091908884851269116009103465155478015,0x132802192008b000610c0012a0304c0181600026803046000520001880032000148),
    (157246077950806554020451991003495538276516351,0x132802192008b000c0b000062018430004a800268000a4000a40182600032003046),
    (146030280064818115716382851375912125330440703,0x265180448a209030110808a40086800099400488804580030860009500036000268001480003100c1180014800190),
    (157245984168153287316955656343944121727140351,0x4ca0210901090810540004ca0045800308600095000290001b0001900009a000520000c403046) ]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 105000000 in
theorem ok6 : Excludes (b6.map Prod.fst) :=
  of_valid _ (by decide +kernel)

def b7 : List (ℕ × ℕ) :=
  [ (157246071892007444612268212137278107197456895,0x8b008e0960c2842704a804ca002444022c001160008b001850801328009111540aed6402030860009500036000268001900182300018800290000a4),
    (157245986826608011236187173922156745584624127,0x2650108484828401130920a1008680c906824142180a40044c2c906824142180a4008680a0510042341a1085a0a0008424082c00185080122200994008b000610c0012a0006c0004d00608c00062000c800c0980014800148),
    (157202430683643398763464090201806975956763135,0x9a8840114831090003086020950083600826800190080a4000290020c403046),
    (157180652622545052418872089483992335449670143,0x1ed001),
    (146030280064979107342611836509902206637523455,0x26518084810580602120215012830001903004ca0045800308600095000290001b000134018230001880029000190),
    (140455093765347719207828135171141612964233727,0x994011483009803029000994008b015a210030860009500029274420bb2010006c0004d374020001900182300018bd880200148),
    (157246239374896538963197297265658532179558911,0x22216214002124160880000950003600026800148000310002900608c00190),
    (157246069233713712319265679693055564647055871,0x16f001),
    (157245984168314278943184641477934203034223103,0x4fc006764032f201),
    (157180649964251320125869557039769792899269119,0x6ec007b8803cd400),
    (157245984163122298997299870906754080880804351,0x9940c4c90451801082a08425042480415000122200994008b000604c03086000c80004a8001b000134000a40001880608c000a4),
    (157246071948676497044870979301786727290585599,0x4ca28e084c0848085406824028e085a030000994008b000610c0012a0006c0300d0003200c1140182300018800290000a4),
    (157245986878125331629462416798982763851104767,0x1109252251106801980702134008984162951814805825c4a64a320580a992811308611203132409460042a0341201106801998205825c606200122200994008b0252251106801980702134008984162951814805825c4a64a320580a992811308611203132409460042a0341201106801998205825c60620022c00099400490808908084480221203c1282c52a16097129928c81602a64a044c2f04104a4c806112088848d0180042a0341201106800b04b8c0c401e094162950b04b894c94640b015325022610c224062648128c0d0280042a0341201106800b04b8c0c41542300122200994008b001e094162950b04b894c94640b01532502261782082526403089044424680c0021501a09008834005825c606200f04a0b14a85825c4a64a320580a99281130861120313240946068140021501a09008834005825c60620aa11801160004ca00248404484042246830000610c0012a000520003600026803046000310005200032003026),
    (157245986878085083722905170515485243524334079,0x2148010a40044c0000c80005200014801062),
    (157246242012583343098889732559150667423367679,0x22c002211021c0010e0004442009110004a8001b000134000a4000290000c403046),
    (157202515749203823765774113550918418876678655,0x7710079c8027b009),
    (157180652622706044045101074617982416756752895,0x7710079a802bb009),
    (157202430678612410443808304764616935110427135,0x8b00045801084a1819008a1602105410920c0540008b0002651860c0941800048880610c0012a0005200036000320001340181300c118000c400148),
    (146052058125834079627240488607192778918674943,0x264231920d0a0290489443f0803cc403dd10006c12cb20947900a00911008a40001b000134000a4000318003200012add00468844188048c4084000317e800476412000a4),
    (157246238045425802943618189856028152024875519,0x849008290004520109202064035104201c00023101052020340010c8002290482901032018112080d005908cc0380250c00023106060873900400291f28012b04a0006400014800062) ]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 105000000 in
theorem ok7 : Excludes (b7.map Prod.fst) :=
  of_valid _ (by decide +kernel)

def b8 : List (ℕ × ℕ) :=
  [ (146051288456179120219922684210226011110982143,0x1f4801f8408d504654a1843102ae408802c218a225164048000630004a8001b1f8801f60047c20255418892034b208401c11a24260000d8000957202400018c00134c900a2482500014800148000c80c4128e201400062),
    (146030280064735733282648487889378138411581951,0x1d90495c09404590f9201f8408b34108024852a118068232a4129d2014000c60009a00036000254321106e8010c8841fa002000a40003100052064121f8801),
    (157246069233470338259302331072531496421114367,0x5b410008a6148440022125211000018c0012a0006c0001880032137005f6200ed80400014800148),
    (157245984168070904883221292857410134808281599,0x4fc006764032f201),
    (157246071871157142394994766366023631664923135,0x2104840c40d048052110008908108840841204221101a0000134084421031034120148440000630004a8001b0044240003100052000320000a4),
    (157202515748960449705810764930394350650737151,0x2c8853a032064260862c5620624504ce9208555023d11402c846528068022901888500031802588001340006c0004a802484684480221225845008984013284b08a011308026510532504a2101130a40e0008640cb802d21100d089004484009110004a8001b0001341908a35104a90481a2090d114053500aa2245a2090a41201504c98098004530424426882429a804319088b0985221010910822a80a4600042482a2245a2090a41201504c98098004530424420424284160054132a412021221291081a2090d114055408fe1012c08c008490034098089088488408485082c010910948840d1048688a02aa047f0809604600424801a08c04530043200c44280884804484620621500d808a61486000221202190002588b21194a01a0004d002484000d800095000318046209609400052000520000c400190),
    (157245986805757709018913728150902270052090367,0xcf040c7c207412000864020610082c0021180001489d90080018964231f88015d804800643b880255026) ]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 105000000 in
theorem ok8 : Excludes (b8.map Prod.fst) :=
  of_valid _ (by decide +kernel)

def b9 : List (ℕ × ℕ) :=
  [ (157202430678369036383844956144092866884485631,0xa49203400d344501a2090159848114c802588044260616052408b44501cc402d11403400d292481a2090a4811030b00aa08e31248188256c844292480d0034620621414839c80208640959048c84c004590000d8000950341180018c001340114800490a9a0845052018190688242920458c0c0d118031101980848044580224353410b44600c408626825f3900410c80023246808a31021b44600a60d026815808c90a205f492209908ccac82692045a2300620431340ac5e092023246840a5484909a0962f049978049340aca205e0452c14c250110981a04c045180841501109b44600c408626825f3900410c80023245306852508109180c04240228c212301808480445802243481c01a0228c4086d11807c6006566020d0c2a4a102032018110820b00a491052408b44120d0124a68216c84400464949240c30685ac8070c12bf0810c60601a0ca1a1028c0824011922123030c1a1b2110d1048004ca01a18410894011920bc126e02404d02b288179640aae1200c4086009940343081858002324530685c20831818010894b4904342051810481082a268159440bcb2054848c0b848031021b446014902202243481c021a09786095181906882400890d2070018190688242a42482f049d10484bc026e02414902202260141480d0e41a2090a0310021900088b00451820610212301810481082a0846903430808a30848c060412042128211a40445804b10141481019004d04b268159440bc10e106872028290301210a205f0d04ba68216c8443e30020d0c21889461825460641a2090114480114601ca100d0c24246030109012844044860228c212301808480445802243481c02920454d042d1180310218a0a40330580228c03942109180c042480700042348a0a40086403439053410b4412149022d11802c84650e12a33118043840111601a1840451842460301090088b00962040640302210416003102a0702c008c4000254000d80009a0c845292480d0034c60602182740893009422c62206303018804dec4011904a0ec42402588c4406d11406882414c9202609dc321881126002588c04244304ecc846462215b2110a68217390054c9202609dc3218d24901a00688609d0224c0c442808980012c4022236ac8069a8040e0c8a8813d2408b44501cc40284520302091808498c0c0d104843d00c12c40318481052408aa0021094109204064001126244a20c04244304ecc84669a085ce4010706454409e92044c4046d1140534109a006949240e7200cac9074412032094188256c844292480d00346206214148010c800441e009620250880893149022c03402c826476212044981988c0c442a92481406206801a3010910c13a012c40220f004b10089300942204b100219001c190022c819098008a401a08c001340006c0004a80018c01222000520006400029000062) ]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 105000000 in
theorem ok9 : Excludes (b9.map Prod.fst) :=
  of_valid _ (by decide +kernel)

def b10 : List (ℕ × ℕ) :=
  [ (146029511713924175943176901139157438225793535,0x420a901881805084146120310021240024c28908a0420a90188080c40084906011200490980508084154ca05101880828c20848a4ca05101880109208908a448452650281082ac042420310224228109149940a6021210188010920c02240090900018c0012a0006c004888024845182200911004908a30140122210540314128a22140122200921146088024440124228c05314128a22140122230148004888415006089000911004888415005180ac04840048880244420a8028c05602421561085110a28885042428a301460290009110048884150060890084900004a80018c00134000520005200032000062),
    (146018622683375002770880900780250117972247039,0x220a10046400121228c098c0621d011928184082a000018c0012a7a8048049092a094000d80009a042423e9003ae40176900d5042154108af004000c80005200014800062),
    (146018622678182708388226151722480171441275391,0x320240ab0840730064140047188603100841a0421280244450320009627c2042505212a095c8090082a0321200ab084288851440a80018c0013410c615a044321200ab084058431444a000254000d8b40480005235e002000a47690080018800321ae401),
    (157245211201307440306287944343578197945827839,0x8248041240108c0000c80005200414801062),
    (140454325414453779434622184934386925859586559,0x121203112301181ae0816c88456046664068000d8000950003199a091808c0468252ec0875c102d9108ac08ccc80d0001b00012a000635c20535c803320947680480064274028dd008fc40080018b5e002000a4),
    (140443436378712311879671435517709659075068415,0x180a4301108b90257c8109b48250e096000d813825831420024846031040610082a000265001242063041b4825b2210a704200921180c400e184000d80009a00031800254603100628421c118002680c60836904a1c12c001b02f049062845e0441b22118088417824831422f0220d9108c044204248021228d9108c044236442301108109200848a01c308001b000134000630004aa5412a00190000526b9007f1001af001000a4000189da403f8010),
    (157244870919102778644653694332362344187904511,0x8248041240108c0000c80005200414801062),
    (157201655058503819459793845757218509625049599,0x8248041240108c0000c80005200414801062),
    (157246238045506298756732682423023192678416895,0x7b8007e9003f2801),
    (157245982849307998628489567777659107839918591,0x60490008a4041480000d800095004909812400444202294021a0002650218422241130248000268000c600095004888001b020a4001188042240ca0849a090000c80005200014800062),
    (146018622724910527901189086863101270822044159,0x1148008a40024c0000c80005200014801062),
    (157244876916040541237579956976301208642863615,0x1148008a40024c0000c80005200014801062),
    (157201661055441582052720108401157374080008703,0x1148008a40024c0000c80005200014801062),
    (157168993963794062535832107324435413319369215,0x6790071e8029f005),
    (157245984168151400696335785424405175461822975,0x82a00211a010848043400111081a10c0a700206100114a010d000442211448004ca0211a020a80084842500a8003200012a0091100036000268000c6a28114a0a0004521aa20055048000290000c400148),
    (157246071871237638208109258933018672318464511,0x10d0001242022215741000018c001340006c0004aa8a085a0900fc400f7100676402aa110000c80005200014800062) ]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 105000000 in
theorem ok10 : Excludes (b10.map Prod.fst) :=
  of_valid _ (by decide +kernel)

def b11 : List (ℕ × ℕ) :=
  [ (157202515749040945518925257497389391304278527,0x64260022c80006c0004a80018c00134011480cc0aa40e000a4900009500036000268000c60434001110b109003102a903800004a8001b0001340434000031a8a085207000009500036000268000c6c424001108802444aa090000c80005200014800062),
    (137655843228896617812279584848329362238423551,0x1af001),
    (157244870919103407518193651305541992943010303,0x423002118020920000a40002900032000062),
    (157179884313186637775974325330088801194820095,0x1148008a40024c0000c80005200014801062),
    (146052143191193257727152484168037171195888127,0x8c8004640012c0000c80005200014800062),
    (146052058125793824351071445952915809583055359,0x8c8004640012c0000c80005200014800062),
    (157246238045385547667449147201751182689255935,0x8c8004640012c0000c80005200014800062),
    (157202515748920194429641722276117381315117567,0x8c8004640012c0000c80005200014800062),
    (146052058120642092311743921665233207756407295,0x8c8004640012c0000c80005200014800062),
    (157246237380812114594198514090695547051655679,0x8c8004640012c0000c80005200014800062),
    (157246238086599403982069341503211997302440447,0x8c8004640012c0000c80005200014800062),
    (157202515790134050744261916577578195928302079,0x7e4007f1003f1801),
    (146051287791483678310308601931539067974009343,0x960009300049800462001260011880025800c4220611102c3000014800062),
    (146050777368176685817857226914715287337124351,0x1fc001),
    (140454323420611471378506836433588711447413247,0x1ed001) ]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 105000000 in
theorem ok11 : Excludes (b11.map Prod.fst) :=
  of_valid _ (by decide +kernel)

def reps : List ℕ := ((((((((((((direct.map Prod.fst ++ b0.map Prod.fst) ++ b1.map Prod.fst) ++ b2.map Prod.fst) ++ b3.map Prod.fst) ++ b4.map Prod.fst) ++ b5.map Prod.fst) ++ b6.map Prod.fst) ++ b7.map Prod.fst) ++ b8.map Prod.fst) ++ b9.map Prod.fst) ++ b10.map Prod.fst) ++ b11.map Prod.fst)

theorem all : ∀ p ∈ reps, Unit21.Impossible p :=
  (append (append (append (append (append (append (append (append (append (append (append (append CycleSeven.impossible ok0) ok1) ok2) ok3) ok4) ok5) ok6) ok7) ok8) ok9) ok10) ok11)

end CycleSeven.Tree
end

section
noncomputable section
open Finset
namespace CycleSeven.Orbit

def a0r0 : S := {{0,4,5},{1,4,5},{2,4,5},{3,4,5},{0,4,6},{1,4,6}}

private def c0r0 : List ℕ := []

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r0 (known : AllImpossible) : Ready 0 a0r0 :=
  row_ok known 0 a0r0 c0r0 (by decide +kernel)

def a0r1 : S := {{0,4,5},{1,4,5},{2,4,5},{3,4,5},{0,4,6},{3,4,6}}

private def c0r1 : List ℕ := []

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r1 (known : AllImpossible) : Ready 0 a0r1 :=
  row_ok known 0 a0r1 c0r1 (by decide +kernel)

def a0r2 : S := {{0,4,5},{1,4,5},{2,4,5},{3,4,5},{0,4,6},{0,5,6}}

private def c0r2 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1064,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r2 (known : AllImpossible) : Ready 0 a0r2 :=
  row_ok known 0 a0r2 c0r2 (by decide +kernel)

def a0r3 : S := {{0,4,5},{1,4,5},{2,4,5},{3,4,5},{0,4,6},{1,5,6}}

private def c0r3 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1314,0,4450,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r3 (known : AllImpossible) : Ready 0 a0r3 :=
  row_ok known 0 a0r3 c0r3 (by decide +kernel)

def a0r4 : S := {{0,4,5},{1,4,5},{2,4,5},{3,4,5},{0,4,6},{3,5,6}}

private def c0r4 : List ℕ := [
    0,0,0,0,0,0,11204,0,0,0,0,11210,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r4 (known : AllImpossible) : Ready 0 a0r4 :=
  row_ok known 0 a0r4 c0r4 (by decide +kernel)

def a0r5 : S := {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,4,6},{2,4,6}}

private def c0r5 : List ℕ := []

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r5 (known : AllImpossible) : Ready 0 a0r5 :=
  row_ok known 0 a0r5 c0r5 (by decide +kernel)

def a0r6 : S := {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,4,6},{3,4,6}}

private def c0r6 : List ℕ := []

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r6 (known : AllImpossible) : Ready 0 a0r6 :=
  row_ok known 0 a0r6 c0r6 (by decide +kernel)

def a0r7 : S := {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,4,6},{0,5,6}}

private def c0r7 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3376 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r7 (known : AllImpossible) : Ready 0 a0r7 :=
  row_ok known 0 a0r7 c0r7 (by decide +kernel)

def a0r8 : S := {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,4,6},{1,5,6}}

private def c0r8 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9444,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r8 (known : AllImpossible) : Ready 0 a0r8 :=
  row_ok known 0 a0r8 c0r8 (by decide +kernel)

def a0r9 : S := {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,4,6},{2,5,6}}

private def c0r9 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,1648,0,0,0,0,0,0,0,0,0,0,0,0,
    0,11364,0,0,0,0,0,0,0,0,0,0,0,0,0,7646,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r9 (known : AllImpossible) : Ready 0 a0r9 :=
  row_ok known 0 a0r9 c0r9 (by decide +kernel)

def a0r10 : S := {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,4,6},{3,5,6}}

private def c0r10 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,240,0,0,0,0,0,0,0,0,0,0,0,0,0,8804,0,0,0,0,
    0,0,0,0,0,0,0,0,11312,0,0,0,0,0,0,0,0,0,0,0,1700,0,0,0,
    0,0,0,0,0,0,0,6512,0,0,6058,0,12079,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r10 (known : AllImpossible) : Ready 0 a0r10 :=
  row_ok known 0 a0r10 c0r10 (by decide +kernel)

def a0r11 : S := {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{3,4,6},{0,5,6}}

private def c0r11 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,810,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13360,
    0,0,0,0,0,0,0,0,0,0,0,0,0,13354,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r11 (known : AllImpossible) : Ready 0 a0r11 :=
  row_ok known 0 a0r11 c0r11 (by decide +kernel)

def a0r12 : S := {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{3,4,6},{1,5,6}}

private def c0r12 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,688,0,0,0,0,0,0,0,0,0,0,0,0,0,8932,0,0,0,0,
    0,0,0,0,0,0,0,0,13104,0,0,0,0,0,0,0,0,0,0,0,2468,0,0,0,
    0,0,0,0,0,0,0,8560,0,0,13802,0,18735,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r12 (known : AllImpossible) : Ready 0 a0r12 :=
  row_ok known 0 a0r12 c0r12 (by decide +kernel)

def a0r13 : S := {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{3,4,6},{3,5,6}}

private def c0r13 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,10992,0,0,0,0,0,0,0,0,0,0,0,0,
    0,10986,0,0,0,0,0,0,0,0,4848,0,0,4842,0,19370,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7884,0,0,0,0,0,0,
    0,0,0,0,7878,0,0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r13 (known : AllImpossible) : Ready 0 a0r13 :=
  row_ok known 0 a0r13 c0r13 (by decide +kernel)

def a0r14 : S := {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,5,6},{2,5,6}}

private def c0r14 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,2408,0,0,0,0,0,0,0,0,0,0,0,0,
    0,13154,0,0,0,0,0,0,0,0,0,0,0,0,0,13148,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r14 (known : AllImpossible) : Ready 0 a0r14 :=
  row_ok known 0 a0r14 c0r14 (by decide +kernel)

def a0r15 : S := {{0,4,5},{1,4,5},{2,4,5},{0,4,6},{1,5,6},{3,5,6}}

private def c0r15 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,750,0,0,0,0,0,0,0,0,0,0,0,0,0,15650,0,0,0,0,
    0,0,0,0,0,0,0,0,7598,0,0,0,0,0,0,0,0,0,0,0,2274,0,0,0,
    0,0,0,0,0,0,0,10274,0,0,17622,0,15072,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r15 (known : AllImpossible) : Ready 0 a0r15 :=
  row_ok known 0 a0r15 c0r15 (by decide +kernel)

def a0r16 : S := {{0,4,5},{1,4,5},{2,4,5},{1,4,6},{2,4,6},{3,4,6}}

private def c0r16 : List ℕ := []

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r16 (known : AllImpossible) : Ready 0 a0r16 :=
  row_ok known 0 a0r16 c0r16 (by decide +kernel)

def a0r17 : S := {{0,4,5},{1,4,5},{2,4,5},{1,4,6},{2,4,6},{1,5,6}}

private def c0r17 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,7844,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r17 (known : AllImpossible) : Ready 0 a0r17 :=
  row_ok known 0 a0r17 c0r17 (by decide +kernel)

def a0r18 : S := {{0,4,5},{1,4,5},{2,4,5},{1,4,6},{2,4,6},{3,5,6}}

private def c0r18 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,7332,0,0,0,0,0,0,0,0,0,0,
    0,0,0,7326,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,13860,0,0,13854,0,19614,0,0,0,0,0,0,0,0,0,0,0,7448,0,0,0,0,0,
    0,0,0,0,0,7442,0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r18 (known : AllImpossible) : Ready 0 a0r18 :=
  row_ok known 0 a0r18 c0r18 (by decide +kernel)

def a0r19 : S := {{0,4,5},{1,4,5},{2,4,5},{1,4,6},{3,4,6},{1,5,6}}

private def c0r19 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,15780,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,2596,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,16536,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r19 (known : AllImpossible) : Ready 0 a0r19 :=
  row_ok known 0 a0r19 c0r19 (by decide +kernel)

def a0r20 : S := {{0,4,5},{1,4,5},{2,4,5},{1,4,6},{3,4,6},{2,5,6}}

private def c0r20 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,11108,0,0,0,0,0,0,0,0,0,0,
    0,0,0,12958,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,11684,0,0,12312,0,19428,0,0,0,0,0,0,0,0,0,0,0,11416,0,0,0,0,0,
    0,0,0,0,0,7698,0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r20 (known : AllImpossible) : Ready 0 a0r20 :=
  row_ok known 0 a0r20 c0r20 (by decide +kernel)

def a0r21 : S := {{0,4,5},{1,4,5},{2,4,5},{1,4,6},{3,4,6},{3,5,6}}

private def c0r21 : List ℕ := [
    0,0,0,0,0,0,0,0,2968,0,0,0,0,0,0,0,0,0,0,17444,0,0,10392,0,
    14551,0,0,0,0,0,0,0,0,0,0,0,16152,0,0,0,0,0,0,0,0,0,0,0,
    0,0,16588,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,3404,0,0,0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r21 (known : AllImpossible) : Ready 0 a0r21 :=
  row_ok known 0 a0r21 c0r21 (by decide +kernel)

def a0r22 : S := {{0,4,5},{1,4,5},{0,4,6},{1,4,6},{0,5,6},{1,5,6}}

private def c0r22 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10719 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r22 (known : AllImpossible) : Ready 0 a0r22 :=
  row_ok known 0 a0r22 c0r22 (by decide +kernel)

def a0r23 : S := {{0,4,5},{1,4,5},{0,4,6},{1,4,6},{0,5,6},{2,5,6}}

private def c0r23 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,7011,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10350,0,0,0,0,10349,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r23 (known : AllImpossible) : Ready 0 a0r23 :=
  row_ok known 0 a0r23 c0r23 (by decide +kernel)

def a0r24 : S := {{0,4,5},{1,4,5},{0,4,6},{1,4,6},{0,5,6},{3,5,6}}

private def c0r24 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,7087,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,8686,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8685,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r24 (known : AllImpossible) : Ready 0 a0r24 :=
  row_ok known 0 a0r24 c0r24 (by decide +kernel)

def a0r25 : S := {{0,4,5},{1,4,5},{0,4,6},{1,4,6},{2,5,6},{3,5,6}}

private def c0r25 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,5731,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5808,0,0,0,0,5807,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5924,
    0,0,0,0,0,0,0,0,0,5923,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,5936,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5935,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,5796,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,5795,0,0,0,0,0,0,0,0,0,8482,0,0,0,0,8341,0,
    0,0,0,19168,0,0,0,0,19167,0,0,0,0,8342,0,0,0,0,8481,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r25 (known : AllImpossible) : Ready 0 a0r25 :=
  row_ok known 0 a0r25 c0r25 (by decide +kernel)

def a0r26 : S := {{0,4,5},{1,4,5},{0,4,6},{2,4,6},{0,5,6},{3,5,6}}

private def c0r26 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,6441,0,0,0,0,7146,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8430,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,10149,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,10156,0,0,0,0,0,0,0,0,0,8423,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r26 (known : AllImpossible) : Ready 0 a0r26 :=
  row_ok known 0 a0r26 c0r26 (by decide +kernel)

def a0r27 : S := {{0,4,5},{1,4,5},{0,4,6},{2,4,6},{1,5,6},{2,5,6}}

private def c0r27 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17577,0,0,0,0,18090,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10094,
    0,0,0,0,0,0,0,0,0,18341,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,18348,0,0,0,0,10087,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r27 (known : AllImpossible) : Ready 0 a0r27 :=
  row_ok known 0 a0r27 c0r27 (by decide +kernel)

def a0r28 : S := {{0,4,5},{1,4,5},{0,4,6},{2,4,6},{1,5,6},{3,5,6}}

private def c0r28 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,6256,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5652,0,0,0,0,5866,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14244,
    0,0,0,0,0,0,0,0,0,18403,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,11810,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12591,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,14180,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,10211,0,0,0,0,0,0,0,0,0,6242,0,0,0,0,10220,0,
    0,0,0,12576,0,0,0,0,18412,0,0,0,0,5846,0,0,0,0,8607,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r28 (known : AllImpossible) : Ready 0 a0r28 :=
  row_ok known 0 a0r28 c0r28 (by decide +kernel)

def a0r29 : S := {{0,4,5},{1,4,5},{0,4,6},{3,4,6},{0,5,6},{3,5,6}}

private def c0r29 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4974,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,7279,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,7276,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r29 (known : AllImpossible) : Ready 0 a0r29 :=
  row_ok known 0 a0r29 c0r29 (by decide +kernel)

def a0r30 : S := {{0,4,5},{1,4,5},{0,4,6},{3,4,6},{1,5,6},{2,5,6}}

private def c0r30 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,6308,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14050,0,0,0,0,18159,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11940,
    0,0,0,0,0,0,0,0,0,12643,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,14114,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18223,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,6372,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,7203,0,0,0,0,0,0,0,0,0,6318,0,0,0,0,7212,0,
    0,0,0,18208,0,0,0,0,12652,0,0,0,0,18144,0,0,0,0,8737,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r30 (known : AllImpossible) : Ready 0 a0r30 :=
  row_ok known 0 a0r30 c0r30 (by decide +kernel)

def a0r31 : S := {{0,4,5},{1,4,5},{0,4,6},{3,4,6},{2,5,6},{3,5,6}}

private def c0r31 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11009,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,5999,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,4871,0,0,0,0,0,0,0,0,0,11881,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,5955,0,0,0,0,11849,0,0,0,0,19841,0,0,0,0,19906,0,0,0,
    0,12170,0,0,0,0,12676,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,19888,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,12198,0,0,0,0,14284,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,12716,0,0,0,0,0,0,0,0,0,
    15110,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r31 (known : AllImpossible) : Ready 0 a0r31 :=
  row_ok known 0 a0r31 c0r31 (by decide +kernel)

def a0r32 : S := {{0,4,5},{3,4,5},{0,4,6},{3,4,6},{0,5,6},{3,5,6}}

private def c0r32 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,10817,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r32 (known : AllImpossible) : Ready 0 a0r32 :=
  row_ok known 0 a0r32 c0r32 (by decide +kernel)

def a0r33 : S := {{0,4,5},{3,4,5},{0,4,6},{3,4,6},{1,5,6},{2,5,6}}

private def c0r33 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4993,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,4994,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,4999,0,0,0,0,0,0,0,0,0,5000,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,11971,0,0,0,0,11977,0,0,0,0,19969,0,0,0,0,19970,0,0,0,
    0,11978,0,0,0,0,11972,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,10885,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,5030,0,0,0,0,5029,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,5036,0,0,0,0,0,0,0,0,0,
    5035,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready0r33 (known : AllImpossible) : Ready 0 a0r33 :=
  row_ok known 0 a0r33 c0r33 (by decide +kernel)

end CycleSeven.Orbit
end
end

section
noncomputable section
open Finset
namespace CycleSeven.Orbit

def a1r0 : S := {{0,4,5},{1,4,5},{2,4,5},{3,4,5}}

private def c1r0 : List ℕ := [
    0,0,0,0,0,1220,0,4356,0,0,4362,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r0 (known : AllImpossible) : Ready 1 a1r0 :=
  row_ok known 1 a1r0 c1r0 (by decide +kernel)

def a1r1 : S := {{0,4,5},{1,4,5},{2,4,5},{0,4,6}}

private def c1r1 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,106,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,1130,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1456,
    0,4592,0,0,0,0,0,0,0,0,0,0,0,1450,0,0,0,0,0,0,4586,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r1 (known : AllImpossible) : Ready 1 a1r1 :=
  row_ok known 1 a1r1 c1r1 (by decide +kernel)

def a1r2 : S := {{0,4,5},{1,4,5},{2,4,5},{1,4,6}}

private def c1r2 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,48,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,1508,0,4644,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1188,0,
    0,0,0,0,0,0,0,0,0,0,0,0,16036,0,0,0,0,16088,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r2 (known : AllImpossible) : Ready 1 a1r2 :=
  row_ok known 1 a1r2 c1r2 (by decide +kernel)

def a1r3 : S := {{0,4,5},{1,4,5},{2,4,5},{3,4,6}}

private def c1r3 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,560,0,4336,0,0,0,0,0,0,
    0,0,0,0,0,554,0,0,0,0,0,0,4330,0,0,0,0,0,0,0,0,0,0,0,
    15588,0,0,0,0,15582,0,0,0,0,0,0,0,0,0,0,0,0,13040,0,0,0,0,13034,
    0,0,0,0,0,0,0,0,0,0,0,1368,0,0,0,0,0,0,4504,0,0,0,0,0,
    0,0,0,0,0,0,1362,0,4498,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r3 (known : AllImpossible) : Ready 1 a1r3 :=
  row_ok known 1 a1r3 c1r3 (by decide +kernel)

def a1r4 : S := {{0,4,5},{1,4,5},{0,4,6},{1,4,6}}

private def c1r4 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,3747,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,9636,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,9635,0,0,0,0,0,0,0,0,0,
    0,0,3748,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r4 (known : AllImpossible) : Ready 1 a1r4 :=
  row_ok known 1 a1r4 c1r4 (by decide +kernel)

def a1r5 : S := {{0,4,5},{1,4,5},{0,4,6},{2,4,6}}

private def c1r5 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,2800,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3818,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,2864,0,0,0,0,0,0,0,0,0,0,0,0,0,9065,0,0,0,0,
    0,0,0,0,0,0,0,0,0,17007,0,0,0,0,0,0,0,0,0,0,0,0,0,9072,
    0,0,0,0,0,0,0,0,0,0,0,0,0,17002,0,0,0,0,0,0,0,0,3823,0,
    0,2793,0,2857,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r5 (known : AllImpossible) : Ready 1 a1r5 :=
  row_ok known 1 a1r5 c1r5 (by decide +kernel)

def a1r6 : S := {{0,4,5},{1,4,5},{0,4,6},{3,4,6}}

private def c1r6 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8176,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,944,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13680,0,0,0,
    0,0,0,0,0,0,0,0,0,0,3875,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,13744,0,0,0,0,0,0,0,0,0,0,0,2532,0,0,0,0,0,0,0,0,0,
    0,9711,0,0,17071,0,17135,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3951,
    0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r6 (known : AllImpossible) : Ready 1 a1r6 :=
  row_ok known 1 a1r6 c1r6 (by decide +kernel)

def a1r7 : S := {{0,4,5},{1,4,5},{0,4,6},{0,5,6}}

private def c1r7 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,4016,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,17200,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,4014,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17198,0,0,0,0,0,0,
    0,0,0,0,0,0,0,9896,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r7 (known : AllImpossible) : Ready 1 a1r7 :=
  row_ok known 1 a1r7 c1r7 (by decide +kernel)

def a1r8 : S := {{0,4,5},{1,4,5},{0,4,6},{1,5,6}}

private def c1r8 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,3120,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,16676,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9200,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,3492,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3502,
    0,0,0,0,0,0,0,0,0,0,0,0,0,9186,0,0,0,0,0,0,0,0,0,0,
    0,0,16686,0,0,0,0,0,0,0,0,0,0,0,3106,0,0,0,0,0,0,0,0,0,
    0,10530,0,0,17814,0,19231,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r8 (known : AllImpossible) : Ready 1 a1r8 :=
  row_ok known 1 a1r8 c1r8 (by decide +kernel)

def a1r9 : S := {{0,4,5},{1,4,5},{0,4,6},{2,5,6}}

private def c1r9 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1968,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3178,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2734,
    0,0,0,0,0,0,0,0,0,0,0,0,0,13218,0,0,0,0,0,0,0,0,0,0,
    0,0,0,16412,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,2096,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,15408,0,0,0,0,0,0,0,0,0,0,0,0,0,16298,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,3560,0,0,0,0,0,0,0,0,0,0,0,0,0,11492,0,0,0,0,
    0,0,0,0,0,0,0,0,15854,0,0,0,0,0,0,0,0,0,0,0,292,0,0,0,
    0,0,0,0,0,0,0,6564,0,0,10652,0,18533,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,2670,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,9566,0,0,0,0,0,0,0,0,0,0,0,
    0,16744,0,0,0,0,0,0,0,0,14626,0,0,19050,0,18471,0,0,0,0,0,0,0,0,
    3228,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r9 (known : AllImpossible) : Ready 1 a1r9 :=
  row_ok known 1 a1r9 c1r9 (by decide +kernel)

def a1r10 : S := {{0,4,5},{1,4,5},{0,4,6},{3,5,6}}

private def c1r10 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,5232,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,432,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5296,0,0,0,0,0,0,
    0,0,0,0,0,0,0,5354,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,878,0,0,0,0,0,0,
    0,0,0,0,0,0,0,8868,0,0,0,0,0,0,0,0,0,0,0,0,13550,0,0,0,
    0,0,0,0,0,0,0,0,1814,0,0,0,0,0,0,0,0,0,0,6768,0,0,6890,0,
    12783,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5424,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,13422,0,0,0,0,0,0,0,0,0,0,0,1764,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,8076,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,7982,0,0,0,0,0,0,0,0,0,0,0,0,0,8040,0,0,0,0,
    0,0,0,0,18594,0,0,17686,0,19296,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,5514,0,0,0,0,0,0,0,0,0,0,5572,0,
    0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r10 (known : AllImpossible) : Ready 1 a1r10 :=
  row_ok known 1 a1r10 c1r10 (by decide +kernel)

def a1r11 : S := {{0,4,5},{1,4,5},{2,4,6},{3,4,6}}

private def c1r11 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,581,0,0,0,0,0,0,0,0,0,
    0,0,0,0,7365,0,0,0,0,0,0,0,0,0,0,0,0,7377,0,0,0,0,0,0,
    0,0,0,0,0,593,0,0,0,0,0,0,0,0,0,0,14341,0,0,14405,0,14469,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7755,0,0,0,0,0,0,0,0,
    0,0,0,0,7786,0,0,0,0,0,0,0,0,14436,0,0,14731,0,14795,0,0,0,0,0,
    0,0,0,2903,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14500,0,0,14808,0,
    19717,0,0,0,0,0,0,0,0,0,0,0,7768,0,0,0,0,0,0,0,0,0,0,9746,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7773,0,0,0,0,0,0,
    0,0,0,0,9734,0,0,0,0,0,0,0,0,0,0,0,0,0,2892,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r11 (known : AllImpossible) : Ready 1 a1r11 :=
  row_ok known 1 a1r11 c1r11 (by decide +kernel)

def a1r12 : S := {{0,4,5},{1,4,5},{2,4,6},{2,5,6}}

private def c1r12 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,1584,0,0,0,0,0,0,0,0,0,0,0,0,
    0,4708,0,0,0,0,0,0,0,0,0,0,0,0,0,10012,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9822,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17374,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1582,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    17372,0,0,0,0,0,0,0,0,0,0,0,0,9128,0,0,0,0,0,0,0,0,17520,0,
    0,10474,0,18857,0,0,0,0,0,0,0,0,4252,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,4706,0,0,0,0,0,0,0,0,0,0,
    0,0,0,9820,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,17518,0,0,10472,0,18854,0,0,0,0,0,0,0,0,0,0,0,4758,0,0,0,0,0,
    0,0,0,0,0,17296,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,10014,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4254,0,0,0,0,0,
    0,0,0,0,0,0,0,0,17298,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r12 (known : AllImpossible) : Ready 1 a1r12 :=
  row_ok known 1 a1r12 c1r12 (by decide +kernel)

def a1r13 : S := {{0,4,5},{1,4,5},{2,4,6},{3,5,6}}

private def c1r13 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,176,0,0,0,0,0,0,0,0,0,0,0,0,0,12900,0,0,0,0,
    0,0,0,0,0,0,0,0,11184,0,0,0,0,0,0,0,0,0,0,0,342,0,0,0,
    0,0,0,0,0,0,0,6128,0,0,6698,0,12847,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,362,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,15518,0,0,0,0,0,0,0,0,0,0,0,
    0,11562,0,0,0,0,0,0,0,0,6178,0,0,6614,0,12244,0,0,0,0,0,0,0,0,
    2206,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,11170,0,0,0,0,0,0,0,0,0,0,0,0,0,15964,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,13988,0,0,17994,0,19684,0,0,0,0,0,
    0,0,0,0,0,0,11542,0,0,0,0,0,0,0,0,0,0,16848,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12910,0,0,0,0,0,0,
    0,0,0,0,0,0,0,13288,0,0,0,0,0,0,0,0,11746,0,0,12374,0,19490,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15498,
    0,0,0,0,0,0,0,0,0,0,16452,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,162,0,0,0,0,0,0,0,0,0,0,13924,0,0,14680,0,
    18903,0,0,0,0,0,0,0,0,0,0,0,13272,0,0,0,0,0,0,0,0,0,0,0,
    0,0,15948,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,3268,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6114,0,
    0,6678,0,12832,0,0,0,0,0,0,0,0,3282,0,0,0,0,0,0,0,0,0,0,0,
    0,0,16466,0,0,0,0,0,0,0,0,0,0,0,0,0,16838,0,0,0,0,0,0,0,
    0,0,0,0,0,0,2186,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r13 (known : AllImpossible) : Ready 1 a1r13 :=
  row_ok known 1 a1r13 c1r13 (by decide +kernel)

def a1r14 : S := {{0,4,5},{3,4,5},{0,4,6},{3,4,6}}

private def c1r14 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,8261,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,8267,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,8268,0,0,0,0,0,0,0,0,0,0,8262,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r14 (known : AllImpossible) : Ready 1 a1r14 :=
  row_ok known 1 a1r14 c1r14 (by decide +kernel)

def a1r15 : S := {{0,4,5},{3,4,5},{0,4,6},{0,5,6}}

private def c1r15 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,4200,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,9968,0,0,0,0,0,0,0,0,0,0,0,0,
    0,9962,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9966,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,9960,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r15 (known : AllImpossible) : Ready 1 a1r15 :=
  row_ok known 1 a1r15 c1r15 (by decide +kernel)

def a1r16 : S := {{0,4,5},{3,4,5},{0,4,6},{1,5,6}}

private def c1r16 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,9264,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,2154,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16368,0,0,0,0,0,0,
    0,0,0,0,0,0,0,15466,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3694,0,0,0,0,0,0,
    0,0,0,0,0,0,0,9314,0,0,0,0,0,0,0,0,0,0,0,0,16942,0,0,0,
    0,0,0,0,0,0,0,0,2006,0,0,0,0,0,0,0,0,0,0,10608,0,0,17962,0,
    15215,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9392,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,16814,0,0,0,0,0,0,0,0,0,0,0,3620,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,7500,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,9518,0,0,0,0,0,0,0,0,0,0,0,0,0,15912,0,0,0,0,
    0,0,0,0,19106,0,0,17878,0,18784,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,5130,0,0,0,0,0,0,0,0,0,0,5060,0,
    0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r16 (known : AllImpossible) : Ready 1 a1r16 :=
  row_ok known 1 a1r16 c1r16 (by decide +kernel)

def a1r17 : S := {{0,4,5},{3,4,5},{0,4,6},{3,5,6}}

private def c1r17 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5488,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,5482,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13614,
    0,0,0,0,0,0,0,0,0,0,0,0,0,13608,0,0,0,0,0,0,0,0,12484,0,
    0,12490,0,10756,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,5450,0,0,0,0,0,0,0,0,0,0,5444,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,13580,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,13574,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r17 (known : AllImpossible) : Ready 1 a1r17 :=
  row_ok known 1 a1r17 c1r17 (by decide +kernel)

def a1r18 : S := {{0,4,5},{3,4,5},{1,4,6},{2,4,6}}

private def c1r18 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,965,0,0,0,0,0,0,0,0,0,
    0,0,0,0,8197,0,0,0,0,0,0,0,0,0,0,0,0,8977,0,0,0,0,0,0,
    0,0,0,0,0,984,0,0,0,0,0,0,0,0,0,0,14853,0,0,14917,0,14981,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8203,0,0,0,0,0,0,0,0,
    0,0,0,0,8983,0,0,0,0,0,0,0,0,14923,0,0,14859,0,14987,0,0,0,0,0,
    0,0,0,978,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,14994,0,0,15000,0,
    19781,0,0,0,0,0,0,0,0,0,0,0,8216,0,0,0,0,0,0,0,0,0,0,8210,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8972,0,0,0,0,0,0,
    0,0,0,0,8966,0,0,0,0,0,0,0,0,0,0,0,0,0,1001,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r18 (known : AllImpossible) : Ready 1 a1r18 :=
  row_ok known 1 a1r18 c1r18 (by decide +kernel)

def a1r19 : S := {{0,4,5},{3,4,5},{1,4,6},{1,5,6}}

private def c1r19 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,4068,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3054,
    0,0,0,0,0,0,0,0,0,0,0,0,0,17250,0,0,0,0,0,0,0,0,0,0,
    0,0,16240,0,0,0,0,0,0,0,0,0,0,0,4054,0,0,0,0,0,0,0,0,0,
    0,18992,0,0,18954,0,18259,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17252,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4120,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,17240,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,16238,0,0,0,0,0,0,0,0,0,0,0,4118,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,16202,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4056,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,4066,0,0,0,0,0,0,0,0,0,0,18990,0,0,18956,0,18261,0,0,0,0,0,
    0,0,0,0,0,0,17238,0,0,0,0,0,0,0,0,0,0,0,0,0,16204,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3018,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r19 (known : AllImpossible) : Ready 1 a1r19 :=
  row_ok known 1 a1r19 c1r19 (by decide +kernel)

def a1r20 : S := {{0,4,5},{3,4,5},{1,4,6},{2,5,6}}

private def c1r20 : List ℕ := [
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,1896,0,0,0,0,0,0,0,0,0,0,0,0,0,11620,0,0,0,0,
    0,0,0,0,0,0,0,0,15344,0,0,0,0,0,0,0,0,0,0,0,484,0,0,0,
    0,0,0,0,0,0,0,6800,0,0,6936,0,12110,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,2346,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,13470,0,0,0,0,0,0,0,0,0,0,0,
    0,15722,0,0,0,0,0,0,0,0,17732,0,0,18634,0,15240,0,0,0,0,0,0,0,0,
    464,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,13474,0,0,0,0,0,0,0,0,0,0,0,0,0,11612,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,12452,0,0,12440,0,19544,0,0,0,0,0,
    0,0,0,0,0,0,13462,0,0,0,0,0,0,0,0,0,0,11600,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15726,0,0,0,0,0,0,
    0,0,0,0,0,0,0,15336,0,0,0,0,0,0,0,0,12432,0,0,12444,0,19536,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,15690,
    0,0,0,0,0,0,0,0,0,0,15300,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,472,0,0,0,0,0,0,0,0,0,0,6928,0,0,6808,0,
    12119,0,0,0,0,0,0,0,0,0,0,0,11608,0,0,0,0,0,0,0,0,0,0,0,
    0,0,15308,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,1860,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18630,0,
    0,17740,0,15237,0,0,0,0,0,0,0,0,476,0,0,0,0,0,0,0,0,0,0,0,
    0,0,13458,0,0,0,0,0,0,0,0,0,0,0,0,0,15686,0,0,0,0,0,0,0,
    0,0,0,0,0,0,2310,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0 ]

set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
theorem ready1r20 (known : AllImpossible) : Ready 1 a1r20 :=
  row_ok known 1 a1r20 c1r20 (by decide +kernel)

end CycleSeven.Orbit
end
end

section
namespace CycleSeven.Orbit

/- The table indices refer to the direct proofs followed by the branch
proofs, in the exact order of their lists of first projections. -/
set_option maxRecDepth 48000 in
set_option maxHeartbeats 120000000 in
private theorem reps_order : allP = CycleSeven.Tree.reps := by rfl

private theorem all_known : AllImpossible := by
  intro p hp
  rw [reps_order] at hp
  exact CycleSeven.Tree.all p hp

private theorem nilReady (z : ℕ) : ∀ X ∈ ([] : List S), Ready z X := by simp

private theorem consReady {z : ℕ} {A : S} {xs : List S}
    (head : Ready z A) (tail : ∀ X ∈ xs, Ready z X) :
    ∀ X ∈ A :: xs, Ready z X := by
  intro X h
  rcases List.mem_cons.mp h with rfl | hx
  · exact head
  · exact tail X hx

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem rows0 (known : AllImpossible) : ∀ X ∈ xs0, Ready 0 X := by
  change ∀ X ∈ [a0r0,a0r1,a0r2,a0r3,a0r4,a0r5,a0r6,a0r7,a0r8,a0r9,a0r10,a0r11,a0r12,a0r13,a0r14,a0r15,a0r16,a0r17,a0r18,a0r19,a0r20,a0r21,a0r22,a0r23,a0r24,a0r25,a0r26,a0r27,a0r28,a0r29,a0r30,a0r31,a0r32,a0r33], Ready 0 X
  refine consReady (ready0r0 known) ?_
  refine consReady (ready0r1 known) ?_
  refine consReady (ready0r2 known) ?_
  refine consReady (ready0r3 known) ?_
  refine consReady (ready0r4 known) ?_
  refine consReady (ready0r5 known) ?_
  refine consReady (ready0r6 known) ?_
  refine consReady (ready0r7 known) ?_
  refine consReady (ready0r8 known) ?_
  refine consReady (ready0r9 known) ?_
  refine consReady (ready0r10 known) ?_
  refine consReady (ready0r11 known) ?_
  refine consReady (ready0r12 known) ?_
  refine consReady (ready0r13 known) ?_
  refine consReady (ready0r14 known) ?_
  refine consReady (ready0r15 known) ?_
  refine consReady (ready0r16 known) ?_
  refine consReady (ready0r17 known) ?_
  refine consReady (ready0r18 known) ?_
  refine consReady (ready0r19 known) ?_
  refine consReady (ready0r20 known) ?_
  refine consReady (ready0r21 known) ?_
  refine consReady (ready0r22 known) ?_
  refine consReady (ready0r23 known) ?_
  refine consReady (ready0r24 known) ?_
  refine consReady (ready0r25 known) ?_
  refine consReady (ready0r26 known) ?_
  refine consReady (ready0r27 known) ?_
  refine consReady (ready0r28 known) ?_
  refine consReady (ready0r29 known) ?_
  refine consReady (ready0r30 known) ?_
  refine consReady (ready0r31 known) ?_
  refine consReady (ready0r32 known) ?_
  refine consReady (ready0r33 known) ?_
  exact nilReady 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem rows1 (known : AllImpossible) : ∀ X ∈ xs1, Ready 1 X := by
  change ∀ X ∈ [a1r0,a1r1,a1r2,a1r3,a1r4,a1r5,a1r6,a1r7,a1r8,a1r9,a1r10,a1r11,a1r12,a1r13,a1r14,a1r15,a1r16,a1r17,a1r18,a1r19,a1r20], Ready 1 X
  refine consReady (ready1r0 known) ?_
  refine consReady (ready1r1 known) ?_
  refine consReady (ready1r2 known) ?_
  refine consReady (ready1r3 known) ?_
  refine consReady (ready1r4 known) ?_
  refine consReady (ready1r5 known) ?_
  refine consReady (ready1r6 known) ?_
  refine consReady (ready1r7 known) ?_
  refine consReady (ready1r8 known) ?_
  refine consReady (ready1r9 known) ?_
  refine consReady (ready1r10 known) ?_
  refine consReady (ready1r11 known) ?_
  refine consReady (ready1r12 known) ?_
  refine consReady (ready1r13 known) ?_
  refine consReady (ready1r14 known) ?_
  refine consReady (ready1r15 known) ?_
  refine consReady (ready1r16 known) ?_
  refine consReady (ready1r17 known) ?_
  refine consReady (ready1r18 known) ?_
  refine consReady (ready1r19 known) ?_
  refine consReady (ready1r20 known) ?_
  exact nilReady 1

theorem complete : FamilyCases := by
  apply assemble
  · intro X hx
    obtain ⟨τ,hit⟩ := reach0 X hx
    exact pull_ready 0 X τ.perm τ.inner τ.edges (rows0 all_known (shift τ X) hit)
  · intro X hx
    obtain ⟨τ,hit⟩ := reach1 X hx
    exact pull_ready 1 X τ.perm τ.inner τ.edges (rows1 all_known (shift τ X) hit)

end CycleSeven.Orbit

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1.H1 :=
  CycleSeven.normalize_family CycleSeven.Orbit.complete
end
