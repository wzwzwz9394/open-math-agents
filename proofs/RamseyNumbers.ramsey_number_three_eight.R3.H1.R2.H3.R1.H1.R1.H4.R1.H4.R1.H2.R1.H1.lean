import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

-- Credit: @lfzax
/- Place the centre of the star at label zero. Each triple either
contains both outside labels, neither of them, or exactly one. Put the
first two classes together with the unique triple through the centre.
There are 518 possible starting sets, only 25 up to symmetry. The last
two column sums determine how many triples to complete on each side.
The finite checks below certify every relabeling and eliminate the 113
remaining families using Hall's inequality and triangle-freeness. -/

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
namespace StarFive

def P0 : Finset (Finset (Fin 7)) := {{0,1},{0,2},{0,3},{0,4}}

set_option maxHeartbeats 1200000 in
private theorem place {a b c d e : Fin 7}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e)
    (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    ∃ σ : Equiv.Perm (Fin 7), σ a = 0 ∧ σ b = 1 ∧ σ c = 2 ∧ σ d = 3 ∧ σ e = 4 := by
  have inj : Function.Injective (![a,b,c,d,e] : Fin 5 → Fin 7) := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair
    (![a,b,c,d,e] : Fin 5 → Fin 7) (Fin.castLE (by decide : 5 ≤ 7))
    inj (fun _ _ h => Fin.ext (congrArg (fun x : Fin 7 => x.val) h))
  exact ⟨σ,hs 0,hs 1,hs 2,hs 3,hs 4⟩

/-- All four pairs contain the centre. The four other labels in their
union can be named in any order. -/
theorem star_normalize (P : Finset (Finset (Fin 7))) (pairs : ∀ p ∈ P, p.card = 2)
    (four : P.card = 4) (five : (P.biUnion fun p => p).card = 5)
    (center : ∃ a : Fin 7, (P.filter fun p => a ∈ p).card = 4) :
    ∃ σ : Equiv.Perm (Fin 7), P.image (fun p => p.map σ.toEmbedding) = P0 := by
  obtain ⟨a,degree⟩ := center
  have full : P.filter (fun p => a ∈ p) = P :=
    eq_of_subset_of_card_le (filter_subset _ _) (four.trans degree.symm).le
  have common (p) (hp : p ∈ P) : a ∈ p := by
    have h : p ∈ P.filter (fun q => a ∈ q) := by rw [full]; exact hp
    exact (mem_filter.mp h).2
  let U := P.biUnion fun p => p
  have ha : a ∈ U := by
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by omega)
    exact mem_biUnion.mpr ⟨p,hp,common p hp⟩
  have leaves : (U.erase a).card = 4 := by
    change U.card = 5 at five
    rw [card_erase_of_mem ha,five]
  obtain ⟨b,c,d,e,bc,bd,be,cd,ce,de,labels⟩ := card_eq_four.mp leaves
  have fresh : a ∉ ({b,c,d,e} : Finset (Fin 7)) := by
    rw [← labels]
    exact notMem_erase _ _
  simp only [mem_insert,mem_singleton,not_or] at fresh
  obtain ⟨ab,ac,ad,ae⟩ := fresh
  have star : P = {{a,b},{a,c},{a,d},{a,e}} := by
    refine eq_of_subset_of_card_le ?_ (card_le_four.trans four.ge)
    intro p hp
    have ap := common p hp
    have one : (p.erase a).card = 1 := by rw [card_erase_of_mem ap,pairs p hp]
    obtain ⟨v,eq⟩ := card_eq_one.mp one
    have hv : v ∈ p.erase a := by rw [eq]; exact mem_singleton_self _
    obtain ⟨ne,vp⟩ := mem_erase.mp hv
    have leaf : v ∈ U.erase a := mem_erase.mpr ⟨ne,mem_biUnion.mpr ⟨p,hp,vp⟩⟩
    have edge : p = {a,v} := by rw [← eq,insert_erase ap]
    rw [edge]
    simp only [labels,mem_insert,mem_singleton] at leaf
    rcases leaf with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨σ,h0,h1,h2,h3,h4⟩ := place ab ac ad ae bc bd be cd ce de
  exact ⟨σ,by simp [star,P0,h0,h1,h2,h3,h4]⟩

end StarFive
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
open Finset SimpleGraph
namespace StarFive

def Solved (T : Finset (Finset (Fin 7))) : Prop :=
    ∃ (p : ℕ) (τ : Equiv.Perm (Fin 7)),
      P0.image (fun q => q.map τ.toEmbedding) = P0 ∧
      (∀ i, Unit21.rows p i ∈ insert univ
        (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
          P0 ∪ (T.image (fun t => t.map τ.toEmbedding)))) ∧
      Function.Injective (Unit21.rows p) ∧ Unit21.Impossible p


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

def AllFamilies : Prop := ∀ T : Finset (Finset (Fin 7)), T.card = 9 →
    (∀ t ∈ T, t.card = 3) →
    (∀ a, (P0.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P0.filter (fun p => p ⊆ t)).card ≤ 1) → Solved T

private theorem image_compose (S : Finset (Finset (Fin 7))) (σ τ : Equiv.Perm (Fin 7)) :
    S.image (fun q => q.map (σ.trans τ).toEmbedding) =
      (S.image (fun q => q.map σ.toEmbedding)).image (fun q => q.map τ.toEmbedding) := by
  rw [image_image]
  apply image_congr
  intro q _
  simp only [Function.comp_apply,Finset.map_map]
  rfl

theorem normalize : AllFamilies → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro check F A x tri noSeven _sz apart hall _degree _inj single _edges few
    P T four nine balance five U n d _profile star
  have center : ∃ a : Fin 7, (P.filter fun p => a ∈ p).card = 4 := by
    have hd : 0 < d 4 := by rw [star.2.2.2]; decide
    obtain ⟨a,ha⟩ := card_pos.mp hd
    exact ⟨a,(mem_filter.mp ha).2⟩
  have pair (p) (hp : p ∈ P) : p.card = 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hi).2
  obtain ⟨σ,base⟩ := star_normalize P pair four five center
  let B := T.image (fun t => t.map σ.toEmbedding)
  have card : B.card = 9 := (card_image_of_injective _ (Finset.map_injective σ.toEmbedding)).trans nine
  have triples (t) (ht : t ∈ B) : t.card = 3 := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    rw [card_map]
    exact (mem_filter.mp hi).2
  have col (a) : (P0.filter (fun p => a ∈ p)).card + (B.filter (fun t => a ∈ t)).card = 5 := by
    have transport (L : Finset (Finset (Fin 7))) :
        ((L.image fun t => t.map σ.toEmbedding).filter (fun t => a ∈ t)).card =
        (L.filter (fun t => σ.symm a ∈ t)).card := by
      rw [filter_image,card_image_of_injective _ (Finset.map_injective σ.toEmbedding)]
      simp only [mem_map_equiv]
    unfold B
    rw [← base,transport P,transport T]
    exact balance (σ.symm a)
  have bound (t) (ht : t ∈ B) : (P0.filter (fun p => p ⊆ t)).card ≤ 1 := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    rw [← base,filter_image,card_image_of_injective _ (Finset.map_injective σ.toEmbedding)]
    simp only [map_subset_map]
    change (((univ.filter (fun i => (A i).card = 2)).image A).filter (fun p => p ⊆ A i)).card ≤ 1
    rw [filter_image,filter_filter]
    exact card_image_le.trans (few i (mem_filter.mp hi).2)
  obtain ⟨p,τ,fixPairs,covered,distinct,impossible⟩ := check B card triples col bound
  have pairs : P.image (fun q => q.map (σ.trans τ).toEmbedding) = P0 := by
    rw [image_compose,base,fixPairs]
  have tails : T.image (fun t => t.map (σ.trans τ).toEmbedding) =
      B.image (fun t => t.map τ.toEmbedding) := image_compose T σ τ
  refine CycleSeven.family_transfer F A x tri noSeven apart hall single (σ.trans τ) p ?_ distinct impossible
  rw [pairs,tails]
  exact covered

end StarFive
end

section
open Finset
namespace StarFive

abbrev R := Finset (Fin 7)
abbrev S := Finset R

def inner5 : R := {0,1,2,3,4}
def hits (T : S) (a : Fin 7) := (T.filter (fun t => a ∈ t)).card
def Cols (T : S) : Prop :=
  ∀ a : Fin 7, hits T a = if a = 0 then 1 else if a ∈ inner5 then 4 else 5

def Aset : S := {{0,5,6},{1,5,6},{2,5,6},{3,5,6},{4,5,6}}
def Dset : S := {{1,2,3},{1,2,4},{1,3,4},{2,3,4}}
def Cset : S := {{0,1,5},{0,2,5},{0,3,5},{0,4,5},{0,1,6},{0,2,6},{0,3,6},{0,4,6}}
def sides (a : Fin 7) : S :=
  (({1,2,3,4} : R).powersetCard 2).image (fun q => insert a q)

def Seeds (X : S) : Prop :=
  ∃ A D : S, A ⊆ Aset ∧ D ⊆ Dset ∧ A.card = D.card + 1 ∧
    (({0,5,6} ∈ A ∧ X = A ∪ D) ∨
     ({0,5,6} ∉ A ∧ ∃ t ∈ Cset, X = insert t (A ∪ D)))

-- Classify just the 35 possible triples, using the two outer labels
-- and the star centre. A triple containing two whole spokes is forbidden.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem classify :
    ∀ t ∈ (univ : R).powersetCard 3, (P0.filter (fun p => p ⊆ t)).card ≤ 1 →
      (5 ∈ t → 6 ∈ t → t ∈ Aset) ∧
      (5 ∉ t → 6 ∉ t → t ∈ Dset) ∧
      (0 ∈ t → t = {0,5,6} ∨ t ∈ Cset) ∧
      (5 ∈ t → 6 ∉ t → 0 ∉ t → t ∈ sides 5) ∧
      (6 ∈ t → 5 ∉ t → 0 ∉ t → t ∈ sides 6) := by
  have a : ∀ t ∈ (univ : R).powersetCard 3,
      5 ∈ t → 6 ∈ t → t ∈ Aset := by decide +kernel
  have d : ∀ t ∈ (univ : R).powersetCard 3, (P0.filter (fun p => p ⊆ t)).card ≤ 1 →
      5 ∉ t → 6 ∉ t → t ∈ Dset := by decide +kernel
  have c : ∀ t ∈ (univ : R).powersetCard 3, (P0.filter (fun p => p ⊆ t)).card ≤ 1 →
      0 ∈ t → t = {0,5,6} ∨ t ∈ Cset := by decide +kernel
  have y : ∀ t ∈ (univ : R).powersetCard 3,
      5 ∈ t → 6 ∉ t → 0 ∉ t → t ∈ sides 5 := by decide +kernel
  have z : ∀ t ∈ (univ : R).powersetCard 3,
      6 ∈ t → 5 ∉ t → 0 ∉ t → t ∈ sides 6 := by decide +kernel
  intro t ht few
  exact ⟨a t ht,d t ht few,c t ht few,y t ht,z t ht⟩

/-- The outer columns overlap in A and miss D. Their combined size is
ten, one more than the size of T. Take their overlap, their complement
and the unique triple at the centre before selecting the two sides. -/
theorem deck (T : S) (nine : T.card = 9) (size : ∀ t ∈ T, t.card = 3)
    (cols : Cols T) (few : ∀ t ∈ T, (P0.filter (fun p => p ⊆ t)).card ≤ 1) :
    ∃ X Y Z : S, Seeds X ∧ Y ∈ (sides 5).powersetCard (5 - hits X 5) ∧
      Z ∈ (sides 6).powersetCard (5 - hits X 6) ∧ T = X ∪ Y ∪ Z := by
  let C := fun a : Fin 7 => T.filter fun t => a ∈ t
  have sub (a) : C a ⊆ T := filter_subset _ _
  have n0 : (C 0).card = 1 := by
    change hits T 0 = 1
    rw [cols]
    decide
  have n5 : (C 5).card = 5 := by
    change hits T 5 = 5
    rw [cols]
    decide
  have n6 : (C 6).card = 5 := by
    change hits T 6 = 5
    rw [cols]
    decide
  obtain ⟨c,ec⟩ := card_eq_one.mp n0
  have hc : c ∈ C 0 := by rw [ec]; exact mem_singleton_self _
  obtain ⟨ct,zero⟩ := mem_filter.mp hc
  have unique {t} (ht : t ∈ T) (h : 0 ∈ t) : t = c := by
    have h0 : t ∈ C 0 := mem_filter.mpr ⟨ht,h⟩
    rwa [ec,mem_singleton] at h0
  have rule (t) (ht : t ∈ T) :=
    classify t (mem_powersetCard.mpr ⟨subset_univ _,size t ht⟩) (few t ht)
  let A := C 5 ∩ C 6
  let D := T \ (C 5 ∪ C 6)
  let X := insert c (A ∪ D)
  have sA : A ⊆ Aset := by
    intro t ht
    obtain ⟨h5,h6⟩ := mem_inter.mp ht
    exact (rule t (sub 5 h5)).1 (mem_filter.mp h5).2 (mem_filter.mp h6).2
  have sD : D ⊆ Dset := by
    intro t ht
    obtain ⟨h,miss⟩ := mem_sdiff.mp ht
    exact (rule t h).2.1
      (fun ha => miss (mem_union.mpr (.inl (mem_filter.mpr ⟨h,ha⟩))))
      (fun ha => miss (mem_union.mpr (.inr (mem_filter.mpr ⟨h,ha⟩))))
  have balance : A.card = D.card + 1 := by
    have both := union_subset (sub 5) (sub 6)
    have bound := card_le_card both
    have d : D.card = T.card - (C 5 ∪ C 6).card := card_sdiff_of_subset both
    have total := card_union_add_card_inter (C 5) (C 6)
    change (C 5 ∪ C 6).card + A.card = (C 5).card + (C 6).card at total
    omega
  have seed : Seeds X := by
    refine ⟨A,D,sA,sD,balance,?_⟩
    by_cases h : ({0,5,6} : R) ∈ A
    · have eq := unique (sub 5 (mem_inter.mp h).1) (by decide)
      have mem : c ∈ A := eq ▸ h
      exact .inl ⟨h,insert_eq_of_mem (mem_union.mpr (.inl mem))⟩
    · refine .inr ⟨h,c,?_,rfl⟩
      rcases (rule c ct).2.2.1 zero with eq | inC
      · have mem : c ∈ A := mem_inter.mpr
          ⟨mem_filter.mpr ⟨ct,by simp [eq]⟩,mem_filter.mpr ⟨ct,by simp [eq]⟩⟩
        exact (h (eq ▸ mem)).elim
      · exact inC
  have subX : X ⊆ T :=
    insert_subset ct (union_subset (inter_subset_left.trans (sub 5)) sdiff_subset)
  have chooseSide (a b : Fin 7) (n : (C a).card = 5) (overlap : C a ∩ C b ⊆ A)
      (allow : ∀ t ∈ T, a ∈ t → b ∉ t → 0 ∉ t → t ∈ sides a) :
      C a \ X ∈ (sides a).powersetCard (5 - hits X a) := by
    apply mem_powersetCard.mpr
    constructor
    · intro t ht
      obtain ⟨ha,out⟩ := mem_sdiff.mp ht
      obtain ⟨h,at'⟩ := mem_filter.mp ha
      apply allow t h at'
      · intro bt
        have mem := overlap (mem_inter.mpr ⟨ha,mem_filter.mpr ⟨h,bt⟩⟩)
        exact out (mem_insert.mpr (.inr (mem_union.mpr (.inl mem))))
      · intro z
        exact out (mem_insert.mpr (.inl (unique h z)))
    · have cut : C a ∩ X = X.filter (fun t => a ∈ t) := by
        ext t
        simp only [C,mem_inter,mem_filter]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨subX h.1,h.2⟩,h.1⟩⟩
      have h := card_sdiff_add_card_inter (C a) X
      rw [cut,n] at h
      unfold hits
      omega
  refine ⟨X,C 5 \ X,C 6 \ X,seed,
    chooseSide 5 6 n5 Subset.rfl (fun t ht => (rule t ht).2.2.2.1),
    chooseSide 6 5 n6 (by rw [inter_comm]) (fun t ht => (rule t ht).2.2.2.2),?_⟩
  apply Subset.antisymm
  · intro t ht
    by_cases h : t ∈ X
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl h)))
    by_cases mem : t ∈ C 5 ∪ C 6
    · rcases mem_union.mp mem with l | r
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_sdiff.mpr ⟨l,h⟩))))
      · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨r,h⟩))
    have dt : t ∈ D := mem_sdiff.mpr ⟨ht,mem⟩
    exact (h (mem_insert.mpr (.inr (mem_union.mpr (.inr dt))))).elim
  · exact union_subset (union_subset subX (sdiff_subset.trans (sub 5)))
      (sdiff_subset.trans (sub 6))

end StarFive
end

section
open Finset
namespace StarFive

def Ready (X : S) : Prop :=
  ∀ Y ∈ (sides 5).powersetCard (5 - hits X 5),
    ∀ Z ∈ (sides 6).powersetCard (5 - hits X 6),
      Cols (X ∪ Y ∪ Z) → Solved (X ∪ Y ∪ Z)

structure Sym where
  perm : Equiv.Perm (Fin 7)
  edges : P0.image (fun p => p.map perm.toEmbedding) = P0
  fix : perm 0 = 0
  inner : inner5.map perm.toEmbedding = inner5
  swap : (perm 5 = 5 ∧ perm 6 = 6) ∨ (perm 5 = 6 ∧ perm 6 = 5)

def shift (τ : Sym) (T : S) : S := T.image fun p => p.map τ.perm.toEmbedding

private theorem keeps_zero (τ : Sym) (a : Fin 7) : τ.perm a = 0 ↔ a = 0 :=
  ⟨fun h => τ.perm.injective (h.trans τ.fix.symm),fun h => by rw [h,τ.fix]⟩

private theorem keeps_inner (τ : Sym) (a : Fin 7) : τ.perm a ∈ inner5 ↔ a ∈ inner5 := by
  have h := mem_map_equiv (s := inner5) (f := τ.perm) (b := τ.perm a)
  rw [τ.inner,Equiv.symm_apply_apply] at h
  exact h

theorem shift_hits (τ : Sym) (T : S) (a : Fin 7) :
    hits (shift τ T) (τ.perm a) = hits T a := by
  unfold hits shift
  rw [filter_image,card_image_of_injective _ (Finset.map_injective τ.perm.toEmbedding)]
  simp only [mem_map_equiv,Equiv.symm_apply_apply]

theorem shift_cols (τ : Sym) (T : S) (cols : Cols T) : Cols (shift τ T) := by
  intro b
  obtain ⟨a,rfl⟩ := τ.perm.surjective b
  rw [shift_hits]
  simp only [keeps_zero,keeps_inner]
  exact cols a

private theorem keep_leaf (τ : Sym) (a : Fin 7) (h : a ∈ ({1,2,3,4} : R)) :
    τ.perm a ∈ ({1,2,3,4} : R) := by
  have eq : ({1,2,3,4} : R) = inner5.erase 0 := by decide +kernel
  rw [eq] at h ⊢
  obtain ⟨ne,ha⟩ := mem_erase.mp h
  exact mem_erase.mpr ⟨fun e => ne ((keeps_zero τ a).mp e),(keeps_inner τ a).mpr ha⟩

/-- A side is a set of pairs of leaves with one specified exterior label.
Both membership and the required number of triples move with that label. -/
theorem shift_side (τ : Sym) (X Y : S) (a : Fin 7)
    (hy : Y ∈ (sides a).powersetCard (5 - hits X a)) :
    shift τ Y ∈ (sides (τ.perm a)).powersetCard (5 - hits (shift τ X) (τ.perm a)) := by
  rw [shift_hits]
  obtain ⟨sub,amount⟩ := mem_powersetCard.mp hy
  refine mem_powersetCard.mpr ⟨?_,(card_image_of_injective _
    (Finset.map_injective τ.perm.toEmbedding)).trans amount⟩
  intro t ht
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  obtain ⟨q,hq,rfl⟩ := mem_image.mp (sub hs)
  obtain ⟨le,two⟩ := mem_powersetCard.mp hq
  refine mem_image.mpr ⟨q.map τ.perm.toEmbedding,mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := mem_map.mp hb
    exact keep_leaf τ c (le hc)
  · rw [card_map,two]
  · simp only [Finset.map_insert,Equiv.coe_toEmbedding]

theorem pull_ready (X : S) (τ : Sym) (done : Ready (shift τ X)) : Ready X := by
  intro Y hy Z hz cols
  have cy := shift_side τ X Y 5 hy
  have cz := shift_side τ X Z 6 hz
  have moved := shift_cols τ _ cols
  apply pull_solved _ τ.perm τ.edges
  change Solved (shift τ (X ∪ Y ∪ Z))
  have add (A B : S) : shift τ (A ∪ B) = shift τ A ∪ shift τ B := image_union _ _
  rw [add,add] at moved ⊢
  rcases τ.swap with ⟨e5,e6⟩ | ⟨e5,e6⟩
  · rw [e5] at cy
    rw [e6] at cz
    exact done _ cy _ cz moved
  · rw [e5] at cy
    rw [e6] at cz
    rw [Finset.union_right_comm] at moved ⊢
    exact done _ cz _ cy moved

theorem cover (all : ∀ X, Seeds X → Ready X) : AllFamilies := by
  intro T nine size balance few
  have base : ∀ a : Fin 7, hits P0 a + (if a = 0 then 1 else if a ∈ inner5 then 4 else 5) = 5 := by
    decide +kernel
  have cols : Cols T := by
    intro a
    exact Nat.add_left_cancel ((balance a).trans (base a).symm)
  obtain ⟨X,Y,Z,seed,hy,hz,eq⟩ := deck T nine size cols few
  rw [eq] at cols ⊢
  exact all X seed Y hy Z hz cols

end StarFive
end

section
noncomputable section
open Finset
namespace StarFive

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

def listA : List R := [{0,5,6},{1,5,6},{2,5,6},{3,5,6},{4,5,6}]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem listA_ok : listA.toFinset = Aset := by decide +kernel

def listD : List R := [{1,2,3},{1,2,4},{1,3,4},{2,3,4}]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem listD_ok : listD.toFinset = Dset := by decide +kernel

def listC : List R := [{0,1,5},{0,2,5},{0,3,5},{0,4,5},{0,1,6},{0,2,6},{0,3,6},{0,4,6}]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem listC_ok : listC.toFinset = Cset := by decide +kernel

def listY : List R := [{1,2,5},{1,3,5},{2,3,5},{1,4,5},{2,4,5},{3,4,5}]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem listY_ok : listY.toFinset = sides 5 := by decide +kernel

def listZ : List R := [{1,2,6},{1,3,6},{2,3,6},{1,4,6},{2,4,6},{3,4,6}]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem listZ_ok : listZ.toFinset = sides 6 := by decide +kernel

def seeds : List S :=
  [0,1,2,3,4].flatMap fun d =>
    (pick (d+1) listA).flatMap fun a =>
      (pick d listD).flatMap fun b =>
        if {0,5,6} ∈ a.toFinset then [a.toFinset ∪ b.toFinset]
        else listC.map fun t => insert t (a.toFinset ∪ b.toFinset)

theorem seeds_ok {X : S} (hx : Seeds X) : X ∈ seeds := by
  obtain ⟨A,D,ha,hd,sz,cases⟩ := hx
  have dl : D.card ≤ 4 := (card_le_card hd).trans (show Dset.card ≤ 4 by decide)
  have alld : ∀ d : ℕ, d ≤ 4 → d ∈ [0,1,2,3,4] := by
    intro d h
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  obtain ⟨a,ma,ea⟩ := pick_ok listA A (D.card+1) (by rw [listA_ok]; exact ha) sz
  obtain ⟨b,mb,eb⟩ := pick_ok listD D D.card (by rw [listD_ok]; exact hd) rfl
  unfold seeds
  refine List.mem_flatMap.mpr ⟨D.card,alld D.card dl,?_⟩
  refine List.mem_flatMap.mpr ⟨a,ma,?_⟩
  refine List.mem_flatMap.mpr ⟨b,mb,?_⟩
  rw [ea,eb]
  rcases cases with ⟨yes,rfl⟩|⟨no,t,mt,rfl⟩
  · simp only [if_pos yes,List.mem_singleton]
  · rw [if_neg no]
    refine List.mem_map.mpr ⟨t,List.mem_toFinset.mp ?_,rfl⟩
    rw [listC_ok]
    exact mt

def completions (X : S) : List S :=
  (pick (5 - hits X 5) listY).flatMap fun y =>
    (pick (5 - hits X 6) listZ).map fun z => X ∪ y.toFinset ∪ z.toFinset

theorem complete_ok (X Y Z : S) (hy : Y ∈ (sides 5).powersetCard (5 - hits X 5))
    (hz : Z ∈ (sides 6).powersetCard (5 - hits X 6)) : X ∪ Y ∪ Z ∈ completions X := by
  obtain ⟨sy,cy⟩ := mem_powersetCard.mp hy
  obtain ⟨sz,cz⟩ := mem_powersetCard.mp hz
  obtain ⟨y,my,ey⟩ := pick_ok listY Y _ (by rw [listY_ok]; exact sy) cy
  obtain ⟨z,mz,ez⟩ := pick_ok listZ Z _ (by rw [listZ_ok]; exact sz) cz
  exact List.mem_flatMap.mpr ⟨y,my,List.mem_map.mpr ⟨z,mz,by rw [ey,ez]⟩⟩

end StarFive
end
end

section
noncomputable section
open Finset
namespace StarFive

def decode (q : ℕ) (i : Fin 7) : Fin 7 :=
  ⟨((q >>> (3*i.val)) % 8) % 7, Nat.mod_lt _ (by decide)⟩

def bij (q : ℕ) (inj : ∀ i j, decode q i = decode q j → i = j) : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective (decode q)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun {i j} => inj i j,rfl⟩)

def s0 : Sym :=
  ⟨bij 1754760 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s1 : Sym :=
  ⟨bij 1525384 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s2 : Sym :=
  ⟨bij 1751176 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s3 : Sym :=
  ⟨bij 1521800 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s4 : Sym :=
  ⟨bij 1754312 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s5 : Sym :=
  ⟨bij 1524936 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s6 : Sym :=
  ⟨bij 1747144 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s7 : Sym :=
  ⟨bij 1517768 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s8 : Sym :=
  ⟨bij 1750280 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s9 : Sym :=
  ⟨bij 1520904 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s10 : Sym :=
  ⟨bij 1746696 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s11 : Sym :=
  ⟨bij 1517320 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s12 : Sym :=
  ⟨bij 1754704 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s13 : Sym :=
  ⟨bij 1525328 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s14 : Sym :=
  ⟨bij 1751120 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s15 : Sym :=
  ⟨bij 1521744 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s16 : Sym :=
  ⟨bij 1753808 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s17 : Sym :=
  ⟨bij 1524432 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s18 : Sym :=
  ⟨bij 1743056 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s19 : Sym :=
  ⟨bij 1513680 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s20 : Sym :=
  ⟨bij 1749776 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s21 : Sym :=
  ⟨bij 1520400 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s22 : Sym :=
  ⟨bij 1742608 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s23 : Sym :=
  ⟨bij 1513232 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s24 : Sym :=
  ⟨bij 1754200 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s25 : Sym :=
  ⟨bij 1524824 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s26 : Sym :=
  ⟨bij 1747032 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s27 : Sym :=
  ⟨bij 1517656 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s28 : Sym :=
  ⟨bij 1753752 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s29 : Sym :=
  ⟨bij 1524376 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s30 : Sym :=
  ⟨bij 1743000 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s31 : Sym :=
  ⟨bij 1513624 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s32 : Sym :=
  ⟨bij 1745688 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s33 : Sym :=
  ⟨bij 1516312 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s34 : Sym :=
  ⟨bij 1742104 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s35 : Sym :=
  ⟨bij 1512728 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s36 : Sym :=
  ⟨bij 1750112 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s37 : Sym :=
  ⟨bij 1520736 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s38 : Sym :=
  ⟨bij 1746528 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s39 : Sym :=
  ⟨bij 1517152 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s40 : Sym :=
  ⟨bij 1749664 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s41 : Sym :=
  ⟨bij 1520288 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s42 : Sym :=
  ⟨bij 1742496 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s43 : Sym :=
  ⟨bij 1513120 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s44 : Sym :=
  ⟨bij 1745632 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s45 : Sym :=
  ⟨bij 1516256 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s46 : Sym :=
  ⟨bij 1742048 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def s47 : Sym :=
  ⟨bij 1512672 (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

def symmetries : List Sym := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47]

def seed0 : S := {{1,2,3},{1,2,4},{1,3,4},{2,3,4},{0,5,6},{1,5,6},{2,5,6},{3,5,6},{4,5,6}}
def seed1 : S := {{1,2,3},{1,2,4},{1,3,4},{0,1,5},{1,5,6},{2,5,6},{3,5,6},{4,5,6}}
def seed2 : S := {{1,2,3},{1,2,4},{1,3,4},{0,2,5},{1,5,6},{2,5,6},{3,5,6},{4,5,6}}
def seed3 : S := {{1,2,3},{1,2,4},{1,3,4},{0,5,6},{1,5,6},{2,5,6},{3,5,6}}
def seed4 : S := {{1,2,3},{1,2,4},{1,3,4},{0,5,6},{2,5,6},{3,5,6},{4,5,6}}
def seed5 : S := {{1,2,3},{1,2,4},{0,1,5},{1,5,6},{2,5,6},{3,5,6}}
def seed6 : S := {{1,2,3},{1,2,4},{0,1,5},{1,5,6},{3,5,6},{4,5,6}}
def seed7 : S := {{1,2,3},{1,2,4},{0,1,5},{2,5,6},{3,5,6},{4,5,6}}
def seed8 : S := {{1,2,3},{1,2,4},{0,3,5},{1,5,6},{2,5,6},{3,5,6}}
def seed9 : S := {{1,2,3},{1,2,4},{0,3,5},{1,5,6},{2,5,6},{4,5,6}}
def seed10 : S := {{1,2,3},{1,2,4},{0,3,5},{1,5,6},{3,5,6},{4,5,6}}
def seed11 : S := {{1,2,3},{1,2,4},{0,5,6},{1,5,6},{2,5,6}}
def seed12 : S := {{1,2,3},{1,2,4},{0,5,6},{1,5,6},{3,5,6}}
def seed13 : S := {{1,2,3},{1,2,4},{0,5,6},{3,5,6},{4,5,6}}
def seed14 : S := {{1,2,3},{0,1,5},{1,5,6},{2,5,6}}
def seed15 : S := {{1,2,3},{0,1,5},{1,5,6},{4,5,6}}
def seed16 : S := {{1,2,3},{0,1,5},{2,5,6},{3,5,6}}
def seed17 : S := {{1,2,3},{0,1,5},{2,5,6},{4,5,6}}
def seed18 : S := {{1,2,3},{0,4,5},{1,5,6},{2,5,6}}
def seed19 : S := {{1,2,3},{0,4,5},{1,5,6},{4,5,6}}
def seed20 : S := {{1,2,3},{0,5,6},{1,5,6}}
def seed21 : S := {{1,2,3},{0,5,6},{4,5,6}}
def seed22 : S := {{0,1,5},{1,5,6}}
def seed23 : S := {{0,1,5},{2,5,6}}
def seed24 : S := {{0,5,6}}

def table : List S := [seed0,seed1,seed2,seed3,seed4,seed5,seed6,seed7,seed8,seed9,seed10,seed11,seed12,seed13,seed14,seed15,seed16,seed17,seed18,seed19,seed20,seed21,seed22,seed23,seed24]

private def witnesses : List ℕ := [1536,1408,1484,1488,1490,1409,1485,1489,1491,1472,1420,1500,1502,1473,1421,1501,1503,1476,1496,1424,1506,1477,1497,1425,1507,1478,1498,1504,1426,1479,1499,1505,1427,1280,1282,1288,1380,1292,1294,1352,1316,1296,1346,1300,1320,1344,1298,1302,1322,896,908,1040,1152,897,909,1041,1153,898,910,1154,1042,899,911,1155,1043,968,1224,1108,1110,969,1225,1109,1111,1252,996,1128,1130,1253,997,1129,1131,900,1036,912,1156,901,1037,913,1157,962,1102,1218,1106,963,1103,1219,1107,904,1160,916,1046,905,1161,917,1047,1256,1124,1000,1134,1257,1125,1001,1135,960,1100,1104,1216,961,1101,1105,1217,902,1038,1158,914,903,1039,1159,915,906,1162,1044,918,907,1163,1045,919,1258,1126,1132,1002,1259,1127,1133,1003,1024,920,924,1176,1025,921,925,1177,1090,974,1230,1118,1091,975,1231,1119,1096,1236,980,1122,1097,1237,981,1123,1188,932,936,1066,1189,933,937,1067,1088,972,1116,1228,1089,973,1117,1229,1026,922,1178,926,1027,923,1179,927,1098,1238,1120,982,1099,1239,1121,983,1190,934,1064,938,1191,935,1065,939,1092,1112,976,1232,1093,1113,977,1233,1094,1114,1234,978,1095,1115,1235,979,1032,1184,928,930,1033,1185,929,931,1196,1060,940,942,1197,1061,941,943,704,772,792,774,794,864,768,708,796,778,858,800,770,776,856,710,798,802,780,784,728,838,806,812,782,836,804,786,730,814,832,788,808,790,810,736,320,332,512,578,321,333,513,579,324,516,336,584,325,517,337,585,536,344,348,612,537,345,349,613,390,646,650,466,391,647,651,467,666,410,678,478,667,411,679,479,672,684,416,482,673,685,417,483,322,334,576,514,323,335,577,515,388,644,464,648,389,645,465,649,664,408,476,676,665,409,477,677,326,518,586,338,327,519,587,339,538,346,614,350,539,347,615,351,674,686,480,418,675,687,481,419,384,460,640,642,385,461,641,643,328,580,340,520,329,581,341,521,668,472,412,680,669,473,413,681,330,582,522,342,331,583,523,343,670,474,682,414,671,475,683,415,544,620,352,354,545,621,353,355,448,396,652,654,449,397,653,655,452,656,400,660,453,657,401,661,600,356,360,548,601,357,361,549,454,658,662,402,455,659,663,403,602,358,550,362,603,359,551,363,608,556,364,366,609,557,365,367,192,204,208,274,194,206,272,210,200,268,212,214,256,228,232,234,64,128,132,134,65,129,133,135,140,76,152,154,141,77,153,155,144,156,80,160,145,157,81,161,146,158,162,82,147,159,163,83,0]

def Reach (tab : List S) (X : S) : Prop := ∃ τ : Sym, shift τ X ∈ tab

def test (syms : List Sym) (tab : List S) (xs : S) (w : ℕ) : Bool :=
  match syms[w % 64]?, tab[w / 64]? with
  | some τ, some a => decide (shift τ xs = a)
  | _, _ => false

def traceOk (syms : List Sym) (tab : List S) : List S → List ℕ → Bool
  | [],[] => true
  | xs::ls, w::ws => test syms tab xs w && traceOk syms tab ls ws
  | _,_ => false

theorem trace_sound (syms : List Sym) (tab : List S) {ls : List S} {ws : List ℕ}
    (h : traceOk syms tab ls ws = true) : ∀ t ∈ ls, Reach tab t := by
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

set_option maxRecDepth 28000 in
set_option maxHeartbeats 60000000 in
theorem orbit_ok : ∀ X ∈ seeds, Reach table X :=
  trace_sound symmetries table (ws := witnesses) (by decide +kernel)

theorem reduce (done : ∀ X ∈ table, Ready X) : AllFamilies := by
  apply cover
  intro X hx
  obtain ⟨τ,mem⟩ := orbit_ok X (seeds_ok hx)
  exact pull_ready X τ (done (shift τ X) mem)

end StarFive
end
end

section
/- A Hall witness requires at least one edge among its vertices.
When two vertices share a label or a known neighbor that edge is
impossible. Branch on every other pair with that edge added to the
known graph. A witness with no possible edge closes a branch. -/

namespace StarFive.Tree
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
  [ (157070652359429709988367832214799920526344703,0xe1800281500c09800250000a4),
    (145920279760488916971258399805258895793930751,0xc3800502a018130004a00014800062),
    (157070648361685647470208984973100903047447039,0xc3800502a018130004a00014800062),
    (157245218543130260635844697005108296115372543,0x1f0800),
    (137557500311202826395311832931108086591078911,0x87000221640310000630208320018c000528108705e08580620280d013821840834051e0178214213000442c806200110b20188040834051e0178214213000014a043801020d04148001422043800110b004980cc600000a5021c0002844d0880061c00009480a05c061c001813370400000c403046000947e200000460000a4),
    (157179884328924829366103549125568763634205183,0x8e00004a00014800062),
    (157070478220502820826277367400497935514943999,0x84250340f0004a40c380084a01021481a0780014a061c01029035900009036051600008c00a05c061c00009400c0980014800062),
    (140345093450634560570934142458128139120886271,0x14a0848504250010e0100c2401a0355821410e001094080612009300815000a3c09d820d58214049810f4058fa00fe20000014800128018130001880608c00230),
    (145920279729498028922178761512168244180500991,0x14780c003c501a03a0864e01812b44101260000528028450d42987a80821c01d04330d42995a20809302e60830f501a7a00c340e4147800d03c205407320002104c70840381203000f1406800018c01260000528028450d42987a80d5c0141870133007998218009480608d883000281701870000250000a4e60800008c00604c00062),
    (157070647011851357353283129033264183812112895,0x340f01478000252e4500102a000c3800502efa4007308000604c0023000094000290000c403046),
    (157070478199895892668967270249767528208351743,0x93001478100c300014a1029035900010826d640004209821181ac800084131029000052900c3080618042300004a408700022c000052808858024c00481d0050886c3000502e030e0000290000c5883000009400c0980608c00230),
    (157026922077699199979783268814138247194165759,0x1be000),
    (157245218574040652871809842731203907075260927,0x8e00004a00014800062),
    (157245218532826796557189648429743092462076415,0x8e00004a00014800062),
    (157245217213983394489343430782997024840172031,0x8e00004a00014800062),
    (146051289832296239008206311735303194022068735,0x1bd000),
    (157201662390023175710695549843383404141298175,0x8e00004a00014800062),
    (157201661071179773642849332196637336519393791,0x8e00004a00014800062),
    (157245218512219868399879551279012685155484159,0x8e00004a00014800062),
    (157244876931778732827709180771781171082248703,0xfd000),
    (157246242089899888411295834646067256689246719,0x1f0800),
    (157179884328683341926760071424583641673581055,0x8e00004a00014800062),
    (146029511729501061470307161314057494980542975,0x1ed000),
    (146051289832054751568862834034318072061444607,0x1ed000),
    (157245218511978380960536073578027563194860031,0xfd000),
    (157244876931537245388365703070796049121624575,0x8e00004a00014800062),
    (146051289790599407814899162031872135487635967,0x1ed000),
    (146051288471756005747052944385126067865731583,0x1ed000),
    (157201657072952736246003529552968075119247871,0x8e00004a00014800062),
    (157245213195149428935187530988597356133433855,0x8e00004a00014800062),
    (157244872933551695430863378128111909682102783,0x8e00004a00014800062),
    (137557494963139612260920303428063159690281471,0xa0340104152020e01c900000c60421c0090b201880014222041a300e01010700242c80620000318028440258000a110140d81ca0001422012c00005290160000128205400009480605c00230f94003388000014800062),
    (146029511760652941145615784741138227901055487,0x1ed000),
    (157179884318379877848105022849218438020284927,0x8e00004a00014800062),
    (157179882999536475780258805202472370398380543,0x8e00004a00014800062),
    (157246071948797557580478709640459329810285055,0x8e00004a00014800062),
    (146029511698510173421227523020966843367113215,0x1ed000),
    (146029170118069037849057152513735329293877759,0xfd000),
    (157179878980863501852331890542062782998725119,0x8e00004a00014800062),
    (157202515764780080419364416752638826876322303,0xfb000),
    (157246069249289968972855982894775972646699519,0x8e00004a00014800062),
    (157201661060634822124850805920287010905473535,0x8e00004a00014800062),
    (157004632232671245447852162242788712974991871,0x5036a7400538400120754e08080618042098120740e4800006300c0ba9c40070840380a0730844004a401422a710003980398423cd011a7400102430088694e1000481d53820201861cc211104151c03008105870840018170240e81c900000c601817039800004a40014a00a11021c00001494e400000316348440046000128),
    (157245217182831514814034807355916291919659519,0x8e00004a00014800062),
    (157244876921233781309710654495430845468328447,0x8e00004a00014800062),
    (157246242079596424332640786070702053035950591,0x8e00004a00014800062),
    (146051288440765117697973306092035416252301823,0x1ed000),
    (157244871583717405313937522188275190446768639,0x8e00004a00014800062),
    (157244702771761940629621663404778534843007487,0x8e00004a00014800062),
    (157246242017775639860710494618510831116173823,0x8e00004a00014800062),
    (157246239380088835725018059325018695872365055,0x8e00004a00014800062) ]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 105000000 in
theorem ok0 : Excludes (b0.map Prod.fst) :=
  of_valid _ (by decide +kernel)

def b1 : List (ℕ × ℕ) :=
  [ (157246248756603378460127479458831703312777727,0x8e00004a00014800062),
    (157246242079475680612969047220209492055638527,0x8e00004a00014800062),
    (157202515805752449294641133353114519528882687,0x8e00004a00014800062),
    (157246239421061204600294775925494388524925439,0x8e00004a00014800062),
    (146052143206811656277531700943573494796468735,0xfb000),
    (157202515764538592980020939051653704915698175,0x3bc007e9003f2800),
    (157246069249048481533512505193790850686075391,0x8e00004a00014800062),
    (157246239379847348285674581624033573911740927,0x8e00004a00014800062),
    (157246238061003946217828363977287506289836543,0x8e00004a00014800062),
    (146052140538214459905874119923985748592771583,0xfb000),
    (157202513095941396608363358032065958712001023,0xfb000),
    (157179884328642150709892889681316648214151679,0x8e00004a00014800062),
    (146051289832013560351995652291051078602015231,0x7c60033e003f8801),
    (157245218511937189743668891834760569735430655,0x8e00004a00014800062),
    (157244876931496054171498521327529055662195199,0x8e00004a00014800062),
    (146029511729419622346882733287292981194342911,0x8e00004a00014800062),
    (146051289790517968691474734005107621701435903,0x1bb000),
    (146051288471674566623628516358361554079531519,0x8e00004a00014800062),
    (140454325419645761759672968507157265174839807,0x1bb000),
    (146051288440764174387663370632265943119643135,0x8e00004a00014800062),
    (146050948179166440883339217771780496668312063,0xfb000),
    (136163703736051283495270784118524596560413183,0x2018400018c022864060980284c07500012a040308008b0100c20aac02c060980284c075008061043d00c08b00000c60224620246280868d090000a604030820184004580000c60424328086820852a021a1020d1a1200014c08061040308008b00000c6084c000018800250000a4),
    (157168995292941245498269365034726726133957119,0x8e00004a00014800062),
    (157168995323851637734234510760822337093845503,0x8e00004a00014800062),
    (136163698388231443420842603236003737885557247,0xa13000948810680014a104250210e101600014c00234000950201840002942044a0050988106800252104150210e081500014c0012a0403080211800a340910150c0700a058111026000a5082128004a404434084130090a901600014c002340009502018400018c0221a2020e00018c108260121500530004a8002540806100423000a58111026180e0280d0244054031c0000520008c0000c400128),
    (136163529576275978736526744452507082281796095,0x16f001),
    (146018622724910844717125078351281312361431551,0x8e00004a00014800062),
    (157168995282637781419614316459361522480660991,0x8e00004a00014800062),
    (157168993963794379351768098812615454858756607,0x1be001),
    (157245986878125648445398408287162805390492159,0x8e00004a00014800062),
    (146018622683375005150046913781840335134081535,0x8e00004a00014800062),
    (140443436383904608641492197577069822767874559,0x13f000),
    (140443435065061206573645979930323755145970175,0x8e00004a00014800062),
    (146018622662768076992736816631109927827489279,0x8e00004a00014800062),
    (157202430683804707205629066823977098803233279,0x8e00004a00014800062),
    (157246248092029945386876846347776067675177471,0x8e00004a00014800062),
    (157245986806001399894813068259606379817419263,0x8e00004a00014800062),
    (157245984168314595759120632966114244573610495,0x1fc001),
    (157202430693947179658055130265352221149446655,0x8e00004a00014800062),
    (157245984178457068211546696407489366919823871,0x8e00004a00014800062),
    (157180652622545369234808080972172376989057535,0xbf000),
    (140455093765348036023764126659321654503621119,0x1af000),
    (157202430724857571894020275991447832109335039,0x8e00004a00014800062),
    (157245984209367460447511842133584977879712255,0x8e00004a00014800062),
    (157202430683643715579400081689987017496150527,0x8e00004a00014800062),
    (157245984168153604132891647832124163266527743,0x8e00004a00014800062),
    (157245982849310202065045430185378095644623359,0x1fc001),
    (157246077930320686398749624191437733489623551,0x8e00004a00014800062),
    (157246248802968966814075198047975119752610303,0x3c1001007800062),
    (146051289826861828312668128003368476775367167,0x8e00004a00014800062),
    (157244876266922621098247888216473420024594943,0x8e00004a00014800062),
    (146029511755460017889421078710188632614978047,0x8e00004a00014800062),
    (157179882334921851490140990348149741301350911,0x8e00004a00014800062),
    (157244876957254714368136142765942064795435519,0x8e00004a00014800062),
    (146051288497714962166166861781257205500166655,0x1af000),
    (157201660396020197834732991065964381808443903,0x8e00004a00014800062),
    (157245216518216890523916992501593662822629887,0x8e00004a00014800062),
    (157244876256619157019592839641108216371298815,0x168210),
    (157244706125820290267430763210865493145633279,0xdf000),
    (157246242074323948573641522932526890228990463,0x8e00004a00014800062),
    (157202515749204140581710105039098460416066047,0x8e00004a00014800062),
    (157246238045669493819517529964732261790204415,0x8e00004a00014800062) ]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 105000000 in
theorem ok1 : Excludes (b1.map Prod.fst) :=
  of_valid _ (by decide +kernel)

def reps : List ℕ := (b0.map Prod.fst ++ b1.map Prod.fst)

theorem all : ∀ p ∈ reps, Unit21.Impossible p :=
  (append ok0 ok1)

end StarFive.Tree
end

section
noncomputable section
open Finset
namespace StarFive

def allP : List ℕ := [157070652359429709988367832214799920526344703,145920279760488916971258399805258895793930751,157070648361685647470208984973100903047447039,157245218543130260635844697005108296115372543,137557500311202826395311832931108086591078911,157179884328924829366103549125568763634205183,157070478220502820826277367400497935514943999,140345093450634560570934142458128139120886271,145920279729498028922178761512168244180500991,157070647011851357353283129033264183812112895,157070478199895892668967270249767528208351743,157026922077699199979783268814138247194165759,157245218574040652871809842731203907075260927,157245218532826796557189648429743092462076415,157245217213983394489343430782997024840172031,146051289832296239008206311735303194022068735,157201662390023175710695549843383404141298175,157201661071179773642849332196637336519393791,157245218512219868399879551279012685155484159,157244876931778732827709180771781171082248703,157246242089899888411295834646067256689246719,157179884328683341926760071424583641673581055,146029511729501061470307161314057494980542975,146051289832054751568862834034318072061444607,157245218511978380960536073578027563194860031,157244876931537245388365703070796049121624575,146051289790599407814899162031872135487635967,146051288471756005747052944385126067865731583,157201657072952736246003529552968075119247871,157245213195149428935187530988597356133433855,157244872933551695430863378128111909682102783,137557494963139612260920303428063159690281471,146029511760652941145615784741138227901055487,157179884318379877848105022849218438020284927,157179882999536475780258805202472370398380543,157246071948797557580478709640459329810285055,146029511698510173421227523020966843367113215,146029170118069037849057152513735329293877759,157179878980863501852331890542062782998725119,157202515764780080419364416752638826876322303,157246069249289968972855982894775972646699519,157201661060634822124850805920287010905473535,157004632232671245447852162242788712974991871,157245217182831514814034807355916291919659519,157244876921233781309710654495430845468328447,157246242079596424332640786070702053035950591,146051288440765117697973306092035416252301823,157244871583717405313937522188275190446768639,157244702771761940629621663404778534843007487,157246242017775639860710494618510831116173823,157246239380088835725018059325018695872365055,157246248756603378460127479458831703312777727,157246242079475680612969047220209492055638527,157202515805752449294641133353114519528882687,157246239421061204600294775925494388524925439,146052143206811656277531700943573494796468735,157202515764538592980020939051653704915698175,157246069249048481533512505193790850686075391,157246239379847348285674581624033573911740927,157246238061003946217828363977287506289836543,146052140538214459905874119923985748592771583,157202513095941396608363358032065958712001023,157179884328642150709892889681316648214151679,146051289832013560351995652291051078602015231,157245218511937189743668891834760569735430655,157244876931496054171498521327529055662195199,146029511729419622346882733287292981194342911,146051289790517968691474734005107621701435903,146051288471674566623628516358361554079531519,140454325419645761759672968507157265174839807,146051288440764174387663370632265943119643135,146050948179166440883339217771780496668312063,136163703736051283495270784118524596560413183,157168995292941245498269365034726726133957119,157168995323851637734234510760822337093845503,136163698388231443420842603236003737885557247,136163529576275978736526744452507082281796095,146018622724910844717125078351281312361431551,157168995282637781419614316459361522480660991,157168993963794379351768098812615454858756607,157245986878125648445398408287162805390492159,146018622683375005150046913781840335134081535,140443436383904608641492197577069822767874559,140443435065061206573645979930323755145970175,146018622662768076992736816631109927827489279,157202430683804707205629066823977098803233279,157246248092029945386876846347776067675177471,157245986806001399894813068259606379817419263,157245984168314595759120632966114244573610495,157202430693947179658055130265352221149446655,157245984178457068211546696407489366919823871,157180652622545369234808080972172376989057535,140455093765348036023764126659321654503621119,157202430724857571894020275991447832109335039,157245984209367460447511842133584977879712255,157202430683643715579400081689987017496150527,157245984168153604132891647832124163266527743,157245982849310202065045430185378095644623359,157246077930320686398749624191437733489623551,157246248802968966814075198047975119752610303,146051289826861828312668128003368476775367167,157244876266922621098247888216473420024594943,146029511755460017889421078710188632614978047,157179882334921851490140990348149741301350911,157244876957254714368136142765942064795435519,146051288497714962166166861781257205500166655,157201660396020197834732991065964381808443903,157245216518216890523916992501593662822629887,157244876256619157019592839641108216371298815,157244706125820290267430763210865493145633279,157246242074323948573641522932526890228990463,157202515749204140581710105039098460416066047,157246238045669493819517529964732261790204415]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
private theorem ordered : allP = Tree.reps := by rfl

theorem known : ∀ p ∈ allP, Unit21.Impossible p := by rw [ordered]; exact Tree.all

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
  if h : n < 7 then
    let a : Fin 7 := ⟨n,h⟩
    decide (hits T a ≠ if a = 0 then 1 else if a ∈ inner5 then 4 else 5)
  else
  match symmetries[(n-7) % 64]?, allP[(n-7) / 64]? with
  | some τ, some p => decide (
      (∀ i, Unit21.rows p i ∈ insert univ
        (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
          P0 ∪ shift τ T)) ∧
      (∀ i j : Fin 21, Unit21.line 7 p i = Unit21.line 7 p j → i = j))
  | _, _ => false

theorem cell_ok (T : S) (n : ℕ)
    (ok : cell T n = true) (cols : Cols T) : Solved T := by
  unfold cell at ok
  split at ok
  · rename_i h
    exact False.elim ((of_decide_eq_true ok) (cols ⟨n,h⟩))
  · split at ok
    · rename_i τ p _ ep
      obtain ⟨cov,inj⟩ := of_decide_eq_true ok
      exact ⟨p,τ.perm,τ.edges,cov,fun {i j} eq => inj i j (line_eq eq),known p (List.mem_of_getElem? ep)⟩
    · contradiction

def checkCells : List S → List ℕ → Bool
  | [],[] => true
  | Y::ys, w::ws => cell Y w && checkCells ys ws
  | _,_ => false

theorem checkCells_sound
    {ys : List S} {ws : List ℕ} (ok : checkCells ys ws = true) :
    ∀ Y ∈ ys, Cols Y → Solved Y := by
  induction ys generalizing ws with
  | nil => simp
  | cons Y ys ih =>
    cases ws with
    | nil => simp [checkCells] at ok
    | cons w ws =>
      rw [checkCells,Bool.and_eq_true] at ok
      intro t ht
      rcases List.mem_cons.mp ht with rfl|mem
      · exact cell_ok _ w ok.1
      · exact ih ok.2 t mem

theorem ready (X : S) (ws : List ℕ) (ok : checkCells (completions X) ws = true) : Ready X := by
  intro Y hy Z hz
  exact checkCells_sound ok _ (complete_ok X Y Z hy hz)

end StarFive
end
end

section
noncomputable section
open Finset
namespace StarFive

private def check0 : List ℕ := [6343]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready0 : Ready seed0 := ready seed0 check0 (by decide +kernel)

private def check1 : List ℕ := [1,1,1,1,1,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready1 : Ready seed1 := ready seed1 check1 (by decide +kernel)

private def check2 : List ℕ := [1,1,2,1,2,3271]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready2 : Ready seed2 := ready seed2 check2 (by decide +kernel)

private def check3 : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,3,1,1,1,1,1,1,1,1,2,1,2,6285,1,1,3,1,6286,2]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready3 : Ready seed3 := ready seed3 check3 (by decide +kernel)

private def check4 : List ℕ := [1,1,2,1,2,5511,1,1,3,1,5515,2,2,3,1,5518,1,1,1,1,5517,1,3,2,2,5516,1,3,1,1,5512,2,1,2,1,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready4 : Ready seed4 := ready seed4 check4 (by decide +kernel)

private def check5 : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,2,3,1,1,2505]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready5 : Ready seed5 := ready seed5 check5 (by decide +kernel)

private def check6 : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,1,1,2247,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2249,1,1,3,1,1,1,1,1,1,1,1,1,1,2567,2,1,1,2]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready6 : Ready seed6 := ready seed6 check6 (by decide +kernel)

private def check7 : List ℕ := [1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,2,3,1,1,1287,1,2,1,2,2,2,1,2,3,2,1,1,2,2887,1,1,1,1,1,1,1,1,1,1,1,2,1289,1,1,3,1,2,1,2,2,2,1,2,2889,2,1,1,2,3,1,1,2,1,2,3143,3,1,3207,2,3209,1,1,3,2,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready7 : Ready seed7 := ready seed7 check7 (by decide +kernel)

private def check8 : List ℕ := [1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,2,3,1,1,3,1,2,1,2,2,2,1,2,3,2,1,1,2,3,1,1,1,1,1,1,1,1,1,1,1,2,3,1,1,3527,1,2,1,2,2,2,1,2,3,2,1,1,2,3539,1,1,2,1,2,3,3,1,3,2,3,1,1,3847,2,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready8 : Ready seed8 := ready seed8 check8 (by decide +kernel)

private def check9 : List ℕ := [1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,2,3,1,1,3399,1,2,1,2,2,2,1,2,3,2,1,1,2,3411,1,1,1,1,1,1,1,1,1,1,1,2,3591,1,1,3,1,2,1,2,2,2,1,2,3603,2,1,1,2,3,1,1,2,1,2,7112,3,1,3911,2,3923,1,1,3,2,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready9 : Ready seed9 := ready seed9 check9 (by decide +kernel)

private def check10 : List ℕ := [1,1,1,1,1,1,1,1,1,1,2,3,1,1,3347,1,1,1,1,1,1,1,1,1,1,3,2,1,1,2,1,2,1,2,3,3,1,3,2,3,1,1,3475,2,1,1,1,1,1,1,1,1,1,1,1,3655,2,1,1,2,1,2,1,2,7188,3,1,3795,2,3731,1,1,3,2,1,1,3,1,7062,2,2,1,2,2,2,1,1,2,2,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready10 : Ready seed10 := ready seed10 check10 (by decide +kernel)

private def check11 : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,2,3,1,1,5895,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,2,1,2,2,2,1,2,2,2,1,1,2,2,1,1,2,1,2,2,2,1,2,3,2,1,1,2,5898,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,2,5897,1,1,3,1,2,1,2,2,2,1,2,5896,2,1,1,2,3,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready11 : Ready seed11 := ready seed11 check11 (by decide +kernel)

private def check12 : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,2,3,1,1,5461,1,1,1,1,1,1,1,1,1,1,2,3,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,1,1,6101,1,1,1,1,1,1,1,1,1,1,3,2,1,1,2,1,1,1,1,1,1,1,1,1,1,2,3,1,1,5833,1,2,1,2,2,2,1,2,3,2,1,1,2,5717,1,1,2,1,2,3,3,1,3,2,3,1,1,5974,2,1,1,1,1,1,1,1,1,1,1,1,2,5973,1,1,3,1,1,1,1,1,1,1,1,1,1,5718,2,1,1,2,1,2,1,2,5462,3,1,6102,2,5834,1,1,3,2,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready12 : Ready seed12 := ready seed12 check12 (by decide +kernel)

private def check13 : List ℕ := [1,1,1,1,1,1,1,1,1,1,2,3,1,1,5127,1,2,1,2,2,2,1,2,3,2,1,1,2,5139,1,1,1,1,1,1,1,1,1,1,1,2,5129,1,1,3,1,2,1,2,2,2,1,2,5141,2,1,1,2,3,1,1,2,1,2,5575,3,1,5639,2,5641,1,1,3,2,1,1,2,1,2,3,3,1,3,2,3,1,1,6023,2,1,1,1,1,1,1,1,1,1,1,1,5767,2,1,1,2,1,2,1,2,5640,3,1,6151,2,6215,1,1,3,2,1,1,3,1,5142,2,2,1,2,2,2,1,1,2,2,1,1,2,1,2,5642,3,1,6216,2,6153,1,1,3,2,1,2,1,2,1,1,1,5768,1,1,1,1,1,1,1,1,3,1,5130,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,2,3,6024,1,3,2,3,1,1,3,2,1,1,5140,1,3,2,2,1,2,2,2,1,1,2,2,1,5128,1,3,1,1,1,2,1,1,1,1,1,1,1,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready13 : Ready seed13 := ready seed13 check13 (by decide +kernel)

private def check14 : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2,1,1,2,1,2,2,1,1,2,2,2,1,2,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,3,2,3,1,2059,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1419,1,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,2315,2,2379,1,3]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready14 : Ready seed14 := ready seed14 check14 (by decide +kernel)

private def check15 : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,327,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,331,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1351,1,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,2119,2,2183,1,3,1,1,1,1,1,2,3,1,1,2123,1,3,2,1,1,2,2187,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2439,1,1,3,1,2443,2,1,1,2,3,2,1,2]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready15 : Ready seed15 := ready seed15 check15 (by decide +kernel)

private def check16 : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2,1,1,2,1,2,2,1,1,2,2,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2,1,1,2,1,2,2,1,1,2,2,2,1,2,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,3,2,3,1,967,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,3,2,3,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,3,2,3,1,971,1,1,1,1,1,2,3,1,1,3,1,3,2,1,1,2,3,2,1,2,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,3,2,3,1,1479,2,1,2,2,2,1,1,2,2,1,2,1,1,2,3,1,1,1,1,1,2,1,2,3,2,1,1,2,3,1,3,1,1,3,2,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,1671,2,1735,1,3,1,1,1,1,1,2,3,1,1,1675,1,3,2,1,1,2,1739,2,1,2,2,1,2,3,2,1,1,2,2951,1,3,1,1,2955,2,1,1,1,1,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready16 : Ready seed16 := ready seed16 check16 (by decide +kernel)

private def check17 : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2,1,1,2,1,2,2,1,1,2,2,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2,1,1,2,1,2,2,1,1,2,2,2,1,2,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,1031,2,1095,1,3,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,3,2,3,1,779,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,203,1,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,1163,2,1227,1,3,1,1,1,1,1,2,3,1,1,843,1,3,2,1,1,2,907,2,1,2,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,1547,2,1611,1,3,2,1,2,2,2,1,1,2,2,1,2,1,1,2,2631,1,1,1,1,1,2,1,2,3,2,1,1,2,2827,1,3,1,1,2763,2,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,2,1799,1,1,3,2,3,1,3,1,1,1,1,1,2,1931,1,1,3,1,1867,2,1,1,2,3,2,1,2,2,1,2,3019,2,1,1,2,3,1,3083,1,1,3,2,1,1,1,1,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready17 : Ready seed17 := ready seed17 check17 (by decide +kernel)

private def check18 : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2,1,1,2,1,2,2,1,1,2,2,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2,1,1,2,1,2,2,1,1,2,2,2,1,2,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,4423,2,4435,1,3,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,3,2,3,1,4055,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4235,1,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,4503,2,4567,1,3,1,1,1,1,1,2,3,1,1,4375,1,3,2,1,1,2,4311,2,1,2,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,4579,2,4515,1,3,2,1,2,2,2,1,1,2,2,1,2,1,1,2,4255,1,1,1,1,1,2,1,2,3,2,1,1,2,4387,1,3,1,1,4323,2,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,2,6424,1,1,3,2,3,1,3,1,1,1,1,1,2,6560,1,1,3,1,6756,2,1,1,2,3,2,1,2,2,1,2,6540,2,1,1,2,3,1,6744,1,1,3,2,1,1,1,1,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready18 : Ready seed18 := ready seed18 check18 (by decide +kernel)

private def check19 : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3975,1,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,4191,2,4127,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,2,2,1,1,2,1,2,6500,1,1,3,2,3,1,3,1,1,1,1,1,2,6944,1,1,3,1,7012,2,1,1,2,3,2,1,2,1,1,1,1,1,2,3,1,1,4195,1,3,2,1,1,2,4131,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,7008,1,1,3,1,6948,2,1,1,2,3,2,1,2,1,1,1,1,1,6496,2,1,1,2,1,2,2,1,1,2,2,2,1,2,1,1,1,1,1,2,6880,1,1,3,1,6884,2,1,1,2,3,2,1,2,2,1,2,6604,2,1,1,2,3,1,6808,1,1,3,2,1,1,1,1,1,3,1,6600,2,6804,1,1,3,2,1,2,1,1,2,2,1,1,1,1,1,1,1,1,1,1,2,3,1,1,3,1,3,2,1,1,2,3,2,1,2,1,1,1,1,1,3,2,1,1,2,1,2,2,1,1,2,2,2,1,2,6688,1,3,2,3,1,1,3,2,1,2,1,1,2,2,1,1,1,1,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready19 : Ready seed19 := ready seed19 check19 (by decide +kernel)

private def check20 : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,2,1,1,2,1,2,2,1,1,2,2,2,1,2,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,3,2,3,1,4959,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,5216,1,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,5331,2,5267,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,3,2,3,1,4963,1,1,1,1,1,2,3,1,1,3,1,3,2,1,1,2,3,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,5220,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,3,1,1,5332,1,3,2,1,1,2,5271,2,1,2,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,5272,2,5407,1,3,1,1,1,1,1,2,3,1,1,5268,1,3,2,1,1,2,5408,2,1,2,2,1,2,3,2,1,1,2,5215,1,3,1,1,5219,2,1,1,1,1,1,1,1,1,1,1,2,4960,1,1,3,1,4964,2,1,1,2,3,2,1,2]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready20 : Ready seed20 := ready seed20 check20 (by decide +kernel)

private def check21 : List ℕ := [1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,3,2,3,1,4743,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4679,1,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,4999,2,5063,1,3,1,1,1,1,1,2,3,1,1,5003,1,3,2,1,1,2,5067,2,1,2,1,1,1,1,1,2,2,1,1,2,1,2,3,1,1,5075,2,5011,1,3,2,1,2,2,2,1,1,2,2,1,2,1,1,2,4691,1,1,1,1,1,2,1,2,3,2,1,1,2,5023,1,3,1,1,5087,2,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,2,4696,1,1,3,2,3,1,3,1,1,1,1,1,2,5024,1,1,3,1,5092,2,1,1,2,3,2,1,2,2,1,2,5004,2,1,1,2,3,1,5080,1,1,3,2,1,1,1,1,1,1,1,1,1,1,2,3,1,1,5079,1,3,2,1,1,2,5015,2,1,2,2,1,2,3,2,1,1,2,5091,1,3,1,1,5027,2,1,1,1,1,1,3,1,3,2,3,1,1,4695,2,1,2,1,1,2,2,1,1,1,1,1,1,1,1,1,1,2,5088,1,1,3,1,5028,2,1,1,2,3,2,1,2,1,1,1,1,1,4692,2,1,1,2,1,2,2,1,1,2,2,2,1,2,3,1,5000,2,5076,1,1,3,2,1,2,1,1,2,2,1,1,1,1,1,2,1,2,5068,2,1,1,2,3,1,5016,1,1,3,2,1,1,1,1,1,3,1,5064,2,5012,1,1,3,2,1,2,1,1,2,2,1,1,1,1,1,1,4680,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4744,1,3,2,3,1,1,3,2,1,2,1,1,2,2,1,1,1,1,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready21 : Ready seed21 := ready seed21 check21 (by decide +kernel)

private def check22 : List ℕ := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,2,1,1,1,1,1,1,1,1,2,1,1,1,3,1,263,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,265,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,3,1,267,1,1,1,1,1,1,1,1,3,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,271,1,1,1,2,1,2,1,1,1,1,1,1,1,1,2,1,1,1,269,1,3,1,1,1,1,1,1,1,1,273,1,1,1,2,1,2,1,2,3,1,1,1991,2,1993,1,3,1999,2,1,2,1,1,1,1,1,1,1,1,1,3,1,1,1,2,1,2]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready22 : Ready seed22 := ready seed22 check22 (by decide +kernel)

private def check23 : List ℕ := [1,1,1,1,1,1,1,1,2,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,2,1,1,1,1,1,1,1,1,2,1,1,1,3,1,75,1,1,1,1,1,1,1,1,2,1,1,1,2,1,2,1,2,2,1,1,2,2,2,1,2,2,2,1,2,1,1,2,2,1,1,2,2,2,1,2,2,3,1,455,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,2,1,1,1,1,1,1,1,1,2,1,1,1,77,1,3,1,2,2,1,1,2,2,2,1,2,2,457,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,3,1,143,1,2,2,1,1,2,2,2,1,2,2,3,1,523,1,1,2,3,1,1,3,2,3,1,399,3,2,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,145,1,3,1,1,1,1,1,1,1,1,15,1,1,1,2,1,2,1,2,3,1,1,655,2,719,1,3,591,2,1,2,1,1,2,2,1,1,2,2,2,1,2,2,525,1,3,1,1,2,3,1,1,721,2,657,1,3,593,2,1,2,1,2,1,1,2,2703,1,1,1,1,1,1,1,1,1,1,1,2,401,1,1,3,2,3,1,3,3,2,1,2,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready23 : Ready seed23 := ready seed23 check23 (by decide +kernel)

private def check24 : List ℕ := [1,1,1,1,1,1,1,1,2,1,1,1,3,1,4615,1,2,2,1,1,2,2,2,1,2,2,3,1,4627,1,1,2,3,1,1,3,2,3,1,4631,3,2,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,4617,1,3,1,1,1,1,1,1,1,1,4623,1,1,1,2,1,2,1,2,3,1,1,4807,2,4871,1,3,4875,2,1,2,1,1,2,2,1,1,2,2,2,1,2,2,4629,1,3,1,1,2,3,1,1,4872,2,4809,1,3,4877,2,1,2,1,2,1,1,2,4624,1,1,1,1,1,1,1,1,1,1,1,2,4632,1,1,3,2,3,1,3,3,2,1,2,1,1,2,3,1,1,4876,2,4878,1,3,4815,2,1,2,1,1,3,2,1,1,2,4630,2,1,2,2,2,1,2,1,3,1,1,4618,2,1,1,1,1,1,1,1,1,1,1,1,4628,2,1,1,2,3,2,1,2,2,2,1,2,1,4616,1,1,3,2,1,1,1,1,1,1,1,1,1,1]

set_option maxRecDepth 36000 in
set_option maxHeartbeats 90000000 in
theorem ready24 : Ready seed24 := ready seed24 check24 (by decide +kernel)

private theorem consReady {A : S} {xs : List S}
    (head : Ready A) (tail : ∀ X ∈ xs, Ready X) :
    ∀ X ∈ A :: xs, Ready X := by
  intro X h
  rcases List.mem_cons.mp h with rfl|mem
  · exact head
  · exact tail X mem

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem all_ready : ∀ X ∈ table, Ready X := by
  unfold table
  refine consReady ready0 ?_
  refine consReady ready1 ?_
  refine consReady ready2 ?_
  refine consReady ready3 ?_
  refine consReady ready4 ?_
  refine consReady ready5 ?_
  refine consReady ready6 ?_
  refine consReady ready7 ?_
  refine consReady ready8 ?_
  refine consReady ready9 ?_
  refine consReady ready10 ?_
  refine consReady ready11 ?_
  refine consReady ready12 ?_
  refine consReady ready13 ?_
  refine consReady ready14 ?_
  refine consReady ready15 ?_
  refine consReady ready16 ?_
  refine consReady ready17 ?_
  refine consReady ready18 ?_
  refine consReady ready19 ?_
  refine consReady ready20 ?_
  refine consReady ready21 ?_
  refine consReady ready22 ?_
  refine consReady ready23 ?_
  refine consReady ready24 ?_
  simp

end StarFive

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 :=
  StarFive.normalize (StarFive.reduce StarFive.all_ready)
end
end
