import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H2_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Powerset

-- Credit: @lfzax
/- The singleton star and repeated-pair arguments from the 49-edge case
use only an upper bound of six per column. Charge a second incidence to
each support with two or more labels outside the star. For a five-point
star the two outside columns then have total size at least eleven and
overlap at most once. The neighbourhood cut uses actual degrees, so
the four cases keep the column deficit and allow short neighbourhoods. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, 4 ≤ F.degree i ∧ F.degree i + (A i).card ≤ 7) →
    (∀ L : Finset (Fin 7),
      40 ≤ (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) +
        (7 - L.card) * (L.card + 1) + 2 * (univ.filter (fun i => A i ⊆ L)).card) →
    (∀ q : Finset (Fin 7), q.Nonempty → (univ.filter (fun i => A i = q)).card ≤ q.card) →
    (∀ (x : Fin 20) (a : Fin 7), A x = {a} →
      let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
      let L := J.biUnion A
      L.card = J.card ∧ J.card ≤ 5 ∧ (univ.filter (fun z => A z ⊆ L)).card < 2 * J.card ∧
      21 + (univ.filter (fun i => 2 ≤ (A i \ L).card)).card ≤
        (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) + 2 * J.card ∧
      ∀ z, z ∉ J → A z ⊆ L → F.Adj z x) →
    (∀ p q : Finset (Fin 7), p.card = 2 → q.card = 2 →
      2 ≤ (univ.filter (fun i => A i = p)).card →
      2 ≤ (univ.filter (fun i => A i = q)).card → p = q) →
    (∀ (x : Fin 20) (U : Finset (Fin 7)), Disjoint (A x) U →
      F.degree x + (A x).card + U.card ≤
        7 + ((F.neighborFinset x).filter fun i => ¬ Disjoint (A i) U).card) →
    let m := fun k : ℕ => (univ.filter (fun i => (A i).card = k)).card
    let δ := 42 - ∑ y : Fin 7, (univ.filter (fun i => y ∈ A i)).card
    m 1 = 4 → m 2 = 10 + δ → m 3 + δ = 6 → False

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, 4 ≤ F.degree i ∧ F.degree i + (A i).card ≤ 7) →
    (∀ L : Finset (Fin 7),
      40 ≤ (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) +
        (7 - L.card) * (L.card + 1) + 2 * (univ.filter (fun i => A i ⊆ L)).card) →
    (∀ q : Finset (Fin 7), q.Nonempty → (univ.filter (fun i => A i = q)).card ≤ q.card) →
    (∀ (x : Fin 20) (a : Fin 7), A x = {a} →
      let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
      let L := J.biUnion A
      L.card = J.card ∧ J.card ≤ 5 ∧ (univ.filter (fun z => A z ⊆ L)).card < 2 * J.card ∧
      21 + (univ.filter (fun i => 2 ≤ (A i \ L).card)).card ≤
        (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) + 2 * J.card ∧
      ∀ z, z ∉ J → A z ⊆ L → F.Adj z x) →
    (∀ p q : Finset (Fin 7), p.card = 2 → q.card = 2 →
      2 ≤ (univ.filter (fun i => A i = p)).card →
      2 ≤ (univ.filter (fun i => A i = q)).card → p = q) →
    (∀ (x : Fin 20) (U : Finset (Fin 7)), Disjoint (A x) U →
      F.degree x + (A x).card + U.card ≤
        7 + ((F.neighborFinset x).filter fun i => ¬ Disjoint (A i) U).card) →
    let m := fun k : ℕ => (univ.filter (fun i => (A i).card = k)).card
    let δ := 42 - ∑ y : Fin 7, (univ.filter (fun i => y ∈ A i)).card
    m 1 = 5 → m 2 = 8 + δ → m 3 + δ = 7 → False

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, 4 ≤ F.degree i ∧ F.degree i + (A i).card ≤ 7) →
    (∀ L : Finset (Fin 7),
      40 ≤ (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) +
        (7 - L.card) * (L.card + 1) + 2 * (univ.filter (fun i => A i ⊆ L)).card) →
    (∀ q : Finset (Fin 7), q.Nonempty → (univ.filter (fun i => A i = q)).card ≤ q.card) →
    (∀ (x : Fin 20) (a : Fin 7), A x = {a} →
      let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
      let L := J.biUnion A
      L.card = J.card ∧ J.card ≤ 5 ∧ (univ.filter (fun z => A z ⊆ L)).card < 2 * J.card ∧
      21 + (univ.filter (fun i => 2 ≤ (A i \ L).card)).card ≤
        (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) + 2 * J.card ∧
      ∀ z, z ∉ J → A z ⊆ L → F.Adj z x) →
    (∀ p : Finset (Fin 7), p.card = 2 → (univ.filter (fun i => A i = p)).card ≤ 1) →
    (∀ (x : Fin 20) (U : Finset (Fin 7)), Disjoint (A x) U →
      F.degree x + (A x).card + U.card ≤
        7 + ((F.neighborFinset x).filter fun i => ¬ Disjoint (A i) U).card) →
    let m := fun k : ℕ => (univ.filter (fun i => (A i).card = k)).card
    let δ := 42 - ∑ y : Fin 7, (univ.filter (fun i => y ∈ A i)).card
    m 1 = 6 → m 2 = 6 + δ → m 3 + δ = 8 → False

def H4 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, 4 ≤ F.degree i ∧ F.degree i + (A i).card ≤ 7) →
    (∀ L : Finset (Fin 7),
      40 ≤ (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) +
        (7 - L.card) * (L.card + 1) + 2 * (univ.filter (fun i => A i ⊆ L)).card) →
    (∀ q : Finset (Fin 7), q.Nonempty → (univ.filter (fun i => A i = q)).card ≤ q.card) →
    (∀ (x : Fin 20) (a : Fin 7), A x = {a} →
      let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
      let L := J.biUnion A
      L.card = J.card ∧ J.card ≤ 5 ∧ (univ.filter (fun z => A z ⊆ L)).card < 2 * J.card ∧
      21 + (univ.filter (fun i => 2 ≤ (A i \ L).card)).card ≤
        (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) + 2 * J.card ∧
      ∀ z, z ∉ J → A z ⊆ L → F.Adj z x) →
    (∀ p : Finset (Fin 7), p.card = 2 → (univ.filter (fun i => A i = p)).card ≤ 1) →
    (∀ (x : Fin 20) (U : Finset (Fin 7)), Disjoint (A x) U →
      F.degree x + (A x).card + U.card ≤
        7 + ((F.neighborFinset x).filter fun i => ¬ Disjoint (A i) U).card) →
    let m := fun k : ℕ => (univ.filter (fun i => (A i).card = k)).card
    let δ := 42 - ∑ y : Fin 7, (univ.filter (fun i => y ∈ A i)).card
    m 1 = 7 → m 2 = 4 + δ → m 3 + δ = 9 → False

namespace Stars

variable {F : SimpleGraph (Fin 20)} {A : Fin 20 → Finset (Fin 7)}
    {x : Fin 20} {a : Fin 7}

/-- A singleton and any collection of pairs through its label cover
at most one new label per pair. -/
theorem star_upper (hx : A x = {a}) (T : Finset (Fin 20)) (xt : x ∈ T)
    (star : ∀ i ∈ T, a ∈ A i ∧ (A i).card ≤ 2) :
    (T.biUnion A).card ≤ T.card := by
  let f := fun i => (A i).erase a
  have little := card_biUnion_le_card_mul (T.erase x) f 1 (by
    intro i hi
    obtain ⟨ai,sz⟩ := star i (mem_erase.mp hi).2
    unfold f
    rw [card_erase_of_mem ai]
    omega)
  have inside : T.biUnion A ⊆ insert a ((T.erase x).biUnion f) := by
    intro b hb
    obtain ⟨i,hi,bi⟩ := mem_biUnion.mp hb
    by_cases eq : b = a
    · exact mem_insert.mpr (.inl eq)
    have ne : i ≠ x := by
      rintro rfl
      exact eq (mem_singleton.mp (hx ▸ bi : b ∈ ({a} : Finset (Fin 7))))
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨ne,hi⟩,
      mem_erase.mpr ⟨eq,bi⟩⟩))
  have size := (card_le_card inside).trans (card_insert_le _ _)
  rw [card_erase_of_mem xt, Nat.mul_one] at little
  have pos := card_pos.mpr ⟨x,xt⟩
  omega

/-- Every additional support inside the star has a forced edge to its
centre. Restrict to the pairs meeting it before applying Hall. -/
theorem star_forced (hx : A x = {a})
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card)
    (J : Finset (Fin 20)) (xj : x ∈ J)
    (star : ∀ i ∈ J, a ∈ A i ∧ (A i).card ≤ 2)
    (z : Fin 20) (out : z ∉ J) (sub : A z ⊆ J.biUnion A) : F.Adj z x := by
  by_contra none
  let T := J.filter fun i => i = x ∨ ¬ Disjoint (A z) (A i)
  have xt : x ∈ T := mem_filter.mpr ⟨xj,.inl rfl⟩
  have jt : T ⊆ J := filter_subset _ _
  have small := star_upper hx T xt (fun i hi => star i (jt hi))
  have no {i} (hi : i ∈ T) : ¬ F.Adj z i := by
    rcases (mem_filter.mp hi).2 with rfl | meet
    · exact none
    exact fun e => meet (apart _ _ e)
  have ind : Fᶜ.IsClique (insert z T : Finset (Fin 20)) := by
    intro i hi j hj ne
    refine ⟨ne, ?_⟩
    intro e
    rcases mem_insert.mp hi with rfl | si <;> rcases mem_insert.mp hj with rfl | sj
    · exact ne rfl
    · exact no sj e
    · exact no si e.symm
    · exact disjoint_left.mp (apart _ _ e) (star _ (jt si)).1 (star _ (jt sj)).1
  have incl : (insert z T).biUnion A ⊆ T.biUnion A := by
    intro b hb
    obtain ⟨i,hi,bi⟩ := mem_biUnion.mp hb
    rcases mem_insert.mp hi with rfl | it
    · obtain ⟨u,hu,bu⟩ := mem_biUnion.mp (sub bi)
      exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,.inr (fun d =>
        disjoint_left.mp d bi bu)⟩,bu⟩
    exact mem_biUnion.mpr ⟨i,it,bi⟩
  have absurd := (hall _ ind).trans ((card_le_card incl).trans small)
  rw [card_insert_of_notMem (fun h => out (jt h))] at absurd
  omega

/-- With six as the column cap, the star uses at most five labels.
An outside column covers at most six of the remaining vertices. -/
theorem star_bound (hx : A x = {a})
    (tri : F.CliqueFree 3)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card)
    (cols : ∀ y, (univ.filter fun i => y ∈ A i).card ≤ 6)
    (J : Finset (Fin 20)) (xj : x ∈ J)
    (star : ∀ i ∈ J, a ∈ A i ∧ (A i).card ≤ 2) :
    (J.biUnion A).card = J.card ∧ J.card ≤ 5 ∧
      (univ.filter (fun z => A z ⊆ J.biUnion A)).card < 2 * J.card := by
  let L := J.biUnion A
  have ind : Fᶜ.IsClique J := by
    intro i hi j hj ne
    exact ⟨ne, fun e => disjoint_left.mp (apart _ _ e) (star _ hi).1 (star _ hj).1⟩
  have size : L.card = J.card := le_antisymm (star_upper hx J xj star) (hall J ind)
  let I := univ.filter fun z => A z ⊆ L
  have ji : J ⊆ I := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, fun b hb => mem_biUnion.mpr ⟨i,hi,hb⟩⟩
  have edge {i} (hi : i ∈ I \ J) : F.Adj i x :=
    star_forced hx apart hall J xj star i (mem_sdiff.mp hi).2
      (mem_filter.mp (mem_sdiff.mp hi).1).2
  have other : Fᶜ.IsClique (I \ J : Finset (Fin 20)) := by
    intro i hi j hj ne
    exact ⟨ne, fun e => tri _ (is3Clique_triple_iff.mpr ⟨e,edge hi,edge hj⟩)⟩
  have inc : (I \ J).biUnion A ⊆ L.erase a := by
    intro b hb
    obtain ⟨i,hi,bi⟩ := mem_biUnion.mp hb
    refine mem_erase.mpr ⟨?_, (mem_filter.mp (mem_sdiff.mp hi).1).2 bi⟩
    intro eq
    exact disjoint_left.mp (apart _ _ (edge hi)) bi (by rw [hx]; exact mem_singleton.mpr eq)
  have al : a ∈ L := mem_biUnion.mpr ⟨x,xj,(star _ xj).1⟩
  have inside := (hall _ other).trans (card_le_card inc)
  rw [card_sdiff_of_subset ji,card_erase_of_mem al,size] at inside
  let C := fun y => univ.filter fun i => y ∈ A i
  have outside := card_biUnion_le_card_mul (univ \ L) C 6 (fun y _ => cols y)
  have cover : (univ \ I) ⊆ (univ \ L).biUnion C := by
    intro i hi
    have fail : ¬ A i ⊆ L := fun sub => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,sub⟩)
    obtain ⟨y,yi,yl⟩ := not_subset.mp fail
    exact mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨mem_univ _,yl⟩,mem_filter.mpr ⟨mem_univ _,yi⟩⟩
  have rest := (card_le_card cover).trans outside
  rw [card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _),
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,size] at rest
  have lim7 := card_le_univ L
  rw [Fintype.card_fin,size] at lim7
  have pos := card_pos.mpr ⟨x,xj⟩
  refine ⟨size,?_,?_⟩
  · omega
  · change I.card < 2 * J.card
    omega


end Stars

namespace Pairs

/-- At most one repeated pair when there are at least four singletons. -/
theorem repeated_pair {F : SimpleGraph (Fin 20)} {A : Fin 20 → Finset (Fin 7)}
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card)
    (copies : ∀ q : Finset (Fin 7), q.Nonempty → (univ.filter (fun i => A i = q)).card ≤ q.card)
    (many : 4 ≤ (univ.filter (fun i => (A i).card = 1)).card)
    (p q : Finset (Fin 7)) (hp : p.card = 2) (hq : q.card = 2)
    (rp : 2 ≤ (univ.filter (fun i => A i = p)).card)
    (rq : 2 ≤ (univ.filter (fun i => A i = q)).card) : p = q ∧ (univ.filter (fun i => (A i).card = 1)).card ≤ 5 := by
  let S := univ.filter fun i => (A i).card = 1
  let C := fun r => univ.filter fun i => A i = r
  let L := univ \ S.biUnion A
  have one {i} (hi : i ∈ S) : (A i).card = 1 := (mem_filter.mp hi).2
  have dis : (S : Set (Fin 20)).PairwiseDisjoint A := by
    intro i hi j hj ne
    refine disjoint_left.mpr ?_
    intro a ai aj
    have ip : A i = {a} := eq_of_subset_of_card_le (singleton_subset_iff.mpr ai)
      (by rw [one hi,card_singleton])
      |>.symm
    have jp : A j = {a} := eq_of_subset_of_card_le (singleton_subset_iff.mpr aj)
      (by rw [one hj,card_singleton])
      |>.symm
    have t := copies {a} (singleton_nonempty _)
    rw [card_singleton] at t
    exact ne (card_le_one.mp t i (mem_filter.mpr ⟨mem_univ _,ip⟩)
      j (mem_filter.mpr ⟨mem_univ _,jp⟩))
  have lc : L.card = 7 - S.card := by
    have size : (S.biUnion A).card = S.card := by
      rw [card_biUnion dis, sum_const_nat (fun i hi => one hi),Nat.mul_one]
    change 4 ≤ S.card at many
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,size]
  have small : L.card ≤ 3 := by
    change 4 ≤ S.card at many
    omega
  have avoid (r : Finset (Fin 7)) (hr : r.card = 2) (reps : 2 ≤ (C r).card) : r ⊆ L := by
    intro a ar
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro used
    obtain ⟨i,hi,ai⟩ := mem_biUnion.mp used
    have ip : A i = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ai)
      (by rw [one hi,card_singleton])).symm
    have out : i ∉ C r := by
      intro h
      have h1 := one hi
      rw [(mem_filter.mp h).2,hr] at h1
      contradiction
    have support {j} (h : j ∈ insert i (C r)) : a ∈ A j ∧ A j ⊆ r := by
      rcases mem_insert.mp h with rfl | h
      · rw [ip]
        exact ⟨mem_singleton_self _, singleton_subset_iff.mpr ar⟩
      rw [(mem_filter.mp h).2]
      exact ⟨ar,Subset.rfl⟩
    have ind : Fᶜ.IsClique (insert i (C r) : Finset (Fin 20)) := by
      intro j hj k hk ne
      exact ⟨ne, fun e => disjoint_left.mp (apart _ _ e) (support hj).1 (support hk).1⟩
    have incl : (insert i (C r)).biUnion A ⊆ r := by
      intro b hb
      obtain ⟨k,hk,bk⟩ := mem_biUnion.mp hb
      exact (support hk).2 bk
    have size := (hall _ ind).trans (card_le_card incl)
    rw [card_insert_of_notMem out,hr] at size
    omega
  have ip := avoid p hp rp
  have iq := avoid q hq rq
  have two := card_le_card ip
  rw [hp] at two
  constructor
  case right =>
    change S.card ≤ 5
    omega
  by_contra ne
  have dis : Disjoint (C p) (C q) := disjoint_left.mpr (fun i hi hj =>
    ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2))
  have each {i} (hi : i ∈ C p ∪ C q) : A i ⊆ L ∧ (A i).card = 2 := by
    rcases mem_union.mp hi with h | h
    · rw [(mem_filter.mp h).2]
      exact ⟨ip,hp⟩
    rw [(mem_filter.mp h).2]
    exact ⟨iq,hq⟩
  have ind : Fᶜ.IsClique (C p ∪ C q : Finset (Fin 20)) := by
    intro i hi j hj diff
    refine ⟨diff,fun e => ?_⟩
    have t := card_le_card (union_subset (each hi).1 (each hj).1)
    rw [card_union_of_disjoint (apart i j e),(each hi).2,(each hj).2] at t
    omega
  have incl : (C p ∪ C q).biUnion A ⊆ L := by
    intro a ha
    obtain ⟨i,hi,ai⟩ := mem_biUnion.mp ha
    exact (each hi).1 ai
  have cnt := (hall _ ind).trans (card_le_card incl)
  rw [card_union_of_disjoint dis] at cnt
  change 2 ≤ (C p).card at rp
  change 2 ≤ (C q).card at rq
  omega


end Pairs

namespace Cuts

/-- Charge the first two outside labels of each support. A support
inside L receives its first charge from the inside count instead. -/
theorem outside (A : Fin 20 → Finset (Fin 7)) (L : Finset (Fin 7)) :
    20 + (univ.filter (fun i => 2 ≤ (A i \ L).card)).card ≤
      (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) +
        (univ.filter (fun i => A i ⊆ L)).card := by
  have total : (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) =
      ∑ i, (A i \ L).card := by
    calc
      _ = ∑ y ∈ univ \ L, ∑ i, if y ∈ A i then (1 : ℕ) else 0 := by
        simp only [sum_boole,Nat.cast_id]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        have eq : ((univ \ L).filter fun y => y ∈ A i) = A i \ L := by
          ext y
          simp [and_comm]
        simp only [sum_boole,Nat.cast_id,eq]
  have charge (i : Fin 20) (_ : i ∈ univ) :
      1 + (if 2 ≤ (A i \ L).card then 1 else 0) ≤
        (A i \ L).card + (if A i ⊆ L then 1 else 0) := by
    by_cases h : A i ⊆ L
    · rw [if_pos h]
      split <;> omega
    obtain ⟨y,hy,out⟩ := not_subset.mp h
    have pos : 0 < (A i \ L).card := card_pos.mpr ⟨y,mem_sdiff.mpr ⟨hy,out⟩⟩
    rw [if_neg h]
    split <;> omega
  have paid := sum_le_sum charge
  simp only [sum_add_distrib,sum_boole,Nat.cast_id] at paid
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at paid
  rw [total]
  exact paid

/-- The neighbours avoiding U form an independent set supported
on the labels outside both A x and U. Use the actual degree of x. -/
theorem hits {F : SimpleGraph (Fin 20)} {A : Fin 20 → Finset (Fin 7)}
    (tri : F.CliqueFree 3)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card)
    (x : Fin 20) (U : Finset (Fin 7)) (dis : Disjoint (A x) U) :
    F.degree x + (A x).card + U.card ≤
      7 + ((F.neighborFinset x).filter fun i => ¬ Disjoint (A i) U).card := by
  let N := F.neighborFinset x
  let T := N.filter fun i => ¬ Disjoint (A i) U
  have edge {i} (hi : i ∈ N \ T) : F.Adj i x :=
    ((F.mem_neighborFinset x i).mp (mem_sdiff.mp hi).1).symm
  have ind : Fᶜ.IsClique (N \ T : Finset (Fin 20)) := by
    intro i hi j hj ne
    exact ⟨ne, fun e => tri _ (is3Clique_triple_iff.mpr ⟨e,edge hi,edge hj⟩)⟩
  have sub : (N \ T).biUnion A ⊆ univ \ (A x ∪ U) := by
    intro y hy
    obtain ⟨i,hi,yi⟩ := mem_biUnion.mp hy
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro bad
    rcases mem_union.mp bad with yx | yu
    · exact disjoint_left.mp (apart _ _ (edge hi)) yi yx
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,
      fun h => disjoint_left.mp h yi yu⟩)
  have bound := (hall _ ind).trans (card_le_card sub)
  have room := card_le_univ (A x ∪ U)
  rw [card_union_of_disjoint dis,Fintype.card_fin] at room
  have size : N.card = F.degree x := F.card_neighborFinset_eq_degree x
  have tn : T ⊆ N := filter_subset _ _
  rw [card_sdiff_of_subset tn,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin,card_union_of_disjoint dis] at bound
  change F.degree x + (A x).card + U.card ≤ 7 + T.card
  omega

end Cuts

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H2_R1.H4 := by
  intro s4 s5 s6 s7 F A tri noSeven sz apart cols hall degree cover copies m δ balance triples range
  have tight : ∀ (x : Fin 20) (a : Fin 7), A x = {a} →
      let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
      let L := J.biUnion A
      L.card = J.card ∧ J.card ≤ 5 ∧ (univ.filter (fun z => A z ⊆ L)).card < 2 * J.card ∧
      21 + (univ.filter (fun i => 2 ≤ (A i \ L).card)).card ≤
        (∑ y ∈ univ \ L, (univ.filter (fun i => y ∈ A i)).card) + 2 * J.card ∧
      ∀ z, z ∉ J → A z ⊆ L → F.Adj z x := by
    intro x a hx J L
    have xj : x ∈ J := mem_filter.mpr ⟨mem_univ _,by simp [hx]⟩
    have allJ : ∀ i ∈ J, a ∈ A i ∧ (A i).card ≤ 2 := fun i hi => (mem_filter.mp hi).2
    obtain ⟨eq,lim,inside⟩ := Stars.star_bound hx tri apart hall cols J xj allJ
    refine ⟨eq,lim,inside,?_,Stars.star_forced hx apart hall J xj allJ⟩
    change (univ.filter (fun z => A z ⊆ L)).card < 2 * J.card at inside
    have paid := Cuts.outside A L
    omega
  have hit : ∀ (x : Fin 20) (U : Finset (Fin 7)), Disjoint (A x) U →
      F.degree x + (A x).card + U.card ≤
        7 + ((F.neighborFinset x).filter fun i => ¬ Disjoint (A i) U).card := Cuts.hits tri apart hall
  have forbid := Pairs.repeated_pair apart hall copies range.1
  have twice : ∀ p q : Finset (Fin 7), p.card = 2 → q.card = 2 →
      2 ≤ (univ.filter (fun i => A i = p)).card →
      2 ≤ (univ.filter (fun i => A i = q)).card → p = q := fun p q hp hq r t => (forbid p q hp hq r t).1
  by_cases h4 : m 1 = 4
  · exact s4 F A tri noSeven sz apart cols hall degree cover copies tight twice hit h4
      (show m 2 = 10 + δ by omega) (show m 3 + δ = 6 by omega)
  by_cases h5 : m 1 = 5
  · exact s5 F A tri noSeven sz apart cols hall degree cover copies tight twice hit h5
      (show m 2 = 8 + δ by omega) (show m 3 + δ = 7 by omega)
  have once : ∀ p : Finset (Fin 7), p.card = 2 → (univ.filter (fun i => A i = p)).card ≤ 1 := by
    intro p hp
    by_contra! many
    have low : m 1 ≤ 5 := (forbid p p hp hp many many).2
    omega
  by_cases h6 : m 1 = 6
  · exact s6 F A tri noSeven sz apart cols hall degree cover copies tight once hit h6
      (show m 2 = 6 + δ by omega) (show m 3 + δ = 8 by omega)
  exact s7 F A tri noSeven sz apart cols hall degree cover copies tight once hit (show m 1 = 7 by omega)
      (show m 2 = 4 + δ by omega) (show m 3 + δ = 9 by omega)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H2_R1_H4_R1
