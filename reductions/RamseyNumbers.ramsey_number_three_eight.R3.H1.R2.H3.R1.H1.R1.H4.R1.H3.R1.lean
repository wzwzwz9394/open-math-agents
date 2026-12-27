import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset

-- Credit: @lfzax
/- Distinguish the unique missing singleton label m. Ordinary pair
edges force adjacency of their singleton vertices. The neighbours of
m induce a matching among the pair edges. A triple can contain two
distinct pairs only if they meet at m. Repeated triples occur exactly
twice, contain m, avoid all pairs, and form a matching off m.
If q pairs contain m, precisely 6-q triples contain m and 2+q do not. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (m : Fin 7) (x : Fin 7 → Fin 20),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card = 6) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, F.degree i + (A i).card = 7) →
    (∀ L : Finset (Fin 7), L.card = 4 → 4 ≤ (univ.filter (fun i => A i ⊆ L)).card) →
    (∀ i, A i ≠ {m}) → (∀ a, a ≠ m → A (x a) = {a}) →
    (∀ p : Finset (Fin 7), p.card = 2 → (univ.filter (fun i => A i = p)).card ≤ 1) →
    (∀ a, a ≠ m → (univ.filter (fun i => (A i).card = 2 ∧ a ∈ A i)).card ≤ 4) →
    (∀ a b : Fin 7, a ≠ b → a ≠ m → b ≠ m → (∃ i, A i = {a,b}) → F.Adj (x a) (x b)) →
    (∀ a b c : Fin 7, a ≠ b → a ≠ c → a ≠ m → b ≠ c → b ≠ m → c ≠ m →
      (∃ i, A i = {a,m}) → (∃ i, A i = {a,b}) → (∃ i, A i = {a,c}) →
      (∃ i, A i = {b,m}) → (∃ i, A i = {c,m}) → False) →
    (∀ z i j, (A z).card = 3 → (A i).card = 2 → (A j).card = 2 →
      A i ⊆ A z → A j ⊆ A z → ∀ a, a ≠ m → a ∈ A i → a ∈ A j → A i = A j) →
    let copies := fun t => (univ.filter (fun i => A i = t)).card
    (∀ t : Finset (Fin 7), t.card = 3 → 2 ≤ copies t →
      m ∈ t ∧ copies t = 2 ∧ (∀ i, (A i).card = 2 → ¬ A i ⊆ t) ∧
      (∀ a ∈ t, ∀ b ∈ t, a ≠ m → b ≠ m → a ≠ b → F.Adj (x a) (x b))) →
    (∀ t u : Finset (Fin 7), t.card = 3 → u.card = 3 → copies t = 2 → copies u = 2 → t ≠ u →
      Disjoint (t.erase m) (u.erase m)) →
    (∀ t : Finset (Fin 7), t.card = 3 → copies t = 2 → ∀ a ∈ t, a ≠ m →
      (univ.filter fun i => a ∈ A i ∧ (A i).card = 2).card ≤ 2) →
    (univ.filter (fun i => (A i).card = 1)).card = 6 →
    (univ.filter (fun i => (A i).card = 2)).card = 6 →
    let q := (univ.filter (fun i => (A i).card = 2 ∧ m ∈ A i)).card
    q + (univ.filter (fun i => (A i).card = 3 ∧ m ∈ A i)).card = 6 →
    (univ.filter (fun i => (A i).card = 3 ∧ m ∉ A i)).card = 2 + q →
    q = 0 → False

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (m : Fin 7) (x : Fin 7 → Fin 20),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card = 6) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, F.degree i + (A i).card = 7) →
    (∀ L : Finset (Fin 7), L.card = 4 → 4 ≤ (univ.filter (fun i => A i ⊆ L)).card) →
    (∀ i, A i ≠ {m}) → (∀ a, a ≠ m → A (x a) = {a}) →
    (∀ p : Finset (Fin 7), p.card = 2 → (univ.filter (fun i => A i = p)).card ≤ 1) →
    (∀ a, a ≠ m → (univ.filter (fun i => (A i).card = 2 ∧ a ∈ A i)).card ≤ 4) →
    (∀ a b : Fin 7, a ≠ b → a ≠ m → b ≠ m → (∃ i, A i = {a,b}) → F.Adj (x a) (x b)) →
    (∀ a b c : Fin 7, a ≠ b → a ≠ c → a ≠ m → b ≠ c → b ≠ m → c ≠ m →
      (∃ i, A i = {a,m}) → (∃ i, A i = {a,b}) → (∃ i, A i = {a,c}) →
      (∃ i, A i = {b,m}) → (∃ i, A i = {c,m}) → False) →
    (∀ z i j, (A z).card = 3 → (A i).card = 2 → (A j).card = 2 →
      A i ⊆ A z → A j ⊆ A z → ∀ a, a ≠ m → a ∈ A i → a ∈ A j → A i = A j) →
    let copies := fun t => (univ.filter (fun i => A i = t)).card
    (∀ t : Finset (Fin 7), t.card = 3 → 2 ≤ copies t →
      m ∈ t ∧ copies t = 2 ∧ (∀ i, (A i).card = 2 → ¬ A i ⊆ t) ∧
      (∀ a ∈ t, ∀ b ∈ t, a ≠ m → b ≠ m → a ≠ b → F.Adj (x a) (x b))) →
    (∀ t u : Finset (Fin 7), t.card = 3 → u.card = 3 → copies t = 2 → copies u = 2 → t ≠ u →
      Disjoint (t.erase m) (u.erase m)) →
    (∀ t : Finset (Fin 7), t.card = 3 → copies t = 2 → ∀ a ∈ t, a ≠ m →
      (univ.filter fun i => a ∈ A i ∧ (A i).card = 2).card ≤ 2) →
    (univ.filter (fun i => (A i).card = 1)).card = 6 →
    (univ.filter (fun i => (A i).card = 2)).card = 6 →
    let q := (univ.filter (fun i => (A i).card = 2 ∧ m ∈ A i)).card
    q + (univ.filter (fun i => (A i).card = 3 ∧ m ∈ A i)).card = 6 →
    (univ.filter (fun i => (A i).card = 3 ∧ m ∉ A i)).card = 2 + q →
    q = 1 → False

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (m : Fin 7) (x : Fin 7 → Fin 20),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card = 6) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, F.degree i + (A i).card = 7) →
    (∀ L : Finset (Fin 7), L.card = 4 → 4 ≤ (univ.filter (fun i => A i ⊆ L)).card) →
    (∀ i, A i ≠ {m}) → (∀ a, a ≠ m → A (x a) = {a}) →
    (∀ p : Finset (Fin 7), p.card = 2 → (univ.filter (fun i => A i = p)).card ≤ 1) →
    (∀ a, a ≠ m → (univ.filter (fun i => (A i).card = 2 ∧ a ∈ A i)).card ≤ 4) →
    (∀ a b : Fin 7, a ≠ b → a ≠ m → b ≠ m → (∃ i, A i = {a,b}) → F.Adj (x a) (x b)) →
    (∀ a b c : Fin 7, a ≠ b → a ≠ c → a ≠ m → b ≠ c → b ≠ m → c ≠ m →
      (∃ i, A i = {a,m}) → (∃ i, A i = {a,b}) → (∃ i, A i = {a,c}) →
      (∃ i, A i = {b,m}) → (∃ i, A i = {c,m}) → False) →
    (∀ z i j, (A z).card = 3 → (A i).card = 2 → (A j).card = 2 →
      A i ⊆ A z → A j ⊆ A z → ∀ a, a ≠ m → a ∈ A i → a ∈ A j → A i = A j) →
    let copies := fun t => (univ.filter (fun i => A i = t)).card
    (∀ t : Finset (Fin 7), t.card = 3 → 2 ≤ copies t →
      m ∈ t ∧ copies t = 2 ∧ (∀ i, (A i).card = 2 → ¬ A i ⊆ t) ∧
      (∀ a ∈ t, ∀ b ∈ t, a ≠ m → b ≠ m → a ≠ b → F.Adj (x a) (x b))) →
    (∀ t u : Finset (Fin 7), t.card = 3 → u.card = 3 → copies t = 2 → copies u = 2 → t ≠ u →
      Disjoint (t.erase m) (u.erase m)) →
    (∀ t : Finset (Fin 7), t.card = 3 → copies t = 2 → ∀ a ∈ t, a ≠ m →
      (univ.filter fun i => a ∈ A i ∧ (A i).card = 2).card ≤ 2) →
    (univ.filter (fun i => (A i).card = 1)).card = 6 →
    (univ.filter (fun i => (A i).card = 2)).card = 6 →
    let q := (univ.filter (fun i => (A i).card = 2 ∧ m ∈ A i)).card
    q + (univ.filter (fun i => (A i).card = 3 ∧ m ∈ A i)).card = 6 →
    (univ.filter (fun i => (A i).card = 3 ∧ m ∉ A i)).card = 2 + q →
    q = 2 → False

def H4 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (m : Fin 7) (x : Fin 7 → Fin 20),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card = 6) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, F.degree i + (A i).card = 7) →
    (∀ L : Finset (Fin 7), L.card = 4 → 4 ≤ (univ.filter (fun i => A i ⊆ L)).card) →
    (∀ i, A i ≠ {m}) → (∀ a, a ≠ m → A (x a) = {a}) →
    (∀ p : Finset (Fin 7), p.card = 2 → (univ.filter (fun i => A i = p)).card ≤ 1) →
    (∀ a, a ≠ m → (univ.filter (fun i => (A i).card = 2 ∧ a ∈ A i)).card ≤ 4) →
    (∀ a b : Fin 7, a ≠ b → a ≠ m → b ≠ m → (∃ i, A i = {a,b}) → F.Adj (x a) (x b)) →
    (∀ a b c : Fin 7, a ≠ b → a ≠ c → a ≠ m → b ≠ c → b ≠ m → c ≠ m →
      (∃ i, A i = {a,m}) → (∃ i, A i = {a,b}) → (∃ i, A i = {a,c}) →
      (∃ i, A i = {b,m}) → (∃ i, A i = {c,m}) → False) →
    (∀ z i j, (A z).card = 3 → (A i).card = 2 → (A j).card = 2 →
      A i ⊆ A z → A j ⊆ A z → ∀ a, a ≠ m → a ∈ A i → a ∈ A j → A i = A j) →
    let copies := fun t => (univ.filter (fun i => A i = t)).card
    (∀ t : Finset (Fin 7), t.card = 3 → 2 ≤ copies t →
      m ∈ t ∧ copies t = 2 ∧ (∀ i, (A i).card = 2 → ¬ A i ⊆ t) ∧
      (∀ a ∈ t, ∀ b ∈ t, a ≠ m → b ≠ m → a ≠ b → F.Adj (x a) (x b))) →
    (∀ t u : Finset (Fin 7), t.card = 3 → u.card = 3 → copies t = 2 → copies u = 2 → t ≠ u →
      Disjoint (t.erase m) (u.erase m)) →
    (∀ t : Finset (Fin 7), t.card = 3 → copies t = 2 → ∀ a ∈ t, a ≠ m →
      (univ.filter fun i => a ∈ A i ∧ (A i).card = 2).card ≤ 2) →
    (univ.filter (fun i => (A i).card = 1)).card = 6 →
    (univ.filter (fun i => (A i).card = 2)).card = 6 →
    let q := (univ.filter (fun i => (A i).card = 2 ∧ m ∈ A i)).card
    q + (univ.filter (fun i => (A i).card = 3 ∧ m ∈ A i)).card = 6 →
    (univ.filter (fun i => (A i).card = 3 ∧ m ∉ A i)).card = 2 + q →
    3 ≤ q → False

namespace SixSingles
variable {F : SimpleGraph (Fin 20)} {A : Fin 20 → Finset (Fin 7)}

/-- Exactly one of the seven labels is absent among the singletons.
Use an arbitrary value for the missing index of the selector. -/
theorem six_singles
    (copies : ∀ q : Finset (Fin 7), q.Nonempty → (univ.filter (fun i => A i = q)).card ≤ q.card)
    (six : (univ.filter (fun i => (A i).card = 1)).card = 6) :
    ∃ (m : Fin 7) (x : Fin 7 → Fin 20), (∀ i, A i ≠ {m}) ∧ (∀ a, a ≠ m → A (x a) = {a}) := by
  let S := univ.filter fun i => (A i).card = 1
  have one {i} (hi : i ∈ S) : (A i).card = 1 := (mem_filter.mp hi).2
  have single {i a} (hi : i ∈ S) (ai : a ∈ A i) : A i = {a} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr ai) (by rw [one hi, card_singleton])).symm
  have dis : (S : Set (Fin 20)).PairwiseDisjoint A := by
    intro i hi j hj ne
    refine disjoint_left.mpr ?_
    intro a ai aj
    have t := copies {a} (singleton_nonempty _)
    rw [card_singleton] at t
    exact ne (card_le_one.mp t i (mem_filter.mpr ⟨mem_univ _,single hi ai⟩)
      j (mem_filter.mpr ⟨mem_univ _,single hj aj⟩))
  have missing : (univ \ S.biUnion A).card = 1 := by
    change S.card = 6 at six
    rw [card_sdiff_of_subset (subset_univ _),card_biUnion dis,
      sum_const_nat (fun i hi => one hi),Nat.mul_one,six,card_univ,Fintype.card_fin]
  obtain ⟨m,eq⟩ := card_eq_one.mp missing
  have out (a : Fin 7) : a ∉ S.biUnion A ↔ a = m := by
    have e : a ∈ univ \ S.biUnion A ↔ a = m := by rw [eq,mem_singleton]
    simpa only [mem_sdiff,mem_univ,true_and] using e
  have sel (a : Fin 7) : ∃ i, a ≠ m → A i = {a} := by
    by_cases h : a = m
    · exact ⟨0,fun ne => False.elim (ne h)⟩
    have ai : a ∈ S.biUnion A := Classical.byContradiction fun miss => h ((out a).mp miss)
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp ai
    exact ⟨i,fun _ => single hi hit⟩
  refine ⟨m,fun a => Classical.choose (sel a),?_,fun a => Classical.choose_spec (sel a)⟩
  intro i e
  apply (out m).mpr rfl
  exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [e,card_singleton]⟩,by simp [e]⟩

/-- A doubleton avoiding the missing label forces its singleton edge. -/
theorem pair_edge (m : Fin 7) (x : Fin 7 → Fin 20) (single : ∀ a, a ≠ m → A (x a) = {a})
    (forced : (∀ (u : Fin 20) (a : Fin 7), A u = {a} →
    let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
    ∀ z, z ∉ J → A z ⊆ J.biUnion A → F.Adj z u)) {a b : Fin 7} (ne : a ≠ b) (am : a ≠ m) (bm : b ≠ m)
    {i : Fin 20} (pair : A i = {a,b}) : F.Adj (x a) (x b) := by
  let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
  have ij : i ∈ J := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [pair]
    exact ⟨mem_insert_self _ _,card_le_two⟩
  have out : x b ∉ J := by
    intro h
    have ab := (mem_filter.mp h).2.1
    rw [single b bm] at ab
    exact ne (mem_singleton.mp ab)
  have sub : A (x b) ⊆ J.biUnion A := by
    rw [single b bm]
    refine singleton_subset_iff.mpr (mem_biUnion.mpr ⟨i,ij,?_⟩)
    simp [pair]
  exact (forced (x a) a (single a am) (x b) out sub).symm

theorem counts (m : Fin 7) (miss : ∀ i, A i ≠ {m})
    (sizes : ∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3)
    (col : (univ.filter (fun i => m ∈ A i)).card = 6)
    (eight : (univ.filter (fun i => (A i).card = 3)).card = 8) :
    let r := (univ.filter (fun i => (A i).card = 2 ∧ m ∈ A i)).card
    let W := univ.filter (fun i => (A i).card = 3 ∧ m ∈ A i)
    let D := univ.filter (fun i => (A i).card = 3 ∧ m ∉ A i)
    r + W.card = 6 ∧ D.card = 2 + r := by
  intro r W D
  have split := card_filter_add_card_filter_not (fun i => (A i).card = 2)
    (s := univ.filter fun i => m ∈ A i)
  have other : (univ.filter (fun i => m ∈ A i)).filter (fun i => ¬ (A i).card = 2) = W := by
    ext i
    simp only [W,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨hm,nt⟩
      have no : (A i).card ≠ 1 := by
        intro e
        exact miss i (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm)
          (by rw [e,card_singleton])).symm
      have s := sizes i
      exact ⟨by omega,hm⟩
    · rintro ⟨three,hm⟩
      exact ⟨hm,by omega⟩
  rw [other,col,filter_filter] at split
  have hit : r + W.card = 6 := by simpa only [r,and_comm] using split
  have total := card_filter_add_card_filter_not (fun i => m ∈ A i)
    (s := univ.filter fun i => (A i).card = 3)
  rw [eight,filter_filter,filter_filter] at total
  change W.card + D.card = 8 at total
  exact ⟨hit,by omega⟩

end SixSingles

namespace SixLocal
variable {F : SimpleGraph (Fin 20)} {A : Fin 20 → Finset (Fin 7)}

/-- A triple may contain two pair rows only when their common label
is the missing label. -/
theorem incident_unique (m : Fin 7) (x : Fin 7 → Fin 20) (single : ∀ a, a ≠ m → A (x a) = {a})
    (forced : (∀ (u : Fin 20) (a : Fin 7), A u = {a} →
    let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
    ∀ z, z ∉ J → A z ⊆ J.biUnion A → F.Adj z u)) (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    {z i j : Fin 20} (hz : (A z).card = 3)
    (hi : (A i).card = 2) (hj : (A j).card = 2)
    (si : A i ⊆ A z) (sj : A j ⊆ A z)
    {a : Fin 7} (am : a ≠ m) (ai : a ∈ A i) (aj : a ∈ A j) : A i = A j := by
  by_contra ne
  have cover : A i ∪ A j = A z := by
    apply eq_of_subset_of_card_le (union_subset si sj)
    by_contra small
    have li : A i = A i ∪ A j := eq_of_subset_of_card_le subset_union_left (by omega)
    have lj : A j = A i ∪ A j := eq_of_subset_of_card_le subset_union_right (by omega)
    exact ne (li.trans lj.symm)
  let J := univ.filter (fun k => a ∈ A k ∧ (A k).card ≤ 2)
  have ij : i ∈ J := mem_filter.mpr ⟨mem_univ _,ai,hi.le⟩
  have jj : j ∈ J := mem_filter.mpr ⟨mem_univ _,aj,hj.le⟩
  have out : z ∉ J := by
    intro h
    have := (mem_filter.mp h).2.2
    omega
  have sub : A z ⊆ J.biUnion A := by
    rw [← cover]
    exact union_subset (fun _ h => mem_biUnion.mpr ⟨i,ij,h⟩)
      (fun _ h => mem_biUnion.mpr ⟨j,jj,h⟩)
  have adj := forced (x a) a (single a am) z out sub
  exact disjoint_left.mp (apart _ _ adj) (si ai) (by rw [single a am]; exact mem_singleton_self _)

theorem ordinary_bound (m : Fin 7) (x : Fin 7 → Fin 20) (single : ∀ a, a ≠ m → A (x a) = {a})
    (bound : ∀ (u : Fin 20) (a : Fin 7), A u = {a} →
      (univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)).card ≤ 5)
    (a : Fin 7) (am : a ≠ m) :
    (univ.filter (fun i => (A i).card = 2 ∧ a ∈ A i)).card ≤ 4 := by
  let P := univ.filter (fun i => (A i).card = 2 ∧ a ∈ A i)
  let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
  have out : x a ∉ P := by simp [P,single a am]
  have sub : insert (x a) P ⊆ J := by
    refine insert_subset (by simp [J,single a am]) ?_
    intro i hi
    obtain ⟨pair,ai⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,ai,pair.le⟩
  have small := (card_le_card sub).trans (bound (x a) a (single a am))
  rw [card_insert_of_notMem out] at small
  change P.card ≤ 4
  omega

end SixLocal

namespace Singleton20

/-- Among the neighbours of the missing label, no label can have two
neighbours of its own. The extra two pairs and the singleton rows
outside the star would double its size within the same label set. -/
theorem missing_star {F : SimpleGraph (Fin 20)} {A : Fin 20 → Finset (Fin 7)}
    (x : Fin 7 → Fin 20) (m : Fin 7)
    (single : ∀ a, a ≠ m → A (x a) = {a})
    (star : ∀ (x : Fin 20) (a : Fin 7), A x = {a} →
      let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
      let L := J.biUnion A
      L.card = J.card ∧ J.card ≤ 5 ∧ (univ.filter (fun z => A z ⊆ L)).card < 2 * J.card ∧
      ∀ z, z ∉ J → A z ⊆ L → F.Adj z x)
    (a b c : Fin 7) (ab : a ≠ b) (ac : a ≠ c) (am : a ≠ m)
    (bc : b ≠ c) (bm : b ≠ m) (cm : c ≠ m)
    (pam : ∃ i, A i = {a,m}) (pab : ∃ i, A i = {a,b}) (pac : ∃ i, A i = {a,c})
    (pbm : ∃ i, A i = {b,m}) (pcm : ∃ i, A i = {c,m}) : False := by
  let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
  let L := J.biUnion A
  have tight : L.card = J.card := (star (x a) a (single a am)).1
  have bound : (univ.filter (fun z => A z ⊆ L)).card < 2 * J.card :=
    (star (x a) a (single a am)).2.2.1
  have label {d : Fin 7} (p : ∃ i, A i = {a,d}) : d ∈ L := by
    obtain ⟨i,hi⟩ := p
    refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [hi]⟩
    rw [hi]
    exact ⟨mem_insert_self _ _, (card_insert_le _ _).trans (by simp)⟩
  have ha : a ∈ L := by
    refine mem_biUnion.mpr ⟨x a,mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩ <;> simp [single a am]
  have hm : m ∈ L.erase a := mem_erase.mpr ⟨am.symm,label pam⟩
  let E := (L.erase a).erase m
  let W := E.image x
  have one {d} (hd : d ∈ E) : A (x d) = {d} := single d (mem_erase.mp hd).1
  have count : W.card = E.card := by
    apply card_image_iff.mpr
    intro d hd e he eq
    have h := (one hd).symm.trans ((congrArg A eq).trans (one he))
    simpa using h
  have outside {i} (hi : i ∈ W) : a ∉ A i ∧ (A i).card = 1 ∧ A i ⊆ L := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    obtain ⟨ne,dl⟩ := mem_erase.mp (mem_erase.mp hd).2
    rw [one hd]
    exact ⟨fun h => ne (mem_singleton.mp h).symm,card_singleton _,singleton_subset_iff.mpr dl⟩
  have dis : Disjoint J W := disjoint_left.mpr fun _ hj hw =>
    (outside hw).1 (mem_filter.mp hj).2.1
  have extra {i d} (eq : A i = {d,m}) (ad : a ≠ d) (dm : d ≠ m) : i ∉ J ∪ W := by
    intro h
    rcases mem_union.mp h with hj|hw
    · have ai := (mem_filter.mp hj).2.1
      simp [eq,ad,am] at ai
    · have sz := (outside hw).2.1
      simp [eq,dm] at sz
  obtain ⟨u,hu⟩ := pbm
  obtain ⟨v,hv⟩ := pcm
  have uv : u ≠ v := by
    intro e
    have h : b ∈ A v := by simp [← e,hu]
    simp [hv,bc,bm] at h
  have incl : insert u (insert v (J ∪ W)) ⊆ univ.filter (fun z => A z ⊆ L) := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hi with rfl|hi
    · rw [hu]
      exact insert_subset (label pab) (singleton_subset_iff.mpr (label pam))
    rcases mem_insert.mp hi with rfl|hi
    · rw [hv]
      exact insert_subset (label pac) (singleton_subset_iff.mpr (label pam))
    rcases mem_union.mp hi with hj|hw
    · exact fun d hd => mem_biUnion.mpr ⟨i,hj,hd⟩
    exact (outside hw).2.2
  have small := lt_of_le_of_lt (card_le_card incl) bound
  have fresh : u ∉ insert v (J ∪ W) := by simp only [mem_insert,uv,false_or]; exact extra hu ab bm
  rw [card_insert_of_notMem fresh,card_insert_of_notMem (extra hv ac cm),
    card_union_of_disjoint dis,count] at small
  unfold E at small
  rw [card_erase_of_mem hm,card_erase_of_mem ha,tight] at small
  omega

end Singleton20

namespace RepeatSix

/-- Two copies of a triple leave room for at most one further independent
vertex with nonempty support properly inside the triple. -/
theorem repeated (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (tri : F.CliqueFree 3)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card)
    (m : Fin 7) (x : Fin 7 → Fin 20) (single : ∀ a, a ≠ m → A (x a) = {a})
    (T : Finset (Fin 7)) (three : T.card = 3) (p q : Fin 20)
    (ne : p ≠ q) (ep : A p = T) (eq : A q = T) :
    m ∈ T ∧ (univ.filter (fun i => A i = T)).card = 2 ∧
    (∀ i, (A i).card = 2 → ¬ A i ⊆ T) ∧
    (∀ a ∈ T, ∀ b ∈ T, a ≠ m → b ≠ m → a ≠ b → F.Adj (x a) (x b)) := by
  let C := univ.filter fun i => A i = T
  have many : 2 ≤ C.card := by
    have sub : ({p,q} : Finset (Fin 20)) ⊆ C :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,ep⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,eq⟩))
    exact (card_pair ne).symm.le.trans (card_le_card sub)
  let small := fun i => A i ⊆ T ∧ 1 ≤ (A i).card ∧ (A i).card < 3
  have bound (i j : Fin 20) (hi : small i) (hj : small j) (miss : ¬ F.Adj i j) :
      i = j ∧ C.card = 2 := by
    let I := insert i (insert j C)
    have sub {k} (hk : k ∈ I) : A k ⊆ T ∧ 1 ≤ (A k).card := by
      rcases mem_insert.mp hk with rfl | hk
      · exact ⟨hi.1,hi.2.1⟩
      rcases mem_insert.mp hk with rfl | hk
      · exact ⟨hj.1,hj.2.1⟩
      rw [(mem_filter.mp hk).2,three]
      exact ⟨Subset.rfl,by decide⟩
    have endpoint {k l} (hk : k ∈ I) (hl : l ∈ I) (e : F.Adj k l) : k = i ∨ k = j := by
      rcases mem_insert.mp hk with h | hk
      · exact .inl h
      rcases mem_insert.mp hk with h | hk
      · exact .inr h
      have dis := apart _ _ e
      rw [(mem_filter.mp hk).2] at dis
      obtain ⟨a,al⟩ := card_pos.mp (sub hl).2
      exact (disjoint_left.mp dis ((sub hl).1 al) al).elim
    have free : Fᶜ.IsClique I := by
      intro k hk l hl diff
      refine ⟨diff,fun e => ?_⟩
      rcases endpoint hk hl e with rfl | rfl <;>
        rcases endpoint hl hk e.symm with rfl | rfl
      · exact diff rfl
      · exact miss e
      · exact miss e.symm
      · exact diff rfl
    have incl : I.biUnion A ⊆ T := by
      intro a ha
      obtain ⟨k,hk,ak⟩ := mem_biUnion.mp ha
      exact (sub hk).1 ak
    have cap := (hall I free).trans (card_le_card incl)
    have out {k} (h : small k) : k ∉ C := by
      intro mem
      have lt := h.2.2
      rw [(mem_filter.mp mem).2,three] at lt
      contradiction
    unfold I at cap
    rw [three] at cap
    by_cases same : i = j
    · rw [same,insert_idem,card_insert_of_notMem (out hj)] at cap
      exact ⟨same,by omega⟩
    · have fresh : i ∉ insert j C := by simp [same,out hi]
      rw [card_insert_of_notMem fresh,card_insert_of_notMem (out hj)] at cap
      omega
  have one {a} (ha : a ∈ T) (am : a ≠ m) : small (x a) := by
    unfold small
    rw [single a am,card_singleton]
    exact ⟨singleton_subset_iff.mpr ha,by decide,by decide⟩
  have edge : ∀ a ∈ T, ∀ b ∈ T, a ≠ m → b ≠ m → a ≠ b → F.Adj (x a) (x b) := by
    intro a ha b hb am bm ab
    by_contra miss
    have same := (bound _ _ (one ha am) (one hb bm) miss).1
    have lab : a ∈ A (x b) := by rw [← same,single a am]; exact mem_singleton_self _
    rw [single b bm,mem_singleton] at lab
    exact ab lab
  refine ⟨?_,?_,?_,edge⟩
  · by_contra missing
    obtain ⟨a,b,c,ab,ac,bc,all⟩ := card_eq_three.mp three
    have ha : a ∈ T := by simp [all]
    have hb : b ∈ T := by simp [all]
    have hc : c ∈ T := by simp [all]
    have away {v} (h : v ∈ T) : v ≠ m := fun e => missing (e ▸ h)
    exact tri {x a,x b,x c} (is3Clique_triple_iff.mpr
      ⟨edge a ha b hb (away ha) (away hb) ab,edge a ha c hc (away ha) (away hc) ac,
       edge b hb c hc (away hb) (away hc) bc⟩)
  · obtain ⟨a,ha,out⟩ := exists_mem_notMem_of_card_lt_card
      (show ({m} : Finset (Fin 7)).card < T.card by rw [three,card_singleton]; decide)
    have h := one ha (fun e => out (mem_singleton.mpr e))
    exact (bound _ _ h h (F.loopless.irrefl _)).2
  · intro i two sub
    obtain ⟨a,ha,out⟩ := exists_mem_notMem_of_card_lt_card
      (show ({m} : Finset (Fin 7)).card < (A i).card by rw [two,card_singleton]; decide)
    have am : a ≠ m := fun e => out (mem_singleton.mpr e)
    have hi : small i := ⟨sub,by omega,by omega⟩
    have miss : ¬ F.Adj i (x a) := by
      intro e
      exact disjoint_left.mp (apart _ _ e) ha (by rw [single a am]; exact mem_singleton_self _)
    have same := (bound _ _ hi (one (sub ha) am) miss).1
    rw [same,single a am,card_singleton] at two
    contradiction

end RepeatSix

namespace RepeatMatch

/-- A second shared label would give an independent five-set carried by
at most four labels: the four copies and the shared singleton. -/
theorem disjoint_of_counts (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card)
    (m : Fin 7) (x : Fin 7 → Fin 20) (single : ∀ a, a ≠ m → A (x a) = {a})
    (T U : Finset (Fin 7)) (threeT : T.card = 3) (threeU : U.card = 3)
    (mt : m ∈ T) (mu : m ∈ U)
    (twiceT : (univ.filter fun i => A i = T).card = 2)
    (twiceU : (univ.filter fun i => A i = U).card = 2)
    (ne : T ≠ U) : Disjoint (T.erase m) (U.erase m) := by
  refine disjoint_left.mpr fun a ha hb => ?_
  obtain ⟨am,t⟩ := mem_erase.mp ha
  have u := (mem_erase.mp hb).2
  have common : 2 ≤ (T ∩ U).card := by
    have sub : ({a,m} : Finset (Fin 7)) ⊆ T ∩ U :=
      insert_subset (mem_inter.mpr ⟨t,u⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mt,mu⟩))
    exact (card_pair am).symm.le.trans (card_le_card sub)
  let C := univ.filter fun i => A i = T
  let D := univ.filter fun i => A i = U
  let I := insert (x a) (C ∪ D)
  have dis : Disjoint C D := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have fresh : x a ∉ C ∪ D := by
    intro h
    have bad : (A (x a)).card = 3 := by
      rcases mem_union.mp h with h | h
      · rw [(mem_filter.mp h).2,threeT]
      · rw [(mem_filter.mp h).2,threeU]
    rw [single a am,card_singleton] at bad
    contradiction
  have five : I.card = 5 := by
    rw [show I = insert (x a) (C ∪ D) from rfl,card_insert_of_notMem fresh,
      card_union_of_disjoint dis]
    change C.card = 2 at twiceT
    change D.card = 2 at twiceU
    rw [twiceT,twiceU]
  have row {i} (hi : i ∈ I) : a ∈ A i ∧ A i ⊆ T ∪ U := by
    rcases mem_insert.mp hi with rfl | h
    · rw [single a am]
      exact ⟨mem_singleton_self _,singleton_subset_iff.mpr (mem_union.mpr (.inl t))⟩
    rcases mem_union.mp h with h | h
    · rw [(mem_filter.mp h).2]
      exact ⟨t,subset_union_left⟩
    · rw [(mem_filter.mp h).2]
      exact ⟨u,subset_union_right⟩
  have free : Fᶜ.IsClique I := by
    intro i hi j hj diff
    exact ⟨diff,fun e => disjoint_left.mp (apart _ _ e) (row hi).1 (row hj).1⟩
  have sub : I.biUnion A ⊆ T ∪ U := by
    intro b hb
    obtain ⟨i,hi,bi⟩ := mem_biUnion.mp hb
    exact (row hi).2 bi
  have lower := (hall I free).trans (card_le_card sub)
  have total := card_union_add_card_inter T U
  omega

theorem matching (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (tri : F.CliqueFree 3)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card)
    (m : Fin 7) (x : Fin 7 → Fin 20) (single : ∀ a, a ≠ m → A (x a) = {a})
    (T U : Finset (Fin 7)) (threeT : T.card = 3) (threeU : U.card = 3)
    (p q r s : Fin 20) (pq : p ≠ q) (rs : r ≠ s)
    (ep : A p = T) (eq : A q = T) (er : A r = U) (es : A s = U)
    (ne : T ≠ U) : Disjoint (T.erase m) (U.erase m) := by
  obtain ⟨mt,ct,_⟩ := RepeatSix.repeated F A tri apart hall m x single T threeT p q pq ep eq
  obtain ⟨mu,cu,_⟩ := RepeatSix.repeated F A tri apart hall m x single U threeU r s rs er es
  exact disjoint_of_counts F A apart hall m x single T U threeT threeU mt mu ct cu ne

end RepeatMatch

namespace RepeatDegree

/-- A label with a singleton and a repeated triple belongs to at most
two doubletons. The two copies contribute two new labels in total,
and the same remains true when we keep only rows meeting a given row. -/
theorem degree_of_counts (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (tri : F.CliqueFree 3)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ I : Finset (Fin 20), Fᶜ.IsClique I → I.card ≤ (I.biUnion A).card)
    (cols : ∀ y, (univ.filter (fun i => y ∈ A i)).card = 6)
    (T : Finset (Fin 7)) (three : T.card = 3)
    (twice : (univ.filter fun i => A i = T).card = 2)
    (a : Fin 7) (ha : a ∈ T) (x : Fin 20) (hx : A x = {a}) :
    (univ.filter fun i => a ∈ A i ∧ (A i).card = 2).card ≤ 2 := by
  let P := univ.filter fun i => a ∈ A i ∧ (A i).card = 2
  let C := univ.filter fun i => A i = T
  let J := insert x (C ∪ P)
  let L := J.biUnion A
  let I := univ.filter fun i => A i ⊆ L
  change C.card = 2 at twice
  have xp : x ∉ P := by simp [P,hx]
  have xc : x ∉ C := by
    intro h
    have e := congrArg Finset.card ((mem_filter.mp h).2.symm.trans hx)
    rw [three,card_singleton] at e
    contradiction
  have dis : Disjoint C P := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have e := (mem_filter.mp hj).2.2
    rw [(mem_filter.mp hi).2,three] at e
    contradiction
  have size : J.card = P.card + 3 := by
    have fresh : x ∉ C ∪ P := by simp [xc,xp]
    unfold J
    rw [card_insert_of_notMem fresh,card_union_of_disjoint dis,twice]
    omega
  have common {i} (hi : i ∈ J) : a ∈ A i := by
    rcases mem_insert.mp hi with rfl|h
    · simp [hx]
    rcases mem_union.mp h with h|h
    · rwa [(mem_filter.mp h).2]
    exact (mem_filter.mp h).2.1
  have lim : J.card ≤ 6 := (card_le_card (show J ⊆ univ.filter (fun i => a ∈ A i)
    from fun i hi => mem_filter.mpr ⟨mem_univ _,common hi⟩)).trans (cols a).le
  have free : Fᶜ.IsClique J := fun _ hi _ hj ne =>
    ⟨ne, fun e => disjoint_left.mp (apart _ _ e) (common hi) (common hj)⟩
  have labels : J.card ≤ L.card := hall J free
  have ji : J ⊆ I := fun i hi => mem_filter.mpr ⟨mem_univ _,
    fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩⟩
  have force {z} (hz : z ∈ I \ J) : F.Adj z x := by
    obtain ⟨hz,out⟩ := mem_sdiff.mp hz
    by_contra miss
    let K := J.filter fun i => i = x ∨ ¬ Disjoint (A z) (A i)
    have kj : K ⊆ J := filter_subset _ _
    have no {i} (hi : i ∈ K) : ¬ F.Adj z i := by
      rcases (mem_filter.mp hi).2 with rfl|h
      · exact miss
      exact fun e => h (apart _ _ e)
    have ind : Fᶜ.IsClique (insert z K : Finset (Fin 20)) := by
      intro i hi j hj ne
      refine ⟨ne, fun e => ?_⟩
      rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
      · exact ne rfl
      · exact no hj e
      · exact no hi e.symm
      exact (free (kj hi) (kj hj) ne).2 e
    have sub : (insert z K).biUnion A ⊆ K.biUnion A := by
      intro b hb
      obtain ⟨i,hi,bi⟩ := mem_biUnion.mp hb
      rcases mem_insert.mp hi with rfl|hi
      · obtain ⟨j,hj,bj⟩ := mem_biUnion.mp ((mem_filter.mp hz).2 bi)
        exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,.inr (fun h =>
          disjoint_left.mp h bi bj)⟩,bj⟩
      exact mem_biUnion.mpr ⟨i,hi,bi⟩
    -- The non-pair rows of K are either the singleton alone or the
    -- singleton together with both copies. They cover at most their size.
    let V := K \ P
    have xv : x ∈ V := mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_insert_self _ _,.inl rfl⟩,xp⟩
    have casesV {i} (hi : i ∈ V) : i = x ∨ (A i = T ∧ ¬ Disjoint (A z) T) := by
      obtain ⟨hk,hp⟩ := mem_sdiff.mp hi
      rcases (mem_filter.mp hk).2 with e|meet
      · exact .inl e
      rcases mem_insert.mp (kj hk) with e|h
      · exact .inl e
      have eq := (mem_filter.mp ((mem_union.mp h).resolve_right hp)).2
      exact .inr ⟨eq,eq ▸ meet⟩
    have cap : (V.biUnion A).card ≤ V.card := by
      by_cases sep : Disjoint (A z) T
      · have incl : V.biUnion A ⊆ {a} := by
          intro b hb
          obtain ⟨i,hi,bi⟩ := mem_biUnion.mp hb
          rcases casesV hi with rfl|h
          · rwa [hx] at bi
          exact (h.2 sep).elim
        exact (card_le_card incl).trans (by rw [card_singleton]; exact card_pos.mpr ⟨x,xv⟩)
      have incl : V.biUnion A ⊆ T := by
        intro b hb
        obtain ⟨i,hi,bi⟩ := mem_biUnion.mp hb
        rcases casesV hi with rfl|h
        · rw [hx,mem_singleton] at bi
          exact bi ▸ ha
        rwa [h.1] at bi
      have both : insert x C ⊆ V := by
        refine insert_subset xv fun i hi => mem_sdiff.mpr ⟨?_,disjoint_left.mp dis hi⟩
        exact mem_filter.mpr ⟨mem_insert.mpr (.inr (mem_union.mpr (.inl hi))),
          .inr (by rwa [(mem_filter.mp hi).2])⟩
      have lower := card_le_card both
      rw [card_insert_of_notMem xc,twice] at lower
      exact (card_le_card incl).trans (by rw [three]; exact lower)
    let f := fun i => (A i).erase a
    have little := card_biUnion_le_card_mul (K \ V) f 1 (by
      intro i hi
      obtain ⟨hk,hv⟩ := mem_sdiff.mp hi
      have hp : i ∈ P := Classical.byContradiction fun h => hv (mem_sdiff.mpr ⟨hk,h⟩)
      unfold f
      rw [card_erase_of_mem (common (kj hk)),(mem_filter.mp hp).2.2])
    have cover : K.biUnion A ⊆ V.biUnion A ∪ (K \ V).biUnion f := by
      intro b hb
      obtain ⟨i,hi,bi⟩ := mem_biUnion.mp hb
      by_cases h : i ∈ V
      · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨i,h,bi⟩))
      by_cases e : b = a
      · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨x,xv,by simp [hx,e]⟩))
      exact mem_union.mpr (.inr (mem_biUnion.mpr
        ⟨i,mem_sdiff.mpr ⟨hi,h⟩,mem_erase.mpr ⟨e,bi⟩⟩))
    have bad := (hall _ ind).trans ((card_le_card (sub.trans cover)).trans (card_union_le _ _))
    have vk : V ⊆ K := sdiff_subset
    have vkCard := card_le_card vk
    rw [card_sdiff_of_subset vk,Nat.mul_one] at little
    rw [card_insert_of_notMem (fun h => out (kj h))] at bad
    omega
  have other : Fᶜ.IsClique (I \ J : Finset (Fin 20)) := by
    intro i hi j hj ne
    exact ⟨ne, fun e => tri _ (is3Clique_triple_iff.mpr ⟨e,force hi,force hj⟩)⟩
  have inside := (hall _ other).trans (card_le_univ _)
  rw [card_sdiff_of_subset ji,Fintype.card_fin] at inside
  let col := fun y => univ.filter fun i => y ∈ A i
  have outside := card_biUnion_le_card_mul (univ \ L) col 6 (fun y _ => (cols y).le)
  have cover : (univ \ I) ⊆ (univ \ L).biUnion col := by
    intro i hi
    have fail : ¬ A i ⊆ L := fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨b,bi,bl⟩ := not_subset.mp fail
    exact mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨mem_univ _,bl⟩,mem_filter.mpr ⟨mem_univ _,bi⟩⟩
  have rest := (card_le_card cover).trans outside
  rw [card_sdiff_of_subset (subset_univ _),card_sdiff_of_subset (subset_univ _),
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at rest
  change P.card ≤ 2
  omega

end RepeatDegree

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1.H3 := by
  intro h0 h1 h2 h3 F A tri noSeven sz apart cols hall deg cover copies star once cnt s p t
  obtain ⟨m,x,miss,single⟩ := SixSingles.six_singles copies s
  have forced := fun u a e => (star u a e).2.2.2
  have bound := SixLocal.ordinary_bound m x single (fun u a e => (star u a e).2.1)
  have edges : ∀ a b : Fin 7, a ≠ b → a ≠ m → b ≠ m →
      (∃ i, A i = {a,b}) → F.Adj (x a) (x b) := by
    rintro a b ne am bm ⟨i,hi⟩
    exact SixSingles.pair_edge m x single forced ne am bm hi
  have missingStar := Singleton20.missing_star x m single star
  have unique := fun z i j (hz : (A z).card = 3) (hi : (A i).card = 2) (hj : (A j).card = 2)
      (si : A i ⊆ A z) (sj : A j ⊆ A z) a (am : a ≠ m) (ai : a ∈ A i) (aj : a ∈ A j) =>
    SixLocal.incident_unique m x single forced apart hz hi hj si sj am ai aj
  let mult := fun T => (univ.filter (fun i => A i = T)).card
  have repeated (T : Finset (Fin 7)) (three : T.card = 3) (many : 2 ≤ mult T) :
      m ∈ T ∧ mult T = 2 ∧ (∀ i, (A i).card = 2 → ¬ A i ⊆ T) ∧
      (∀ a ∈ T, ∀ b ∈ T, a ≠ m → b ≠ m → a ≠ b → F.Adj (x a) (x b)) := by
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp many
    exact RepeatSix.repeated F A tri apart hall m x single T three i j ne
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have matching (T U : Finset (Fin 7)) (ht : T.card = 3) (hu : U.card = 3)
      (ct : mult T = 2) (cu : mult U = 2) (ne : T ≠ U) :=
    RepeatMatch.disjoint_of_counts F A apart hall m x single T U ht hu
      (repeated T ht ct.ge).1 (repeated U hu cu.ge).1 ct cu ne
  have twice := fun T (ht : Finset.card T = 3) (ct : mult T = 2) a (ha : a ∈ T) (am : a ≠ m) =>
    RepeatDegree.degree_of_counts F A tri apart hall cols T ht ct a ha (x a) (single a am)
  obtain ⟨w,d⟩ := SixSingles.counts m miss sz (cols m) t
  let q := (univ.filter (fun i => (A i).card = 2 ∧ m ∈ A i)).card
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q by omega) with e|e|e|e
  · exact h0 F A m x tri noSeven sz apart cols hall deg cover miss single once bound edges
      missingStar unique repeated matching twice s p w d e
  · exact h1 F A m x tri noSeven sz apart cols hall deg cover miss single once bound edges
      missingStar unique repeated matching twice s p w d e
  · exact h2 F A m x tri noSeven sz apart cols hall deg cover miss single once bound edges
      missingStar unique repeated matching twice s p w d e
  · exact h3 F A m x tri noSeven sz apart cols hall deg cover miss single once bound edges
      missingStar unique repeated matching twice s p w d e

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1
