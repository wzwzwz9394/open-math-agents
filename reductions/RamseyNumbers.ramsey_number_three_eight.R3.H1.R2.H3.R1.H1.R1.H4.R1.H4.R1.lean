import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.SplitIfs

-- Credit: @lfzax
/- With seven singletons, all twenty supports are distinct. A repeated
triple would force a triangle on its three singleton vertices. The four
pairs force edges on the singletons and each triple contains at most
one pair. After deleting the seven singletons each label has exactly
five incidences. Split by how many labels the four pairs use. If they
use four, they form a cycle. Triples then meet this cycle in at most
two labels, with exactly two possible incidence distributions. -/
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (x : Fin 7 → Fin 20),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, F.degree i + (A i).card = 7) →
    Function.Injective A → (∀ a, A (x a) = {a}) →
    (∀ a b : Fin 7, a ≠ b → (∃ i, A i = {a,b}) → F.Adj (x a) (x b)) →
    (∀ z, (A z).card = 3 → (univ.filter (fun i => (A i).card = 2 ∧ A i ⊆ A z)).card ≤ 1) →
    let P := (univ.filter (fun i => (A i).card = 2)).image A
    let T := (univ.filter (fun i => (A i).card = 3)).image A
    P.card = 4 → T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun p => a ∈ p)).card = 5) →
    (P.biUnion (fun p => p)).card = 4 → let U := P.biUnion (fun p => p)
    let n := fun j : ℕ => (T.filter (fun t => (t ∩ U).card = j)).card
    ((∀ a ∈ U, (P.filter (fun p => a ∈ p)).card = 2) ∧
      (∀ t ∈ T, (t ∩ U).card ≤ 2) ∧
      ((n 0 = 0 ∧ n 1 = 6 ∧ n 2 = 3) ∨ (n 0 = 1 ∧ n 1 = 4 ∧ n 2 = 4))) →
    False

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (x : Fin 7 → Fin 20),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, F.degree i + (A i).card = 7) →
    Function.Injective A → (∀ a, A (x a) = {a}) →
    (∀ a b : Fin 7, a ≠ b → (∃ i, A i = {a,b}) → F.Adj (x a) (x b)) →
    (∀ z, (A z).card = 3 → (univ.filter (fun i => (A i).card = 2 ∧ A i ⊆ A z)).card ≤ 1) →
    let P := (univ.filter (fun i => (A i).card = 2)).image A
    let T := (univ.filter (fun i => (A i).card = 3)).image A
    P.card = 4 → T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun p => a ∈ p)).card = 5) →
    (P.biUnion (fun p => p)).card = 5 → False

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (x : Fin 7 → Fin 20),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, F.degree i + (A i).card = 7) →
    Function.Injective A → (∀ a, A (x a) = {a}) →
    (∀ a b : Fin 7, a ≠ b → (∃ i, A i = {a,b}) → F.Adj (x a) (x b)) →
    (∀ z, (A z).card = 3 → (univ.filter (fun i => (A i).card = 2 ∧ A i ⊆ A z)).card ≤ 1) →
    let P := (univ.filter (fun i => (A i).card = 2)).image A
    let T := (univ.filter (fun i => (A i).card = 3)).image A
    P.card = 4 → T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun p => a ∈ p)).card = 5) →
    (P.biUnion (fun p => p)).card = 6 → False

def H4 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (x : Fin 7 → Fin 20),
    F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card) →
    (∀ i, F.degree i + (A i).card = 7) →
    Function.Injective A → (∀ a, A (x a) = {a}) →
    (∀ a b : Fin 7, a ≠ b → (∃ i, A i = {a,b}) → F.Adj (x a) (x b)) →
    (∀ z, (A z).card = 3 → (univ.filter (fun i => (A i).card = 2 ∧ A i ⊆ A z)).card ≤ 1) →
    let P := (univ.filter (fun i => (A i).card = 2)).image A
    let T := (univ.filter (fun i => (A i).card = 3)).image A
    P.card = 4 → T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun p => a ∈ p)).card = 5) →
    (P.biUnion (fun p => p)).card = 7 → False

namespace SevenSimple

variable {F : SimpleGraph (Fin 20)} {A : Fin 20 → Finset (Fin 7)}

/-- The multiplicity bound makes the seven singleton supports disjoint. -/
theorem seven_singles
    (copies : ∀ q : Finset (Fin 7), q.Nonempty → (univ.filter (fun i => A i = q)).card ≤ q.card)
    (seven : (univ.filter (fun i => (A i).card = 1)).card = 7) :
    ∃ x : Fin 7 → Fin 20, ∀ a, A (x a) = {a} := by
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
  have all : S.biUnion A = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    change S.card = 7 at seven
    rw [card_biUnion dis, sum_const_nat (fun i hi => one hi), Nat.mul_one,
      seven, card_univ, Fintype.card_fin]
  have hit (a : Fin 7) : ∃ i, A i = {a} := by
    have h : a ∈ S.biUnion A := by rw [all]; exact mem_univ _
    obtain ⟨i,hi,ai⟩ := mem_biUnion.mp h
    exact ⟨i,single hi ai⟩
  exact ⟨fun a => Classical.choose (hit a), fun a => Classical.choose_spec (hit a)⟩

/-- Two copies of a triple would force a triangle on its three singleton
vertices. A missing edge gives an independent set with only three labels. -/
theorem simple_triples (tri : F.CliqueFree 3)
    (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (hall : ∀ S : Finset (Fin 20), Fᶜ.IsClique S → S.card ≤ (S.biUnion A).card)
    (x : Fin 7 → Fin 20) (hx : ∀ a, A (x a) = {a})
    (p : Finset (Fin 7)) (hp : p.card = 3) :
    (univ.filter (fun i => A i = p)).card ≤ 1 := by
  let C := univ.filter fun i => A i = p
  have inj : Function.Injective x := by
    intro a b h
    have t : a ∈ A (x b) := by rw [← h, hx]; exact mem_singleton_self _
    rwa [hx, mem_singleton] at t
  have single {i} (hi : i ∈ p.image x) : A i ⊆ p ∧ (A i).card = 1 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    rw [hx]
    exact ⟨singleton_subset_iff.mpr ha, card_singleton _⟩
  have out {i} (hi : i ∈ p.image x) : i ∉ C := by
    intro h
    have t := (single hi).2
    rw [(mem_filter.mp h).2, hp] at t
    contradiction
  change C.card ≤ 1
  by_contra many
  apply tri (p.image x)
  refine ⟨?_, by rw [card_image_of_injective _ inj, hp]⟩
  intro i hi j hj ne
  by_contra miss
  let T := insert i (insert j C)
  have sub {k} (hk : k ∈ T) : A k ⊆ p ∧ 1 ≤ (A k).card := by
    rcases mem_insert.mp hk with rfl | hk
    · exact ⟨(single hi).1,(single hi).2.ge⟩
    rcases mem_insert.mp hk with rfl | hk
    · exact ⟨(single hj).1,(single hj).2.ge⟩
    rw [(mem_filter.mp hk).2, hp]
    exact ⟨Subset.rfl, by decide⟩
  have endpoint {k l} (hk : k ∈ T) (hl : l ∈ T) (e : F.Adj k l) : k = i ∨ k = j := by
    rcases mem_insert.mp hk with h | hk
    · exact .inl h
    rcases mem_insert.mp hk with h | hk
    · exact .inr h
    have d := apart _ _ e
    rw [(mem_filter.mp hk).2] at d
    obtain ⟨a,al⟩ := card_pos.mp (sub hl).2
    exact (disjoint_left.mp d ((sub hl).1 al) al).elim
  have free : Fᶜ.IsClique T := by
    intro k hk l hl diff
    refine ⟨diff,fun e => ?_⟩
    rcases endpoint hk hl e with rfl | rfl <;> rcases endpoint hl hk e.symm with rfl | rfl
    · exact diff rfl
    · exact miss e
    · exact miss e.symm
    · exact diff rfl
  have incl : T.biUnion A ⊆ p := by
    intro a ha
    obtain ⟨k,hk,ak⟩ := mem_biUnion.mp ha
    exact (sub hk).1 ak
  have bound := (hall T free).trans (card_le_card incl)
  have fresh : i ∉ insert j C := fun h => (mem_insert.mp h).elim ne (out hi)
  unfold T at bound
  rw [card_insert_of_notMem fresh, card_insert_of_notMem (out hj), hp] at bound
  omega

end SevenSimple

namespace SevenPairs

variable {F : SimpleGraph (Fin 20)} {A : Fin 20 → Finset (Fin 7)}

theorem forced_stars
    (tight : ∀ (u : Fin 20) (a : Fin 7), A u = {a} →
      let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
      let L := J.biUnion A
      L.card = J.card ∧ J.card ≤ 5 ∧ (univ.filter (fun z => A z ⊆ L)).card < 2 * J.card ∧
      ∀ z, z ∉ J → A z ⊆ L → F.Adj z u) : (∀ (u : Fin 20) (a : Fin 7), A u = {a} →
    let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
    ∀ z, z ∉ J → A z ⊆ J.biUnion A → F.Adj z u) :=
  fun u a h => (tight u a h).2.2.2

/-- A pair through a puts the singleton b inside the star of a. -/
theorem pair_edge (x : Fin 7 → Fin 20) (single : ∀ a, A (x a) = {a})
    (forced : (∀ (u : Fin 20) (a : Fin 7), A u = {a} →
    let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
    ∀ z, z ∉ J → A z ⊆ J.biUnion A → F.Adj z u)) {a b : Fin 7} (ne : a ≠ b)
    {i : Fin 20} (pair : A i = {a,b}) : F.Adj (x a) (x b) := by
  let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
  have ij : i ∈ J := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [pair]
    exact ⟨mem_insert_self _ _,card_le_two⟩
  have out : x b ∉ J := by
    intro h
    have ab := (mem_filter.mp h).2.1
    rw [single b] at ab
    exact ne (mem_singleton.mp ab)
  have sub : A (x b) ⊆ J.biUnion A := by
    rw [single b]
    refine singleton_subset_iff.mpr (mem_biUnion.mpr ⟨i,ij,?_⟩)
    simp [pair]
  exact (forced (x a) a (single a) (x b) out sub).symm

/-- Two different pairs inside one triple meet in a label a and cover
the triple. Its vertex would have to be adjacent to the singleton a
despite sharing that label. -/
theorem triple_pair_unique (x : Fin 7 → Fin 20) (single : ∀ a, A (x a) = {a})
    (forced : (∀ (u : Fin 20) (a : Fin 7), A u = {a} →
    let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
    ∀ z, z ∉ J → A z ⊆ J.biUnion A → F.Adj z u)) (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    {z i j : Fin 20} (hz : (A z).card = 3)
    (hi : (A i).card = 2) (hj : (A j).card = 2)
    (si : A i ⊆ A z) (sj : A j ⊆ A z) : A i = A j := by
  by_contra ne
  have cover : A i ∪ A j = A z := by
    apply eq_of_subset_of_card_le (union_subset si sj)
    by_contra small
    have li : A i = A i ∪ A j := eq_of_subset_of_card_le subset_union_left (by omega)
    have lj : A j = A i ∪ A j := eq_of_subset_of_card_le subset_union_right (by omega)
    exact ne (li.trans lj.symm)
  have meet : ¬ Disjoint (A i) (A j) := by
    intro d
    have count := card_union_of_disjoint d
    rw [cover,hz,hi,hj] at count
    omega
  obtain ⟨a,ai,aj⟩ := not_disjoint_iff.mp meet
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
  have adj := forced (x a) a (single a) z out sub
  exact disjoint_left.mp (apart _ _ adj) (si ai) (by rw [single a]; exact mem_singleton_self _)

/-- For the seven-singleton case the pair supports also have multiplicity
at most one, so the same bound holds for the number of vertices. -/
theorem triple_pair_count (x : Fin 7 → Fin 20) (single : ∀ a, A (x a) = {a})
    (forced : (∀ (u : Fin 20) (a : Fin 7), A u = {a} →
    let J := univ.filter (fun i => a ∈ A i ∧ (A i).card ≤ 2)
    ∀ z, z ∉ J → A z ⊆ J.biUnion A → F.Adj z u)) (apart : ∀ i j, F.Adj i j → Disjoint (A i) (A j))
    (once : ∀ p : Finset (Fin 7), p.card = 2 → (univ.filter (fun i => A i = p)).card ≤ 1)
    (z : Fin 20) (hz : (A z).card = 3) :
    (univ.filter (fun i => (A i).card = 2 ∧ A i ⊆ A z)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨pi,si⟩ := (mem_filter.mp hi).2
  obtain ⟨pj,sj⟩ := (mem_filter.mp hj).2
  have eq := triple_pair_unique x single forced apart hz pi pj si sj
  exact card_le_one.mp (once (A i) pi) i (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    j (mem_filter.mpr ⟨mem_univ _,eq.symm⟩)

end SevenPairs

namespace SevenBalance

variable {A : Fin 20 → Finset (Fin 7)}

/-- All three possible support sizes have multiplicity at most one. -/
theorem seven_injective
    (sz : ∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3)
    (copies : ∀ q : Finset (Fin 7), q.Nonempty → (univ.filter (fun i => A i = q)).card ≤ q.card)
    (once : ∀ q : Finset (Fin 7), q.card = 2 → (univ.filter (fun i => A i = q)).card ≤ 1)
    (simple : ∀ q : Finset (Fin 7), q.card = 3 → (univ.filter (fun i => A i = q)).card ≤ 1) :
    Function.Injective A := by
  intro i j eq
  have size := sz i
  have bound : (univ.filter (fun k => A k = A i)).card ≤ 1 := by
    rcases (show (A i).card = 1 ∨ (A i).card = 2 ∨ (A i).card = 3 by omega) with h|h|h
    · exact (copies _ (card_pos.mp size.1)).trans h.le
    · exact once _ h
    · exact simple _ h
  exact card_le_one.mp bound i (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    j (mem_filter.mpr ⟨mem_univ _,eq.symm⟩)

/-- Images count vertices because the supports are distinct. Removing the
unique singleton in a column leaves precisely its pairs and triples. -/
theorem seven_balance (inj : Function.Injective A)
    (cols : ∀ a, (univ.filter (fun i => a ∈ A i)).card = 6)
    (single : ∀ a : Fin 7, ∃ i, A i = {a})
    (sz : ∀ i, 1 ≤ (A i).card ∧ (A i).card ≤ 3)
    (m2 : (univ.filter (fun i => (A i).card = 2)).card = 4)
    (m3 : (univ.filter (fun i => (A i).card = 3)).card = 9) :
    let P := (univ.filter (fun i => (A i).card = 2)).image A
    let T := (univ.filter (fun i => (A i).card = 3)).image A
    P.card = 4 ∧ T.card = 9 ∧ ∀ a : Fin 7,
      (P.filter (fun p => a ∈ p)).card + (T.filter (fun p => a ∈ p)).card = 5 := by
  intro P T
  refine ⟨(card_image_of_injective _ inj).trans m2, (card_image_of_injective _ inj).trans m3, ?_⟩
  intro a
  obtain ⟨u,hu⟩ := single a
  let C := univ.filter fun i => a ∈ A i
  let X := univ.filter fun i => (A i).card = 2 ∧ a ∈ A i
  let Y := univ.filter fun i => (A i).card = 3 ∧ a ∈ A i
  have size : C.card = 6 := cols a
  have hit : u ∈ C := mem_filter.mpr ⟨mem_univ _,by rw [hu]; exact mem_singleton_self _⟩
  have dis : Disjoint X Y := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have two := (mem_filter.mp hi).2.1
    have three := (mem_filter.mp hj).2.1
    omega
  have partition : X ∪ Y = C.erase u := by
    ext i
    simp only [X,Y,C,mem_union,mem_filter,mem_univ,true_and,mem_erase]
    constructor
    · intro h
      refine ⟨?_,h.elim And.right And.right⟩
      intro e
      rw [e,hu,card_singleton] at h
      rcases h with h|h <;> omega
    · rintro ⟨ne,ai⟩
      have notOne : (A i).card ≠ 1 := by
        intro one
        apply ne
        apply inj
        rw [hu]
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr ai)
          (by rw [one,card_singleton])).symm
      have bound := sz i
      rcases (show (A i).card = 2 ∨ (A i).card = 3 by omega) with h|h
      · exact .inl ⟨h,ai⟩
      · exact .inr ⟨h,ai⟩
  simp only [P,T,filter_image,card_image_of_injective _ inj,filter_filter]
  change X.card + Y.card = 5
  rw [← card_union_of_disjoint dis,partition,card_erase_of_mem hit,size]

end SevenBalance

namespace Cycle


/-- Four distinct pairs on four labels with no triangle give degree two
at each label. A degree-three star would leave no place for the fourth pair. -/
theorem cycle_four (U : Finset (Fin 7)) (P : Finset (Finset (Fin 7)))
    (four : U.card = 4) (count : P.card = 4)
    (size : ∀ p ∈ P, p.card = 2) (inside : ∀ p ∈ P, p ⊆ U)
    (tri : ∀ a b c : Fin 7, a ≠ b → b ≠ c → a ≠ c →
      {a,b} ∈ P → {b,c} ∈ P → {a,c} ∈ P → False) :
    ∀ a ∈ U, (P.filter (fun p => a ∈ p)).card = 2 := by
  have upper (a : Fin 7) (ha : a ∈ U) : (P.filter (fun p => a ∈ p)).card ≤ 2 := by
    let S := P.filter fun p => a ∈ p
    let B := (U.erase a).image fun b => ({a,b} : Finset (Fin 7))
    have sub : S ⊆ B := by
      intro p h
      obtain ⟨hp,ap⟩ := mem_filter.mp h
      have one : (p.erase a).card = 1 := by rw [card_erase_of_mem ap,size p hp]
      obtain ⟨b,eq⟩ := card_eq_one.mp one
      have bh : b ∈ p.erase a := by rw [eq]; exact mem_singleton_self _
      obtain ⟨ne,bp⟩ := mem_erase.mp bh
      refine mem_image.mpr ⟨b,mem_erase.mpr ⟨ne,inside p hp bp⟩,?_⟩
      rw [← eq,insert_erase ap]
    have atMost : B.card ≤ 3 := by
      calc
        _ ≤ (U.erase a).card := card_image_le
        _ = 3 := by rw [card_erase_of_mem ha,four]
    change S.card ≤ 2
    by_contra bad
    have full : S = B := eq_of_subset_of_card_le sub (by omega)
    have all : P ⊆ S := by
      intro p hp
      refine mem_filter.mpr ⟨hp,?_⟩
      by_contra miss
      have through (y : Fin 7) (hy : y ∈ p) : {a,y} ∈ P := by
        have ne : y ≠ a := fun e => miss (e ▸ hy)
        have hit : ({a,y} : Finset (Fin 7)) ∈ S := by
          rw [full]
          exact mem_image.mpr ⟨y,mem_erase.mpr ⟨ne,inside p hp hy⟩,rfl⟩
        exact (mem_filter.mp hit).1
      obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp (size p hp)
      have bp : b ∈ p := by simp [eq]
      have cp : c ∈ p := by simp [eq]
      exact tri a b c (fun e => miss (e.symm ▸ bp)) bc (fun e => miss (e.symm ▸ cp))
        (through b bp) (eq ▸ hp) (through c cp)
    have tooMany := card_le_card (all.trans sub)
    omega
  have total : (∑ a ∈ U, (P.filter (fun p => a ∈ p)).card) = 8 := by
    calc
      _ = ∑ a ∈ U, ∑ p ∈ P, if a ∈ p then (1 : ℕ) else 0 := by
        simp only [sum_boole,Nat.cast_id]
      _ = ∑ _p ∈ P, (2 : ℕ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro p hp
        have seen : U.filter (fun a => a ∈ p) = p := by
          ext a
          exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨inside p hp h,h⟩⟩
        simp only [sum_boole,Nat.cast_id,seen,size p hp]
      _ = 8 := by rw [sum_const,count]; decide
  intro a ha
  have rest : (∑ b ∈ U.erase a, (P.filter (fun p => b ∈ p)).card) ≤ 6 := by
    calc
      _ ≤ ∑ _b ∈ U.erase a, (2 : ℕ) := sum_le_sum fun b hb => upper b (mem_erase.mp hb).2
      _ = 6 := by rw [sum_const,card_erase_of_mem ha,four]; decide
  rw [← add_sum_erase U (fun b => (P.filter (fun p => b ∈ p)).card) ha] at total
  have := upper a ha
  omega



/-- The three labels outside a four-set are the only possible disjoint triple. -/
theorem triple_disjoint_complement {U t : Finset (Fin 7)}
    (hU : U.card = 4) (ht : t.card = 3) (hz : (t ∩ U).card = 0) :
    t = univ \ U := by
  apply eq_of_subset_of_card_le
  · intro a ha
    refine mem_sdiff.mpr ⟨mem_univ _, fun hu => ?_⟩
    have hm : a ∈ t ∩ U := mem_inter.mpr ⟨ha, hu⟩
    rw [card_eq_zero.mp hz] at hm
    exact notMem_empty _ hm
  · simp [card_sdiff_of_subset (subset_univ U), hU, ht]

/-- Count nine distinct triples by how often they hit U. Each of the four
labels occurs three times, giving twelve incidences in total. -/
theorem triple_counts (U : Finset (Fin 7)) (T : Finset (Finset (Fin 7)))
    (hU : U.card = 4) (hT : T.card = 9) (size : ∀ t ∈ T, t.card = 3)
    (cols : ∀ a ∈ U, (T.filter (fun t => a ∈ t)).card = 3)
    (bound : ∀ t ∈ T, (t ∩ U).card ≤ 2) :
    let n := fun k : ℕ => (T.filter (fun t => (t ∩ U).card = k)).card
    (n 0 = 0 ∧ n 1 = 6 ∧ n 2 = 3) ∨ (n 0 = 1 ∧ n 1 = 4 ∧ n 2 = 4) := by
  intro n
  have few : n 0 ≤ 1 := by
    apply card_le_one.mpr
    intro t ht u hu
    obtain ⟨mt, zt⟩ := mem_filter.mp ht
    obtain ⟨mu, zu⟩ := mem_filter.mp hu
    exact (triple_disjoint_complement hU (size t mt) zt).trans
      (triple_disjoint_complement hU (size u mu) zu).symm
  have weight : (∑ t ∈ T, (t ∩ U).card) = 12 := by
    calc
      _ = ∑ t ∈ T, ∑ a ∈ U, if a ∈ t then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro t _
        simpa only [sum_boole, Nat.cast_id, filter_mem_eq_inter] using
          congrArg Finset.card (Finset.inter_comm t U)
      _ = ∑ a ∈ U, ∑ t ∈ T, if a ∈ t then (1 : ℕ) else 0 := sum_comm
      _ = ∑ _a ∈ U, (3 : ℕ) := by
        apply sum_congr rfl
        intro a ha
        simp only [sum_boole, Nat.cast_id, cols a ha]
      _ = 12 := by rw [sum_const,hU]; decide
  have total : (∑ _t ∈ T, (1 : ℕ)) = ∑ t ∈ T,
      ((if (t ∩ U).card = 0 then 1 else 0) + (if (t ∩ U).card = 1 then 1 else 0)
        + (if (t ∩ U).card = 2 then 1 else 0)) := by
    apply sum_congr rfl
    intro t ht
    have := bound t ht
    split_ifs <;> omega
  have diff : (∑ t ∈ T, ((t ∩ U).card + if (t ∩ U).card = 0 then 1 else 0)) =
      ∑ t ∈ T, ((1 : ℕ) + if (t ∩ U).card = 2 then 1 else 0) := by
    apply sum_congr rfl
    intro t ht
    have := bound t ht
    split_ifs <;> omega
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, sum_const, hT,
    show (9 : ℕ) • (1 : ℕ) = 9 by decide, weight] at total diff
  change 9 = n 0 + n 1 + n 2 at total
  change 12 + n 0 = 9 + n 2 at diff
  omega



theorem outside_four (U : Finset (Fin 7)) (P : Finset (Finset (Fin 7)))
    (four : U.card = 4) (count : P.card = 4)
    (inside : ∀ p ∈ P, p ⊆ U)
    (deg : ∀ a ∈ U, (P.filter (fun p => a ∈ p)).card = 2)
    (t : Finset (Fin 7)) (size : t.card = 3)
    (few : (P.filter (fun p => p ⊆ t)).card ≤ 1) : (t ∩ U).card ≤ 2 := by
  by_contra! large
  have sub : t ⊆ U := by
    have eq : t ∩ U = t := eq_of_subset_of_card_le inter_subset_left (show t.card ≤ (t ∩ U).card by omega)
    have h : t ∩ U ⊆ U := inter_subset_right
    rwa [eq] at h
  have left : (U \ t).card = 1 := by rw [card_sdiff_of_subset sub,four,size]
  obtain ⟨a,eq⟩ := card_eq_one.mp left
  have ha : a ∈ U \ t := eq.symm ▸ mem_singleton_self a
  have avoid : P.filter (fun p => a ∉ p) ⊆ P.filter (fun p => p ⊆ t) := by
    intro p hp
    obtain ⟨inP,miss⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨inP,?_⟩
    intro b hb
    by_contra no
    have out := mem_sdiff.mpr ⟨inside p inP hb,no⟩
    rw [eq,mem_singleton] at out
    exact miss (out ▸ hb)
  have total := card_filter_add_card_filter_not (s := P) (fun p => a ∈ p)
  rw [count,deg a (mem_sdiff.mp ha).1] at total
  have := (card_le_card avoid).trans few
  omega



theorem profile (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)) (x : Fin 7 → Fin 20)
    (tri : F.CliqueFree 3)
    (edges : ∀ a b : Fin 7, a ≠ b → (∃ i, A i = {a,b}) → F.Adj (x a) (x b))
    (few : ∀ z, (A z).card = 3 → (univ.filter (fun i => (A i).card = 2 ∧ A i ⊆ A z)).card ≤ 1) :
    let P := (univ.filter (fun i => (A i).card = 2)).image A
    let T := (univ.filter (fun i => (A i).card = 3)).image A
    let U := P.biUnion (fun p => p)
    P.card = 4 → T.card = 9 →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun p => a ∈ p)).card = 5) →
    U.card = 4 →
    let n := fun k : ℕ => (T.filter (fun t => (t ∩ U).card = k)).card
    (∀ a ∈ U, (P.filter (fun p => a ∈ p)).card = 2) ∧
    (∀ t ∈ T, (t ∩ U).card ≤ 2) ∧
    ((n 0 = 0 ∧ n 1 = 6 ∧ n 2 = 3) ∨ (n 0 = 1 ∧ n 1 = 4 ∧ n 2 = 4)) := by
  intro P T U four nine balance span n
  have inside (p) (hp : p ∈ P) : p ⊆ U := fun _ ha => mem_biUnion.mpr ⟨p,hp,ha⟩
  have size (p) (hp : p ∈ P) : p.card = 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hi).2
  have forced (a b : Fin 7) (ne : a ≠ b) (hab : ({a,b} : Finset (Fin 7)) ∈ P) :
      F.Adj (x a) (x b) := by
    obtain ⟨i,_,hit⟩ := mem_image.mp hab
    exact edges a b ne ⟨i,hit⟩
  have deg := cycle_four U P span four size inside (by
    intro a b c ab bc ac pab pbc pac
    exact tri {x a,x b,x c} (is3Clique_triple_iff.mpr
      ⟨forced a b ab pab,forced a c ac pac,forced b c bc pbc⟩))
  have triples (t) (ht : t ∈ T) : t.card = 3 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hi).2
  have bound (t) (ht : t ∈ T) : (t ∩ U).card ≤ 2 := by
    apply outside_four U P span four inside deg t (triples t ht)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    have lim := few z (mem_filter.mp hz).2
    change (((univ.filter (fun i => (A i).card = 2)).image A).filter (fun p => p ⊆ A z)).card ≤ 1
    rw [filter_image,filter_filter]
    exact card_image_le.trans lim
  have cols (a) (ha : a ∈ U) : (T.filter (fun t => a ∈ t)).card = 3 := by
    have h := balance a
    rw [deg a ha] at h
    omega
  exact ⟨deg,bound,triple_counts U T span nine triples cols bound⟩

end Cycle

theorem pair_span (P : Finset (Finset (Fin 7))) (four : P.card = 4)
    (pairs : ∀ p ∈ P, p.card = 2) :
    4 ≤ (P.biUnion (fun p => p)).card ∧ (P.biUnion (fun p => p)).card ≤ 7 := by
  let U := P.biUnion (fun p => p)
  have sub : P ⊆ U.powersetCard 2 := by
    intro p hp
    exact mem_powersetCard.mpr ⟨fun a ha => mem_biUnion.mpr ⟨p,hp,ha⟩,pairs p hp⟩
  have lo := card_le_card sub
  rw [four,card_powersetCard] at lo
  refine ⟨?_,card_le_univ U⟩
  by_contra! small
  have le : U.card ≤ 3 := Nat.le_of_lt_succ small
  have : 4 ≤ Nat.choose 3 2 := lo.trans (Nat.choose_le_choose 2 le)
  exact (by decide : ¬ 4 ≤ Nat.choose 3 2) this

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1.H4 := by
  intro h4 h5 h6 h7 F A tri noSeven sz apart cols hall degree _cover copies tight once m s p t
  obtain ⟨x,hx⟩ := SevenSimple.seven_singles copies s
  have simple := SevenSimple.simple_triples tri apart hall x hx
  have inj := SevenBalance.seven_injective sz copies once simple
  obtain ⟨four,nine,balance⟩ := SevenBalance.seven_balance inj cols (fun a => ⟨x a,hx a⟩) sz p t
  have forced := SevenPairs.forced_stars tight
  have edges : ∀ a b : Fin 7, a ≠ b → (∃ i, A i = {a,b}) → F.Adj (x a) (x b) := by
    rintro a b ne ⟨i,hi⟩
    exact SevenPairs.pair_edge x hx forced ne hi
  have few := SevenPairs.triple_pair_count x hx forced apart once
  let P := (univ.filter (fun i => (A i).card = 2)).image A
  have pair : ∀ q ∈ P, q.card = 2 := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp hi).2
  have span := pair_span P four pair
  rcases (show (P.biUnion (fun q => q)).card = 4 ∨ (P.biUnion (fun q => q)).card = 5 ∨
      (P.biUnion (fun q => q)).card = 6 ∨ (P.biUnion (fun q => q)).card = 7 by omega) with e|e|e|e
  · exact h4 F A x tri noSeven sz apart hall degree inj hx edges few four nine balance e
      (Cycle.profile F A x tri edges few four nine balance e)
  · exact h5 F A x tri noSeven sz apart hall degree inj hx edges few four nine balance e
  · exact h6 F A x tri noSeven sz apart hall degree inj hx edges few four nine balance e
  · exact h7 F A x tri noSeven sz apart hall degree inj hx edges few four nine balance e

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1
