import OMAStatements.S_independent_transversals_count_at_twice_maximum_degree
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Order.Preorder.Finite

-- Reduction independent-transversals-count-at-twice-maximum-degree.R2
-- Credit: @abishekraom
-- Counting form of arXiv:2611.21966, Conjecture 4.
-- Compare R1 (PR 330665) for the observation that within-part edges do not matter.
-- Here we maximize the cross-part graph and localize every degree deficit.

namespace OMA.R_independent_transversals_count_at_twice_maximum_degree_R2

open Finset
open OMA.S_independent_transversals_count_at_twice_maximum_degree

/-- Regular graphs with only cross-part edges. -/
def H1 : Prop :=
  ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d →
    ∀ G : SimpleGraph (Fin n × Fin (2 * d)),
      (∀ u v, G.Adj u v → u.1 ≠ v.1) →
      (∀ v, degree G v = d) →
      2 * d ^ n ≤ transversalCount n d G

/-- All deficits are in a single part and at least one is positive. -/
def H2 : Prop :=
  ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d →
    ∀ G : SimpleGraph (Fin n × Fin (2 * d)),
      (∀ u v, G.Adj u v → u.1 ≠ v.1) →
      (∀ v, degree G v ≤ d) →
      ∀ a, degree G a < d →
      (∀ v, v.1 ≠ a.1 → degree G v = d) →
      2 * d ^ n ≤ transversalCount n d G

/-- Deficits in multiple parts induce a complete multipartite graph
on at most 2d - 2 vertices. The cardinal bound is written without subtraction. -/
def H3 : Prop :=
  open Classical in
  ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d →
    ∀ G : SimpleGraph (Fin n × Fin (2 * d)),
      (∀ u v, G.Adj u v → u.1 ≠ v.1) →
      (∀ v, degree G v ≤ d) →
      (∃ a b, degree G a < d ∧ degree G b < d ∧ a.1 ≠ b.1) →
      (∀ u v, degree G u < d → degree G v < d → u.1 ≠ v.1 → G.Adj u v) →
      (univ.filter (fun v => degree G v < d)).card + 2 ≤ 2 * d →
      2 * d ^ n ≤ transversalCount n d G

section Helpers

/-- Adding the edge ab increases each endpoint degree by at most one
and leaves all other neighbor sets unchanged. -/
private lemma edge_cap {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (cap : ∀ v, degree G v ≤ d) {a b : V} (ne : a ≠ b)
    (ha : degree G a < d) (hb : degree G b < d) :
    ∀ v, degree (G ⊔ SimpleGraph.edge a b) v ≤ d := by
  classical
  intro v
  unfold degree at *
  by_cases va : v = a
  · subst v
    refine le_trans (card_le_card ?_) ((card_insert_le b (univ.filter (G.Adj a))).trans ha)
    intro w hw
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.sup_adj] at hw
    rcases hw with h | h
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩)
    rcases ((SimpleGraph.edge_adj _ _ _ _).mp h).1 with ⟨_, h⟩ | ⟨h, _⟩
    · exact mem_insert.mpr (Or.inl h)
    · exact (ne h).elim
  by_cases vb : v = b
  · subst v
    refine le_trans (card_le_card ?_) ((card_insert_le a (univ.filter (G.Adj b))).trans hb)
    intro w hw
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.sup_adj] at hw
    rcases hw with h | h
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩)
    rcases ((SimpleGraph.edge_adj _ _ _ _).mp h).1 with ⟨h, _⟩ | ⟨_, h⟩
    · exact (va h).elim
    · exact mem_insert.mpr (Or.inl h)
  refine le_trans (card_le_card ?_) (cap v)
  intro w hw
  simp only [mem_filter, mem_univ, true_and, SimpleGraph.sup_adj] at hw
  rcases hw with h | h
  · exact mem_filter.mpr ⟨mem_univ _, h⟩
  rcases ((SimpleGraph.edge_adj _ _ _ _).mp h).1 with ⟨h, _⟩ | ⟨h, _⟩
  · exact (va h).elim
  · exact (vb h).elim

/-- At two deficient vertices in distinct rows, their open neighborhoods
cover all deficient vertices, even those in either endpoint's row. -/
private lemma small_support {n d : ℕ} {G : SimpleGraph (Fin n × Fin (2 * d))}
    (sat : ∀ u v, degree G u < d → degree G v < d → u.1 ≠ v.1 → G.Adj u v)
    {a b} (ha : degree G a < d) (hb : degree G b < d) (hab : a.1 ≠ b.1) :
    (univ.filter (fun v => degree G v < d)).card + 2 ≤ 2 * d := by
  classical
  have cover : (univ.filter (fun v => degree G v < d)) ⊆
      (univ.filter (G.Adj a)) ∪ (univ.filter (G.Adj b)) := by
    intro v hv
    have h := (mem_filter.mp hv).2
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases av : a.1 = v.1
    · exact Or.inr (sat b v hb h (fun bv => hab (av.trans bv.symm)))
    · exact Or.inl (sat a v ha h av)
  have count : (univ.filter (fun v => degree G v < d)).card ≤ degree G a + degree G b :=
    (card_le_card cover).trans (card_union_le _ _)
  omega

/-- Choose a maximal cross-part extension of the cross-part edges of G.
The count comparison uses only distinct rows, so G need not be partite. -/
private lemma saturate {n d : ℕ} (G : SimpleGraph (Fin n × Fin (2 * d)))
    (cap : ∀ v, degree G v ≤ d) :
    ∃ F : SimpleGraph (Fin n × Fin (2 * d)),
      (∀ u v, F.Adj u v → u.1 ≠ v.1) ∧
      (∀ v, degree F v ≤ d) ∧
      (∀ u v, degree F u < d → degree F v < d → u.1 ≠ v.1 → F.Adj u v) ∧
      transversalCount n d F ≤ transversalCount n d G := by
  classical
  let C : SimpleGraph (Fin n × Fin (2 * d)) :=
    { Adj := fun u v => G.Adj u v ∧ u.1 ≠ v.1
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2 rfl⟩ }
  let S : Set (SimpleGraph (Fin n × Fin (2 * d))) :=
    {F | C ≤ F ∧ (∀ u v, F.Adj u v → u.1 ≠ v.1) ∧ ∀ v, degree F v ≤ d}
  have start : C ∈ S := by
    refine ⟨le_rfl, fun _ _ h => h.2, fun v => le_trans ?_ (cap v)⟩
    unfold degree
    apply card_le_card
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    exact mem_filter.mpr ⟨mem_univ _, hw.1⟩
  obtain ⟨F, ⟨extC, cross, bound⟩, maximal⟩ :=
    (Set.toFinite S).exists_maximal ⟨C, start⟩
  refine ⟨F, cross, bound, ?_, ?_⟩
  · intro a b ha hb hab
    have ne : a ≠ b := fun h => hab (congrArg Prod.fst h)
    have good : F ⊔ SimpleGraph.edge a b ∈ S := by
      refine ⟨extC.trans le_sup_left, ?_, edge_cap bound ne ha hb⟩
      intro u v huv
      rcases (SimpleGraph.sup_adj _ _ _ _).mp huv with h | h
      · exact cross u v h
      rcases ((SimpleGraph.edge_adj _ _ _ _).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
    have back : F ⊔ SimpleGraph.edge a b ≤ F := maximal good le_sup_left
    exact back ((SimpleGraph.sup_adj _ _ _ _).mpr
      (Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, ne⟩)))
  · unfold transversalCount
    apply card_le_card
    intro f hf
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro i j hij hg
    exact (mem_filter.mp hf).2 i j hij (extC ⟨hg, hij⟩)

end Helpers

theorem main : H1 → H2 → H3 → type_of% @OMA.S_independent_transversals_count_at_twice_maximum_degree.main := by
  intro regular one many n d hn hd G cap _attained
  obtain ⟨F, cross, bound, sat, count⟩ := saturate G cap
  refine le_trans ?_ count
  by_cases low : ∃ a, degree F a < d
  · obtain ⟨a, ha⟩ := low
    by_cases other : ∃ b, degree F b < d ∧ a.1 ≠ b.1
    · obtain ⟨b, hb, hab⟩ := other
      exact many n d hn hd F cross bound ⟨a, b, ha, hb, hab⟩ sat (small_support sat ha hb hab)
    · refine one n d hn hd F cross bound a ha ?_
      intro v hv
      exact le_antisymm (bound v) (le_of_not_gt fun h => other ⟨v, h, hv.symm⟩)
  · exact regular n d hn hd F cross
      (fun v => le_antisymm (bound v) (le_of_not_gt fun h => low ⟨v, h⟩))

end OMA.R_independent_transversals_count_at_twice_maximum_degree_R2
