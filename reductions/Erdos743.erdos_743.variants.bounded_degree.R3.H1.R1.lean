import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R3

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R3_H1_R1

open Finset SimpleGraph
open scoped Classical

/-! Split at m = ⌊√n⌋. The first stage uses only a minimum degree argument.
The second stage is the dense host decomposition problem, with no information
about the shapes or even the existence of the first m trees. -/

private lemma diag {k : ℕ} (G : SimpleGraph (Fin k)) (x : Fin k) :
    G.deleteEdges {s(x,x)} = G := by
  ext a b
  rw [deleteEdges_adj]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  intro he
  rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h.ne rfl

/-- Greedy stage. After inserting i trees each vertex has lost at most i*d
neighbours. For fixed d and large n this leaves enough neighbours to embed
the next tree in parent-first order. Each insertion of order k uses k-1 edges. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 (Nat.sqrt n), (T k).IsTree ∧ (T k).maxDegree ≤ d) →
    ∃ (B : SimpleGraph (Fin n)) (f : (k : Set.Icc 2 n) → Fin k → Fin n),
      B.maxDegree ≤ d * Nat.sqrt n ∧ #B.edgeFinset = (Nat.sqrt n).choose 2 ∧
      (∀ k, k.val ≤ Nat.sqrt n → Function.Injective (f k) ∧
        ((T k).map (f k)).edgeSet ⊆ B.edgeSet) ∧
      (∀ k l : Set.Icc 2 n, k.val < l.val → l.val ≤ Nat.sqrt n →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet)

/-- Dense host stage. The complement of B has the exact edge budget
for the tail and every fixed-size set has n - O(√n) common neighbours.
This is the regime of the dense decomposition theorem discussed in R3. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ B : SimpleGraph (Fin n),
    B.maxDegree ≤ d * Nat.sqrt n → #B.edgeFinset = (Nat.sqrt n).choose 2 →
    ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, Nat.sqrt n < k → (T k).IsTree ∧ (T k).maxDegree ≤ d) →
    ∃ g : (k : Set.Icc 2 n) → Fin k → Fin n,
      (∀ k, Nat.sqrt n < k.val → Function.Injective (g k) ∧
        Disjoint B.edgeSet ((T k).map (g k)).edgeSet) ∧
      (∀ k l : Set.Icc 2 n, k.val < l.val → Nat.sqrt n < k.val →
        Disjoint ((T k).map (g k)).edgeSet ((T l).map (g l)).edgeSet)

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R3.H1 := by
  intro hs ht d
  obtain ⟨M, hM⟩ := hs d
  obtain ⟨N, hN⟩ := ht d
  refine ⟨max M N, ?_⟩
  intro n hn T hT
  obtain ⟨B, f, hd, hc, hf, hff⟩ := hM n (le_of_max_le_left hn) T
    (fun k hk => hT k ⟨hk.1, hk.2.trans (Nat.sqrt_le_self n)⟩)
  obtain ⟨g, hg, hgg⟩ := hN n (le_of_max_le_right hn) B hd hc T (fun k hk _ => hT k hk)
  let z : (k : Set.Icc 2 n) → Fin k := fun k => ⟨0, lt_of_lt_of_le (by decide : 0 < 2) k.property.1⟩
  let F : (k : Set.Icc 2 n) → Fin k → Fin n :=
    fun k => if k.val ≤ Nat.sqrt n then f k else g k
  refine ⟨∅, ∅, z, z, F, ?_, by simp, fun _ _ => rfl, ?_, by simp⟩
  · intro k
    unfold F
    split
    · exact (hf k ‹_›).1
    · exact (hg k (lt_of_not_ge ‹_›)).1
  · intro k l hkl
    rw [diag, diag]
    by_cases hl : l.val ≤ Nat.sqrt n
    · simpa only [F, if_pos hl, if_pos (hkl.le.trans hl)] using hff k l hkl hl
    by_cases hk : k.val ≤ Nat.sqrt n
    · simp only [F, if_pos hk, if_neg hl]
      exact (hg l (lt_of_not_ge hl)).2.mono_left (hf k hk).2
    · simpa only [F, if_neg hk, if_neg hl] using hgg k l hkl (lt_of_not_ge hk)

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R3_H1_R1
