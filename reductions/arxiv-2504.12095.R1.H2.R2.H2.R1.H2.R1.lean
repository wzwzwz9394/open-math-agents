import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1

-- Credit: @ArneDeutsch
/-!
# An eight-cycle and the subdivided utility graph

The intermediate subgraph has six branch vertices of one color. Its nine
remaining vertices subdivide the nine edges of the complete bipartite graph
on two parts of size three. Separate the existence of this subgraph from
the obstruction obtained by completing local matchings through it.

For context see Conjecture 1.1 at https://arxiv.org/abs/2504.12095.
-/
namespace OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1
open SimpleGraph OMA.S_arxiv_2504_12095

/-- Find a subdivided utility graph from the eight-cycle hypotheses. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 30 ≤ n → n % 4 = 2 →
    G.IsBipartite → (∀ v, (G.neighborSet v).ncard = 3) → TwoFactorHamiltonian G →
    (∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1) →
    (∀ S : Finset (Fin n), 3 ≤ S.card → S.card + 3 ≤ n →
      5 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) →
    (∀ S : Finset (Fin n), 4 ≤ S.card → S.card + 4 ≤ n →
      6 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) →
    (¬ ∃ f : Fin 6 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1))) →
    (∃ f : Fin 8 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1))) →
    ∃ c : G.Coloring (Fin 2), ∃ (i j : Fin 2) (r : Fin 3 ⊕ Fin 3 → Fin n) (p : Fin 3 × Fin 3 → Fin n),
      i ≠ j ∧ Function.Injective r ∧ Function.Injective p ∧ (∀ a, c (r a) = i) ∧
      (∀ a, c (p a) = j) ∧ ∀ a b, G.Adj (r (.inl a)) (p (a,b)) ∧ G.Adj (r (.inr b)) (p (a,b))

/-- Exclude this subgraph without assuming an eight-cycle or the graph order. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)),
    (∀ v, (G.neighborSet v).ncard = 3) →
    (∀ F : SimpleGraph (Fin n), F ≤ G → (∀ v, (F.neighborSet v).ncard = 2) → F.Connected) →
    (∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1) →
    (∀ S : Finset (Fin n), 3 ≤ S.card → S.card + 3 ≤ n →
      5 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) →
    (¬ ∃ f : Fin 6 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1))) →
    ¬ (∃ (i j : Fin 2) (r : Fin 3 ⊕ Fin 3 → Fin n) (p : Fin 3 × Fin 3 → Fin n),
      i ≠ j ∧ Function.Injective r ∧ Function.Injective p ∧ (∀ a, c (r a) = i) ∧
      (∀ a, c (p a) = j) ∧ ∀ a b, G.Adj (r (.inl a)) (p (a,b)) ∧ G.Adj (r (.inr b)) (p (a,b)))

theorem main : H1 → H2 → OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1.H2 := by
  intro find exclude n G size md bip reg tf sq big cut no cycle
  obtain ⟨col,h⟩ := find n G size md bip reg tf sq big cut no cycle
  refine exclude n G col reg ?_ sq big no h
  intro F sub d
  apply tf.2 F sub
  intro x
  rw [← OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
  exact d x

end OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1
