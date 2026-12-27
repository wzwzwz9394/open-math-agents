import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1

-- Credit: @ArneDeutsch
/-!
# Reduction to an auxiliary graph of girth at least sixteen

The first step finds a nonempty vertex set of minimum internal degree
at least two and a perfect matching taking each of its vertices outside.
The second constructs an auxiliary graph where such a matching induces
a disconnected spanning 2-factor of the original graph.

Part of our proof of the cubic case of Conjecture 1.1 in
https://arxiv.org/abs/2504.12095. The local matching arguments use
adaptations of @bigdegenenergy's regular bipartite matching lemmas.
-/

namespace OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1
open SimpleGraph Classical Finset

def H1 : Prop :=
  ∀ (t : ℕ) [NeZero t] (J : SimpleGraph (Fin t)) (c : J.Coloring (Fin 2)),
    (∀ x, (J.neighborSet x).ncard = 3) → (∀ T : Finset (Fin t), ∀ m ≤ 14, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin t, (∀ i, f i ∈ T) ∧ ∀ i j,
      (i.val+1 = j.val ∨ i.val+1 = m ∧ j.val = 0) → J.Adj (f i) (f j))) →
    let dense := fun A : Finset (Fin t) =>
      ∀ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, J.Adj x y ∧ J.Adj x z ∧ y ≠ z
    ∀ B : Finset (Fin t), (∀ A : Finset (Fin t), A.card ≤ 2*B.card → dense A → A ⊆ B) →
    165 ≤ B.card → (∑ x ∈ B, ((univ.filter (J.Adj x)) \ B).card) ≤ 42 →
    ∃ S ⊆ B, S.Nonempty ∧ dense S ∧ ∃ m : Fin t → Fin t,
      (∀ x, J.Adj x (m x)) ∧ (∀ x, m (m x) = x) ∧ ∀ x ∈ S, m x ∉ S

def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)), G.Coloring (Fin 2) →
    (∀ x, (G.neighborSet x).ncard = 3) →
    ∀ W : Finset (Fin n), 165 ≤ W.card →
    (∑ x ∈ W, ((Finset.univ.filter (G.Adj x)) \ W).card) ≤ 42 →
    (∀ m ≤ 14, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin n, (∀ i, f i ∈ W) ∧ ∀ i j,
    (i.val + 1 = j.val ∨ i.val + 1 = m ∧ j.val = 0) → G.Adj (f i) (f j))) →
    ∃ (t : ℕ) (J : SimpleGraph (Fin t)) (B : Finset (Fin t)),
      let dense := fun A : Finset (Fin t) =>
      ∀ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, J.Adj x y ∧ J.Adj x z ∧ y ≠ z
      NeZero t ∧ Nonempty (J.Coloring (Fin 2)) ∧ (∀ x, (J.neighborSet x).ncard = 3) ∧
      (∀ T : Finset (Fin t), ∀ m ≤ 14, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin t, (∀ i, f i ∈ T) ∧ ∀ i j,
      (i.val+1 = j.val ∨ i.val+1 = m ∧ j.val = 0) → J.Adj (f i) (f j))) ∧ (∀ A : Finset (Fin t), A.card ≤ 2*B.card → dense A → A ⊆ B) ∧
      165 ≤ B.card ∧ (∑ x ∈ B, ((univ.filter (J.Adj x)) \ B).card) ≤ 42 ∧
      ((∃ S ⊆ B, S.Nonempty ∧ dense S ∧ ∃ m : Fin t → Fin t,
      (∀ x, J.Adj x (m x)) ∧ (∀ x, m (m x) = x) ∧ ∀ x ∈ S, m x ∉ S) → ∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = 2) ∧ ¬ F.Connected)

theorem main : H1 → H2 → OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1.H4 := by
  intro matchAux project n nz G c reg W sz cut free
  obtain ⟨t,J,B,pos,⟨d⟩,r,l,big,size,price,back⟩ := project n G c reg W sz cut free
  exact back (matchAux t J d r l B big size price)

end OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1
