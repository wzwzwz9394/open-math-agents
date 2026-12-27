import OMAReductions.R_Erdos722_erdos_722_R1

open Finset

namespace OMA.R_Erdos722_erdos_722_R1_H1_R1

/-- A reserve for the nibble with reserves. For arbitrarily small fixed power
savings in maximum codegree, choose R before the forbidden edges are known.
The packing may use reserve edges and must cover all other available edges. -/
def H1 : Prop :=
  ∀ k r : ℕ, 1 < r → r < k →
    ∃ D : ℕ, 2 ≤ D ∧ ∀ d : ℕ, D ≤ d →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        let U : ℕ → Finset (Finset (Fin n)) := fun t ↦
          (Finset.univ : Finset (Fin n)).powersetCard t
        let sparse := fun (d : ℕ) (X : Finset (Finset (Fin n))) ↦
          ∀ S ∈ U (r - 1), (X.filter fun A ↦ S ⊆ A).card ^ d ≤ n ^ (d - 1)
        let BD : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Prop :=
          fun host blocks ↦ (∀ B ∈ blocks, B.card = k) ∧
            (∀ B ∈ blocks, B.powersetCard r ⊆ host) ∧
            ∀ A ∈ host,
              (blocks.filter fun B ↦ A ∈ B.powersetCard r).card = 1
        ∃ R : Finset (Finset (Fin n)), R ⊆ U r ∧ sparse d R ∧
          ∀ a : Finset (Finset (Fin n)), a ⊆ U r → Disjoint a R → sparse (2*d) a →
            ∃ c u : Finset (Finset (Fin n)),
              BD c u ∧ c ⊆ U r \ a ∧ (U r \ a) \ c ⊆ R

/-- Sparse omni-absorption for an arbitrary reserve. The change from d to 2d
allows a factor n^(1/(2d)) of growth in maximum codegree. -/
def H2 : Prop :=
  ∀ k r : ℕ, 1 < r → r < k →
    ∃ E : ℕ, 2 ≤ E ∧ ∀ d : ℕ, E ≤ d →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        let U : ℕ → Finset (Finset (Fin n)) := fun t ↦
          (Finset.univ : Finset (Fin n)).powersetCard t
        let sparse := fun (d : ℕ) (X : Finset (Finset (Fin n))) ↦
          ∀ S ∈ U (r - 1), (X.filter fun A ↦ S ⊆ A).card ^ d ≤ n ^ (d - 1)
        let ID : Finset (Finset (Fin n)) → Prop := fun host ↦
          ∃ φ : Finset (Fin n) → ℤ, ∀ A ∈ U r,
            (∑ B ∈ U k, if A ⊆ B then φ B else 0) =
              if A ∈ host then 1 else 0
        let BD : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Prop :=
          fun host blocks ↦ (∀ B ∈ blocks, B.card = k) ∧
            (∀ B ∈ blocks, B.powersetCard r ⊆ host) ∧
            ∀ A ∈ host,
              (blocks.filter fun B ↦ A ∈ B.powersetCard r).card = 1
        ∀ R : Finset (Finset (Fin n)), R ⊆ U r → sparse d R →
          ∃ a : Finset (Finset (Fin n)), a ⊆ U r ∧ Disjoint a R ∧ sparse (2*d) a ∧
            ∀ L : Finset (Finset (Fin n)), L ⊆ R → ID L →
              ∃ b : Finset (Finset (Fin n)), BD (a ∪ L) b

/-- The incidence vector of a decomposed host is an integral sum of columns. -/
def H3 : Prop :=
  ∀ n k r : ℕ,
        let U : ℕ → Finset (Finset (Fin n)) := fun t ↦
          (Finset.univ : Finset (Fin n)).powersetCard t
        let ID : Finset (Finset (Fin n)) → Prop := fun host ↦
          ∃ φ : Finset (Fin n) → ℤ, ∀ A ∈ U r,
            (∑ B ∈ U k, if A ⊆ B then φ B else 0) =
              if A ∈ host then 1 else 0
        let BD : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Prop :=
          fun host blocks ↦ (∀ B ∈ blocks, B.card = k) ∧
            (∀ B ∈ blocks, B.powersetCard r ⊆ host) ∧
            ∀ A ∈ host,
              (blocks.filter fun B ↦ A ∈ B.powersetCard r).card = 1
        ∀ a b : Finset (Finset (Fin n)), BD a b → ID a

theorem main : H1 → H2 → H3 → OMA.R_Erdos722_erdos_722_R1.H1 := by
  intro reserve absorb integral k r hr hk
  obtain ⟨D, _, h⟩ := reserve k r hr hk
  obtain ⟨E, _, g⟩ := absorb k r hr hk
  obtain ⟨N, hN⟩ := h (max D E) (le_max_left _ _)
  obtain ⟨M, hM⟩ := g (max D E) (le_max_right _ _)
  refine ⟨max (k + r) (max N M), le_max_left _ _, ?_⟩
  intro n hn _
  obtain ⟨R, hR, hdeg, cover⟩ := hN n (by omega)
  obtain ⟨a, ha, disj, small, flex⟩ := hM n (by omega) R hR hdeg
  obtain ⟨c, u, pack⟩ := cover a ha disj small
  refine ⟨a, R, c, u, ha, hR, disj, ?_, flex, pack⟩
  obtain ⟨b, hb⟩ := flex ∅ (empty_subset _) (by
    refine ⟨fun _ ↦ 0, ?_⟩
    intro A _
    simp)
  rw [union_empty] at hb
  exact integral n k r a b hb

end OMA.R_Erdos722_erdos_722_R1_H1_R1
