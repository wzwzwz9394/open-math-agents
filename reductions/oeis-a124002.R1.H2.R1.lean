import OMAReductions.R_oeis_a124002_R1

namespace OMA.R_oeis_a124002_R1_H2_R1

/-- Proves Kelly-Ulam vertex reconstruction on `n = 3` vertices: any deck bijection `σ : Fin 3 ≃ Fin 3` is itself a graph isomorphism `G₁ ≃g G₂`. -/
def H1 : Prop :=
  ∀ (G₁ G₂ : SimpleGraph (Fin 3)),
    (∃ σ : Fin 3 ≃ Fin 3, ∀ v : Fin 3,
      Nonempty (OMA.S_oeis_a124002.vertexDeleted G₁ v ≃g OMA.S_oeis_a124002.vertexDeleted G₂ (σ v))) →
    Nonempty (G₁ ≃g G₂)

/-- Remaining non-regular hypomorphic graph pairs on `4 ≤ n` vertices. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G₁ G₂ : SimpleGraph (Fin n)),
    (¬ ∃ r : ℕ, (∀ x, (G₁.neighborSet x).ncard = r) ∧ (∀ x, (G₂.neighborSet x).ncard = r)) →
    (∃ σ : Fin n ≃ Fin n, ∀ v : Fin n,
      Nonempty (OMA.S_oeis_a124002.vertexDeleted G₁ v ≃g OMA.S_oeis_a124002.vertexDeleted G₂ (σ v))) →
    Nonempty (G₁ ≃g G₂)

theorem main : H1 → H2 → OMA.R_oeis_a124002_R1.H2 := by
  intro h1 h2 n hn G₁ G₂ hreg hσ
  by_cases h3 : n = 3
  · subst h3
    exact h1 G₁ G₂ hσ
  · exact h2 n (by omega) G₁ G₂ hreg hσ

end OMA.R_oeis_a124002_R1_H2_R1
