import OMAReductions.R_Erdos713_erdos_713_parts_ii_R3_H2_R1

/-!
Split H1 at r = 300.
-/

namespace OMA.R_Erdos713_erdos_713_parts_ii_R3_H2_R1_H1_R1

open Filter Asymptotics SimpleGraph Finset
open scoped Classical BigOperators Topology Sym2

def H1 : Prop :=
  ∀ (r : ℕ), r ≤ 300 → ∀ (F : SimpleGraph (Fin r)), F.IsBipartite →
    6 ≤ r → 9 ≤ F.edgeFinset.card → F.Connected → (∀ v : Fin r, 2 ≤ F.degree v) →
    (∀ (c : F.Coloring (Fin 2)) (k : Fin 2),
      ∃ u₁ u₂ u₃ : Fin r, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        c u₁ = k ∧ c u₂ = k ∧ c u₃ = k ∧
        3 ≤ F.degree u₁ ∧ 3 ≤ F.degree u₂ ∧ 3 ≤ F.degree u₃) →
    ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F →
    ∀ α : ℝ, 3 / 2 < α → α < 2 →
      (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
        s + J.edgeFinset.card < r + F.edgeFinset.card →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((s - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ) < α) →
      (∀ (R : Finset (Fin r)) (t : ℕ), 0 < t →
        (∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R)) →
        ∀ E : Finset {v : Fin r // v ∉ R}, E.card ≤ t →
          (∀ v ∉ E, F.degree v.val ≤ t) → α < 2 - 1 / (t : ℝ)) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

def H2 : Prop :=
  ∀ (r : ℕ), 300 < r → ∀ (F : SimpleGraph (Fin r)), F.IsBipartite →
    6 ≤ r → 9 ≤ F.edgeFinset.card → F.Connected → (∀ v : Fin r, 2 ≤ F.degree v) →
    (∀ (c : F.Coloring (Fin 2)) (k : Fin 2),
      ∃ u₁ u₂ u₃ : Fin r, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        c u₁ = k ∧ c u₂ = k ∧ c u₃ = k ∧
        3 ≤ F.degree u₁ ∧ 3 ≤ F.degree u₂ ∧ 3 ≤ F.degree u₃) →
    ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F →
    ∀ α : ℝ, 3 / 2 < α → α < 2 →
      (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
        s + J.edgeFinset.card < r + F.edgeFinset.card →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((s - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ) < α) →
      (∀ (R : Finset (Fin r)) (t : ℕ), 0 < t →
        (∀ ⦃u v⦄, F.Adj u v → (u ∈ R ↔ v ∉ R)) →
        ∀ E : Finset {v : Fin r // v ∉ R}, E.card ≤ t →
          (∀ v ∉ E, F.degree v.val ≤ t) → α < 2 - 1 / (t : ℝ)) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_ii_R3_H2_R1.H1 := by
  intro h1 h2 r
  by_cases h : r ≤ 300
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos713_erdos_713_parts_ii_R3_H2_R1_H1_R1
