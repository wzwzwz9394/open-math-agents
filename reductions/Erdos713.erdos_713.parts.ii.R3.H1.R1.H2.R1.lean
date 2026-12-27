import OMAReductions.R_Erdos713_erdos_713_parts_ii_R3_H1_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_Erdos713_erdos_713_parts_ii_R3_H1_R1_H2_R1

open Filter Asymptotics SimpleGraph Finset
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ (r : ℕ), r ≤ 300 → ∀ (F : SimpleGraph (Fin r)), 6 ≤ r → F.IsBipartite →
    ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F →
    ¬ F.IsAcyclic → (∀ v, ¬ F.IsIsolated v) →
    ¬ (F.Connected ∧
      ∀ v : Fin r, ¬ ∃ a b c : Fin r, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F.Adj v a ∧ F.Adj v b ∧ F.Adj v c) →
    ∀ α : ℝ, 1 < α → α < 3 / 2 →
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
  ∀ (r : ℕ), 300 < r → ∀ (F : SimpleGraph (Fin r)), 6 ≤ r → F.IsBipartite →
    ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ F →
    ¬ F.IsAcyclic → (∀ v, ¬ F.IsIsolated v) →
    ¬ (F.Connected ∧
      ∀ v : Fin r, ¬ ∃ a b c : Fin r, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F.Adj v a ∧ F.Adj v b ∧ F.Adj v c) →
    ∀ α : ℝ, 1 < α → α < 3 / 2 →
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

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_ii_R3_H1_R1.H2 := by
  intro h1 h2 r
  by_cases h : r ≤ 300
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos713_erdos_713_parts_ii_R3_H1_R1_H2_R1
