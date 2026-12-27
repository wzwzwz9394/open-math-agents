import OMAReductions.R_erdos_580_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_erdos_580_R1_H2_R1

open OMA.S_erdos_580

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (G : SimpleGraph (Fin n)),
    ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ) →
    ∀ (m : ℕ), (m : ℚ) ≤ (n : ℚ) / 2 →
    ∀ (T : SimpleGraph (Fin m)), T.IsTree → (∃ u v : Fin m, 6 ≤ T.dist u v) → T.IsContained G

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (G : SimpleGraph (Fin n)),
    ((n : ℚ) / 2) ≤ (numHighDegree G : ℚ) →
    ∀ (m : ℕ), (m : ℚ) ≤ (n : ℚ) / 2 →
    ∀ (T : SimpleGraph (Fin m)), T.IsTree → (∃ u v : Fin m, 6 ≤ T.dist u v) → T.IsContained G

theorem main : H1 → H2 → OMA.R_erdos_580_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_erdos_580_R1_H2_R1
