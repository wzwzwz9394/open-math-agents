import OMAReductions.R_Erdos700_erdos_700_parts_iii_R1

/-!
Split H2 at A = 0.
-/

namespace OMA.R_Erdos700_erdos_700_parts_iii_R1_H2_R1

open Erdos700

def H1 : Prop :=
  ∀ A : ℝ, A ≤ 0 → 1 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ¬ n.Prime → 1 < n → ¬ Squarefree n →
    (Q n : ℝ) < Real.log n ^ A → (f n : ℝ) ≤ C * (n : ℝ) / Real.log n ^ A

def H2 : Prop :=
  ∀ A : ℝ, 0 < A → 1 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ¬ n.Prime → 1 < n → ¬ Squarefree n →
    (Q n : ℝ) < Real.log n ^ A → (f n : ℝ) ≤ C * (n : ℝ) / Real.log n ^ A

theorem main : H1 → H2 → OMA.R_Erdos700_erdos_700_parts_iii_R1.H2 := by
  intro h1 h2 A
  rcases le_or_gt A 0 with hle | hgt
  · exact h1 A hle
  · exact h2 A hgt

end OMA.R_Erdos700_erdos_700_parts_iii_R1_H2_R1
