import OMAReductions.R_mo_211315_R1

/-!
Split H1 at η = 0.
-/

namespace OMA.R_mo_211315_R1_H1_R1

open OMA.S_mo_211315

def H1 : Prop :=
  ∀ η : ℝ, η ≤ 0 → 0 < η → ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Q : ℕ,
      (Q : ℝ) ≤ C * ε ^ (-(20 / 19 : ℝ) - η) ∧ Covers ε Q

def H2 : Prop :=
  ∀ η : ℝ, 0 < η → 0 < η → ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Q : ℕ,
      (Q : ℝ) ≤ C * ε ^ (-(20 / 19 : ℝ) - η) ∧ Covers ε Q

theorem main : H1 → H2 → OMA.R_mo_211315_R1.H1 := by
  intro h1 h2 η
  rcases le_or_gt η 0 with hle | hgt
  · exact h1 η hle
  · exact h2 η hgt

end OMA.R_mo_211315_R1_H1_R1
