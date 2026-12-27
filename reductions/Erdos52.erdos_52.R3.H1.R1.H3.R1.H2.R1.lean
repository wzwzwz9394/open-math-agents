import OMAReductions.R_Erdos52_erdos_52_R3_H1_R1_H3_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_Erdos52_erdos_52_R3_H1_R1_H3_R1_H2_R1

open Finset
open scoped Pointwise

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ε < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℕ,
    17 ≤ A.card →
    (∃ a ∈ A, ¬ Nat.Prime a) →
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    (A.card : ℝ) ^ ((3 : ℝ) / 2) < ((A + A).card : ℝ) →
    (A.card : ℝ) ^ ((3 : ℝ) / 2) < ((A * A).card : ℝ) →
    (A.card : ℝ) ^ (2 + ε) < (addEnergy A A : ℝ) →
    (A.card : ℝ) ^ (2 + ε) < (mulEnergy A A : ℝ) →
    (A * A).card < (A + A).card →
    C * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ε < 1 / 2 → ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℕ,
    17 ≤ A.card →
    (∃ a ∈ A, ¬ Nat.Prime a) →
    (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
    (A.card : ℝ) ^ ((3 : ℝ) / 2) < ((A + A).card : ℝ) →
    (A.card : ℝ) ^ ((3 : ℝ) / 2) < ((A * A).card : ℝ) →
    (A.card : ℝ) ^ (2 + ε) < (addEnergy A A : ℝ) →
    (A.card : ℝ) ^ (2 + ε) < (mulEnergy A A : ℝ) →
    (A * A).card < (A + A).card →
    C * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos52_erdos_52_R3_H1_R1_H3_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos52_erdos_52_R3_H1_R1_H3_R1_H2_R1
