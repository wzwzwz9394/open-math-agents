import OMAReductions.R_arxiv_2310_07964_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_arxiv_2310_07964_R1_H2_R1

open Pointwise

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ε ≤ 2 / 3 → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty → (∀ a ∈ A, 0 < a) →
    c * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ) + (A * A).card

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ε ≤ 2 / 3 → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty → (∀ a ∈ A, 0 < a) →
    c * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ) + (A * A).card

theorem main : H1 → H2 → OMA.R_arxiv_2310_07964_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_arxiv_2310_07964_R1_H2_R1
