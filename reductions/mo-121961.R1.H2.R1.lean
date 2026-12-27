import OMAReductions.R_mo_121961_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_mo_121961_R1_H2_R1

open Finset Filter
open OMA.S_mo_121961

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    ∃ C : Finset (Finset (Fin (4 * m + 2))), IsCover (4 * m + 2) C ∧
      (C.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ) / ((4 * m + 2).choose (2 * m + 1) : ℝ) < 1 + ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    ∃ C : Finset (Finset (Fin (4 * m + 2))), IsCover (4 * m + 2) C ∧
      (C.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ) / ((4 * m + 2).choose (2 * m + 1) : ℝ) < 1 + ε

theorem main : H1 → H2 → OMA.R_mo_121961_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_mo_121961_R1_H2_R1
