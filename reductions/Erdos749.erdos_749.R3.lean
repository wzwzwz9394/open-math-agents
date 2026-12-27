import FormalConjectures.ErdosProblems.«749»

/-!
# Unconditional `1 < ε` Discharge and Density-Threshold Split for Erdős Problem 749 (`R3`)

Unconditionally proves that every `1 < ε` follows immediately from the `ε = 1 / 2` witness
(since `1 - ε ≤ 1 - 1 / 2`).

Splits the remaining `0 < ε ≤ 1` regime into `0 < ε ≤ 1 / 2` (`H1`) and `1 / 2 < ε ≤ 1` (`H2`).
-/

namespace OMA.R_Erdos749_erdos_749_R3

open Set Pointwise AdditiveCombinatorics

/-- Small-gap regime (`0 < ε ≤ 1 / 2`) of Erdős Problem 749. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∃ A : Set ℕ, 1 - ε ≤ lowerDensity (A + A) ∧
      ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1 : ℝ)))

/-- Moderate-gap regime (`1 / 2 < ε ≤ 1`) of Erdős Problem 749. -/
def H2 : Prop :=
  ∀ ε : ℝ, 1 / 2 < ε → ε ≤ 1 →
    ∃ A : Set ℕ, 1 - ε ≤ lowerDensity (A + A) ∧
      ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun _ => (1 : ℝ)))

theorem main : H1 → H2 → type_of% @Erdos749.erdos_749 := by
  intro h1 h2 ε hε
  by_cases hle1 : ε ≤ 1
  · by_cases hhalf : ε ≤ 1 / 2
    · exact h1 ε hε hhalf
    · exact h2 ε (lt_of_not_ge hhalf) hle1
  · rcases h1 (1 / 2) (by norm_num) le_rfl with ⟨A, hdens, hrep⟩
    refine ⟨A, ?_, hrep⟩
    have hle : (1 - ε : ℝ) ≤ (1 - (1 / 2 : ℝ)) := by linarith
    exact le_trans hle hdens

end OMA.R_Erdos749_erdos_749_R3
