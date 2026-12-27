import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H2_R1

/-!
Split H1 at δ = 0.
-/

namespace OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H2_R1_H1_R1

open scoped LinearAlgebra.Projectivization
open Submodule

def H1 : Prop :=
  ∀ δ : ℝ, δ ≤ 0 → 0 < δ → δ ≤ 1 / 2 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ q : ℕ, IsPrimePow q ∧ q ≤ m ∧ (m : ℝ) - (m : ℝ) ^ δ ≤ q

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → 0 < δ → δ ≤ 1 / 2 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ q : ℕ, IsPrimePow q ∧ q ≤ m ∧ (m : ℝ) - (m : ℝ) ^ δ ≤ q

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 δ
  rcases le_or_gt δ 0 with hle | hgt
  · exact h1 δ hle
  · exact h2 δ hgt

end OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H2_R1_H1_R1
