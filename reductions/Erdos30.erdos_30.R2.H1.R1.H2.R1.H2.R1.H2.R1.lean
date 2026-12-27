import OMAReductions.R_Erdos30_erdos_30_R2_H1_R1_H2_R1_H2_R1

/-!
Split H2 at δ = 0.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R1_H2_R1_H2_R1_H2_R1

open scoped LinearAlgebra.Projectivization
open Submodule

def H1 : Prop :=
  ∀ δ : ℝ, δ ≤ 0 → 1 / 2 < δ → δ ≤ 21 / 40 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ q : ℕ, IsPrimePow q ∧ q ≤ m ∧ (m : ℝ) - (m : ℝ) ^ δ ≤ q

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → 1 / 2 < δ → δ ≤ 21 / 40 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ q : ℕ, IsPrimePow q ∧ q ≤ m ∧ (m : ℝ) - (m : ℝ) ^ δ ≤ q

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 δ
  rcases le_or_gt δ 0 with hle | hgt
  · exact h1 δ hle
  · exact h2 δ hgt

end OMA.R_Erdos30_erdos_30_R2_H1_R1_H2_R1_H2_R1_H2_R1
