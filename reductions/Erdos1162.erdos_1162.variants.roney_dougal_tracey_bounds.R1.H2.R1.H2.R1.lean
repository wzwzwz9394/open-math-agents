import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1_H2_R1

/-!
Split H2 at γ = 0.
-/

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1_H2_R1_H2_R1

open Erdos1162

def H1 : Prop :=
  ∀ γ : ℝ, γ ≤ 0 → 0 ≤ γ →
    (∀ n : ℕ, 1 < n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H} : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + γ * (n : ℝ) * Real.logb 2 (n : ℝ))) →
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ n : ℕ, 1 < n →
      (f n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + γ * (n : ℝ) * Real.logb 2 (n : ℝ) +
        κ * (n : ℝ) ^ ((3 : ℝ) / 2))

def H2 : Prop :=
  ∀ γ : ℝ, 0 < γ → 0 ≤ γ →
    (∀ n : ℕ, 1 < n →
      (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Group.IsNilpotent H} : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + γ * (n : ℝ) * Real.logb 2 (n : ℝ))) →
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ n : ℕ, 1 < n →
      (f n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + γ * (n : ℝ) * Real.logb 2 (n : ℝ) +
        κ * (n : ℝ) ^ ((3 : ℝ) / 2))

theorem main : H1 → H2 → OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1_H2_R1.H2 := by
  intro h1 h2 γ
  rcases le_or_gt γ 0 with hle | hgt
  · exact h1 γ hle
  · exact h2 γ hgt

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_bounds_R1_H2_R1_H2_R1
