import OMAReductions.R_Erdos30_erdos_30_R2_H1_R2_H2_R1

/-!
Split H1 at e = 0.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H1_R2_H2_R1_H1_R1

open Filter
open OMA.R_Erdos30_erdos_30_R2

def H1 : Prop :=
  ∀ e : ℝ, e ≤ 0 → 0 < e → e ≤ 1 / 2 → ∀ᶠ n : ℕ in atTop,
    (∀ j < n, (Erdos30.h (j ^ 2) : ℝ) - j < (Erdos30.h (n ^ 2) : ℝ) - n) →
    ∃ u v : ℕ, 4 * u ≤ n ∧ u + v = 2 * n ∧
      2 * (Erdos30.h (n ^ 2) : ℝ) ≤ (Erdos30.h (u ^ 2) : ℝ) + (Erdos30.h (v ^ 2) : ℝ) + (n : ℝ) ^ e

def H2 : Prop :=
  ∀ e : ℝ, 0 < e → 0 < e → e ≤ 1 / 2 → ∀ᶠ n : ℕ in atTop,
    (∀ j < n, (Erdos30.h (j ^ 2) : ℝ) - j < (Erdos30.h (n ^ 2) : ℝ) - n) →
    ∃ u v : ℕ, 4 * u ≤ n ∧ u + v = 2 * n ∧
      2 * (Erdos30.h (n ^ 2) : ℝ) ≤ (Erdos30.h (u ^ 2) : ℝ) + (Erdos30.h (v ^ 2) : ℝ) + (n : ℝ) ^ e

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R2_H2_R1.H1 := by
  intro h1 h2 e
  rcases le_or_gt e 0 with hle | hgt
  · exact h1 e hle
  · exact h2 e hgt

end OMA.R_Erdos30_erdos_30_R2_H1_R2_H2_R1_H1_R1
