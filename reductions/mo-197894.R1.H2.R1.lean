import OMAReductions.R_mo_197894_R1

/-!
Split H2 at b = 0.
-/

namespace OMA.R_mo_197894_R1_H2_R1

open Filter OMA.S_mo_197894
open scoped Topology

def H1 : Prop :=
  ∀ b : ℝ, b ≤ 0 → Tendsto (fun n => average n (fun π => (scaled n π)^2)) atTop (𝓝 b) →
    ∃ a : ℝ, Tendsto (fun n => scale n * (mean n - 2 * Real.sqrt n -
      a * scale n - 1/2)) atTop (𝓝 (b / 60))

def H2 : Prop :=
  ∀ b : ℝ, 0 < b → Tendsto (fun n => average n (fun π => (scaled n π)^2)) atTop (𝓝 b) →
    ∃ a : ℝ, Tendsto (fun n => scale n * (mean n - 2 * Real.sqrt n -
      a * scale n - 1/2)) atTop (𝓝 (b / 60))

theorem main : H1 → H2 → OMA.R_mo_197894_R1.H2 := by
  intro h1 h2 b
  rcases le_or_gt b 0 with hle | hgt
  · exact h1 b hle
  · exact h2 b hgt

end OMA.R_mo_197894_R1_H2_R1
