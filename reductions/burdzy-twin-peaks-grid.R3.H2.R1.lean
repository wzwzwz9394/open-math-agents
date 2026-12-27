import OMAReductions.R_burdzy_twin_peaks_grid_R3

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_burdzy_twin_peaks_grid_R3_H2_R1

open Filter Topology OMA.S_burdzy_twin_peaks_grid

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → Tendsto (fun k : ℕ => probFar (2 * k + 1) ε) atTop (𝓝 0)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → Tendsto (fun k : ℕ => probFar (2 * k + 1) ε) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_burdzy_twin_peaks_grid_R3.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_burdzy_twin_peaks_grid_R3_H2_R1
