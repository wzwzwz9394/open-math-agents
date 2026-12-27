import OMAReductions.R_oeis_a238695_R1

/-!
Split H2 at c = 0.
-/

namespace OMA.R_oeis_a238695_R1_H2_R1

open Filter
open OMA.S_oeis_a238695

def H1 : Prop :=
  ∀ c : ℝ, c ≤ 0 → Filter.Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, (1 + 1 / (k.factorial : ℝ)))
      Filter.atTop (nhds c) → Transcendental ℚ c

def H2 : Prop :=
  ∀ c : ℝ, 0 < c → Filter.Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, (1 + 1 / (k.factorial : ℝ)))
      Filter.atTop (nhds c) → Transcendental ℚ c

theorem main : H1 → H2 → OMA.R_oeis_a238695_R1.H2 := by
  intro h1 h2 c
  rcases le_or_gt c 0 with hle | hgt
  · exact h1 c hle
  · exact h2 c hgt

end OMA.R_oeis_a238695_R1_H2_R1
