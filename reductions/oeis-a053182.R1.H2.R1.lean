import OMAReductions.R_oeis_a053182_R1

/-!
Split H2 at C = 0.
-/

namespace OMA.R_oeis_a053182_R1_H2_R1

open Filter Asymptotics
open scoped Topology
open OMA.S_oeis_a053182

def H1 : Prop :=
  ∀ C : ℝ, C ≤ 0 → 0 < C → Tendsto partialProduct atTop (𝓝 C) →
    (fun x : ℝ => (count x : ℝ)) ~[atTop]
      (fun x : ℝ => C / 2 * (x / (Real.log x) ^ 2))

def H2 : Prop :=
  ∀ C : ℝ, 0 < C → 0 < C → Tendsto partialProduct atTop (𝓝 C) →
    (fun x : ℝ => (count x : ℝ)) ~[atTop]
      (fun x : ℝ => C / 2 * (x / (Real.log x) ^ 2))

theorem main : H1 → H2 → OMA.R_oeis_a053182_R1.H2 := by
  intro h1 h2 C
  rcases le_or_gt C 0 with hle | hgt
  · exact h1 C hle
  · exact h2 C hgt

end OMA.R_oeis_a053182_R1_H2_R1
