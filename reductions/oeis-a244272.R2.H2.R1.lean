import OMAReductions.R_oeis_a244272_R2

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_oeis_a244272_R2_H2_R1

open Filter Asymptotics
open scoped Topology

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ n : ℕ in atTop,
    (1 - ε) * (Real.exp Real.eulerMascheroniConstant / Real.log 2 * Real.log n) ≤
      (OMA.S_oeis_a244272.M n : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ n : ℕ in atTop,
    (1 - ε) * (Real.exp Real.eulerMascheroniConstant / Real.log 2 * Real.log n) ≤
      (OMA.S_oeis_a244272.M n : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a244272_R2.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_oeis_a244272_R2_H2_R1
