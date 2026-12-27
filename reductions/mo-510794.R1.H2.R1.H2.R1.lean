import OMAReductions.R_mo_510794_R1_H2_R1

/-!
Split H2 at H = 0.
-/

namespace OMA.R_mo_510794_R1_H2_R1_H2_R1

open S_mo_510794

def H1 : Prop :=
  ∀ (H : ℝ), H ≤ 0 → ∀ (γ : ℝ → E3) (u : E2 → E3),
    0 < H → IsImmersedSphereCurve γ → IsCMCDisk H γ u →
    (¬ ∃ z : ℝ, ∀ t : ℝ, γ t 2 = z) →
    (¬ ∃ (r z : ℝ), 0 < r ∧ Set.range γ =
      {q : E3 | q 2 = z ∧ q 0 ^ 2 + q 1 ^ 2 = r ^ 2}) →
    ∃ v : E2 → E3, IsCMCDisk H γ v ∧ u '' D2 ≠ v '' D2

def H2 : Prop :=
  ∀ (H : ℝ), 0 < H → ∀ (γ : ℝ → E3) (u : E2 → E3),
    0 < H → IsImmersedSphereCurve γ → IsCMCDisk H γ u →
    (¬ ∃ z : ℝ, ∀ t : ℝ, γ t 2 = z) →
    (¬ ∃ (r z : ℝ), 0 < r ∧ Set.range γ =
      {q : E3 | q 2 = z ∧ q 0 ^ 2 + q 1 ^ 2 = r ^ 2}) →
    ∃ v : E2 → E3, IsCMCDisk H γ v ∧ u '' D2 ≠ v '' D2

theorem main : H1 → H2 → OMA.R_mo_510794_R1_H2_R1.H2 := by
  intro h1 h2 H
  rcases le_or_gt H 0 with hle | hgt
  · exact h1 H hle
  · exact h2 H hgt

end OMA.R_mo_510794_R1_H2_R1_H2_R1
