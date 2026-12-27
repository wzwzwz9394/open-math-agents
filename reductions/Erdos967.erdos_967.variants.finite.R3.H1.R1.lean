import OMAReductions.R_Erdos967_erdos_967_variants_finite_R3

/-!
Split H1 at t = 0.
-/

namespace OMA.R_Erdos967_erdos_967_variants_finite_R3_H1_R1

open Filter Finset IntermediateField
open scoped Topology
open MvPolynomial

def H1 : Prop :=
  ∀ t : ℝ, t ≤ 0 → t ≠ 0 →
    ¬ (IsAlgebraic ℚ ((2 : ℂ) ^ ((t : ℂ) * Complex.I)) ∧
       IsAlgebraic ℚ ((3 : ℂ) ^ ((t : ℂ) * Complex.I)))

def H2 : Prop :=
  ∀ t : ℝ, 0 < t → t ≠ 0 →
    ¬ (IsAlgebraic ℚ ((2 : ℂ) ^ ((t : ℂ) * Complex.I)) ∧
       IsAlgebraic ℚ ((3 : ℂ) ^ ((t : ℂ) * Complex.I)))

theorem main : H1 → H2 → OMA.R_Erdos967_erdos_967_variants_finite_R3.H1 := by
  intro h1 h2 t
  rcases le_or_gt t 0 with hle | hgt
  · exact h1 t hle
  · exact h2 t hgt

end OMA.R_Erdos967_erdos_967_variants_finite_R3_H1_R1
