import OMAReductions.R_Kakeya_kakeya_set_conjecture_R4_H2_R1_H2_R1

/-!
Split H1 at η = 0.
-/

namespace OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1_H2_R1_H1_R1

open MeasureTheory Filter Metric
open scoped ENNReal

def H1 : Prop :=
  ∀ η : ℝ, η ≤ 0 → 0 < η → ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin 3)),
      MeasurableSet A → ENNReal.ofReal (δ ^ 3) < volume A →
      volume A < ENNReal.ofReal (δ ^ ((3 : ℝ) * η)) →
      (∫⁻ ω, (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (3 - 1)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map Subtype.val)) ≤
        ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (3 : ℝ)) *
          ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map Subtype.val) Set.univ ^
            (1 - 1 / (3 : ℝ))

def H2 : Prop :=
  ∀ η : ℝ, 0 < η → 0 < η → ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin 3)),
      MeasurableSet A → ENNReal.ofReal (δ ^ 3) < volume A →
      volume A < ENNReal.ofReal (δ ^ ((3 : ℝ) * η)) →
      (∫⁻ ω, (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (3 - 1)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map Subtype.val)) ≤
        ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (3 : ℝ)) *
          ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map Subtype.val) Set.univ ^
            (1 - 1 / (3 : ℝ))

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1_H2_R1.H1 := by
  intro h1 h2 η
  rcases le_or_gt η 0 with hle | hgt
  · exact h1 η hle
  · exact h2 η hgt

end OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1_H2_R1_H1_R1
