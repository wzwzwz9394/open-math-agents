import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
Wolff range of the exponent step for Katz-Tao convex families

The parent step asks for one exponent gain for each exponent in `(0, 1]`. The part above `1/2` is
classical. The hairbrush argument of T. Wolff (Rev. Mat. Iberoam. 11 (1995)) uses only counts of tubes
in convex sets (fat tubes and slabs), so it applies to the Katz-Tao convex class.

- `H1`: the Wolff hairbrush bound for Katz-Tao convex families, all exponents above `1/2`.
- `H2`: one step of exponent improvement in this class for an exponent in `(0, 1/2]`. This is the
  remaining open core (Wang-Zahl, arXiv:2502.17655).
- `main`: for an exponent `ε > 1/2` take the midpoint of `1/2` and `ε` in `H1`; else use `H2`.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open MeasureTheory Metric

/-- Wolff hairbrush estimate for Katz-Tao convex families of tubes: all exponents above `1/2`. -/
def H1 : Prop :=
  let P (ε : ℝ) : Prop :=
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : (EuclideanSpace ℝ (Fin 3))) (T : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))), ‖u‖ = 1 →
      (∀ t ∈ T, ‖t.2‖ = 1 ∧ t.2 ∈ closedBall u (1 / 10 : ℝ) ∧ t.1 ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ t ∈ T, MeasurableSet (Y t) ∧ Y t ⊆ thickening δ (affineSegment ℝ t.1 (t.1 + t.2))) →
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ T ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * δ ^ 2)
          ≤ ENNReal.ofReal (δ ^ (-η)) * volume K) →
      ENNReal.ofReal (δ ^ η * (T.card : ℝ) * δ ^ 2) ≤ ∑ t ∈ T, volume (Y t) →
      ENNReal.ofReal (δ ^ ε * (T.card : ℝ) * δ ^ 2) ≤ volume (⋃ t ∈ T, Y t)
  ∀ ε : ℝ, 1 / 2 < ε → P ε

/-- Exponent improvement below the Wolff exponent for Katz-Tao convex families (open core). -/
def H2 : Prop :=
  let P (ε : ℝ) : Prop :=
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : (EuclideanSpace ℝ (Fin 3))) (T : Finset ((EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)))) (Y : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))), ‖u‖ = 1 →
      (∀ t ∈ T, ‖t.2‖ = 1 ∧ t.2 ∈ closedBall u (1 / 10 : ℝ) ∧ t.1 ∈ closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ t ∈ T, MeasurableSet (Y t) ∧ Y t ⊆ thickening δ (affineSegment ℝ t.1 (t.1 + t.2))) →
      (∀ (p : (EuclideanSpace ℝ (Fin 3))) (K : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
        ENNReal.ofReal (({t | t ∈ T ∧ ∀ x ∈ thickening δ (affineSegment ℝ t.1 (t.1 + t.2)), x - p ∈ K}.ncard : ℝ) * δ ^ 2)
          ≤ ENNReal.ofReal (δ ^ (-η)) * volume K) →
      ENNReal.ofReal (δ ^ η * (T.card : ℝ) * δ ^ 2) ≤ ∑ t ∈ T, volume (Y t) →
      ENNReal.ofReal (δ ^ ε * (T.card : ℝ) * δ ^ 2) ≤ volume (⋃ t ∈ T, Y t)
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → P ε') → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε ∧ P ε₁

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 ε hε hε1 h
  rcases le_or_gt ε (1 / 2) with hc | hc
  · exact h2 ε hε hc h
  · exact ⟨(1 / 2 + ε) / 2, by linarith, by linarith, h1 _ (by linarith)⟩

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
