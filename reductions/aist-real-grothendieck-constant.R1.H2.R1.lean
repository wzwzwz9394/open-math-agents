import OMAReductions.R_aist_real_grothendieck_constant_R1

/-!
Split H2 at K = 0.
-/

namespace OMA.R_aist_real_grothendieck_constant_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ K : ℝ, K ≤ 0 → Real.sqrt 2 ≤ K → K < 1773 / 1000 →
    ∃ (m n d : ℕ) (a : Fin m → Fin n → ℝ)
      (x : Fin m → Fin d → ℝ) (y : Fin n → Fin d → ℝ),
      (∀ i, ∑ k, x i k ^ 2 ≤ 1) ∧
      (∀ j, ∑ k, y j k ^ 2 ≤ 1) ∧
      ∀ s : Fin m → ℝ, ∀ t : Fin n → ℝ,
        (∀ i, s i = 1 ∨ s i = -1) → (∀ j, t j = 1 ∨ t j = -1) →
        K * |∑ i, ∑ j, a i j * s i * t j| <
          |∑ i, ∑ j, a i j * ∑ k, x i k * y j k|

def H2 : Prop :=
  ∀ K : ℝ, 0 < K → Real.sqrt 2 ≤ K → K < 1773 / 1000 →
    ∃ (m n d : ℕ) (a : Fin m → Fin n → ℝ)
      (x : Fin m → Fin d → ℝ) (y : Fin n → Fin d → ℝ),
      (∀ i, ∑ k, x i k ^ 2 ≤ 1) ∧
      (∀ j, ∑ k, y j k ^ 2 ≤ 1) ∧
      ∀ s : Fin m → ℝ, ∀ t : Fin n → ℝ,
        (∀ i, s i = 1 ∨ s i = -1) → (∀ j, t j = 1 ∨ t j = -1) →
        K * |∑ i, ∑ j, a i j * s i * t j| <
          |∑ i, ∑ j, a i j * ∑ k, x i k * y j k|

theorem main : H1 → H2 → OMA.R_aist_real_grothendieck_constant_R1.H2 := by
  intro h1 h2 K
  rcases le_or_gt K 0 with hle | hgt
  · exact h1 K hle
  · exact h2 K hgt

end OMA.R_aist_real_grothendieck_constant_R1_H2_R1
