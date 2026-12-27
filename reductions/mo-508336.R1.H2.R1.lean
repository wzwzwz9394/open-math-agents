import OMAReductions.R_mo_508336_R1

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_mo_508336_R1_H2_R1

open OMA.S_mo_508336

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ n₀ : ℕ, 0 < n₀ ∧
    ∀ (n N : ℕ), n₀ ≤ n → n < N → n ^ 2 < 2 * N →
    ∀ A : Finset (ZMod N), A.card = n →
    (∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A,
      a₁ + a₂ = a₃ + a₄ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄) →
    ∀ H : SimpleGraph (Fin 3 × ZMod N), H ≤ cyclicGraph A →
      (SimpleGraph.cycleGraph 4).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (1 / 2 + ε) * ((cyclicGraph A).edgeSet.ncard : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ n₀ : ℕ, 0 < n₀ ∧
    ∀ (n N : ℕ), n₀ ≤ n → n < N → n ^ 2 < 2 * N →
    ∀ A : Finset (ZMod N), A.card = n →
    (∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A,
      a₁ + a₂ = a₃ + a₄ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄) →
    ∀ H : SimpleGraph (Fin 3 × ZMod N), H ≤ cyclicGraph A →
      (SimpleGraph.cycleGraph 4).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (1 / 2 + ε) * ((cyclicGraph A).edgeSet.ncard : ℝ)

theorem main : H1 → H2 → OMA.R_mo_508336_R1.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_mo_508336_R1_H2_R1
