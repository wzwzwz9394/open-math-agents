import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R1

/-!
Split H1 at δ = 0.
-/

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R1_H1_R1

open OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3 (pairwise_of_sum)

def H1 : Prop :=
  ∀ δ : ℝ, δ ≤ 0 → 0 < δ → ∃ K : ℝ, ∀ x y : ℕ, 0 < x → 2*x ≤ y →
    x.Coprime y → Even (x+y) →
    (y : ℝ)^2 < K * ((∏ p ∈ (x*(y-x)*y*(x+y)).primeFactors, p : ℕ) : ℝ) ^ (1+δ)

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → 0 < δ → ∃ K : ℝ, ∀ x y : ℕ, 0 < x → 2*x ≤ y →
    x.Coprime y → Even (x+y) →
    (y : ℝ)^2 < K * ((∏ p ∈ (x*(y-x)*y*(x+y)).primeFactors, p : ℕ) : ℝ) ^ (1+δ)

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R1.H1 := by
  intro h1 h2 δ
  rcases le_or_gt δ 0 with hle | hgt
  · exact h1 δ hle
  · exact h2 δ hgt

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R1_H1_R1
