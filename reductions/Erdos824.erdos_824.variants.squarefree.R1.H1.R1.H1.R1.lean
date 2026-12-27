import OMAReductions.R_Erdos824_erdos_824_variants_squarefree_R1_H1_R1

/-!
Split H1 at δ = 0.
-/

namespace OMA.R_Erdos824_erdos_824_variants_squarefree_R1_H1_R1_H1_R1

open ArithmeticFunction Filter Finset

def H1 : Prop :=
  ∀ δ : ℝ, δ ≤ 0 → 0 < δ → δ < 1/4 → ∀ e : ℝ, 0 < e → ∀ᶠ y : ℝ in atTop,
    y ^ (1 - e) ≤ ∑ n ∈ (Iic ⌊5*y⌋₊).filter
      (fun n => ∀ q : ℕ, q ∈ (n+1).primeFactors → (q : ℝ) ≤ y^δ), vonMangoldt n

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → 0 < δ → δ < 1/4 → ∀ e : ℝ, 0 < e → ∀ᶠ y : ℝ in atTop,
    y ^ (1 - e) ≤ ∑ n ∈ (Iic ⌊5*y⌋₊).filter
      (fun n => ∀ q : ℕ, q ∈ (n+1).primeFactors → (q : ℝ) ≤ y^δ), vonMangoldt n

theorem main : H1 → H2 → OMA.R_Erdos824_erdos_824_variants_squarefree_R1_H1_R1.H1 := by
  intro h1 h2 δ
  rcases le_or_gt δ 0 with hle | hgt
  · exact h1 δ hle
  · exact h2 δ hgt

end OMA.R_Erdos824_erdos_824_variants_squarefree_R1_H1_R1_H1_R1
