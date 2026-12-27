import OMAReductions.R_arxiv_2608_24930_R1

/-!
Split H2 at C = 0.
-/

namespace OMA.R_arxiv_2608_24930_R1_H2_R1

open OMA.S_arxiv_2608_24930 Filter

def H1 : Prop :=
  ∀ C : ℝ, C ≤ 0 → 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    4 * C - ε ≤ (∑ q ∈ (Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter Nat.Prime,
      ∑ _p ∈ (Finset.range (q + 1)).filter (fun p : ℕ =>
        p.Prime ∧ ⌈x⌉₊ ≤ p * q ∧ p * q ≤ ⌊upperEndpoint C x⌋₊), (1 : ℝ) / q)

def H2 : Prop :=
  ∀ C : ℝ, 0 < C → 0 < C → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
    4 * C - ε ≤ (∑ q ∈ (Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter Nat.Prime,
      ∑ _p ∈ (Finset.range (q + 1)).filter (fun p : ℕ =>
        p.Prime ∧ ⌈x⌉₊ ≤ p * q ∧ p * q ≤ ⌊upperEndpoint C x⌋₊), (1 : ℝ) / q)

theorem main : H1 → H2 → OMA.R_arxiv_2608_24930_R1.H2 := by
  intro h1 h2 C
  rcases le_or_gt C 0 with hle | hgt
  · exact h1 C hle
  · exact h2 C hgt

end OMA.R_arxiv_2608_24930_R1_H2_R1
