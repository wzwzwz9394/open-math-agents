import OMAReductions.R_arxiv_2606_03627_R1

/-!
Split H1 at e = 0.
-/

namespace OMA.R_arxiv_2606_03627_R1_H1_R1

open OMA.S_arxiv_2606_03627

def H1 : Prop :=
  ∀ e : ℝ, e ≤ 0 → 0 < e → ∃ p₀ : ℕ, ∀ (p : ℕ) (hp : p.Prime),
    letI : NeZero p := ⟨hp.ne_zero⟩
    2 < p → p₀ ≤ p → ∀ j : ZMod p, j ≠ 0 → ∀ E : Finset (VectorSpace p),
      E.card ≤ p ^ 2 → ∀ f : VectorSpace p → ℂ,
        Real.sqrt (∑ x ∈ E, ‖extension j f x‖ ^ 2) ≤
          (p : ℝ) ^ e * Real.sqrt ((∑ y ∈ sphere j, ‖f y‖ ^ 2) / ((sphere j).card : ℝ))

def H2 : Prop :=
  ∀ e : ℝ, 0 < e → 0 < e → ∃ p₀ : ℕ, ∀ (p : ℕ) (hp : p.Prime),
    letI : NeZero p := ⟨hp.ne_zero⟩
    2 < p → p₀ ≤ p → ∀ j : ZMod p, j ≠ 0 → ∀ E : Finset (VectorSpace p),
      E.card ≤ p ^ 2 → ∀ f : VectorSpace p → ℂ,
        Real.sqrt (∑ x ∈ E, ‖extension j f x‖ ^ 2) ≤
          (p : ℝ) ^ e * Real.sqrt ((∑ y ∈ sphere j, ‖f y‖ ^ 2) / ((sphere j).card : ℝ))

theorem main : H1 → H2 → OMA.R_arxiv_2606_03627_R1.H1 := by
  intro h1 h2 e
  rcases le_or_gt e 0 with hle | hgt
  · exact h1 e hle
  · exact h2 e hgt

end OMA.R_arxiv_2606_03627_R1_H1_R1
