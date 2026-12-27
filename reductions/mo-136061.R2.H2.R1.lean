import OMAReductions.R_mo_136061_R2

/-!
Split H2 at w = 0.
-/

namespace OMA.R_mo_136061_R2_H2_R1

def H1 : Prop :=
  ∀ (w : ℝ), w ≤ 0 → ∀ (N : ℕ) (K : Set (ℝ × ℝ)), 4 ≤ N →
    0 < w → OMA.S_mo_136061.Admissible w N K →
    (∀ L : Set (ℝ × ℝ), OMA.S_mo_136061.Admissible w N L →
      MeasureTheory.volume K ≤ MeasureTheory.volume L) →
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ θ : ℝ,
      OMA.S_mo_136061.supportAt K o (φ + θ) =
        ∑ j ∈ Finset.range (N + 1), c j * Real.cos ((j : ℝ) * θ)

def H2 : Prop :=
  ∀ (w : ℝ), 0 < w → ∀ (N : ℕ) (K : Set (ℝ × ℝ)), 4 ≤ N →
    0 < w → OMA.S_mo_136061.Admissible w N K →
    (∀ L : Set (ℝ × ℝ), OMA.S_mo_136061.Admissible w N L →
      MeasureTheory.volume K ≤ MeasureTheory.volume L) →
    ∃ (o : ℝ × ℝ) (φ : ℝ) (c : ℕ → ℝ), ∀ θ : ℝ,
      OMA.S_mo_136061.supportAt K o (φ + θ) =
        ∑ j ∈ Finset.range (N + 1), c j * Real.cos ((j : ℝ) * θ)

theorem main : H1 → H2 → OMA.R_mo_136061_R2.H2 := by
  intro h1 h2 w
  rcases le_or_gt w 0 with hle | hgt
  · exact h1 w hle
  · exact h2 w hgt

end OMA.R_mo_136061_R2_H2_R1
