import OMAReductions.R_arxiv_2408_10447_R1

/-!
Split H1 at lower = 0.
-/

namespace OMA.R_arxiv_2408_10447_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ lower : ℝ, lower ≤ 0 → 0 < lower → lower < 1 → lower * (1 - Real.log lower) = 1 / 2 →
    ∀ x : ℝ, Real.exp 1 ≤ x →
      x / Real.log x *
        (∑ j ∈ Finset.range ⌊lower * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) +
      (lower * Real.log x - (⌊lower * Real.log x⌋₊ : ℝ)) * x / Real.log x *
        (((⌊lower * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊lower * Real.log x⌋₊) ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ)

def H2 : Prop :=
  ∀ lower : ℝ, 0 < lower → 0 < lower → lower < 1 → lower * (1 - Real.log lower) = 1 / 2 →
    ∀ x : ℝ, Real.exp 1 ≤ x →
      x / Real.log x *
        (∑ j ∈ Finset.range ⌊lower * Real.log x⌋₊, (j.factorial : ℝ) / Real.log x ^ j) +
      (lower * Real.log x - (⌊lower * Real.log x⌋₊ : ℝ)) * x / Real.log x *
        (((⌊lower * Real.log x⌋₊).factorial : ℝ) / Real.log x ^ ⌊lower * Real.log x⌋₊) ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ)

theorem main : H1 → H2 → OMA.R_arxiv_2408_10447_R1.H1 := by
  intro h1 h2 lower
  rcases le_or_gt lower 0 with hle | hgt
  · exact h1 lower hle
  · exact h2 lower hgt

end OMA.R_arxiv_2408_10447_R1_H1_R1
