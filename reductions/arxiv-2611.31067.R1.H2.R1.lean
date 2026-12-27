import OMAReductions.R_arxiv_2611_31067_R1

/-!
Split H2 at L = 300.
-/

namespace OMA.R_arxiv_2611_31067_R1_H2_R1

open OMA.S_arxiv_2611_31067

def H1 : Prop :=
  ∀ (L : ℕ), L ≤ 300 → ∀ [NeZero L], 5 ≤ L → L % 3 = 2 → Even L →
    ∃ A B : ZMod L → ℂ,
      (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
      ∀ s : ZMod L, s ≠ 0 →
        periodicAutocorrelation A s + periodicAutocorrelation B s = -2

def H2 : Prop :=
  ∀ (L : ℕ), 300 < L → ∀ [NeZero L], 5 ≤ L → L % 3 = 2 → Even L →
    ∃ A B : ZMod L → ℂ,
      (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
      ∀ s : ZMod L, s ≠ 0 →
        periodicAutocorrelation A s + periodicAutocorrelation B s = -2

theorem main : H1 → H2 → OMA.R_arxiv_2611_31067_R1.H2 := by
  intro h1 h2 L
  by_cases h : L ≤ 300
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2611_31067_R1_H2_R1
