import OMAReductions.R_arxiv_2208_14359_R1

/-!
Split H2 at a = 0.
-/

namespace OMA.R_arxiv_2208_14359_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ a : ℝ, a ≤ 0 → IsAlgebraic ℚ a → 2 < (minpoly ℚ a).natDegree →
    ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
      Filter.Tendsto (OMA.S_arxiv_2208_14359.approximation A B) Filter.atTop (nhds a) →
        (∀ n, ∃ k : ℕ,
          OMA.S_arxiv_2208_14359.approximation A B n = (GenContFract.of a).convs k) →
          Filter.Tendsto (fun n : ℕ =>
            |a - OMA.S_arxiv_2208_14359.approximation A B n| * (B n : ℝ) ^ 2 *
              Real.log (B n : ℝ))
            Filter.atTop Filter.atTop

def H2 : Prop :=
  ∀ a : ℝ, 0 < a → IsAlgebraic ℚ a → 2 < (minpoly ℚ a).natDegree →
    ∀ (A : ℕ → ℤ) (B : ℕ → ℕ), (∀ n, 0 < B n) →
      Filter.Tendsto (OMA.S_arxiv_2208_14359.approximation A B) Filter.atTop (nhds a) →
        (∀ n, ∃ k : ℕ,
          OMA.S_arxiv_2208_14359.approximation A B n = (GenContFract.of a).convs k) →
          Filter.Tendsto (fun n : ℕ =>
            |a - OMA.S_arxiv_2208_14359.approximation A B n| * (B n : ℝ) ^ 2 *
              Real.log (B n : ℝ))
            Filter.atTop Filter.atTop

theorem main : H1 → H2 → OMA.R_arxiv_2208_14359_R1.H2 := by
  intro h1 h2 a
  rcases le_or_gt a 0 with hle | hgt
  · exact h1 a hle
  · exact h2 a hgt

end OMA.R_arxiv_2208_14359_R1_H2_R1
