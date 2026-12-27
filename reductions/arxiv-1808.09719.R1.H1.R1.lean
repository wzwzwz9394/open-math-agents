import OMAReductions.R_arxiv_1808_09719_R1

/-!
Split H1 at x = 0.
-/

namespace OMA.R_arxiv_1808_09719_R1_H1_R1

open Filter Topology

def H1 : Prop :=
  ∀ x : ℝ, x ≤ 0 → IsAlgebraic ℚ x → 2 < (minpoly ℚ x).natDegree →
    ∃ y : ℝ, Tendsto (OMA.S_arxiv_1808_09719.jimmApproximation x) atTop (nhds y)

def H2 : Prop :=
  ∀ x : ℝ, 0 < x → IsAlgebraic ℚ x → 2 < (minpoly ℚ x).natDegree →
    ∃ y : ℝ, Tendsto (OMA.S_arxiv_1808_09719.jimmApproximation x) atTop (nhds y)

theorem main : H1 → H2 → OMA.R_arxiv_1808_09719_R1.H1 := by
  intro h1 h2 x
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 x hle
  · exact h2 x hgt

end OMA.R_arxiv_1808_09719_R1_H1_R1
