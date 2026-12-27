import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H2_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H2_R1_H1_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ε ≤ 1 / 1000 → ∀ᶠ H : ℕ in Filter.atTop,
    (16503 / 80000 : ℝ) - ε ≤
      ({E ∈ heightLE H | E.rank = 0}.ncard : ℝ) / (heightLE H).ncard

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ε ≤ 1 / 1000 → ∀ᶠ H : ℕ in Filter.atTop,
    (16503 / 80000 : ℝ) - ε ≤
      ({E ∈ heightLE H | E.rank = 0}.ncard : ℝ) / (heightLE H).ncard

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H2_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H2_R1_H1_R1
