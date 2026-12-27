import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R1_H1_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve Filter

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ε ≤ 1 / 1000 → ∀ᶠ H : ℕ in Filter.atTop,
    (∑ᶠ E : heightLE H, (5 : ℝ) ^ E.1.rank) / (heightLE H).ncard ≤ 6 + ε

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ε ≤ 1 / 1000 → ∀ᶠ H : ℕ in Filter.atTop,
    (∑ᶠ E : heightLE H, (5 : ℝ) ^ E.1.rank) / (heightLE H).ncard ≤ 6 + ε

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R1_H1_R1_H1_R1
