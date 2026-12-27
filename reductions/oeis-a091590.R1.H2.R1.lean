import OMAReductions.R_oeis_a091590_R1

namespace OMA.R_oeis_a091590_R1_H2_R1

open Filter Topology Real OMA.S_oeis_a091590

/-- Unconditional 2-adic lower bound `2^(3n) ≤ (H(10^n)).den` for `n ≥ 1`, forcing the integer-part offset `1 / log ((H(10^n)).den)` to vanish at infinity. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (1 : ℝ) / log ((H (10 ^ n)).den : ℝ)) atTop (𝓝 0)

/-- Pure partial-denominators length asymptotic normalized by `log ((H(10^n)).den)` without the `1 +` integer-part offset. -/
def H2 : Prop :=
  Tendsto
    (fun n : ℕ =>
      ((sInf {k | (GenContFract.of (H (10 ^ n))).partDens.get? k = none} : ℕ) : ℝ) /
        log ((H (10 ^ n)).den : ℝ))
    atTop (𝓝 (12 * log 2 / π ^ 2))

theorem main : H1 → H2 → OMA.R_oeis_a091590_R1.H2 := by
  intro h1 h2
  have hsum := h1.add h2
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  refine Filter.Eventually.of_forall fun n => ?_
  dsimp [OMA.S_oeis_a091590.a]
  push_cast
  ring

end OMA.R_oeis_a091590_R1_H2_R1
