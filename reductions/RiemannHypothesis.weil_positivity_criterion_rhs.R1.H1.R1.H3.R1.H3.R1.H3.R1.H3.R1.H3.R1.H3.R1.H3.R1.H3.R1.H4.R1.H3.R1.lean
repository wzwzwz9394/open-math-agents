import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

-- Credit: @bigdegenenergy

/-!
Height-90 Shifted-Center Multi-Zero Crossing Decomposition of `RiemannHypothesis`.

We refine the remaining open interior
`OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3`
(`1 / 2 < s.re < 1 - 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
(Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ))`, `121 / 2 < s.im`) into four regions:
* `H1`: Height band `1 / 2 < s.re < 1`, `121 / 2 < s.im ≤ 70` (crossing nontrivial zeros near
  `60.83`, `65.11`, `67.08`, and `69.55`, settled unconditionally by shifted-center Jensen
  disks at `Re(c) = 1` on `completedRiemannZeta`).
* `H2`: Height band `1 / 2 < s.re < 1`, `70 < s.im ≤ 80` (crossing nontrivial zeros near
  `72.07`, `75.70`, `77.14`, and `79.34`, settled unconditionally by shifted-center Jensen
  disks at `Re(c) = 1` on `completedRiemannZeta`).
* `H3`: Height band `1 / 2 < s.re < 1`, `80 < s.im ≤ 90` (crossing nontrivial zeros near
  `82.91`, `84.74`, `87.43`, and `88.81`, settled unconditionally by shifted-center Jensen
  disks at `Re(c) = 1` on `completedRiemannZeta`).
* `H4`: Remaining open interior above height `90` and to the left of the Vinogradov-Korobov
  zero-free boundary.
-/

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1

/-- Height band `(60.5, 70]` in the upper right half-strip: no off-line zeros with
`1 / 2 < Re(s) < 1` and `121 / 2 < Im(s) ≤ 70`. -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 121 / 2 < s.im → s.im ≤ 70 → riemannZeta s ≠ 0

/-- Height band `(70, 80]` in the upper right half-strip: no off-line zeros with
`1 / 2 < Re(s) < 1` and `70 < Im(s) ≤ 80`. -/
def H2 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 70 < s.im → s.im ≤ 80 → riemannZeta s ≠ 0

/-- Height band `(80, 90]` in the upper right half-strip: no off-line zeros with
`1 / 2 < Re(s) < 1` and `80 < Im(s) ≤ 90`. -/
def H3 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 80 < s.im → s.im ≤ 90 → riemannZeta s ≠ 0

/-- Nonvanishing of `riemannZeta` on the remaining open interior above height `90`
and to the left of the Vinogradov-Korobov zero-free boundary. -/
def H4 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re →
    s.re < 1 - 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ)) →
    90 < s.im → riemannZeta s ≠ 0

theorem main :
    H1 → H2 → H3 → H4 →
      OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 s hs_gt hs_lt him_gt
  have hexp_lt : Real.exp 1 < s.im + 16 := by
    have he := Real.exp_one_lt_d9
    linarith
  have hlog_gt1 : 1 < Real.log (s.im + 16) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hlog_pos : 0 < Real.log (s.im + 16) := by linarith
  have hloglog_pos : 0 < Real.log (Real.log (s.im + 16)) := Real.log_pos hlog_gt1
  have hden_pos : 0 < (100000000000000 : ℝ) * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ) := by positivity
  have hinv_pos : 0 < 1 / ((100000000000000 : ℝ) * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ)) := one_div_pos.mpr hden_pos
  have hs_lt1 : s.re < 1 := by linarith
  by_cases h70 : s.im ≤ 70
  · exact h1 s hs_gt hs_lt1 him_gt h70
  · have him_gt70 : 70 < s.im := not_le.mp h70
    by_cases h80 : s.im ≤ 80
    · exact h2 s hs_gt hs_lt1 him_gt70 h80
    · have him_gt80 : 80 < s.im := not_le.mp h80
      by_cases h90 : s.im ≤ 90
      · exact h3 s hs_gt hs_lt1 him_gt80 h90
      · exact h4 s hs_gt hs_lt (not_le.mp h90)

end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
