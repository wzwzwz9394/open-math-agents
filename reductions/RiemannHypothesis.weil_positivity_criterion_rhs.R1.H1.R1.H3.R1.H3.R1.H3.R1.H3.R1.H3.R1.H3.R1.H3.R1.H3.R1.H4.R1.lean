import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Complex.ExponentialBounds

-- Credit: @bigdegenenergy

namespace OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1

/-- The upper right strip just above the previous height bound. -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 113 / 2 < s.im → s.im ≤ 2839 / 50 →
    riemannZeta s ≠ 0

/-- At most one distinct zero of zeta in the whole critical strip in this height band. -/
def H2 : Prop :=
  ∀ s t : ℂ, 0 < s.re → s.re < 1 → 0 < t.re → t.re < 1 →
    2839 / 50 < s.im → s.im ≤ 121 / 2 → 2839 / 50 < t.im → t.im ≤ 121 / 2 →
    riemannZeta s = 0 → riemannZeta t = 0 → s = t

/-- The remaining part of the original region above height 60.5. -/
def H3 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re →
    s.re < 1 - 1 / (100000000000000 * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
      (Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ)) →
    121 / 2 < s.im → riemannZeta s ≠ 0

private theorem reflected_zero {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    (hz : riemannZeta s = 0) : riemannZeta (1 - (starRingEnd ℂ) s) = 0 := by
  have hs : s ≠ 0 := by
    intro h
    simp [h] at hs₀
  have hc : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos hs₀)
  have ht : 1 - s ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hz' : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_def_of_ne_zero ht, completedRiemannZeta_one_sub, hc, zero_div]
  calc
    riemannZeta (1 - (starRingEnd ℂ) s) = riemannZeta ((starRingEnd ℂ) (1 - s)) := by
      rw [map_sub, map_one]
    _ = 0 := by rw [riemannZeta_conj, hz', map_zero]

theorem main : H1 → H2 → H3 → OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro h₁ h₂ h₃ s hs_gt hs_lt him
  by_cases hhigh : 121 / 2 < s.im
  · exact h₃ s hs_gt hs_lt hhigh
  have hexp : Real.exp 1 < s.im + 16 := by
    linarith [Real.exp_one_lt_d9]
  have hlog : 1 < Real.log (s.im + 16) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  have hlog_pos : 0 < Real.log (s.im + 16) := by linarith
  have hloglog_pos : 0 < Real.log (Real.log (s.im + 16)) := Real.log_pos hlog
  have hs₁ : s.re < 1 := by
    have hd : 0 < (100000000000000 : ℝ) * (Real.log (s.im + 16)) ^ (2 / 3 : ℝ) *
        (Real.log (Real.log (s.im + 16))) ^ (1 / 3 : ℝ) := by positivity
    linarith [one_div_pos.mpr hd]
  by_cases hlow : s.im ≤ 2839 / 50
  · exact h₁ s hs_gt hs₁ him hlow
  intro hz
  let t : ℂ := 1 - (starRingEnd ℂ) s
  have hre : t.re = 1 - s.re := by simp [t]
  have him' : t.im = s.im := by simp [t]
  have hs₀ : 0 < s.re := by linarith
  have heq := h₂ s t hs₀ hs₁ (by linarith) (by linarith)
    (lt_of_not_ge hlow) (le_of_not_gt hhigh)
    (by rw [him']; exact lt_of_not_ge hlow) (by rw [him']; exact le_of_not_gt hhigh)
    hz (reflected_zero hs₀ hs₁ hz)
  linarith [congrArg Complex.re heq]

end OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
