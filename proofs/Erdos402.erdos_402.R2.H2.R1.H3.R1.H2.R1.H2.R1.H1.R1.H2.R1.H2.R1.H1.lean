import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @MonMothma1ABY
-- H1 := ∀ x : ℝ, 900000000000000000 ≤ x →     ∃ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0) ∧       (∫ t in (0:ℝ)..1, |x * (exp (0.0000000000154*t) + exp (-(0.0000000000154*t))) -         (psi (x * exp (0.0000000000154*t)) + psi (x * exp (-(0.0000000000154*t)))) - 4 -         ∑ z ∈ S, ((analyticOrderNatAt riemannZeta z * (x:ℂ)^z / z) *           (Complex.exp (0.0000000000154*z*t) + Complex.exp (-(0.0000000000154*z*t)))).re|) ≤ 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4.R1.H2.R1.H3.lean (via LTS Wiki)
-- Credit: @gearashi
-- Source: https://github.com/kimihiro64/PrimeNumberTheoremAnd/tree/f8f58c749d6cde8a641348fcd5e4702993651cd6/PrimeNumberTheoremAnd
-- Source: https://github.com/kimihiro64/Robin1984/tree/acab1a31f31e0499518a4416b63281e0b4838f9c/Robin1984/NicolasLandau
/-!
# A finite zero approximation for the two shifts of Chebyshev's ψ

We prove an unconditional explicit formula in mean square after putting u = 1/y.
The weight u² makes the corrected prime sum square integrable on (0,1]. Removing
the zeros of ξ in a finite disk and estimating the remaining analytic logarithm
gives the partial fractions needed for its Mellin moments.

The zero sums converge strongly in L². Each real cross term is bounded below
by a negative multiple of the product of two summable charges. Thus a corrected
squared norm is monotone, and moment convergence bounds it and identifies the
limit by polynomial density. A single finite sum then works on both short arcs.
The elementary correction and the mean square error cost at most 1/2 per arc.

## Sources for the preliminary growth and logarithmic derivative identities

The following preliminary sections are adapted and abridged from the cited port of
PrimeNumberTheoremAnd and of Robin1984 by Jonas Whidden and contributors.
Copyright (c) 2026 Matteo Cipollina, Copyright (c) 2025 Stefan Kebekus, Copyright (c) 2026 Jonas Whidden.
Apache License 2.0. The comment before each section names the module it comes from.


We retain the growth, completion and derivative identities and the digamma series.
The finite disk argument and the mean square proof begin in LocalFormula.
-/
-- Module PrimeNumberTheoremAnd.IEANTN.HadamardLogDerivative
section
namespace Kadiri
open Complex
/-- The pole factor in the completed zeta function. -/
noncomputable def zetaPoleFactor (s : ℂ) : ℂ :=
  s - 1
/-- The archimedean exponential factor `π^{-s/2}`, written as an exponential
to expose its logarithmic derivative directly. -/
noncomputable def zetaPiFactor (s : ℂ) : ℂ :=
  Complex.exp (-(s / 2) * (Real.log Real.pi : ℂ))
/-- The gamma factor in the Kadiri normalization of the completed zeta function. -/
noncomputable def zetaGammaFactor (s : ℂ) : ℂ :=
  Gamma (s / 2 + 1)
/-- The Kadiri normalization of the completed zeta factor:
`(s - 1) π^{-s/2} Γ(s/2+1) ζ(s)`. -/
noncomputable def completedZetaFactor (s : ℂ) : ℂ :=
  zetaPoleFactor s * zetaPiFactor s * zetaGammaFactor s * riemannZeta s
theorem logDeriv_zetaPoleFactor (s : ℂ) :
    logDeriv zetaPoleFactor s = 1 / (s - 1) := by
  unfold zetaPoleFactor
  rw [logDeriv_apply]
  simp
theorem logDeriv_zetaPiFactor (s : ℂ) :
    logDeriv zetaPiFactor s = -(1 / 2 : ℂ) * Real.log Real.pi := by
  unfold zetaPiFactor
  rw [show (fun s : ℂ => Complex.exp (-(s / 2) * (Real.log Real.pi : ℂ))) =
      Complex.exp ∘ (fun s : ℂ => -(s / 2) * (Real.log Real.pi : ℂ)) by rfl]
  rw [logDeriv_comp]
  · simp
  · fun_prop
  · fun_prop
theorem logDeriv_zetaGammaFactor (s : ℂ)
    (hΓdiff : ∀ m : ℕ, s / 2 + 1 ≠ -m) :
    logDeriv zetaGammaFactor s = (1 / 2 : ℂ) * digamma (s / 2 + 1) := by
  unfold zetaGammaFactor
  rw [show (fun s : ℂ => Gamma (s / 2 + 1)) =
      Gamma ∘ (fun s : ℂ => s / 2 + 1) by rfl]
  rw [logDeriv_comp]
  · simp [digamma_def]
    ring
  · exact differentiableAt_Gamma _ hΓdiff
  · fun_prop
theorem logDeriv_completedZetaFactor (s : ℂ)
    (hs1 : s ≠ 1)
    (hΓdiff : ∀ m : ℕ, s / 2 + 1 ≠ -m)
    (hΓ : zetaGammaFactor s ≠ 0)
    (hζ : riemannZeta s ≠ 0) :
    logDeriv completedZetaFactor s =
      1 / (s - 1)
      - (1 / 2 : ℂ) * Real.log Real.pi
      + (1 / 2 : ℂ) * digamma (s / 2 + 1)
      + deriv riemannZeta s / riemannZeta s := by
  have hpole : zetaPoleFactor s ≠ 0 := by
    simp [zetaPoleFactor, sub_ne_zero, hs1]
  have hpi : zetaPiFactor s ≠ 0 := by
    simp [zetaPiFactor]
  have hpole_diff : DifferentiableAt ℂ zetaPoleFactor s := by
    unfold zetaPoleFactor
    fun_prop
  have hpi_diff : DifferentiableAt ℂ zetaPiFactor s := by
    unfold zetaPiFactor
    fun_prop
  have hgamma_diff : DifferentiableAt ℂ zetaGammaFactor s := by
    unfold zetaGammaFactor
    exact (differentiableAt_Gamma _ hΓdiff).comp s (by fun_prop)
  have hzeta_diff : DifferentiableAt ℂ riemannZeta s :=
    differentiableAt_riemannZeta hs1
  unfold completedZetaFactor
  rw [logDeriv_mul]
  · rw [logDeriv_mul]
    · rw [logDeriv_mul]
      · rw [logDeriv_zetaPoleFactor, logDeriv_zetaPiFactor,
          logDeriv_zetaGammaFactor s hΓdiff, logDeriv_apply]
        ring
      · exact hpole
      · exact hpi
      · exact hpole_diff
      · exact hpi_diff
    · exact mul_ne_zero hpole hpi
    · exact hΓ
    · exact hpole_diff.mul hpi_diff
    · exact hgamma_diff
  · exact mul_ne_zero (mul_ne_zero hpole hpi) hΓ
  · exact hζ
  · exact (hpole_diff.mul hpi_diff).mul hgamma_diff
  · exact hzeta_diff
/-- Kadiri-facing algebraic bridge from the completed zeta factor to `-ζ'/ζ`. -/
theorem neg_zeta_logDeriv_eq_neg_completedZeta_logDeriv
    (s : ℂ)
    (hs1 : s ≠ 1)
    (hΓdiff : ∀ m : ℕ, s / 2 + 1 ≠ -m)
    (hΓ : zetaGammaFactor s ≠ 0)
    (hζ : riemannZeta s ≠ 0) :
    -deriv riemannZeta s / riemannZeta s =
      -logDeriv completedZetaFactor s
      + 1 / (s - 1)
      - (1 / 2 : ℂ) * Real.log Real.pi
      + (1 / 2 : ℂ) * digamma (s / 2 + 1) := by
  rw [logDeriv_completedZetaFactor s hs1 hΓdiff hΓ hζ]
  ring
/-- Kadiri-facing bridge after a Hadamard log-derivative formula has been supplied. -/
theorem neg_zeta_logDeriv_eq_of_completed_hadamard_logDeriv
    (s B Z : ℂ)
    (hs1 : s ≠ 1)
    (hΓdiff : ∀ m : ℕ, s / 2 + 1 ≠ -m)
    (hΓ : zetaGammaFactor s ≠ 0)
    (hζ : riemannZeta s ≠ 0)
    (hHad : logDeriv completedZetaFactor s = B + Z) :
    -deriv riemannZeta s / riemannZeta s =
      -B - Z
      + 1 / (s - 1)
      - (1 / 2 : ℂ) * Real.log Real.pi
      + (1 / 2 : ℂ) * digamma (s / 2 + 1) := by
  rw [neg_zeta_logDeriv_eq_neg_completedZeta_logDeriv s hs1 hΓdiff hΓ hζ, hHad]
  ring
end Kadiri
end
namespace Complex
lemma norm_sub_one_le_one_add_norm (z : ℂ) : ‖z - 1‖ ≤ 1 + ‖z‖ := by
  have hone : ‖(1 : ℂ)‖ = (1 : ℝ) := by simp
  simpa [hone, add_comm] using norm_sub_le z (1 : ℂ)
end Complex
namespace Real
theorem le_exp_self (x : ℝ) : x ≤ exp x :=
  le_trans (by linarith : x ≤ x + 1) (add_one_le_exp x)
theorem sq_le_exp_const_mul_rpow {b r : ℝ} (hb : 0 < b) (hr : 1 ≤ r) :
    r ^ 2 ≤ exp ((4 / b) * r ^ b) := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hcoeff2 : 0 ≤ (2 / b : ℝ) := by positivity
  have hcoeff4 : 0 ≤ (4 / b : ℝ) := by positivity
  have hlog_le : log r ≤ (2 / b) * r ^ (b / 2) := by
    have hle_exp : (b / 2) * log r ≤ exp ((b / 2) * log r) := le_exp_self _
    calc
      log r = (2 / b) * ((b / 2) * log r) := by
        field_simp [ne_of_gt hb]
      _ ≤ (2 / b) * exp ((b / 2) * log r) :=
        mul_le_mul_of_nonneg_left hle_exp hcoeff2
      _ = (2 / b) * r ^ (b / 2) := by
        simp [rpow_def_of_pos hrpos, mul_comm]
  have hpow_le : r ^ (b / 2) ≤ r ^ b :=
    rpow_le_rpow_of_exponent_le hr (by linarith)
  have hlog_sq : log (r ^ 2) ≤ (4 / b) * r ^ b := by
    calc
      log (r ^ 2) = 2 * log r := by
        simp [log_pow]
      _ ≤ 2 * ((2 / b) * r ^ (b / 2)) :=
        mul_le_mul_of_nonneg_left hlog_le (by norm_num)
      _ = (4 / b) * r ^ (b / 2) := by ring
      _ ≤ (4 / b) * r ^ b :=
        mul_le_mul_of_nonneg_left hpow_le hcoeff4
  have hsq_pos : 0 < r ^ 2 := by positivity
  rw [← exp_log hsq_pos]
  exact exp_le_exp.2 hlog_sq
end Real
-- Module PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order
section
section
noncomputable section
open Set Filter Asymptotics
open scoped Topology BigOperators
namespace Complex.Hadamard
/-- An entire function has order at most `ρ` if it satisfies the `ε`-family growth bound used in
this formalization.
For every `ε > 0`, the norm is bounded by an exponential of order `ρ + ε`. This formulation is
the convenient finite-order input for the Jensen/counting estimates used in the Hadamard
factorization pipeline. -/
def EntireOfOrderAtMost (ρ : ℝ) (f : ℂ → ℂ) : Prop :=
    Differentiable ℂ f ∧ ∀ ε : ℝ, 0 < ε →
  ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε))
namespace EntireOfOrderAtMost
theorem differentiable {ρ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f) :
    Differentiable ℂ f :=
  h.1
theorem exists_bound {ρ ε : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε)) :=
  h.2 ε hε
end EntireOfOrderAtMost
end Complex.Hadamard
end
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.CompletedXi
section
section
noncomputable section
open Complex
namespace Complex
/-- The classical entire Riemann xi function, defined using the pole-removed completed zeta
function `Λ₀`.
Away from `0` and `1`, this agrees with `s * (s - 1) * completedRiemannZeta s / 2`; see
`riemannXi_eq_mul_completedRiemannZeta`. -/
noncomputable def riemannXi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
/-- The normalization value `ξ(0) = 1 / 2`, immediate from the pole-removed definition. -/
theorem riemannXi_zero : riemannXi 0 = 1 / 2 := by
  simp [riemannXi]
/-- The Riemann xi function is not identically zero. -/
theorem riemannXi_nontrivial : ∃ s : ℂ, riemannXi s ≠ 0 := by
  refine ⟨0, ?_⟩
  simp [riemannXi_zero]
/-- The Riemann xi function is entire. -/
theorem differentiable_riemannXi : Differentiable ℂ riemannXi := by
  exact (((differentiable_id.mul (differentiable_id.sub (differentiable_const (1 : ℂ)))).mul
    differentiable_completedZeta₀).add (differentiable_const (1 : ℂ))).div_const 2
/-- Away from the poles of `completedRiemannZeta`, `riemannXi` is the classical product
`s * (s - 1) * completedRiemannZeta s / 2`. -/
theorem riemannXi_eq_mul_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannXi s = s * (s - 1) * completedRiemannZeta s / 2 := by
  rw [riemannXi, completedRiemannZeta_eq]
  have h1ms : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp [hs0, h1ms]
  ring
/-- Functional equation for the Riemann xi function. -/
theorem riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  rw [riemannXi, riemannXi, completedRiemannZeta₀_one_sub]
  ring
end Complex
end
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Basic
section
section
namespace Complex
/-- A continuous complex-valued function is bounded on a closed ball. -/
lemma exists_norm_bound_on_closedBall {f : ℂ → ℂ} {R : ℝ}
    (hcont : ContinuousOn f (Metric.closedBall (0 : ℂ) R)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ M := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  exact (hM z (Metric.mem_closedBall.mpr (by simpa using hz))).trans (le_max_left _ _)
/-- If `a < re z`, nested open balls around `z` stay in the half-plane `re · ≥ a`. -/
theorem exists_pos_radius_forall_mem_ball_re_ge {z₀ : ℂ} {a : ℝ} (ha : a < z₀.re) :
    ∃ δ > 0, ∀ (x y : ℂ), dist x z₀ < δ → dist y x < δ → a ≤ y.re := by
  set δ : ℝ := (z₀.re - a) / 2 with hδdef
  have hpos : 0 < z₀.re - a := sub_pos.mpr ha
  have hδpos : 0 < δ := by simpa [hδdef] using half_pos hpos
  refine ⟨δ, hδpos, ?_⟩
  intro x y hx hy
  have htri : dist y z₀ ≤ dist y x + dist x z₀ := dist_triangle y x z₀
  have hsumlt : dist y x + dist x z₀ < δ + δ := add_lt_add hy hx
  have hnorm_lt : ‖y - z₀‖ < δ + δ := by simpa [dist_eq_norm] using lt_of_le_of_lt htri hsumlt
  have hdeltaSum : δ + δ = z₀.re - a := by simp [hδdef, add_halves]
  have hnorm_lt_re : ‖y - z₀‖ < z₀.re - a := by simpa [hdeltaSum] using hnorm_lt
  have h_eps_lt : a < z₀.re - ‖y - z₀‖ := by
    have hsum' : a + ‖y - z₀‖ < z₀.re := by
      simpa [add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using
        (add_lt_add_left hnorm_lt_re a)
    simpa [lt_sub_iff_add_lt] using hsum'
  have hre_lower : -‖y - z₀‖ ≤ (y - z₀).re := (abs_le.mp (abs_re_le_norm (y - z₀))).1
  have hyge : z₀.re - ‖y - z₀‖ ≤ y.re := by
    have h' : z₀.re + (-‖y - z₀‖) ≤ z₀.re + (y - z₀).re := add_le_add_right hre_lower z₀.re
    have h'' : z₀.re + (y - z₀).re = y.re := by
      simp [sub_eq_add_neg]
    simpa [sub_eq_add_neg, h''] using h'
  exact le_of_lt (lt_of_lt_of_le h_eps_lt hyge)
end Complex
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.IntegralBounds
section
open Real Complex Set MeasureTheory
section
noncomputable section
namespace Real
namespace Gamma
/-- For `x ∈ [1, 2]`, `Γ(x) ≤ 1` since `Γ(1) = Γ(2) = 1` and the function is convex. -/
theorem le_one_of_mem_Icc {x : ℝ} (hlo : 1 ≤ x) (hhi : x ≤ 2) : Gamma x ≤ 1 := by
  have h_convex := Real.convexOn_Gamma
  have h1 : Gamma 1 = 1 := Gamma_one
  have h2 : Gamma 2 = 1 := Gamma_two
  let t := 2 - x
  have ht_nonneg : 0 ≤ t := by linarith
  have hx_conv : x = t * 1 + (1 - t) * 2 := by field_simp [t]; ring
  have := h_convex.2 (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
    ht_nonneg (by linarith : 0 ≤ 1 - t) (by ring : t + (1 - t) = 1)
  rw [smul_eq_mul, smul_eq_mul] at this
  calc
    Gamma x = Gamma (t * 1 + (1 - t) * 2) := by rw [hx_conv]
    _ ≤ t * Gamma 1 + (1 - t) * Gamma 2 := this
    _ = 1 := by rw [h1, h2]; ring
end Gamma
end Real
namespace Complex
namespace Gamma
/-- The Euler integral gives `‖Γ z‖ ≤ Γ (re z)` for `0 < re z`; compare [DLMF], §5.2.1. -/
theorem norm_le_Gamma_re {z : ℂ} (hz : 0 < z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  have h_norm_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖((-t).exp : ℂ) * (t : ℂ) ^ (z - 1)‖ = Real.exp (-t) * t ^ (z.re - 1) := by
    intro t ht
    have hcpow : ‖(t : ℂ) ^ (z - 1)‖ = t ^ (z.re - 1) := by
      simpa using norm_cpow_eq_rpow_re_of_pos ht (z - 1)
    simp [norm_exp, hcpow]
  calc
    ‖GammaIntegral z‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖((-t).exp : ℂ) * (t : ℂ) ^ (z - 1)‖ := by
          unfold GammaIntegral
          exact norm_integral_le_integral_norm _
    _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (z.re - 1) := by
          exact setIntegral_congr_fun measurableSet_Ioi h_norm_eq
/-- For `1 ≤ re z ≤ 2`, `‖Γ z‖ ≤ 1`. -/
theorem norm_le_one {z : ℂ} (hlo : 1 ≤ z.re) (hhi : z.re ≤ 2) : ‖Gamma z‖ ≤ 1 := by
  have hz_pos : 0 < z.re := by linarith
  calc
    ‖Gamma z‖ ≤ Real.Gamma z.re := norm_le_Gamma_re hz_pos
    _ ≤ 1 := Real.Gamma.le_one_of_mem_Icc hlo hhi
end Gamma
end Complex
end
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.GammaStirlingAux
section
section
open Complex
open scoped Topology BigOperators
namespace Stirling.GammaAux
/-- If `0 < a < re s`, then subtracting `a` from `s` does not increase the norm. -/
lemma norm_sub_real_le {s : ℂ} {a : ℝ} (ha_pos : 0 < a) (ha_lt : a < s.re) : ‖s - a‖ ≤ ‖s‖ := by
  have h_sq : (s.re - a) ^ 2 ≤ s.re ^ 2 := by nlinarith
  have h1 : Complex.normSq (s - a) ≤ Complex.normSq s := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
               Complex.sub_im, Complex.ofReal_im, sub_zero]
    linarith [sq_nonneg s.im]
  calc
    ‖s - a‖ = Real.sqrt (Complex.normSq (s - a)) := by
      rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt (Complex.normSq s) := Real.sqrt_le_sqrt h1
    _ = ‖s‖ := by
      rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
/-- For s : ℂ and k : ℕ with k + 1 < Re(s), we have |s - 1 - k| ≤ |s|. -/
lemma norm_shift_le {s : ℂ} {k : ℕ} (hk : (k : ℝ) + 1 < s.re) : ‖s - 1 - k‖ ≤ ‖s‖ := by
  have ha_pos : (0 : ℝ) < 1 + k := by linarith
  have ha_lt : (1 : ℝ) + k < s.re := by linarith
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
    norm_sub_real_le (s := s) (a := (1 + k : ℝ)) ha_pos ha_lt
/-- Product bound: |∏_{k < m} (s-1-k)| ≤ |s|^m -/
lemma prod_norm_le_pow {s : ℂ} {m : ℕ} (h : ∀ k < m, (k : ℝ) + 1 < s.re) :
    ‖∏ k ∈ Finset.range m, (s - 1 - k)‖ ≤ ‖s‖ ^ m := by
  calc ‖∏ k ∈ Finset.range m, (s - 1 - k)‖
      = ∏ k ∈ Finset.range m, ‖s - 1 - k‖ := norm_prod _ _
    _ ≤ ∏ _k ∈ Finset.range m, ‖s‖ := by
        apply Finset.prod_le_prod (fun k _ => norm_nonneg _)
        intro k hk; exact norm_shift_le (h k (Finset.mem_range.mp hk))
    _ = ‖s‖ ^ m := by rw [Finset.prod_const, Finset.card_range]
lemma Gamma_iterate {s : ℂ} {n : ℕ} (hs : ∀ k < n, s - 1 - k ≠ 0) :
    Complex.Gamma s = Complex.Gamma (s - n) * ∏ k ∈ Finset.range n, (s - 1 - k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h_prev : ∀ k < m, s - 1 - k ≠ 0 := fun k hk => hs k (Nat.lt_succ_of_lt hk)
    have h_curr : s - 1 - m ≠ 0 := hs m (Nat.lt_succ_self m)
    have h_func : Complex.Gamma (s - m) = (s - m - 1) * Complex.Gamma (s - m - 1) := by
      have h_ne : s - ↑m - 1 ≠ 0 := by convert h_curr using 1; ring
      have := Complex.Gamma_add_one (s - m - 1) h_ne
      simp only [sub_add_cancel] at this
      exact this
    have h_cast : s - ↑(m + 1) = s - m - 1 := by simp only [Nat.cast_add, Nat.cast_one]; ring
    have h_prod_eq : (s - m - 1) * ∏ k ∈ Finset.range m, (s - 1 - k) =
        ∏ k ∈ Finset.range (m + 1), (s - 1 - k) := by
      rw [Finset.prod_range_succ]; ring
    calc
      Complex.Gamma s
          = Complex.Gamma (s - m) * ∏ k ∈ Finset.range m, (s - 1 - k) := ih h_prev
      _ = (s - m - 1) * Complex.Gamma (s - m - 1)
            * ∏ k ∈ Finset.range m, (s - 1 - k) := by
          rw [h_func]
      _ = Complex.Gamma (s - m - 1) *
            ((s - m - 1) * ∏ k ∈ Finset.range m, (s - 1 - k)) := by
          ring
      _ = Complex.Gamma (s - m - 1) * ∏ k ∈ Finset.range (m + 1), (s - 1 - k) := by
          rw [h_prod_eq]
      _ = Complex.Gamma (s - ↑(m + 1)) * ∏ k ∈ Finset.range (m + 1), (s - 1 - k) := by
          rw [← h_cast]
end Stirling.GammaAux
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.StripBounds
section
section
noncomputable section
open Complex Real Set Metric
namespace Real.Stirling
/-- For `x ≥ 1`, `log (1 + x) ≥ log 2`. -/
lemma log_one_add_ge_log_two {x : ℝ} (hx : 1 ≤ x) :
    Real.log 2 ≤ Real.log (1 + x) := by
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hle : (2 : ℝ) ≤ 1 + x := by linarith
  exact Real.log_le_log h₂ hle
/-- For `x ≥ 1`, `log 2 ≤ x * log (1 + x)`. -/
lemma log_two_le_mul_log_one_add {x : ℝ} (hx : 1 ≤ x) :
    Real.log 2 ≤ x * Real.log (1 + x) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog2_le := log_one_add_ge_log_two hx
  have hx_mul : x * Real.log 2 ≤ x * Real.log (1 + x) :=
    mul_le_mul_of_nonneg_left hlog2_le (by linarith)
  have hx_ge : Real.log 2 ≤ x * Real.log 2 := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hx hlog2_pos.le
  exact le_trans hx_ge hx_mul
/-- For `x ≥ 1`, `log 3 ≤ (log 3 / log 2) * log (1 + x)`. -/
lemma log_three_le_coef_mul_log_one_add {x : ℝ} (hx : 1 ≤ x) :
    Real.log 3 ≤ (Real.log 3 / Real.log 2) * Real.log (1 + x) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hcoef_nonneg : 0 ≤ Real.log 3 / Real.log 2 := div_nonneg hlog3_pos.le hlog2_pos.le
  have hscaled :
      (Real.log 3 / Real.log 2) * Real.log 2 ≤
        (Real.log 3 / Real.log 2) * Real.log (1 + x) :=
    mul_le_mul_of_nonneg_left (log_one_add_ge_log_two hx) hcoef_nonneg
  simpa [div_mul_cancel₀ _ hlog2_ne] using hscaled
/-- Absorbs the `s ↦ s/2 + 1` shift in half-plane Stirling bounds. -/
noncomputable def half_shift_log_constant : ℝ :=
  (3 / 2 : ℝ) * (Real.log 3 / Real.log 2 + 1)
lemma half_shift_log_constant_pos : 0 < half_shift_log_constant := by
  have hthree : 0 < (3 / 2 : ℝ) := by norm_num
  have hcoef : 0 < Real.log 3 / Real.log 2 + 1 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    have hcoef_nonneg : 0 ≤ Real.log 3 / Real.log 2 :=
      div_nonneg hlog3_pos.le hlog2_pos.le
    linarith
  simpa [half_shift_log_constant] using mul_pos hthree hcoef
end Real.Stirling
namespace Complex.Gamma
open Real
/-- For `‖s‖ ≥ 1`, `‖s + 1‖ ≤ 2 * ‖s‖`. -/
lemma norm_add_one_le_two_mul_norm {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖s + 1‖ ≤ 2 * ‖s‖ := by
  have h1 : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s (1 : ℂ)
  nlinarith [h1, hs]
/-- For `‖s‖ ≥ 1`, `‖s/2 + 1‖ ≤ (3/2) * ‖s‖`. -/
lemma norm_div_two_add_one_le_three_halves_mul {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖s / 2 + 1‖ ≤ (3 / 2) * ‖s‖ := by
  have h1 : ‖s / 2 + 1‖ ≤ ‖s / 2‖ + 1 := by simpa using norm_add_le (s / 2) (1 : ℂ)
  have h1' : ‖s / 2 + 1‖ ≤ ‖s‖ / 2 + 1 := by simpa using h1
  nlinarith [h1', hs]
/-- For `‖s‖ ≥ 1`, `log(1 + ‖s + 1‖) ≤ log 2 + log(1 + ‖s‖)`. -/
lemma log_one_add_norm_add_one_le {s : ℂ} (hs : 1 ≤ ‖s‖) :
    Real.log (1 + ‖s + 1‖) ≤ Real.log 2 + Real.log (1 + ‖s‖) := by
  have hpos : 0 < (1 + ‖s + 1‖ : ℝ) := by linarith [norm_nonneg (s + 1)]
  have hle : (1 + ‖s + 1‖ : ℝ) ≤ 2 * (1 + ‖s‖) := by
    have hn : ‖s + 1‖ ≤ ‖s‖ + 1 := by simpa using norm_add_le s (1 : ℂ)
    nlinarith [hn, hs]
  have hlog' : Real.log (1 + ‖s + 1‖) ≤ Real.log (2 * (1 + ‖s‖)) :=
    Real.log_le_log hpos (by linarith)
  have hmul : Real.log (2 * (1 + ‖s‖)) = Real.log 2 + Real.log (1 + ‖s‖) := by
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    have h1 : (1 + ‖s‖ : ℝ) ≠ 0 := by linarith [norm_nonneg s]
    simpa [mul_assoc] using Real.log_mul h2 h1
  simpa [hmul] using hlog'
/-- For `‖s‖ ≥ 1`, `log(1 + ‖s/2 + 1‖) ≤ log 3 + log(1 + ‖s‖)`. -/
lemma log_one_add_norm_div_two_add_one_le {s : ℂ} (hs : 1 ≤ ‖s‖) :
    Real.log (1 + ‖s / 2 + 1‖) ≤ Real.log 3 + Real.log (1 + ‖s‖) := by
  have hpos : 0 < (1 + ‖s / 2 + 1‖ : ℝ) := by linarith [norm_nonneg (s / 2 + 1)]
  have hle : (1 + ‖s / 2 + 1‖ : ℝ) ≤ 3 * (1 + ‖s‖) := by
    nlinarith [norm_div_two_add_one_le_three_halves_mul hs]
  have hlog' : Real.log (1 + ‖s / 2 + 1‖) ≤ Real.log (3 * (1 + ‖s‖)) :=
    Real.log_le_log hpos (by linarith)
  have hmul : Real.log (3 * (1 + ‖s‖)) = Real.log 3 + Real.log (1 + ‖s‖) := by
    have h3 : (3 : ℝ) ≠ 0 := by norm_num
    have h1 : (1 + ‖s‖ : ℝ) ≠ 0 := by linarith [norm_nonneg s]
    simpa [mul_assoc] using Real.log_mul h3 h1
  simpa [hmul] using hlog'
/-- For `‖s‖ ≥ 1`, the `s ↦ s + 1` shift in the Stirling exponent is absorbed by a factor `4`. -/
lemma norm_mul_log_shift_add_one_bound {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖s + 1‖ * Real.log (1 + ‖s + 1‖) ≤ 4 * (‖s‖ * Real.log (1 + ‖s‖)) := by
  have hlog2_le := Real.Stirling.log_one_add_ge_log_two hs
  have hlog_add_le : Real.log (1 + ‖s + 1‖) ≤ 2 * Real.log (1 + ‖s‖) := by
    nlinarith [log_one_add_norm_add_one_le hs, hlog2_le]
  have hlog_nonneg : 0 ≤ Real.log (1 + ‖s + 1‖) :=
    Real.log_nonneg (by linarith [norm_nonneg (s + 1)])
  calc
    ‖s + 1‖ * Real.log (1 + ‖s + 1‖)
        ≤ (2 * ‖s‖) * Real.log (1 + ‖s + 1‖) :=
          mul_le_mul_of_nonneg_right (norm_add_one_le_two_mul_norm hs) hlog_nonneg
    _ ≤ (2 * ‖s‖) * (2 * Real.log (1 + ‖s‖)) :=
          mul_le_mul_of_nonneg_left hlog_add_le (by positivity)
    _ = 4 * (‖s‖ * Real.log (1 + ‖s‖)) := by ring
/-- For `‖s‖ ≥ 1`, the `s ↦ s/2 + 1` shift in the half-plane Stirling exponent. -/
lemma norm_mul_log_shift_half_bound {s : ℂ} (hs : 1 ≤ ‖s‖) :
    ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖) ≤
      Real.Stirling.half_shift_log_constant * (‖s‖ * Real.log (1 + ‖s‖)) := by
  have hlog_nonneg : 0 ≤ Real.log (1 + ‖s / 2 + 1‖) :=
    Real.log_nonneg (by linarith [norm_nonneg (s / 2 + 1)])
  have hlog_w' :
      Real.log (1 + ‖s / 2 + 1‖) ≤
        (Real.log 3 / Real.log 2 + 1) * Real.log (1 + ‖s‖) := by
    nlinarith [log_one_add_norm_div_two_add_one_le hs,
      Real.Stirling.log_three_le_coef_mul_log_one_add hs]
  calc
    ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)
        ≤ ((3 / 2 : ℝ) * ‖s‖) * Real.log (1 + ‖s / 2 + 1‖) :=
          mul_le_mul_of_nonneg_right (norm_div_two_add_one_le_three_halves_mul hs) hlog_nonneg
    _ ≤ Real.Stirling.half_shift_log_constant * (‖s‖ * Real.log (1 + ‖s‖)) := by
      have hstep2 :
          ((3 / 2 : ℝ) * ‖s‖) * Real.log (1 + ‖s / 2 + 1‖) ≤
            ((3 / 2 : ℝ) * ‖s‖) * ((Real.log 3 / Real.log 2 + 1) * Real.log (1 + ‖s‖)) :=
        mul_le_mul_of_nonneg_left hlog_w' (by positivity)
      have hEq :
          ((3 / 2 : ℝ) * ‖s‖) * ((Real.log 3 / Real.log 2 + 1) * Real.log (1 + ‖s‖)) =
            Real.Stirling.half_shift_log_constant * (‖s‖ * Real.log (1 + ‖s‖)) := by
        simp [Real.Stirling.half_shift_log_constant, mul_assoc, mul_left_comm, mul_comm]
      exact le_trans hstep2 (by simp [hEq])
/-- From `Γ(z + 1) = z Γ(z)` and `1/2 ≤ ‖z‖`, bound `‖Γ(z)‖` by `2 * ‖Γ(z + 1)‖`. -/
lemma norm_Gamma_le_two_mul_norm_Gamma_add_one {z : ℂ} (hz : z ≠ 0) (hz_lb : (1 / 2 : ℝ) ≤ ‖z‖) :
    ‖Gamma z‖ ≤ 2 * ‖Gamma (z + 1)‖ := by
  have hfunc := Gamma_add_one z hz
  have hnorm_mul : ‖Gamma (z + 1)‖ = ‖z‖ * ‖Gamma z‖ := by
    calc
      ‖Gamma (z + 1)‖ = ‖z * Gamma z‖ := by simp [hfunc]
      _ = ‖z‖ * ‖Gamma z‖ := by simp
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz_lb
  have hz_ne : ‖z‖ ≠ 0 := ne_of_gt hz_pos
  have h_inv : 1 / ‖z‖ ≤ (2 : ℝ) := by
    have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
    simpa using one_div_le_one_div_of_le hhalf_pos hz_lb
  have : ‖Gamma z‖ = ‖Gamma (z + 1)‖ / ‖z‖ := by
    calc
      ‖Gamma z‖ = (‖z‖ * ‖Gamma z‖) / ‖z‖ := by field_simp [hz_ne]
      _ = ‖Gamma (z + 1)‖ / ‖z‖ := by simp [hnorm_mul]
  rw [this, div_eq_mul_inv]
  have :
      (‖Gamma (z + 1)‖ : ℝ) * (1 / ‖z‖) ≤ ‖Gamma (z + 1)‖ * 2 :=
    mul_le_mul_of_nonneg_left h_inv (norm_nonneg _)
  simpa [mul_assoc, mul_left_comm, mul_comm] using this
/-- For `re s ≥ 1`, `‖Γ(s)‖` is bounded by a polynomial in `‖s‖`. -/
theorem norm_bound_re_ge_one :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, 1 ≤ s.re →
        ‖Gamma s‖ ≤ C * (1 + ‖s‖) ^ (‖s‖ + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  intro s hs_re
  classical
  by_cases hs_small : s.re < 2
  ·
    have hΓ : ‖Gamma s‖ ≤ 1 := Complex.Gamma.norm_le_one hs_re
      (le_of_lt hs_small)
    have hpow : (1 : ℝ) ≤ (1 + ‖s‖) ^ (‖s‖ + 1) := by
      have hbase : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
      have hexp : (0 : ℝ) ≤ ‖s‖ + 1 := by linarith [norm_nonneg s]
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hbase hexp
      simpa [Real.one_rpow] using h
    simpa [one_mul] using le_trans hΓ hpow
  ·
    have hs_ge_two : 2 ≤ s.re := le_of_not_gt hs_small
    let m : ℕ := ⌊s.re⌋₊ - 1
    have h_floor_ge2 : 2 ≤ ⌊s.re⌋₊ := Nat.le_floor (by exact_mod_cast hs_ge_two)
    have h_floor_le : (⌊s.re⌋₊ : ℝ) ≤ s.re := Nat.floor_le (by linarith : (0 : ℝ) ≤ s.re)
    have h_floor_gt : s.re < (⌊s.re⌋₊ : ℝ) + 1 := by
      simpa using (Nat.lt_floor_add_one s.re)
    have hm_eq : (m : ℝ) = (⌊s.re⌋₊ : ℝ) - 1 := by
      have : (1 : ℕ) ≤ ⌊s.re⌋₊ := by omega
      simp [m, Nat.cast_sub this, Nat.cast_one]
    have hm_pos : 0 < m := by simp [m]; omega
    have h_re_lo : 1 ≤ (s - (m : ℂ)).re := by
      simp [sub_re, hm_eq]
      linarith [h_floor_le]
    have h_re_hi : (s - (m : ℂ)).re < 2 := by
      simp [sub_re, hm_eq]
      linarith [h_floor_gt]
    have h_k_bound : ∀ k < m, (k : ℝ) + 1 < s.re := by
      intro k hk
      calc (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.lt_iff_add_one_le.mp hk)
        _ = (⌊s.re⌋₊ : ℝ) - 1 := hm_eq
        _ < (⌊s.re⌋₊ : ℝ) := by linarith
        _ ≤ s.re := h_floor_le
    have prod_norm_le_pow :
        ‖∏ k ∈ Finset.range m, (s - 1 - (k : ℂ))‖ ≤ ‖s‖ ^ m := by
      simpa using Stirling.GammaAux.prod_norm_le_pow (s := s) (m := m) h_k_bound
    have Gamma_iterate :
        Gamma s = Gamma (s - (m : ℂ)) * ∏ k ∈ Finset.range m, (s - 1 - (k : ℂ)) := by
      have hs_nonzero : ∀ k < m, s - 1 - (k : ℂ) ≠ 0 := by
        intro k hk hk0
        have : (s - 1 - (k : ℂ)).re = 0 := by simp [hk0]
        have hk' : (k : ℝ) + 1 < s.re := h_k_bound k hk
        simp [Complex.sub_re] at this
        linarith
      simpa using Stirling.GammaAux.Gamma_iterate (s := s) (n := m) hs_nonzero
    have h_gamma_base : ‖Gamma (s - (m : ℂ))‖ ≤ 1 :=
      Complex.Gamma.norm_le_one h_re_lo (le_of_lt h_re_hi)
    have hΓ_le_pow : ‖Gamma s‖ ≤ ‖s‖ ^ m := by
      calc
        ‖Gamma s‖ =
            ‖Gamma (s - (m : ℂ)) * ∏ k ∈ Finset.range m, (s - 1 - (k : ℂ))‖ := by
              simp [Gamma_iterate]
        _ =
            ‖Gamma (s - (m : ℂ))‖ *
              ‖∏ k ∈ Finset.range m, (s - 1 - (k : ℂ))‖ := by
              simp
        _ ≤ 1 * ‖s‖ ^ m :=
            mul_le_mul h_gamma_base prod_norm_le_pow (norm_nonneg _) (by norm_num)
        _ = ‖s‖ ^ m := by ring
    have hm_le_norm : (m : ℝ) ≤ ‖s‖ := by
      have hm_le_floor : m ≤ ⌊s.re⌋₊ := Nat.sub_le _ _
      have hm_le_re : (m : ℝ) ≤ s.re := by
        have h_floor_le' : (⌊s.re⌋₊ : ℝ) ≤ s.re :=
          Nat.floor_le (by linarith : (0 : ℝ) ≤ s.re)
        exact le_trans (by exact_mod_cast hm_le_floor) h_floor_le'
      exact le_trans hm_le_re (Complex.re_le_norm s)
    have hpow_le : ‖s‖ ^ m ≤ (1 + ‖s‖) ^ (‖s‖ + 1) := by
      have hx0 : (0 : ℝ) ≤ ‖s‖ := norm_nonneg _
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.cast_nonneg m)
      have hbase_le : ‖s‖ ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
      have h1 : (‖s‖ : ℝ) ^ m = (‖s‖ : ℝ) ^ (m : ℝ) := by
        simp [Real.rpow_natCast]
      have h2 : (‖s‖ : ℝ) ^ (m : ℝ) ≤ (1 + ‖s‖) ^ (m : ℝ) :=
        Real.rpow_le_rpow hx0 hbase_le hm0
      have hbase1 : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
      have hm_le : (m : ℝ) ≤ ‖s‖ + 1 := by linarith [hm_le_norm]
      have h3 : (1 + ‖s‖) ^ (m : ℝ) ≤ (1 + ‖s‖) ^ (‖s‖ + 1) :=
        Real.rpow_le_rpow_of_exponent_le hbase1 hm_le
      calc
        ‖s‖ ^ m = (‖s‖ : ℝ) ^ (m : ℝ) := h1
        _ ≤ (1 + ‖s‖) ^ (m : ℝ) := h2
        _ ≤ (1 + ‖s‖) ^ (‖s‖ + 1) := h3
    have : ‖Gamma s‖ ≤ (1 + ‖s‖) ^ (‖s‖ + 1) := le_trans hΓ_le_pow hpow_le
    simpa [one_mul] using this
/-- **Main Stirling bound** for `Re(s) ≥ 0`.
There exists a constant `C` such that for any `s` with `re s ≥ 0` and
`‖s‖ ≥ 1` we have `‖Γ(s)‖ ≤ exp (C · ‖s‖ · log (1 + ‖s‖))`. -/
theorem stirling_bound_re_ge_zero :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖s‖ →
        ‖Gamma s‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
  classical
  rcases norm_bound_re_ge_one with ⟨C₁, hC₁_pos, hC₁⟩
  have hlog2_pos : 0 < Real.log 2 := by
    have : (1 : ℝ) < 2 := by norm_num
    exact Real.log_pos this
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  let K : ℝ := |Real.log C₁| + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ |Real.log C₁| := abs_nonneg _
    linarith [K]
  have hC₁_exp : C₁ ≤ Real.exp K := by
    have hlog : Real.log C₁ ≤ |Real.log C₁| + 1 := by
      have : Real.log C₁ ≤ |Real.log C₁| := le_abs_self _
      linarith
    have h := Real.exp_le_exp.mpr hlog
    simpa [K, Real.exp_log hC₁_pos] using h
  let Cbase : ℝ := K / Real.log 2 + 2
  have hCbase_pos : 0 < Cbase := by
    have hK_div_nonneg : 0 ≤ K / Real.log 2 := div_nonneg hK_pos.le hlog2_pos.le
    linarith [Cbase, hK_div_nonneg]
  let C : ℝ := 4 * Cbase
  refine ⟨C, by nlinarith [hCbase_pos], ?_⟩
  have h_re_ge_one :
      ∀ z : ℂ, 1 ≤ z.re →
        ‖Gamma z‖ ≤ Real.exp (Cbase * ‖z‖ * Real.log (1 + ‖z‖)) := by
    intro z hz_re
    have hz_norm : (1 : ℝ) ≤ ‖z‖ := le_trans hz_re (Complex.re_le_norm z)
    have hx_pos : 0 < (1 + ‖z‖ : ℝ) := by linarith [norm_nonneg z]
    have hL_nonneg : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
    have hlog2_le_log : Real.log 2 ≤ Real.log (1 + ‖z‖) :=
      Real.Stirling.log_one_add_ge_log_two hz_norm
    have hlog2_le : Real.log 2 ≤ ‖z‖ * Real.log (1 + ‖z‖) := by
      have hx_mul : ‖z‖ * Real.log 2 ≤ ‖z‖ * Real.log (1 + ‖z‖) :=
        mul_le_mul_of_nonneg_left hlog2_le_log (by linarith)
      have hx_ge : Real.log 2 ≤ ‖z‖ * Real.log 2 := by
        have := mul_le_mul_of_nonneg_right hz_norm hlog2_pos.le
        simpa [one_mul] using this
      exact le_trans hx_ge hx_mul
    have hcoef_nonneg : 0 ≤ K / Real.log 2 := div_nonneg hK_pos.le hlog2_pos.le
    have hscaled :
        (K / Real.log 2) * Real.log 2 ≤ (K / Real.log 2) * (‖z‖ * Real.log (1 + ‖z‖)) :=
      mul_le_mul_of_nonneg_left hlog2_le hcoef_nonneg
    have hK_le : K ≤ (K / Real.log 2) * (‖z‖ * Real.log (1 + ‖z‖)) := by
      have : (K / Real.log 2) * Real.log 2 = K := by field_simp [hlog2_ne]
      simpa [this] using hscaled
    have hlin :
        Real.log (1 + ‖z‖) * (‖z‖ + 1) ≤
          2 * (‖z‖ * Real.log (1 + ‖z‖)) := by
      have hz_le : ‖z‖ + 1 ≤ 2 * ‖z‖ := by linarith [hz_norm]
      have hmul :
          Real.log (1 + ‖z‖) * (‖z‖ + 1) ≤
            Real.log (1 + ‖z‖) * (2 * ‖z‖) :=
        mul_le_mul_of_nonneg_left hz_le hL_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm, two_mul] using hmul
    have hpoly : ‖Gamma z‖ ≤ C₁ * (1 + ‖z‖) ^ (‖z‖ + 1) := hC₁ z hz_re
    have hnonneg_rpow : 0 ≤ (1 + ‖z‖) ^ (‖z‖ + 1) :=
      Real.rpow_nonneg (by linarith [norm_nonneg z]) _
    have hmul :
        C₁ * (1 + ‖z‖) ^ (‖z‖ + 1) ≤
          Real.exp K * (1 + ‖z‖) ^ (‖z‖ + 1) :=
      mul_le_mul_of_nonneg_right hC₁_exp hnonneg_rpow
    have hrpow :
        (1 + ‖z‖) ^ (‖z‖ + 1) =
          Real.exp (Real.log (1 + ‖z‖) * (‖z‖ + 1)) := by
      simp [Real.rpow_def_of_pos hx_pos, mul_comm]
    have hexp1 :
        C₁ * (1 + ‖z‖) ^ (‖z‖ + 1) ≤
          Real.exp (K + Real.log (1 + ‖z‖) * (‖z‖ + 1)) := by
      calc
        C₁ * (1 + ‖z‖) ^ (‖z‖ + 1)
            ≤ Real.exp K * (1 + ‖z‖) ^ (‖z‖ + 1) := hmul
        _ = Real.exp K * Real.exp (Real.log (1 + ‖z‖) * (‖z‖ + 1)) := by simp [hrpow]
        _ = Real.exp (K + Real.log (1 + ‖z‖) * (‖z‖ + 1)) := by
              simp [Real.exp_add]
    have hexp2 :
        Real.exp (K + Real.log (1 + ‖z‖) * (‖z‖ + 1))
          ≤ Real.exp (Cbase * (‖z‖ * Real.log (1 + ‖z‖))) := by
      apply Real.exp_le_exp.mpr
      have hsum :
          K + Real.log (1 + ‖z‖) * (‖z‖ + 1)
            ≤ (K / Real.log 2 + 2) * (‖z‖ * Real.log (1 + ‖z‖)) := by
        have hK_term : K ≤ (K / Real.log 2) * (‖z‖ * Real.log (1 + ‖z‖)) := by
          simpa [mul_assoc] using hK_le
        have h2_term :
            Real.log (1 + ‖z‖) * (‖z‖ + 1) ≤ 2 * (‖z‖ * Real.log (1 + ‖z‖)) := hlin
        have :
            K + Real.log (1 + ‖z‖) * (‖z‖ + 1) ≤
              (K / Real.log 2) * (‖z‖ * Real.log (1 + ‖z‖)) +
                2 * (‖z‖ * Real.log (1 + ‖z‖)) := by
          nlinarith [hK_term, h2_term]
        simpa [Cbase, add_mul, mul_add, two_mul, mul_assoc, mul_left_comm, mul_comm] using this
      simpa [Cbase, mul_assoc] using hsum
    have hexp3 :
        Real.exp (Cbase * (‖z‖ * Real.log (1 + ‖z‖)))
          = Real.exp (Cbase * ‖z‖ * Real.log (1 + ‖z‖)) := by ring_nf
    have : ‖Gamma z‖ ≤ Real.exp (Cbase * ‖z‖ * Real.log (1 + ‖z‖)) :=
      le_trans hpoly (le_trans hexp1 (le_trans hexp2 (by simp [hexp3] )))
    simpa [mul_assoc] using this
  intro s hs_re hs_norm
  have hs0 : s ≠ 0 := (norm_pos_iff).1 (lt_of_lt_of_le (by norm_num) hs_norm)
  by_cases hs_ge_one : 1 ≤ s.re
  · have h1 := h_re_ge_one s hs_ge_one
    have hmul_nonneg : 0 ≤ ‖s‖ * Real.log (1 + ‖s‖) := by
      have : 0 ≤ Real.log (1 + ‖s‖) := Real.log_nonneg (by linarith [norm_nonneg s])
      exact mul_nonneg (norm_nonneg _) this
    have hC_le : Cbase * (‖s‖ * Real.log (1 + ‖s‖)) ≤ C * (‖s‖ * Real.log (1 + ‖s‖)) := by
      have : Cbase ≤ C := by simp [C, le_mul_of_one_le_left, hCbase_pos.le]
      exact mul_le_mul_of_nonneg_right this hmul_nonneg
    have h2 : Real.exp (Cbase * ‖s‖ * Real.log (1 + ‖s‖))
        ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
      apply Real.exp_le_exp.mpr
      have hleft : Cbase * ‖s‖ * Real.log (1 + ‖s‖) = Cbase * (‖s‖ * Real.log (1 + ‖s‖)) := by ring
      have hright : C * ‖s‖ * Real.log (1 + ‖s‖) = C * (‖s‖ * Real.log (1 + ‖s‖)) := by ring
      simpa [hleft, hright] using hC_le
    exact le_trans h1 h2
  · have hs_lt_one : s.re < 1 := lt_of_not_ge hs_ge_one
    have hnorm_eq : ‖Gamma s‖ = ‖Gamma (s + 1)‖ / ‖s‖ := by
      have h := Complex.Gamma_add_one s hs0
      have hn : ‖Gamma (s + 1)‖ = ‖s‖ * ‖Gamma s‖ := by
        calc
          ‖Gamma (s + 1)‖ = ‖s * Gamma s‖ := by simp [h]
          _ = ‖s‖ * ‖Gamma s‖ := by simp
      have hs_norm_ne : ‖s‖ ≠ 0 := (norm_ne_zero_iff).2 hs0
      calc
        ‖Gamma s‖ = (‖s‖ * ‖Gamma s‖) / ‖s‖ := by field_simp [hs_norm_ne]
        _ = ‖Gamma (s + 1)‖ / ‖s‖ := by simp [hn]
    have hdiv : ‖Gamma s‖ ≤ ‖Gamma (s + 1)‖ := by
      rw [hnorm_eq]
      exact div_le_self (norm_nonneg _) hs_norm
    have hs1 : (1 : ℝ) ≤ (s + 1).re := by
      simp [Complex.add_re]
      linarith [hs_re]
    have hG1 : ‖Gamma (s + 1)‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
      have h0 := h_re_ge_one (s + 1) hs1
      have hshift := norm_mul_log_shift_add_one_bound hs_norm
      have hC_nonneg : 0 ≤ Cbase := le_of_lt hCbase_pos
      have hCshift :
          Cbase * (‖s + 1‖ * Real.log (1 + ‖s + 1‖)) ≤ C * (‖s‖ * Real.log (1 + ‖s‖)) := by
        calc
          Cbase * (‖s + 1‖ * Real.log (1 + ‖s + 1‖))
              ≤ Cbase * (4 * (‖s‖ * Real.log (1 + ‖s‖))) := by
                    exact mul_le_mul_of_nonneg_left hshift hC_nonneg
          _ = C * (‖s‖ * Real.log (1 + ‖s‖)) := by simp [C, mul_assoc, mul_left_comm, mul_comm]
      have h0' :
          Cbase * ‖s + 1‖ * Real.log (1 + ‖s + 1‖) =
            Cbase * (‖s + 1‖ * Real.log (1 + ‖s + 1‖)) := by
        ring
      have h1' :
          C * ‖s‖ * Real.log (1 + ‖s‖) =
            C * (‖s‖ * Real.log (1 + ‖s‖)) := by
        ring
      exact le_trans h0 (by
        apply Real.exp_le_exp.mpr
        simpa [h0', h1'] using hCshift)
    exact le_trans hdiv hG1
/-- Stirling bound specialized to `Γ(s/2)` for `re s ≥ 0`. -/
theorem half_bound_re_ge_zero :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖s‖ →
        ‖Gamma (s / 2)‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
  classical
  rcases stirling_bound_re_ge_zero with ⟨C₀, hC₀_pos, hC₀⟩
  let A : ℝ := Real.Stirling.half_shift_log_constant
  have hA_pos := Real.Stirling.half_shift_log_constant_pos
  let C : ℝ := 1 + C₀ * A
  refine ⟨C, by nlinarith [hC₀_pos, hA_pos], ?_⟩
  intro s hs_re hs_norm
  have hs0 : s ≠ 0 := (norm_pos_iff).1 (lt_of_lt_of_le (by norm_num) hs_norm)
  have hs2_neq : s / 2 ≠ 0 := div_ne_zero hs0 (by norm_num : (2 : ℂ) ≠ 0)
  have hs2_lb : (1 / 2 : ℝ) ≤ ‖s / 2‖ := by
    simpa using (show (1 / 2 : ℝ) ≤ ‖s‖ / 2 by nlinarith)
  have hdiv := norm_Gamma_le_two_mul_norm_Gamma_add_one hs2_neq hs2_lb
  have hz_re : 0 ≤ (s / 2 + 1).re := by simp [Complex.add_re]; linarith
  have hz_norm : (1 : ℝ) ≤ ‖s / 2 + 1‖ := by
    have : (1 : ℝ) ≤ (s / 2 + 1).re := by simp [Complex.add_re]; linarith
    exact le_trans this (Complex.re_le_norm (s / 2 + 1))
  have hΓz :
      ‖Gamma (s / 2 + 1)‖ ≤
        Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) :=
    hC₀ (s / 2 + 1) hz_re hz_norm
  have hprod_w :
      ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖) ≤ A * (‖s‖ * Real.log (1 + ‖s‖)) := by
    simpa [A] using norm_mul_log_shift_half_bound hs_norm
  have hlog2_le_xlog := Real.Stirling.log_two_le_mul_log_one_add hs_norm
  have hmain :
      ‖Gamma (s / 2)‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
    have htmp :
        ‖Gamma (s / 2)‖ ≤
          2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) :=
      le_trans hdiv (mul_le_mul_of_nonneg_left hΓz (by norm_num))
    have htmp' :
        2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖))
          = Real.exp (Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) := by
      have htwo : Real.exp (Real.log 2) = (2 : ℝ) := by
        have : (0 : ℝ) < 2 := by norm_num
        simp [Real.exp_log this]
      calc
        2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖))
            = Real.exp (Real.log 2) *
                Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) := by
                simp [htwo, mul_assoc]
        _ = Real.exp (Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) := by
              simp [Real.exp_add]
    refine le_trans htmp (by
      have hexp_le :
          Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)
            ≤ C * (‖s‖ * Real.log (1 + ‖s‖)) := by
        have hC0_nonneg : 0 ≤ C₀ := le_of_lt hC₀_pos
        have hA_term :
            C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖) ≤
              (C₀ * A) * (‖s‖ * Real.log (1 + ‖s‖)) := by
          have := mul_le_mul_of_nonneg_left hprod_w hC0_nonneg
          simpa [mul_assoc, mul_left_comm, mul_comm] using this
        have hlog2_term : Real.log 2 ≤ 1 * (‖s‖ * Real.log (1 + ‖s‖)) := by
          simpa using hlog2_le_xlog
        nlinarith [hA_term, hlog2_term, C]
      have h_exp :
          Real.exp (Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖))
            ≤ Real.exp (C * (‖s‖ * Real.log (1 + ‖s‖))) :=
        Real.exp_le_exp.mpr hexp_le
      have :
          2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖))
            ≤ Real.exp (C * (‖s‖ * Real.log (1 + ‖s‖))) := by
        calc
          2 * Real.exp (C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖))
              = Real.exp (Real.log 2 + C₀ * ‖s / 2 + 1‖ * Real.log (1 + ‖s / 2 + 1‖)) := htmp'
          _ ≤ Real.exp (C * (‖s‖ * Real.log (1 + ‖s‖))) := h_exp
      simpa [mul_assoc] using this)
  simpa [mul_assoc] using hmain
end Complex.Gamma
namespace Complex.Gammaℝ.Stirling
open Real
/-- The norm of `π^{-s/2}` is at most `1` when `Re(s) ≥ 0`. -/
lemma norm_cpow_pi_neg_half_le_one {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpi_pos]
  have h_re : (-s / 2).re = -s.re / 2 := by simp [Complex.neg_re]
  rw [h_re]
  have h_exp : -s.re / 2 ≤ 0 := by linarith
  have hpi_gt_1 : (1 : ℝ) < Real.pi := by
    calc (1 : ℝ) < 3 := by norm_num
      _ < Real.pi := Real.pi_gt_three
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hpi_gt_1) h_exp
/-- **Stirling bound for the archimedean factor** `Γ_ℝ = π^{-s/2} · Γ(s/2)`. -/
theorem bound_re_ge_zero :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖s‖ →
        ‖Complex.Gammaℝ s‖ ≤ Real.exp (C * ‖s‖ * Real.log (1 + ‖s‖)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := Complex.Gamma.half_bound_re_ge_zero
  refine ⟨C₁ + 2, by linarith, ?_⟩
  intro s hs_re hs_norm
  have hdef : Complex.Gammaℝ s = (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
    simp [Complex.Gammaℝ_def]
  have hΓ : ‖Complex.Gamma (s / 2)‖ ≤ Real.exp (C₁ * ‖s‖ * Real.log (1 + ‖s‖)) :=
    hC₁ s hs_re hs_norm
  have hpi : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := norm_cpow_pi_neg_half_le_one hs_re
  have h1 : ‖Complex.Gammaℝ s‖ ≤ ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ := by
    rw [hdef]; exact norm_mul_le _ _
  have h2 : ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖
        ≤ Real.exp (C₁ * ‖s‖ * Real.log (1 + ‖s‖)) := by
    calc ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖
        ≤ 1 * ‖Complex.Gamma (s / 2)‖ := mul_le_mul_of_nonneg_right hpi (norm_nonneg _)
      _ = ‖Complex.Gamma (s / 2)‖ := by ring
      _ ≤ Real.exp (C₁ * ‖s‖ * Real.log (1 + ‖s‖)) := hΓ
  have hlog_nonneg : 0 ≤ Real.log (1 + ‖s‖) := Real.log_nonneg (by linarith [norm_nonneg s])
  have hnorm_nonneg : 0 ≤ ‖s‖ := norm_nonneg _
  have hC_le : C₁ * ‖s‖ * Real.log (1 + ‖s‖) ≤ (C₁ + 2) * ‖s‖ * Real.log (1 + ‖s‖) := by
    apply mul_le_mul_of_nonneg_right _ hlog_nonneg
    apply mul_le_mul_of_nonneg_right _ hnorm_nonneg
    linarith
  exact le_trans (le_trans h1 h2) (Real.exp_le_exp.mpr hC_le)
end Complex.Gammaℝ.Stirling
end
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Pow.Real
section
section
namespace Real
/-- For `1 < u` and `ε > 0`, `log u * u^(-1-ε) ≤ (2/ε) * u^(-1-ε/2)`. -/
theorem log_mul_rpow_neg_le_two_div_mul_rpow_neg {ε : ℝ} (hε : 0 < ε) {u : ℝ} (hu : 1 < u) :
    Real.log u * u ^ (-1 - ε) ≤ (2 / ε) * u ^ (-1 - ε / 2) := by
  have hu0 : 0 < u := lt_trans zero_lt_one hu
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hpos_coeff : 0 < 2 / ε := by
    simpa [one_div, div_eq_mul_inv] using mul_pos (by norm_num : (0 : ℝ) < 2) (inv_pos.mpr hε)
  have hle_exp : (ε / 2) * Real.log u ≤ Real.exp ((ε / 2) * Real.log u) :=
    le_trans (by linarith) (Real.add_one_le_exp ((ε / 2) * Real.log u))
  have hlog_bound : Real.log u ≤ (2 / ε) * Real.exp ((ε / 2) * Real.log u) := by
    calc
      Real.log u = (2 / ε) * ((ε / 2) * Real.log u) := by field_simp [hεne]
      _ ≤ (2 / ε) * Real.exp ((ε / 2) * Real.log u) :=
        mul_le_mul_of_nonneg_left hle_exp (le_of_lt hpos_coeff)
  have hexp_rpow : Real.exp ((ε / 2) * Real.log u) = u ^ (ε / 2) := by
    simp [Real.rpow_def_of_pos hu0, mul_comm]
  have hmul : Real.log u * u ^ (-1 - ε) ≤ ((2 / ε) * u ^ (ε / 2)) * u ^ (-1 - ε) :=
    mul_le_mul_of_nonneg_right (by simpa [hexp_rpow] using hlog_bound)
      (le_of_lt (Real.rpow_pos_of_pos hu0 _))
  have hpow_mul : u ^ (ε / 2) * u ^ (-1 - ε) = u ^ (-1 - ε / 2) := by
    rw [← Real.rpow_add hu0, show ε / 2 + (-1 - ε) = -1 - ε / 2 by ring]
  calc
    Real.log u * u ^ (-1 - ε)
        ≤ ((2 / ε) * u ^ (ε / 2)) * u ^ (-1 - ε) := hmul
    _ = (2 / ε) * u ^ (-1 - ε / 2) := by rw [mul_assoc, hpow_mul]
end Real
namespace Complex
/-- For `0 ≤ p`, one has `1 ≤ (1 + ‖z‖)^p`. -/
theorem one_le_one_add_norm_rpow (z : ℂ) {p : ℝ} (hp : 0 ≤ p) : (1 : ℝ) ≤ (1 + ‖z‖) ^ p :=
  Real.one_le_rpow (by linarith [norm_nonneg z]) hp
end Complex
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZeta
section
section
open scoped BigOperators Topology
open Complex Filter Real Set
namespace Nat.Primes
end Nat.Primes
section RiemannZetaEulerProduct
open Nat.Primes
end RiemannZetaEulerProduct
/-- `1 / (n : ℂ) ^ s` rewrites to `(n : ℂ) ^ (-s)` away from `n = 0`. -/
theorem one_div_natCast_cpow_eq_ite_cpow_neg (s : ℂ) (hs : s ≠ 0) (n : ℕ) :
    1 / (n : ℂ) ^ s = if n = 0 then 0 else (n : ℂ) ^ (-s) := by
  by_cases h : n = 0
  · simp [h, Complex.zero_cpow hs]
  · simp [h, one_div, Complex.cpow_neg]
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Convex
section
section
namespace Complex
theorem isPathConnected_halfSpace_re_gt_diff_singleton (a : ℝ) (p : ℂ) (hp : a < p.re) :
    IsPathConnected ({z : ℂ | a < z.re} \ ({p} : Set ℂ)) := by
  classical
  let S1 : Set ℂ := {z : ℂ | a < z.re ∧ z.im < p.im}
  let S2 : Set ℂ := {z : ℂ | a < z.re ∧ z.re < p.re}
  let S3 : Set ℂ := {z : ℂ | a < z.re ∧ p.im < z.im}
  let S4 : Set ℂ := {z : ℂ | p.re < z.re}
  have hS1conv : Convex ℝ S1 := by
    have h1 : Convex ℝ {z : ℂ | a < z.re} := convex_halfSpace_re_gt (r := a)
    have h2 : Convex ℝ {z : ℂ | z.im < p.im} := convex_halfSpace_im_lt (r := p.im)
    simpa [S1, Set.ofPred_and] using h1.inter h2
  have hS2conv : Convex ℝ S2 := by
    have h1 : Convex ℝ {z : ℂ | a < z.re} := convex_halfSpace_re_gt (r := a)
    have h2 : Convex ℝ {z : ℂ | z.re < p.re} := convex_halfSpace_re_lt (r := p.re)
    simpa [S2, Set.ofPred_and] using h1.inter h2
  have hS3conv : Convex ℝ S3 := by
    have h1 : Convex ℝ {z : ℂ | a < z.re} := convex_halfSpace_re_gt (r := a)
    have h2 : Convex ℝ {z : ℂ | p.im < z.im} := convex_halfSpace_im_gt (r := p.im)
    simpa [S3, Set.ofPred_and] using h1.inter h2
  have hS4conv : Convex ℝ S4 := by
    simpa [S4] using (convex_halfSpace_re_gt (r := p.re))
  have hS1ne : S1.Nonempty := by
    refine ⟨((max a p.re) + 1 : ℝ) + (p.im - 1) * Complex.I, ?_⟩
    have h1 : a < (max a p.re) + 1 := by
      have : a ≤ max a p.re := le_max_left _ _
      exact lt_of_le_of_lt this (by linarith)
    have h2 : (p.im - 1) < p.im := by linarith
    simpa [S1, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      using And.intro h1 h2
  have hS2ne : S2.Nonempty := by
    refine ⟨((a + p.re) / 2 : ℝ) + (p.im : ℝ) * Complex.I, ?_⟩
    have h1 : a < (a + p.re) / 2 := by linarith
    have h2 : (a + p.re) / 2 < p.re := by linarith
    simpa [S2, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      using And.intro h1 h2
  have hS3ne : S3.Nonempty := by
    refine ⟨((max a p.re) + 1 : ℝ) + (p.im + 1) * Complex.I, ?_⟩
    have h1 : a < (max a p.re) + 1 := by
      have : a ≤ max a p.re := le_max_left _ _
      exact lt_of_le_of_lt this (by linarith)
    have h2 : p.im < (p.im + 1) := by linarith
    simpa [S3, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      using And.intro h1 h2
  have hS4ne : S4.Nonempty := by
    refine ⟨(p.re + 1 : ℝ) + (0 : ℝ) * Complex.I, ?_⟩
    have : p.re < p.re + 1 := by linarith
    simp [S4, Complex.add_re]
  have hS1pc : IsPathConnected S1 := (hS1conv.isPathConnected hS1ne)
  have hS2pc : IsPathConnected S2 := (hS2conv.isPathConnected hS2ne)
  have hS3pc : IsPathConnected S3 := (hS3conv.isPathConnected hS3ne)
  have hS4pc : IsPathConnected S4 := (hS4conv.isPathConnected hS4ne)
  let A : Set ℂ := S1 ∪ S2
  let B : Set ℂ := S3 ∪ S4
  have hS1S2_int : (S1 ∩ S2).Nonempty := by
    refine ⟨((a + p.re) / 2 : ℝ) + (p.im - (1/2)) * Complex.I, ?_⟩
    have h1a : a < (a + p.re) / 2 := by linarith
    have h1b : (p.im - (1/2)) < p.im := by linarith
    have h2a : a < (a + p.re) / 2 := by linarith
    have h2b : (a + p.re) / 2 < p.re := by linarith
    constructor
    · simpa [S1, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        using And.intro h1a h1b
    · simpa [S2, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        using And.intro h2a h2b
  have hApc : IsPathConnected A :=
    IsPathConnected.union (U := S1) (V := S2) hS1pc hS2pc (by
      rcases hS1S2_int with ⟨z, hz⟩; exact ⟨z, hz⟩)
  have hS3S4_int : (S3 ∩ S4).Nonempty := by
    refine ⟨(p.re + 1 : ℝ) + (p.im + 1) * Complex.I, ?_⟩
    have h3a : a < p.re + 1 := lt_trans hp (by linarith)
    have h3b : p.im < p.im + 1 := by linarith
    have h4 : p.re < p.re + 1 := by linarith
    constructor
    · simpa [S3, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        using And.intro h3a h3b
    · simp [S4, Complex.add_re, Complex.mul_re]
  have hBpc : IsPathConnected B :=
    IsPathConnected.union (U := S3) (V := S4) hS3pc hS4pc (by
      rcases hS3S4_int with ⟨z, hz⟩; exact ⟨z, hz⟩)
  have hABint : (A ∩ B).Nonempty := by
    refine ⟨(p.re + 1 : ℝ) + (p.im - 1) * Complex.I, ?_⟩
    constructor
    · refine Or.inl ?_
      have h1 : a < p.re + 1 := lt_trans hp (by linarith)
      have h2 : (p.im - 1) < p.im := by linarith
      simpa [S1, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
        using And.intro h1 h2
    · refine Or.inr ?_
      have h4 : p.re < p.re + 1 := by linarith
      simp [S4, Complex.add_re, Complex.mul_re]
  have hUnionPC : IsPathConnected (A ∪ B) :=
    IsPathConnected.union (U := A) (V := B) hApc hBpc (by
      rcases hABint with ⟨z, hz⟩; exact ⟨z, hz⟩)
  have hcover : ({z : ℂ | a < z.re} \ ({p} : Set ℂ)) = A ∪ B := by
    ext z; constructor
    · intro hz
      rcases hz with ⟨hzH, hznot⟩
      rcases lt_trichotomy z.re p.re with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hzH, hlt⟩)
      · rcases lt_trichotomy z.im p.im with himlt | himeq | himgt
        · exact Or.inl (Or.inl ⟨hzH, himlt⟩)
        · have hz_eq : z = p := by
            have hzdecomp : (z.re : ℂ) + (z.im : ℝ) * Complex.I = z := by simp
            have hpdecomp : (p.re : ℂ) + (p.im : ℝ) * Complex.I = p := by simp
            have : (z.re : ℂ) + (z.im : ℝ) * Complex.I = (p.re : ℂ) + (p.im : ℝ) * Complex.I := by
              simp [heq, himeq]
            simpa [hzdecomp, hpdecomp] using this
          have : z ∈ ({p} : Set ℂ) := by simp [Set.mem_singleton_iff, hz_eq]
          exact (hznot this).elim
        · exact Or.inr (Or.inl ⟨hzH, himgt⟩)
      · exact Or.inr (Or.inr hgt)
    · intro hz
      have hzH : a < z.re := by
        rcases hz with hA | hB
        · rcases hA with hS1 | hS2
          · exact hS1.1
          · exact hS2.1
        · rcases hB with hS3 | hS4
          · exact hS3.1
          · exact lt_trans hp hS4
      have hzneq : z ≠ p := by
        rcases hz with hA | hB
        · rcases hA with hS1 | hS2
          · intro h
            have : z.im = p.im := by simp [h]
            have : z.im < z.im := by simpa [this] using hS1.2
            exact lt_irrefl _ this
          · intro h
            have : z.re = p.re := by simp [h]
            exact (ne_of_lt hS2.2) this
        · rcases hB with hS3 | hS4
          · intro h
            have : p.im = z.im := by simp [h]
            have : z.im < z.im := by simpa [this] using hS3.2
            exact lt_irrefl _ this
          · intro h
            have : p.re = z.re := by simp [h]
            exact (ne_of_gt hS4) this.symm
      exact And.intro hzH (by intro hzmem; exact hzneq (by simpa [Set.mem_singleton_iff] using hzmem))
  simpa [hcover] using hUnionPC
end Complex
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.MeasureTheory.Integral.IntegrableOn
section
section
namespace MeasureTheory
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
variable {μ : Measure α} {s : Set α}
/-- If `‖f x‖ ≤ g x` a.e. on `s` and `g` is integrable on `s`, then so is `f`. -/
lemma IntegrableOn.mono' {f : α → E} {g : α → ℝ} (hg : IntegrableOn g s μ)
    (hf : AEStronglyMeasurable f (μ.restrict s))
    (h : ∀ᵐ x ∂μ.restrict s, ‖f x‖ ≤ g x) : IntegrableOn f s μ := by
  exact Integrable.mono' hg hf h
end MeasureTheory
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
section
section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
theorem intervalIntegral.tendsto_integral_Ioi_of_ae_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (g : ℝ → ℝ) (c : ℝ)
    (hfm : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Ioi c)))
    (hbound : ∀ᵐ u ∂MeasureTheory.volume.restrict (Ioi c), ‖f u‖ ≤ g u)
    (hg : MeasureTheory.IntegrableOn g (Ioi c) MeasureTheory.volume) :
    Tendsto (fun N : ℕ => ∫ u in c..N, f u) atTop (𝓝 (∫ u in Ioi c, f u)) :=
  intervalIntegral_tendsto_integral_Ioi c (MeasureTheory.IntegrableOn.mono' hg hfm hbound)
    tendsto_natCast_atTop_atTop
/-- `∫_{1}^∞ u^{-re s - 1} = 1 / re s` for `0 < re s`. -/
theorem integral_Ioi_rpow_neg_re_sub_one {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (1 : ℝ), u ^ (-s.re - 1) = 1 / s.re := by
  have ha : (-s.re - 1) < -1 := by linarith
  have hc : 0 < (1 : ℝ) := zero_lt_one
  have h := integral_Ioi_rpow_of_lt (a := (-s.re - 1)) ha (c := (1 : ℝ)) hc
  have h' : ∫ u in Ioi (1 : ℝ), u ^ (-s.re - 1) = - (1 : ℝ) ^ (-s.re) / (-s.re) := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
  calc
    ∫ u in Ioi (1 : ℝ), u ^ (-s.re - 1)
        = - (1 : ℝ) ^ (-s.re) / (-s.re) := h'
    _ = - (1 : ℝ) / (-s.re) := by simp [Real.one_rpow]
    _ = 1 / s.re := by simp
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.Algebra.Order.Floor.Ring
section
section
namespace Int
variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] [FloorRing R]
theorem fract_abs_le_one (a : R) : |fract a| ≤ 1 := by
  rw [abs_fract]
  exact (fract_lt_one a).le
end Int
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Pow.Deriv
section
section
namespace Complex
/-- `(u : ℂ) ^ r` is continuous on `[a, b]` when `a > 0`. -/
theorem continuousOn_ofReal_cpow {r : ℂ} {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun u : ℝ => (u : ℂ) ^ r) (Set.Icc a b) :=
  (continuous_ofReal.continuousOn.cpow continuousOn_const
    (fun _ hu => (ofReal_mem_slitPlane).2 (lt_of_lt_of_le ha hu.1))).mono Set.Subset.rfl
theorem deriv_ofReal_cpow_neg (s : ℂ) {x : ℝ} (hx : 0 < x) :
    deriv (fun (t : ℝ) => (t : ℂ) ^ (-s)) x = -s * (x : ℂ) ^ (-s - 1) := by
  by_cases hs : s = 0
  · simp [hs, deriv_const, cpow_zero, sub_eq_add_neg]
  · simpa [sub_eq_add_neg] using deriv_ofReal_cpow_const hx.ne' (neg_ne_zero.mpr hs)
theorem continuousOn_deriv_ofReal_cpow_neg (s : ℂ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (deriv (fun (t : ℝ) => (t : ℂ) ^ (-s))) (Set.Icc a b) :=
    ((continuousOn_const : ContinuousOn (fun (_ : ℝ) => (-s : ℂ)) (Set.Icc a b)).mul
      (continuousOn_ofReal_cpow (r := -s - 1) ha)).congr fun _ ht =>
    deriv_ofReal_cpow_neg s (lt_of_lt_of_le ha ht.1)
theorem ofReal_cpow_mul_cpow_neg_sub_one (s : ℂ) {u : ℝ} (hu : 0 < u) :
    (u : ℂ) * (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (-s) := by
  have hx : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  calc
    (u : ℂ) * (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (1 : ℂ) * (u : ℂ) ^ (-s - 1) := by simp [cpow_one]
    _ = (u : ℂ) ^ (-s) := by rw [← cpow_add _ _ hx]; ring_nf
theorem natCast_mul_cpow_neg_eq_cpow_one_sub (N : ℕ) (s : ℂ) (hN : N ≠ 0) :
    (N : ℂ) * (N : ℂ) ^ (-s) = (N : ℂ) ^ (1 - s) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  calc
    (N : ℂ) * (N : ℂ) ^ (-s) = (N : ℂ) ^ (1 : ℂ) * (N : ℂ) ^ (-s) := by simp [cpow_one]
    _ = (N : ℂ) ^ (1 - s) := by rw [← cpow_add _ _ hN']; ring_nf
theorem HasDerivAt.const_mul_ofReal_cpow_neg_sub_one (a : ℂ) {u : ℝ} (hu : 0 < u) (z : ℂ) :
    HasDerivAt (fun w => a * (u : ℂ) ^ (-w - 1))
      (-a * (Complex.log u) * (u : ℂ) ^ (-z - 1)) z := by
  set huC : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  have hf : HasDerivAt (fun w => -w - 1) (-1) z := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      (hasDerivAt_id z).neg.sub_const (1 : ℂ)
  have hbase : HasDerivAt (fun w => (u : ℂ) ^ (-w - 1))
      ((u : ℂ) ^ (-z - 1) * Complex.log (u : ℂ) * (-1)) z :=
    HasDerivAt.const_cpow (c := (u : ℂ)) hf (Or.inl huC)
  have hbase' : HasDerivAt (fun w => (u : ℂ) ^ (-w - 1))
      (-(Complex.log (u : ℂ)) * (u : ℂ) ^ (-z - 1)) z := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hbase
  have hlog : (Real.log u : ℂ) = Complex.log (u : ℂ) := by
    simpa using (ofReal_log (x := u) (hx := le_of_lt hu))
  simpa [hlog, mul_comm, mul_left_comm, mul_assoc] using hbase'.const_mul a
end Complex
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
section
section
open Set MeasureTheory
namespace intervalIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℝ → E} {μ : Measure ℝ}
/-- If two functions agree on `Ioc a b`, their interval integrals agree. -/
theorem integral_congr_Ioc_of_le {a b : ℝ} (hab : a ≤ b)
    (h : ∀ u ∈ Ioc a b, f u = g u) :
    ∫ u in a..b, f u ∂μ = ∫ u in a..b, g u ∂μ := by
  refine integral_congr_ae' (Filter.Eventually.of_forall ?_) (Filter.Eventually.of_forall ?_) <;>
    intro u hu
  · exact h u hu
  · have hempty : Ioc b a = ∅ := Ioc_eq_empty hab.not_gt
    exact (hempty ▸ hu).elim
end intervalIntegral
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaAbelKernel
section
section
open scoped Topology
open Real Set Filter Topology MeasureTheory Complex
/-- Fractional-part kernel `{u} · u^{-s-1}` (`K_s` in the Abel formula). -/
noncomputable def zetaAbelFractKernel (s : ℂ) (u : ℝ) : ℂ :=
  ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)
/-- `{u} · u^{-s-1}` is dominated by `u^{- re s - 1}` for `u ≥ 1`. -/
theorem norm_zetaAbelFractKernel_le (u : ℝ) (hu : 1 ≤ u) (s : ℂ) :
    ‖zetaAbelFractKernel s u‖ ≤ u ^ (-s.re - 1) := by
  have hu0 : 0 < u := one_pos.trans_le hu
  have hfract_le1 : ‖((Int.fract u : ℝ) : ℂ)‖ ≤ 1 := by simpa using Int.fract_abs_le_one u
  have hle : ‖zetaAbelFractKernel s u‖ ≤ ‖(u : ℂ) ^ (-s - 1)‖ := by
    calc
      _ = ‖((Int.fract u : ℝ) : ℂ)‖ * ‖(u : ℂ) ^ (-s - 1)‖ := by rw [zetaAbelFractKernel, norm_mul]
      _ ≤ 1 * ‖(u : ℂ) ^ (-s - 1)‖ := by
        exact mul_le_mul_of_nonneg_right hfract_le1 (norm_nonneg _)
      _ = ‖(u : ℂ) ^ (-s - 1)‖ := one_mul _
  have hb : ‖(u : ℂ) ^ (-s - 1)‖ = u ^ (-s.re - 1) := by
    have hre : (-s - 1).re = -s.re - 1 := by
      simp [sub_eq_add_neg]
    simpa [hre] using Complex.norm_cpow_eq_rpow_re_of_pos hu0 (-s - 1)
  exact hle.trans_eq hb
namespace ZetaAbelFractKernel
lemma aestronglyMeasurable (s : ℂ) (S : Set ℝ) (_ : MeasurableSet S) :
    AEStronglyMeasurable (fun u => zetaAbelFractKernel s u) (volume.restrict S) := by
  refine (measurable_fract.complex_ofReal.mul ?_).aestronglyMeasurable
  simpa using Complex.measurable_ofReal.pow_const (-s - 1)
lemma ae_bound_Ioi (s : ℂ) :
    ∀ᵐ u ∂(volume.restrict (Ioi (1 : ℝ))),
      ‖zetaAbelFractKernel s u‖ ≤ u ^ (-s.re - 1) :=
  ae_restrict_iff' measurableSet_Ioi |>.2 <| ae_of_all _ fun u hu =>
    norm_zetaAbelFractKernel_le u (le_of_lt hu) s
lemma intervalIntegrable (s : ℂ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u => zetaAbelFractKernel s u) volume a b := by
  let μ := volume.restrict (Icc a b)
  set g : ℝ → ℝ := fun u => ‖(u : ℂ) ^ (-s - 1)‖
  have hmeas := aestronglyMeasurable s (Icc a b) measurableSet_Icc
  have hbound_ae : ∀ᵐ u ∂μ, ‖zetaAbelFractKernel s u‖ ≤ g u := by
    refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ ?_)
    intro u huIcc
    have hu0 : 0 < u := lt_of_lt_of_le one_pos (ha.trans huIcc.1)
    have hg_eq : g u = u ^ (-s.re - 1) := by
      simp [g, Complex.norm_cpow_eq_rpow_re_of_pos hu0, sub_eq_add_neg]
    exact (norm_zetaAbelFractKernel_le u (ha.trans huIcc.1) s).trans (le_of_eq hg_eq.symm)
  have hg : Integrable g μ := by
    simpa [μ, g] using!
      (Complex.continuousOn_ofReal_cpow (ha := one_pos.trans_le ha)).norm.integrableOn_compact
        isCompact_Icc
  have hf0 : Integrable (fun _ : ℝ => (0 : ℂ)) μ := by simp [μ]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 <|
    integrable_of_norm_sub_le hmeas hf0 hg
      (hbound_ae.mono fun u hu => by simpa [sub_eq_add_neg, μ, g] using hu)
theorem tendsto_integral_Ioi (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u) atTop
      (𝓝 (∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u)) :=
  intervalIntegral.tendsto_integral_Ioi_of_ae_norm_le (f := fun u => zetaAbelFractKernel s u)
    (g := fun u => u ^ (-s.re - 1)) 1
    (aestronglyMeasurable s (Ioi (1 : ℝ)) measurableSet_Ioi) (ae_bound_Ioi s)
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)
theorem integrableOn_Ioi (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun u => zetaAbelFractKernel s u) (volume.restrict (Ioi (1 : ℝ))) := by
  set ε : ℝ := s.re / 2
  set g : ℝ → ℝ := fun u => u ^ (-1 - ε)
  have hfm := aestronglyMeasurable s (Ioi (1 : ℝ)) measurableSet_Ioi
  have hε : 0 < ε := half_pos hs
  have hεle : ε ≤ s.re := half_le_self (le_of_lt hs)
  have hbound : ∀ᵐ u ∂(volume.restrict (Ioi (1 : ℝ))), ‖zetaAbelFractKernel s u‖ ≤ g u :=
    ae_restrict_iff' measurableSet_Ioi |>.2 <| ae_of_all _ fun u hu =>
      (norm_zetaAbelFractKernel_le u (le_of_lt hu) s).trans
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt hu) (by linarith [hεle]))
  simpa [IntegrableOn] using
    IntegrableOn.mono' (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos) hfm hbound
lemma aestronglyMeasurable_param_deriv (z : ℂ) :
    AEStronglyMeasurable (fun u : ℝ => -((Real.log u) : ℂ) * zetaAbelFractKernel z u)
      (volume.restrict (Ioi (1 : ℝ))) := by
  have hmeas : Measurable (fun u : ℝ => zetaAbelFractKernel z u) :=
    (measurable_fract.complex_ofReal.mul <| by simpa using Complex.measurable_ofReal.pow_const (-z - 1))
  simpa only [neg_mul] using
    (Real.measurable_log.complex_ofReal.fun_mul hmeas).fun_neg.aestronglyMeasurable
lemma eventually_aestronglyMeasurable_param (s : ℂ) :
    ∀ᶠ z in 𝓝 s,
      AEStronglyMeasurable (fun u : ℝ => zetaAbelFractKernel z u) (volume.restrict (Ioi (1 : ℝ))) :=
  Eventually.of_forall fun z => aestronglyMeasurable z (Ioi (1 : ℝ)) measurableSet_Ioi
theorem hasDerivAt_in_param (u : ℝ) (hu : 1 < u) (z : ℂ) :
    HasDerivAt (fun w => zetaAbelFractKernel w u)
      (-((Real.log u) : ℂ) * zetaAbelFractKernel z u) z := by
  have h := HasDerivAt.const_mul_ofReal_cpow_neg_sub_one ((Int.fract u : ℝ) : ℂ)
    (lt_trans zero_lt_one hu) z
  have hfun : (fun w => zetaAbelFractKernel w u) = fun w => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-w - 1) := by
    ext w; simp [zetaAbelFractKernel]
  exact (h.congr_of_eventuallyEq (EventuallyEq.of_eq hfun)).congr_deriv (by
    simp [zetaAbelFractKernel, Complex.ofReal_log (x := u) (hx := le_of_lt (lt_trans zero_lt_one hu)),
      mul_comm, mul_assoc, mul_left_comm])
theorem kernel_deriv_norm_bound_on_ball (ε : ℝ) (u : ℝ) (hu : 1 < u) (x : ℂ) (hx : ε ≤ x.re) :
    ‖-((Real.log u) : ℂ) * zetaAbelFractKernel x u‖ ≤ Real.log u * u ^ (-1 - ε) := by
  have hu1 : (1 : ℝ) ≤ u := le_of_lt hu
  have hinner : ‖zetaAbelFractKernel x u‖ ≤ u ^ (-1 - ε) :=
    (norm_zetaAbelFractKernel_le u hu1 x).trans (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith))
  have hlognorm : ‖-((Real.log u) : ℂ)‖ = Real.log u := by
    have hnonneg : 0 ≤ Real.log u := le_of_lt (Real.log_pos hu)
    simp [norm_neg, Complex.norm_real, abs_of_nonneg hnonneg]
  calc
    ‖-((Real.log u) : ℂ) * zetaAbelFractKernel x u‖
        = Real.log u * ‖zetaAbelFractKernel x u‖ := by rw [norm_mul, hlognorm]
    _ ≤ Real.log u * u ^ (-1 - ε) := mul_le_mul_of_nonneg_left hinner (le_of_lt (Real.log_pos hu))
private lemma ae_on_Ioi_of_all {p : ℝ → Prop} (h : ∀ u ∈ Ioi (1 : ℝ), p u) :
    ∀ᵐ u ∂(volume.restrict (Ioi (1 : ℝ))), p u :=
  ae_restrict_iff' measurableSet_Ioi |>.2 (ae_of_all _ fun u hu => h u hu)
private lemma dist_lt_of_mem_ball_half {z s : ℂ} {δ : ℝ} (hz : z ∈ Metric.ball s (δ / 2)) (hδ : 0 < δ) :
    dist z s < δ :=
  lt_trans (Metric.mem_ball.mp hz) (half_lt_self hδ)
/-- Dominated differentiation under `∫_{(1,∞)} F z`. -/
lemma hasDerivAt_integral_param_dominated_Ioi
  (F F' : ℂ → ℝ → ℂ) (s : ℂ) (δ : ℝ) (hδ : 0 < δ)
  (hmeas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (F z) (volume.restrict (Ioi (1 : ℝ))))
  (hFint : Integrable (F s) (volume.restrict (Ioi (1 : ℝ))))
  (hF'meas : AEStronglyMeasurable (F' s) (volume.restrict (Ioi (1 : ℝ))))
  (bound : ℝ → ℝ) (hbound_int : Integrable bound (volume.restrict (Ioi (1 : ℝ))))
  (hbound : ∀ᵐ u ∂(volume.restrict (Ioi (1 : ℝ))), ∀ z ∈ Metric.ball s δ, ‖F' z u‖ ≤ bound u)
  (hderiv : ∀ᵐ u ∂(volume.restrict (Ioi (1 : ℝ))), ∀ z ∈ Metric.ball s δ,
    HasDerivAt (fun w => F w u) (F' z u) z) :
  HasDerivAt (fun z => ∫ u in Ioi (1 : ℝ), F z u) (∫ u in Ioi (1 : ℝ), F' s u) s := by
  have h :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (1 : ℝ))) (F := F) (F' := F') (x₀ := s)
      (s := Metric.ball s δ) (bound := bound) (Metric.ball_mem_nhds s hδ)
      (hF_meas := hmeas) (hF_int := hFint) (hF'_meas := hF'meas)
      (h_bound := hbound) (bound_integrable := hbound_int) (h_diff := hderiv)
  rcases h with ⟨_, hDeriv⟩
  exact hDeriv
/-- `∫_{(1,∞)} K_z` is analytic in `z` for `re z > 0`. -/
theorem integral_analytic (s : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ (fun z => ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel z u) s := by
  set ε : ℝ := s.re / 2
  have hεpos : 0 < ε := half_pos hs
  obtain ⟨δ, hδpos, hδprop⟩ :=
    Complex.exists_pos_radius_forall_mem_ball_re_ge (z₀ := s) (a := ε) (half_lt_self hs)
  set F : ℂ → ℝ → ℂ := zetaAbelFractKernel
  set F' : ℂ → ℝ → ℂ := fun z u => -((Real.log u) : ℂ) * F z u
  set bound : ℝ → ℝ := fun u => (2 / ε) * u ^ (-1 - ε / 2)
  have hbound_int : Integrable bound (volume.restrict (Ioi (1 : ℝ))) := by
    simpa [bound, IntegrableOn] using
      (integrableOn_Ioi_rpow_of_lt (by linarith [half_pos hεpos]) one_pos).const_mul (2 / ε)
  have hDiff : ∀ᶠ z in 𝓝 s, DifferentiableAt ℂ (fun z0 => ∫ u in Ioi (1 : ℝ), F z0 u) z := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds s (half_pos hδpos)) ?_
    intro z hz
    set δ' : ℝ := δ / 2
    have hz_lt : dist z s < δ := dist_lt_of_mem_ball_half hz hδpos
    have hRe : ∀ y ∈ Metric.ball z δ', ε ≤ y.re := fun y hy =>
      hδprop z y hz_lt (dist_lt_of_mem_ball_half hy hδpos)
    have hzRe : ε ≤ z.re := hδprop s z (by simpa [dist_self] using hδpos) hz_lt
    exact (hasDerivAt_integral_param_dominated_Ioi F F' z δ' (half_pos hδpos)
      (eventually_aestronglyMeasurable_param z)
      (by simpa using integrableOn_Ioi z (lt_of_lt_of_le hεpos hzRe))
      (by simpa [F, F'] using aestronglyMeasurable_param_deriv z)
      bound hbound_int
      (ae_on_Ioi_of_all fun u hu w hw =>
        (kernel_deriv_norm_bound_on_ball ε u hu w (hRe w hw)).trans
          (by simpa [bound] using Real.log_mul_rpow_neg_le_two_div_mul_rpow_neg hεpos hu))
      (ae_on_Ioi_of_all fun u hu w hw => by simpa [F, F'] using hasDerivAt_in_param u hu w)).differentiableAt
  exact (Complex.analyticAt_iff_eventually_differentiableAt
    (f := fun z => ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel z u)).2 hDiff
end ZetaAbelFractKernel
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.NumberTheory.AbelSummation
section
section
open Finset
open scoped BigOperators
variable {𝕜 : Type*} [AddCommGroup 𝕜]
/-- Reindex `∑ k ∈ Icc 1 N, f k` as `∑ n ∈ range N, f (n + 1)`. -/
theorem _root_.Finset.sum_Icc_one_eq_sum_range {N : ℕ} (f : ℕ → 𝕜) :
    ∑ k ∈ Icc 1 N, f k = ∑ n ∈ range N, f (n + 1) := by
  symm
  refine sum_bij (s := range N) (t := Icc 1 N)
    (f := fun n => f (n + 1)) (g := fun k => f k)
    (i := fun n _ => n + 1)
    ?hi ?hinj ?hsurj ?hcongr
  · intro n hn
    have hlt : n < N := mem_range.mp hn
    exact mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le n), Nat.succ_le_of_lt hlt⟩
  · intro a ha b hb h
    exact Nat.succ_injective h
  · intro k hk
    rcases mem_Icc.mp hk with ⟨hk1, hk2⟩
    refine ⟨k - 1, mem_range.mpr ?_, ?_⟩
    · have hsucc : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (by simpa [hsucc] using hk2)
    · simp [Nat.sub_add_cancel hk1]
  · intro n hn
    rfl
/-- If `f 0 = 0`, the term at `0` in `Icc 0 N` is redundant. -/
theorem _root_.Finset.sum_Icc_zero_eq_sum_Icc_one {N : ℕ} {f : ℕ → 𝕜} (h0 : f 0 = 0) :
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k := by
  have hdecomp : insert 0 (Icc 1 N) = Icc 0 N := by
    simpa [Nat.succ_eq_add_one] using
      insert_Icc_succ_left_eq_Icc (a := 0) (b := N) (h := Nat.zero_le N)
  have hnotmem : (0 : ℕ) ∉ Icc 1 N := by
    intro h
    exact (not_le.mpr (Nat.lt_succ_self 0)) (mem_Icc.mp h).1
  calc
    ∑ k ∈ Icc 0 N, f k = ∑ k ∈ insert 0 (Icc 1 N), f k := by simp [hdecomp]
    _ = f 0 + ∑ k ∈ Icc 1 N, f k := by simp
    _ = ∑ k ∈ Icc 1 N, f k := by simp [h0]
/-- If `f 0 = 0`, summing over `Icc 0 m` equals summing `f (n + 1)` over `range m`. -/
theorem _root_.Finset.sum_Icc_zero_eq_sum_range_succ {m : ℕ} {f : ℕ → 𝕜} (h0 : f 0 = 0) :
    ∑ k ∈ Icc 0 m, f k = ∑ n ∈ range m, f (n + 1) := by
  rw [sum_Icc_zero_eq_sum_Icc_one h0, sum_Icc_one_eq_sum_range]
/-- Floor-summation reindexing for sequences with `c 0 = 0`. -/
theorem _root_.sum_Icc_zero_floor_eq_sum_range {c : ℕ → 𝕜} (hc0 : c 0 = 0) (t : ℝ) :
    ∑ k ∈ Icc 0 ⌊t⌋₊, c k = ∑ n ∈ range ⌊t⌋₊, c (n + 1) :=
  Finset.sum_Icc_zero_eq_sum_range_succ (m := ⌊t⌋₊) (f := c) hc0
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaPartialSum
section
section
open scoped BigOperators Topology
open Real Set Filter Topology MeasureTheory Complex Nat ZetaAbelFractKernel
/-- Partial sum of the Dirichlet series defining `ζ` for `re s > 1`. -/
noncomputable def zetaPartialSum (s : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, (n + 1 : ℂ) ^ (-s)
namespace ZetaPartialSum
private lemma natCast_floor_eq_sub_fract (u : ℝ) (hu : 0 ≤ u) :
    (Nat.floor u : ℂ) = (u : ℂ) - ((Int.fract u : ℝ) : ℂ) := by
  have hfloorR : (Nat.floor u : ℝ) = (Int.floor u : ℝ) := by
    simpa using natCast_floor_eq_intCast_floor (R := ℝ) (a := u) hu
  have hfloorC : (Nat.floor u : ℂ) = ((Int.floor u : ℝ) : ℂ) := congrArg (fun x : ℝ => (x : ℂ)) hfloorR
  have hIFR : (Int.floor u : ℝ) = u - Int.fract u := (eq_sub_iff_add_eq).2 (Int.floor_add_fract u)
  have hIFC : ((Int.floor u : ℝ) : ℂ) = ((u - Int.fract u : ℝ) : ℂ) := congrArg (fun x : ℝ => (x : ℂ)) hIFR
  exact hfloorC.trans (by simpa [sub_eq_add_neg] using hIFC)
private lemma intervalIntegrable_mul_cpow_id (s : ℂ) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => (u : ℂ) * (u : ℂ) ^ (-s - 1)) volume a b := by
  have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) * (u : ℂ) ^ (-s - 1)) (Icc a b) :=
    Complex.continuous_ofReal.continuousOn.mul
      (Complex.continuousOn_ofReal_cpow (r := -s - 1) (ha := one_pos.trans_le ha))
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) (a := a) (b := b)
    (f := fun u : ℝ => (u : ℂ) * (u : ℂ) ^ (-s - 1)) hab).2
    (hcont.integrableOn_compact isCompact_Icc)
private lemma abel_summation (s : ℂ) (N : ℕ) (hN : 1 ≤ N) :
    zetaPartialSum s N
      = (N : ℂ) * (N : ℂ) ^ (-s)
        - ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (-s * (u : ℂ) ^ (-s - 1)) := by
  set f : ℝ → ℂ := fun u => (u : ℂ) ^ (-s)
  let c : ℕ → ℂ := fun k => if k = 0 then 0 else (1 : ℂ)
  have hle : (1 : ℝ) ≤ N := mod_cast hN
  have hdiff : ∀ t ∈ Set.Icc (1 : ℝ) N, DifferentiableAt ℝ f t := fun t ht => by
    by_cases hs : s = 0; · simp [f, hs]
    simpa [f] using (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le zero_lt_one ht.1).ne'
      (neg_ne_zero.mpr hs)).differentiableAt
  have hint : IntegrableOn (deriv f) (Set.Icc (1 : ℝ) (N : ℝ)) :=
    (Complex.continuousOn_deriv_ofReal_cpow_neg (s := s) (a := (1 : ℝ)) (b := (N : ℝ)) zero_lt_one).integrableOn_compact
      isCompact_Icc
  have habel :=
    sum_mul_eq_sub_integral_mul₀' (c := c) (f := f) (m := N)
      (hc := by simp [c]) (hf_diff := hdiff) (hf_int := hint)
  have hLHS : (∑ k ∈ Finset.Icc 0 N, f k * c k) = zetaPartialSum s N := by
    rw [Finset.sum_Icc_zero_eq_sum_range_succ (by simp [c])]
    simp [zetaPartialSum, f, c]
  have hInt_congr :
      (∫ u in (1 : ℝ)..N, deriv f u * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k)
        = ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (-s * (u : ℂ) ^ (-s - 1)) := by
    apply intervalIntegral.integral_congr_Ioc_of_le hle
    intro u hu
    rw [sum_Icc_zero_floor_eq_sum_range (hc0 := by simp [c]) u, Complex.deriv_ofReal_cpow_neg s (lt_trans zero_lt_one hu.1)]
    simp [c, Finset.sum_const, Finset.card_range, mul_comm, mul_left_comm]
  calc
    zetaPartialSum s N
        = f N * (∑ k ∈ Finset.Icc 0 N, c k)
            - ∫ u in (1 : ℝ)..N, deriv f u * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k := by
          simpa [hLHS] using habel.trans (by rw [← intervalIntegral.integral_of_le hle])
    _ = f N * (∑ k ∈ Finset.Icc 0 N, c k)
            - ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (-s * (u : ℂ) ^ (-s - 1)) := by
          rw [hInt_congr]
    _ = (N : ℂ) * (N : ℂ) ^ (-s)
            - ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (-s * (u : ℂ) ^ (-s - 1)) := by
          have hMain : f N * (∑ k ∈ Finset.Icc 0 N, c k) = (N : ℂ) * f N := by
            rw [Finset.sum_Icc_zero_eq_sum_range_succ (by simp [c])]
            simp [c, f, Finset.sum_const, Finset.card_range, mul_comm]
          rw [hMain]; simp [f]
private lemma abel_split (s : ℂ) (N : ℕ) (hN : 1 ≤ N) :
    zetaPartialSum s N = (N : ℂ) ^ (1 - s) + s * ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (u : ℂ) ^ (-s - 1) := by
  rw [abel_summation s N hN]
  have hInt :
      ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (-s * (u : ℂ) ^ (-s - 1))
        = (-s) * ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (u : ℂ) ^ (-s - 1) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr_Ioc_of_le (mod_cast hN)]
    intro u _; simp [neg_mul, mul_left_comm]
  rw [hInt, sub_eq_add_neg, neg_mul, neg_neg]
  simp [Complex.natCast_mul_cpow_neg_eq_cpow_one_sub N s (Nat.ne_of_gt (Nat.succ_le_iff.mp hN))]
private lemma integral_split_fract (s : ℂ) (N : ℕ) (hN : 1 ≤ N) :
    ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (u : ℂ) ^ (-s - 1)
      = (∫ u in (1 : ℝ)..N, (u : ℂ) ^ (-s))
        - ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u := by
  have hab : (1 : ℝ) ≤ N := mod_cast hN
  have hI1 := intervalIntegrable_mul_cpow_id s le_rfl hab
  have hI2 := ZetaAbelFractKernel.intervalIntegrable s le_rfl hab
  calc
    ∫ u in (1 : ℝ)..N, (Nat.floor u : ℂ) * (u : ℂ) ^ (-s - 1)
        = ∫ u in (1 : ℝ)..N, ((u : ℂ) - ((Int.fract u : ℝ) : ℂ)) * (u : ℂ) ^ (-s - 1) := by
          apply intervalIntegral.integral_congr_Ioc_of_le hab
          intro u hu
          simp [natCast_floor_eq_sub_fract u (le_trans zero_le_one (le_of_lt hu.1)), sub_eq_add_neg]
    _ = (∫ u in (1 : ℝ)..N, (u : ℂ) * (u : ℂ) ^ (-s - 1))
          - ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u := by
          rw [← intervalIntegral.integral_sub hI1 hI2]
          apply intervalIntegral.integral_congr_Ioc_of_le hab
          intro u _; simp [sub_mul, zetaAbelFractKernel]
    _ = (∫ u in (1 : ℝ)..N, (u : ℂ) ^ (-s))
          - ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u := by
          congr 1
          apply intervalIntegral.integral_congr_Ioc_of_le hab
          intro u hu
          exact Complex.ofReal_cpow_mul_cpow_neg_sub_one (s := s) (hu := lt_trans zero_lt_one hu.1)
private lemma cpow_integral (s : ℂ) (hs : s ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    s * ∫ u in (1 : ℝ)..N, (u : ℂ) ^ (-s) = s / (1 - s) * ((N : ℂ) ^ (1 - s) - 1) := by
  have h01leN : (1 : ℝ) ≤ (N : ℝ) := mod_cast hN
  have hint : ∫ u in (1 : ℝ)..N, (u : ℂ) ^ (-s)
      = ((N : ℂ) ^ ((-s) + 1) - (1 : ℂ) ^ ((-s) + 1)) / ((-s) + 1) := by
    have hrne : -s ≠ (-1 : ℂ) := fun h => hs (neg_inj.mp h)
    simpa using integral_cpow (a := (1 : ℝ)) (b := (N : ℝ)) (r := -s)
      (Or.inr ⟨hrne, by simp [uIcc_of_le h01leN]⟩)
  calc s * ∫ u in (1 : ℝ)..N, (u : ℂ) ^ (-s)
      = s * (((N : ℂ) ^ ((-s) + 1) - (1 : ℂ) ^ ((-s) + 1)) / ((-s) + 1)) := by
        simpa using congrArg (s * ·) hint
      _ = s * (((N : ℂ) ^ (1 - s) - 1) / (1 - s)) := by
        rw [one_cpow, show (1 : ℂ) - s = -s + 1 from by ring]
      _ = s / (1 - s) * ((N : ℂ) ^ (1 - s) - 1) := by field_simp
private lemma abel_sub_fract (s : ℂ) (N : ℕ) (hN : 1 ≤ N) :
    zetaPartialSum s N
      = (N : ℂ) ^ (1 - s)
        + (s * ∫ u in (1 : ℝ)..N, (u : ℂ) ^ (-s))
        - (s * ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u) := by
  rw [abel_split s N hN, integral_split_fract s N hN, mul_sub, add_sub_assoc]
/-- Abel tail formula for `re s > 1`. -/
theorem abel_formula (s : ℂ) (hs : s ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    zetaPartialSum s N
      = (N : ℂ) ^ (1 - s) / (1 - s) + 1 + 1 / (s - 1)
        - s * ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u := by
  have hstep := abel_sub_fract s N hN
  rw [cpow_integral s hs N hN] at hstep
  let A := (N : ℂ) ^ (1 - s)
  have halg : A + s / (1 - s) * (A - 1) = A / (1 - s) + 1 + 1 / (s - 1) := by
    field_simp [sub_ne_zero.mpr hs, sub_ne_zero.mpr hs.symm]; ring
  rwa [halg] at hstep
lemma tendsto_natCast_cpow_zero_of_neg_re (w : ℂ) (hw : w.re < 0) :
    Tendsto (fun N : ℕ => (N : ℂ) ^ w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : (fun N : ℕ => (N : ℝ) ^ w.re) =ᶠ[atTop] fun N : ℕ => ‖(N : ℂ) ^ w‖ := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [Complex.norm_natCast_cpow_of_pos hN w]
  rw [tendsto_congr' (EventuallyEq.symm h1)]
  rw [show w.re = -(-w.re) from by ring]
  exact (tendsto_rpow_neg_atTop (neg_pos.mpr hw)).comp tendsto_natCast_atTop_atTop
/-- `zetaPartialSum` converges to `riemannZeta` for `re s > 1`. -/
theorem tendsto_riemannZeta (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => zetaPartialSum s N) atTop (𝓝 (riemannZeta s)) := by
  set g : ℕ → ℂ := fun n => if n = 0 then 0 else (n : ℂ) ^ (-s)
  set h : ℕ → ℂ := fun n => (n + 1 : ℂ) ^ (-s)
  have hsne : s ≠ 0 := by
    intro h0
    have : (0 : ℝ) < s.re := lt_trans (show (0 : ℝ) < 1 by norm_num) hs
    simpa [h0] using ne_of_gt this
  have hgSumm : Summable g := by
    simpa [g, one_div_natCast_cpow_eq_ite_cpow_neg s hsne] using
      (Complex.summable_one_div_nat_cpow (p := s)).2 hs
  have hhSumm : Summable h := by
    have : Summable (fun n => g (n + 1)) := (summable_nat_add_iff (f := g) (k := 1)).2 hgSumm
    simpa [Function.comp_apply, h, g] using this
  have hg0 : g 0 = 0 := by simp [g]
  have h_tsum_eq : (∑' n, h n) = ∑' n, g n := by
    have : (∑' n, g n) = ∑' n, g (n + 1) := by simpa [hg0, add_comm] using Summable.tsum_eq_zero_add hgSumm
    simpa [h, g] using this.symm
  have hzeta : riemannZeta s = ∑' n, g n := by
    simpa [g, one_div_natCast_cpow_eq_ite_cpow_neg s hsne] using
      zeta_eq_tsum_one_div_nat_cpow (s := s) hs
  simpa [zetaPartialSum, h, h_tsum_eq.trans hzeta.symm] using Summable.tendsto_sum_tsum_nat hhSumm
end ZetaPartialSum
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaAbelContinuation
section
section
open scoped Topology
open Real Set Filter Topology MeasureTheory Complex ZetaPartialSum ZetaAbelFractKernel
/-- Lower threshold on `re s` for the Abel integral continuation of `ζ`. -/
noncomputable def zetaAbelContinuationReLower : ℝ := 1 / 10
theorem zetaAbelContinuationReLower_pos : 0 < zetaAbelContinuationReLower := by
  change 0 < (1 / 10 : ℝ)
  norm_num
theorem one_lt_zetaAbelContinuationReLower : zetaAbelContinuationReLower < (1 : ℝ) := by
  change (1 / 10 : ℝ) < 1
  norm_num
theorem zetaAbelContinuationReLower_lt_half : zetaAbelContinuationReLower < (2⁻¹ : ℝ) := by
  change (1 / 10 : ℝ) < (2⁻¹ : ℝ)
  norm_num
/-- Domain `{s : ℂ | s ≠ 1 ∧ re s > 1/10}` where the Abel continuation of `ζ` is proved. -/
def zetaAbelContinuationDomain : Set ℂ :=
  {s | s ≠ (1 : ℂ) ∧ zetaAbelContinuationReLower < s.re}
theorem isOpen_zetaAbelContinuationDomain : IsOpen zetaAbelContinuationDomain := by
  change IsOpen ({s : ℂ | s ≠ 1} ∩ {s : ℂ | zetaAbelContinuationReLower < s.re})
  exact isOpen_compl_singleton.inter (isOpen_lt continuous_const Complex.continuous_re)
theorem isPreconnected_zetaAbelContinuationDomain : IsPreconnected zetaAbelContinuationDomain := by
  convert (Complex.isPathConnected_halfSpace_re_gt_diff_singleton
      (a := zetaAbelContinuationReLower) (p := (1 : ℂ)) one_lt_zetaAbelContinuationReLower).isConnected.isPreconnected using 1
  ext z; simp [zetaAbelContinuationDomain, and_comm]
theorem two_mem_zetaAbelContinuationDomain : (2 : ℂ) ∈ zetaAbelContinuationDomain := by
  refine ⟨by norm_num, ?_⟩
  change (1 / 10 : ℝ) < (2 : ℂ).re
  norm_num
theorem zetaAbelContinuationDomain_re_pos {s : ℂ} (hs : s ∈ zetaAbelContinuationDomain) :
    0 < s.re := lt_trans zetaAbelContinuationReLower_pos hs.2
theorem mem_zetaAbelContinuationDomain_of_re {s : ℂ} (hs_ne : s ≠ 1)
    (hs_re : zetaAbelContinuationReLower < s.re) : s ∈ zetaAbelContinuationDomain :=
  ⟨hs_ne, hs_re⟩
/-- Abel renormalization `1 + (s-1)⁻¹ - s ∫_{(1,∞)} K_s`. -/
noncomputable def zetaAbelContinuationFormula (s : ℂ) : ℂ :=
  1 + 1 / (s - 1) - s * ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u
theorem riemannZeta_abel_integral (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = zetaAbelContinuationFormula s := by
  have hsne : s ≠ 1 := by
    intro h
    have hre : s.re = 1 := by simp [h]
    linarith
  set G : ℕ → ℂ := fun N =>
    (N : ℂ) ^ (1 - s) / (1 - s) + 1 + 1 / (s - 1)
      - s * ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u
  have hEv : ∀ᶠ N in atTop, zetaPartialSum s N = G N :=
    (eventually_ge_atTop 1).mono fun N hN => (abel_formula s hsne N hN).trans rfl
  have hG_to_zeta := (tendsto_congr' hEv).mp (tendsto_riemannZeta s hs)
  have hA : Tendsto (fun N : ℕ => (N : ℂ) ^ (1 - s) / (1 - s)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_comm] using
      (Tendsto.const_mul (1 / (1 - s))
        (tendsto_natCast_cpow_zero_of_neg_re (1 - s)
          (by rw [Complex.sub_re, Complex.one_re]; linarith)))
  have hK : Tendsto (fun _ : ℕ => (1 + 1 / (s - 1) : ℂ)) atTop
      (𝓝 (1 + 1 / (s - 1))) := tendsto_const_nhds
  have hIntMul := (tendsto_integral_Ioi s hs).const_mul s
  set Aseq : ℕ → ℂ := fun N => (N : ℂ) ^ (1 - s) / (1 - s)
  set Kseq : ℕ → ℂ := fun _ => (1 + 1 / (s - 1) : ℂ)
  set Iseq : ℕ → ℂ := fun N => s * ∫ u in (1 : ℝ)..N, zetaAbelFractKernel s u
  have hSum : Tendsto (fun N => Aseq N + Kseq N) atTop (𝓝 (1 + 1 / (s - 1))) := by
    simpa using! ((continuous_fst.add continuous_snd).tendsto _).comp (hA.prodMk_nhds hK)
  have hG_limit : Tendsto G atTop
      (𝓝 ((1 + 1 / (s - 1)) - s * ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u)) := by
    have hSub : Tendsto (fun N => Aseq N + Kseq N - Iseq N) atTop
        (𝓝 ((1 + 1 / (s - 1)) - s * ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u)) := by
      simpa [Function.comp_apply, Function.comp_def, sub_eq_add_neg] using
        ((continuous_fst.add continuous_snd).tendsto _).comp (hSum.prodMk_nhds hIntMul.neg)
    have hGdef : (fun N => Aseq N + Kseq N - Iseq N) = G := by
      funext N
      simp [Aseq, Kseq, Iseq, G, add_comm, add_left_comm, add_assoc, sub_eq_add_neg]
    simpa [hGdef] using hSub
  have huniq := tendsto_nhds_unique hG_to_zeta hG_limit
  simpa [zetaAbelContinuationFormula, sub_eq_add_neg] using huniq
/-- On `zetaAbelContinuationDomain`, the Abel formula satisfies the standard strip bound. -/
theorem norm_zetaAbelContinuationFormula_le (s : ℂ) (hs : s ∈ zetaAbelContinuationDomain) :
    ‖zetaAbelContinuationFormula s‖ ≤ 1 + ‖1 / (s - 1)‖ + ‖s‖ / s.re := by
  set g : ℝ → ℝ := fun u => u ^ (-s.re - 1)
  let μ := (volume : Measure ℝ).restrict (Ioi (1 : ℝ))
  have hs_re := zetaAbelContinuationDomain_re_pos hs
  have hint :
      ‖s‖ * ‖∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u‖ ≤ ‖s‖ / s.re :=
    mul_le_mul_of_nonneg_left
      ((MeasureTheory.norm_integral_le_of_norm_le (μ := μ)
        (f := fun u => zetaAbelFractKernel s u) (g := g)
        (by
          simpa [μ, g, IntegrableOn] using
            (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos))
        (by
          refine (ae_restrict_iff' measurableSet_Ioi).2 (MeasureTheory.ae_of_all _ ?_)
          intro u hu
          simpa [g] using norm_zetaAbelFractKernel_le u (le_of_lt hu) s)).trans
        (by simpa [μ, g, one_div] using
          (le_of_eq (by simp [integral_Ioi_rpow_neg_re_sub_one (s := s) hs_re]))))
      (norm_nonneg s)
  have hsplit :
      ‖zetaAbelContinuationFormula s‖ ≤
        1 + ‖(s - 1)⁻¹‖ + ‖s‖ * ‖∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u‖ := by
    simp only [zetaAbelContinuationFormula, one_div]
    calc
      ‖1 + (s - 1)⁻¹ - s * ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u‖
          ≤ ‖1 + (s - 1)⁻¹‖ + ‖-s * ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u‖ := by
            simpa [sub_eq_add_neg] using
              norm_add_le (1 + (s - 1)⁻¹) (-s * ∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u)
      _ ≤ 1 + ‖(s - 1)⁻¹‖ + ‖s‖ * ‖∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u‖ := by
        gcongr
        · simpa [norm_one] using norm_add_le (1 : ℂ) ((s - 1)⁻¹)
        · exact (norm_mul_le (-s) (∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u)).trans_eq
            (by rw [norm_neg])
  calc
    ‖zetaAbelContinuationFormula s‖
        ≤ 1 + ‖(s - 1)⁻¹‖ + ‖s‖ * ‖∫ u in Ioi (1 : ℝ), zetaAbelFractKernel s u‖ := hsplit
    _ ≤ 1 + ‖(s - 1)⁻¹‖ + ‖s‖ / s.re := add_le_add_right hint _
    _ ≤ 1 + ‖1 / (s - 1)‖ + ‖s‖ / s.re := by simp [one_div]
/-- The Abel continuation formula is analytic on `zetaAbelContinuationDomain`. -/
theorem analyticOn_zetaAbelContinuationFormula :
    AnalyticOn ℂ zetaAbelContinuationFormula zetaAbelContinuationDomain := by
  simp only [AnalyticOn, zetaAbelContinuationDomain, Set.mem_ofPred_eq]
  intro s ⟨hs_ne, hs_re⟩
  apply AnalyticAt.analyticWithinAt
  refine analyticAt_const.add (analyticAt_const.div (analyticAt_id.sub analyticAt_const) ?_) |>.sub
    (analyticAt_id.mul (integral_analytic s (lt_trans zetaAbelContinuationReLower_pos hs_re)))
  exact sub_ne_zero.mpr hs_ne
/-- The Abel integral formula agrees with `ζ` on `zetaAbelContinuationDomain`. -/
theorem riemannZeta_eq_zetaAbelContinuationFormula (s : ℂ) (hs : s ∈ zetaAbelContinuationDomain) :
    riemannZeta s = zetaAbelContinuationFormula s := by
  have hUo := isOpen_zetaAbelContinuationDomain
  have hζ : AnalyticOnNhd ℂ riemannZeta zetaAbelContinuationDomain := by
    rw [← hUo.analyticOn_iff_analyticOnNhd]
    have h : AnalyticOn ℂ riemannZeta ({1} : Set ℂ)ᶜ :=
      isOpen_compl_singleton.analyticOn_iff_analyticOnNhd.mpr analyticOn_riemannZeta
    exact AnalyticOn.mono h fun _ hz => hz.1
  have hF : AnalyticOnNhd ℂ zetaAbelContinuationFormula zetaAbelContinuationDomain := by
    rw [← hUo.analyticOn_iff_analyticOnNhd]
    exact analyticOn_zetaAbelContinuationFormula
  have hEq : riemannZeta =ᶠ[𝓝 (2 : ℂ)] zetaAbelContinuationFormula := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
      using riemannZeta_abel_integral w hw
  exact (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    hζ hF isPreconnected_zetaAbelContinuationDomain two_mem_zetaAbelContinuationDomain hEq) hs
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaConvexity
section
section
open scoped BigOperators Topology
open Real Set Filter Topology MeasureTheory Complex
/-- On `zetaAbelContinuationDomain`, `‖ζ s‖ ≤ 1 + ‖(s - 1)⁻¹‖ + ‖s‖ / re s`. -/
theorem norm_riemannZeta_le (s : ℂ) (hs : s ∈ zetaAbelContinuationDomain) :
    ‖riemannZeta s‖ ≤ 1 + ‖1 / (s - 1)‖ + ‖s‖ / s.re := by
  rw [riemannZeta_eq_zetaAbelContinuationFormula s hs]
  exact norm_zetaAbelContinuationFormula_le s hs
namespace StripBounds
end StripBounds
open StripBounds
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.ZetaFiniteOrder
section
section
open Complex Set Filter Topology Metric
open scoped Real
namespace Complex
/-- Boundedness of completedRiemannZeta₀ on compact sets. -/
lemma completedRiemannZeta₀_bounded_on_closedBall (R : ℝ) (_hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, ‖w‖ ≤ R → ‖completedRiemannZeta₀ w‖ ≤ M := by
  have hcont : ContinuousOn completedRiemannZeta₀ (Metric.closedBall 0 R) :=
    differentiable_completedZeta₀.continuous.continuousOn
  exact exists_norm_bound_on_closedBall hcont
/-- The functional equation lets one work in the half-plane `1 / 2 ≤ re z`. -/
lemma exists_completedRiemannZeta₀_right_halfPlane (z : ℂ) :
    ∃ w : ℂ,
      completedRiemannZeta₀ w = completedRiemannZeta₀ z ∧
        (2⁻¹ : ℝ) ≤ w.re ∧ ‖w‖ ≤ 1 + ‖z‖ := by
  refine ⟨if z.re < (2⁻¹ : ℝ) then 1 - z else z, ?_, ?_, ?_⟩
  · by_cases hzr : z.re < (2⁻¹ : ℝ)
    · have hw : (if z.re < (2⁻¹ : ℝ) then 1 - z else z) = 1 - z := by
        simp [hzr]
      simpa [hw] using (completedRiemannZeta₀_one_sub z)
    · simp [hzr]
  · by_cases hzr : z.re < (2⁻¹ : ℝ)
    · have : (if z.re < (2⁻¹ : ℝ) then 1 - z else z).re = 1 - z.re := by
        simp [hzr]
      linarith [this, hzr]
    · simpa [hzr] using le_of_not_gt hzr
  · by_cases hzr : z.re < (2⁻¹ : ℝ)
    · have hw : (if z.re < (2⁻¹ : ℝ) then 1 - z else z) = 1 - z := by
        simp [hzr]
      have : ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := by
        simpa using (norm_sub_le (1 : ℂ) z)
      simpa [hw, norm_one, add_comm, add_left_comm, add_assoc] using this
    · simp [hzr]
/-- `completedRiemannZeta₀` has order at most one: for every `ε > 0` there exists `C > 0` with
`‖completedRiemannZeta₀ z‖ ≤ exp (C * (1 + ‖z‖) ^ (1 + ε))`. -/
theorem completedRiemannZeta₀_order_one :
    ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ z : ℂ,  ‖completedRiemannZeta₀ z‖ ≤
      Real.exp (C * (1 + ‖z‖) ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨M, hM_nonneg, hM⟩ := completedRiemannZeta₀_bounded_on_closedBall 3 (by norm_num)
  obtain ⟨CΓ, hCΓ_pos, hΓ⟩ := Complex.Gammaℝ.Stirling.bound_re_ge_zero
  let C : ℝ :=
    max (Real.log (M + 1) + 1) (((2 : ℝ) ^ (1 + ε)) * (10 + CΓ / ε) + 1)
  refine ⟨C, ?_, ?_⟩
  · have : (0 : ℝ) < Real.log (M + 1) + 1 := by
      have hlog : 0 ≤ Real.log (M + 1) := by
        have : (1 : ℝ) ≤ M + 1 := by linarith [hM_nonneg]
        exact Real.log_nonneg this
      linarith
    exact lt_of_lt_of_le this (le_max_left _ _)
  · intro z
    obtain ⟨w, hw_eq, hw_re, hw_norm_le⟩ := exists_completedRiemannZeta₀_right_halfPlane z
    have hw_re0 : 0 ≤ w.re := by linarith
    have htransfer : ‖completedRiemannZeta₀ z‖ = ‖completedRiemannZeta₀ w‖ := by
      simp [hw_eq]
    have hz_base : (1 : ℝ) ≤ (1 + ‖z‖) ^ (1 + ε) :=
      one_le_one_add_norm_rpow (z := z) (by linarith [le_of_lt hε])
    by_cases hw_small : ‖w‖ ≤ 3
    · have hbw : ‖completedRiemannZeta₀ w‖ ≤ M := hM w hw_small
      have hlogC : Real.log (M + 1) ≤ C := by
        have : Real.log (M + 1) + 1 ≤ C := le_max_left _ _
        linarith
      have hpos : 0 < (M + 1 : ℝ) := by linarith [hM_nonneg]
      have hM_le_exp : M ≤ Real.exp (Real.log (M + 1)) := by
        have : Real.exp (Real.log (M + 1)) = M + 1 := by simpa using (Real.exp_log hpos)
        linarith [this]
      have : ‖completedRiemannZeta₀ w‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε)) := by
        have h1 : ‖completedRiemannZeta₀ w‖ ≤ Real.exp (Real.log (M + 1)) := by
          exact le_trans hbw hM_le_exp
        have h2 : Real.log (M + 1) ≤ C * (1 + ‖z‖) ^ (1 + ε) := by
          have hlogMC : Real.log (M + 1) ≤ C := hlogC
          have hCmul : C ≤ C * (1 + ‖z‖) ^ (1 + ε) := by
            have hC0 : 0 ≤ C := le_trans (by
              have : (0 : ℝ) < Real.log (M + 1) + 1 := by
                have hlog : 0 ≤ Real.log (M + 1) := Real.log_nonneg (by linarith [hM_nonneg])
                linarith
              exact this.le) (le_max_left _ _)
            have := mul_le_mul_of_nonneg_left hz_base hC0
            simpa [mul_one] using this
          exact le_trans hlogMC hCmul
        exact le_trans h1 (Real.exp_le_exp.2 h2)
      simpa [htransfer] using this
    · have hw_large : 3 < ‖w‖ := lt_of_not_ge hw_small
      have hw_norm1 : 1 ≤ ‖w‖ := le_trans (by norm_num) (le_of_lt hw_large)
      have hw_ne0 : w ≠ 0 := by
        intro h0; have : (‖w‖ : ℝ) = 0 := by simp [h0]
        linarith [hw_large]
      have hw_ne1 : w ≠ 1 := by
        intro h1; have : (‖w‖ : ℝ) = 1 := by simp [h1]
        linarith [hw_large]
      have hGamma : ‖Complex.Gammaℝ w‖ ≤ Real.exp (CΓ * ‖w‖ * Real.log (1 + ‖w‖)) :=
        hΓ w hw_re0 hw_norm1
      have hw_dom := mem_zetaAbelContinuationDomain_of_re hw_ne1
        (lt_of_lt_of_le zetaAbelContinuationReLower_lt_half hw_re)
      have hzeta0 := norm_riemannZeta_le w hw_dom
      have hdist1 : ‖1 / (w - 1)‖ ≤ 1 := by
        have hnorm : ‖w‖ ≤ ‖w - 1‖ + 1 := by
          have : ‖(w - 1) + (1 : ℂ)‖ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          simpa [sub_add_cancel w (1 : ℂ), norm_one] using this
        have hsub : (2 : ℝ) ≤ ‖w - 1‖ := by
          have : ‖w‖ ≤ ‖w - 1‖ + 1 := by simpa [norm_one] using hnorm
          linarith [hw_large]
        have hsub' : (1 : ℝ) ≤ ‖w - 1‖ := le_trans (by norm_num) hsub
        simpa [one_div, norm_inv] using inv_le_one_of_one_le₀ hsub'
      have hdiv : ‖w‖ / w.re ≤ 2 * ‖w‖ := by
        have hhalf_pos : (0 : ℝ) < (2⁻¹ : ℝ) := by norm_num
        have hinv : (1 / w.re : ℝ) ≤ 2 := by
          have : (1 / w.re : ℝ) ≤ (1 / (2⁻¹ : ℝ)) :=
            one_div_le_one_div_of_le hhalf_pos hw_re
          simpa using this.trans_eq (by norm_num)
        calc
          ‖w‖ / w.re = ‖w‖ * (1 / w.re) := by ring
          _ ≤ ‖w‖ * 2 := mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
          _ = 2 * ‖w‖ := by ring
      have hzeta_le : ‖riemannZeta w‖ ≤ 2 + 2 * ‖w‖ := by
        have hzeta' : ‖riemannZeta w‖ ≤ 1 + ‖1 / (w - 1)‖ + ‖w‖ / w.re := by
          simpa [one_div] using hzeta0
        linarith [hzeta', hdist1, hdiv]
      have hGamma_ne0 : Complex.Gammaℝ w ≠ 0 :=
        Complex.Gammaℝ_ne_zero_of_re_pos (by linarith [hw_re])
      have hΛ_def : completedRiemannZeta w = riemannZeta w * Complex.Gammaℝ w := by
        have hzeta_def := (riemannZeta_def_of_ne_zero (s := w) hw_ne0)
        have hzeta_mul := congrArg (fun x => x * Complex.Gammaℝ w) hzeta_def
        have : riemannZeta w * Complex.Gammaℝ w = completedRiemannZeta w := by
          simpa [div_eq_mul_inv, mul_assoc, hGamma_ne0] using hzeta_mul
        simpa [mul_comm, mul_left_comm, mul_assoc] using this.symm
      have hΛ_bound :
          ‖completedRiemannZeta w‖ ≤ (2 + 2 * ‖w‖) * Real.exp (CΓ * ‖w‖ * Real.log (1 + ‖w‖)) := by
        calc
          ‖completedRiemannZeta w‖ = ‖riemannZeta w * Complex.Gammaℝ w‖ := by simp [hΛ_def]
          _ ≤ ‖riemannZeta w‖ * ‖Complex.Gammaℝ w‖ := norm_mul_le _ _
          _ ≤ (2 + 2 * ‖w‖) * Real.exp (CΓ * ‖w‖ * Real.log (1 + ‖w‖)) := by
            exact mul_le_mul hzeta_le hGamma (by positivity) (by positivity)
      have hΛ0_def : completedRiemannZeta₀ w =
          completedRiemannZeta w + 1 / w + 1 / (1 - w) := by
        have h := completedRiemannZeta_eq w
        have h' := congrArg (fun x => x + (1 / w) + (1 / (1 - w))) h
        simpa [add_assoc, add_left_comm, add_comm, sub_eq_add_neg] using h'.symm
      have hinv1 : ‖1 / w‖ ≤ 1 := by
        have : (1 : ℝ) ≤ ‖w‖ := le_trans (by norm_num) (le_of_lt hw_large)
        simpa [one_div, norm_inv] using inv_le_one_of_one_le₀ this
      have hinv2 : ‖1 / (1 - w)‖ ≤ 1 := by
        have hnorm : ‖w‖ ≤ ‖w - 1‖ + 1 := by
          have : ‖(w - 1) + (1 : ℂ)‖ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          simpa [sub_add_cancel w (1 : ℂ), norm_one] using this
        have : (2 : ℝ) ≤ ‖w - 1‖ := by linarith [hw_large, hnorm]
        have : (1 : ℝ) ≤ ‖w - 1‖ := le_trans (by norm_num) this
        simpa [one_div, norm_inv, norm_sub_rev] using inv_le_one_of_one_le₀ this
      have hΛ0_bound : ‖completedRiemannZeta₀ w‖ ≤ ‖completedRiemannZeta w‖ + 2 := by
        have : ‖completedRiemannZeta₀ w‖ ≤ ‖completedRiemannZeta w‖ + ‖1 / w‖ + ‖1 / (1 - w)‖ := by
          simpa [hΛ0_def, add_assoc] using
            (norm_add₃_le (a := completedRiemannZeta w) (b := (1 / w)) (c := (1 / (1 - w))))
        linarith [this, hinv1, hinv2]
      have hB_nonneg : 0 ≤ CΓ * ‖w‖ * Real.log (1 + ‖w‖) := by
        have hlog : 0 ≤ Real.log (1 + ‖w‖) := Real.log_nonneg (by linarith [norm_nonneg w])
        have hC0 : 0 ≤ CΓ := le_of_lt hCΓ_pos
        exact mul_nonneg (mul_nonneg hC0 (norm_nonneg w)) hlog
      have hexp_ge_one : (1 : ℝ) ≤ Real.exp (CΓ * ‖w‖ * Real.log (1 + ‖w‖)) := by
        simpa using (Real.one_le_exp_iff.2 hB_nonneg)
      have hΛ0_mul_exp :
          ‖completedRiemannZeta₀ w‖ ≤ (5 + 5 * ‖w‖) * Real.exp (CΓ * ‖w‖ * Real.log (1 + ‖w‖)) := by
        have hw1 : (1 : ℝ) ≤ ‖w‖ := le_trans (by norm_num) (le_of_lt hw_large)
        have h2 : (2 : ℝ) ≤ (3 + 3 * ‖w‖) * Real.exp (CΓ * ‖w‖ * Real.log (1 + ‖w‖)) := by
          nlinarith [hexp_ge_one, hw1]
        have :
            ‖completedRiemannZeta w‖ + 2 ≤
              (5 + 5 * ‖w‖) * Real.exp (CΓ * ‖w‖ * Real.log (1 + ‖w‖)) := by
          nlinarith [hΛ_bound, h2]
        exact le_trans hΛ0_bound this
      have hlog : Real.log (1 + ‖w‖) ≤ (1 + ‖w‖) ^ ε / ε :=
        Real.log_le_rpow_div (by linarith [norm_nonneg w]) hε
      have hB_le : CΓ * ‖w‖ * Real.log (1 + ‖w‖) ≤ (CΓ / ε) * (1 + ‖w‖) ^ (1 + ε) := by
        have hw_le : ‖w‖ ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
        have hpos : 0 < (1 + ‖w‖ : ℝ) := by linarith [norm_nonneg w]
        have hlog' : Real.log (1 + ‖w‖) ≤ (1 / ε) * (1 + ‖w‖) ^ ε := by
          simpa [div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm] using hlog
        have hpowε_nonneg : 0 ≤ (1 + ‖w‖) ^ ε := by positivity
        have hstep1 : ‖w‖ * Real.log (1 + ‖w‖) ≤ ‖w‖ * ((1 / ε) * (1 + ‖w‖) ^ ε) :=
          mul_le_mul_of_nonneg_left hlog' (norm_nonneg w)
        have hfactor_nonneg : 0 ≤ (1 / ε) * (1 + ‖w‖) ^ ε := by
          exact mul_nonneg (by positivity) hpowε_nonneg
        have hstep2 :
            ‖w‖ * ((1 / ε) * (1 + ‖w‖) ^ ε) ≤ (1 + ‖w‖) * ((1 / ε) * (1 + ‖w‖) ^ ε) :=
          mul_le_mul_of_nonneg_right hw_le hfactor_nonneg
        have hmulPow : (1 + ‖w‖) * (1 + ‖w‖) ^ ε = (1 + ‖w‖) ^ (1 + ε) := by
          have h := (Real.rpow_add hpos (1 : ℝ) ε)
          simpa [Real.rpow_one, mul_assoc, mul_left_comm, mul_comm] using h.symm
        have hstep :
            ‖w‖ * Real.log (1 + ‖w‖) ≤ (1 / ε) * (1 + ‖w‖) ^ (1 + ε) := by
          have : ‖w‖ * Real.log (1 + ‖w‖) ≤ (1 + ‖w‖) * ((1 / ε) * (1 + ‖w‖) ^ ε) :=
            le_trans hstep1 hstep2
          calc
            ‖w‖ * Real.log (1 + ‖w‖)
                ≤ (1 + ‖w‖) * ((1 / ε) * (1 + ‖w‖) ^ ε) := this
            _ = (1 / ε) * ((1 + ‖w‖) * (1 + ‖w‖) ^ ε) := by ring
            _ = (1 / ε) * (1 + ‖w‖) ^ (1 + ε) := by simp [hmulPow]
        have hCΓ0 : 0 ≤ CΓ := le_of_lt hCΓ_pos
        have := mul_le_mul_of_nonneg_left hstep hCΓ0
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
      have hpref :
          (5 + 5 * ‖w‖) ≤ Real.exp (10 * (1 + ‖w‖) ^ (1 + ε)) := by
        have hlin : (5 + 5 * ‖w‖ : ℝ) ≤ 10 * (1 + ‖w‖) := by nlinarith [norm_nonneg w]
        have hbase : (1 : ℝ) ≤ (1 + ‖w‖) := by linarith [norm_nonneg w]
        have hexp : (1 + ‖w‖) ≤ (1 + ‖w‖) ^ (1 + ε) := by
          have : (1 : ℝ) ≤ (1 + ε : ℝ) := by linarith [le_of_lt hε]
          simpa [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hbase this)
        have : (10 * (1 + ‖w‖) : ℝ) ≤ 10 * (1 + ‖w‖) ^ (1 + ε) := by nlinarith [hexp]
        exact le_trans hlin (le_trans this (Real.le_exp_self _))
      have hbig :
          ‖completedRiemannZeta₀ w‖ ≤
            Real.exp ((10 + CΓ / ε) * (1 + ‖w‖) ^ (1 + ε)) := by
        set X : ℝ := (1 + ‖w‖) ^ (1 + ε)
        have hexp_replace :
            Real.exp (CΓ * ‖w‖ * Real.log (1 + ‖w‖)) ≤ Real.exp ((CΓ / ε) * X) :=
          Real.exp_le_exp.2 (by simpa [X] using hB_le)
        have hC0 : 0 ≤ (5 + 5 * ‖w‖ : ℝ) := by positivity
        have h1 : ‖completedRiemannZeta₀ w‖ ≤ (5 + 5 * ‖w‖) * Real.exp ((CΓ / ε) * X) :=
          le_trans hΛ0_mul_exp (by
            simpa [mul_assoc] using (mul_le_mul_of_nonneg_left hexp_replace hC0))
        have h2 :
            (5 + 5 * ‖w‖) * Real.exp ((CΓ / ε) * X) ≤
              Real.exp (10 * X) * Real.exp ((CΓ / ε) * X) := by
          have : (5 + 5 * ‖w‖) ≤ Real.exp (10 * X) := by
            simpa [X] using hpref
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have h3 : Real.exp (10 * X) * Real.exp ((CΓ / ε) * X) = Real.exp ((10 + CΓ / ε) * X) := by
          calc
            Real.exp (10 * X) * Real.exp ((CΓ / ε) * X)
                = Real.exp (10 * X + (CΓ / ε) * X) := by
                    simp [Real.exp_add]
            _ = Real.exp ((10 + CΓ / ε) * X) := by ring_nf
        have : ‖completedRiemannZeta₀ w‖ ≤ Real.exp ((10 + CΓ / ε) * X) :=
          le_trans (le_trans h1 h2) (by simp [h3])
        simpa [X] using this
      have hw_le_z : (1 + ‖w‖ : ℝ) ≤ 2 * (1 + ‖z‖) := by linarith [hw_norm_le, norm_nonneg z]
      have hwbase_nonneg : (0 : ℝ) ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
      have hε' : (0 : ℝ) ≤ 1 + ε := by linarith [le_of_lt hε]
      have hpow_le :
          (1 + ‖w‖) ^ (1 + ε) ≤ (2 * (1 + ‖z‖)) ^ (1 + ε) :=
        Real.rpow_le_rpow hwbase_nonneg hw_le_z hε'
      have hC_ge : ((2 : ℝ) ^ (1 + ε)) * (10 + CΓ / ε) ≤ C := by
        have : ((2 : ℝ) ^ (1 + ε)) * (10 + CΓ / ε) + 1 ≤ C := le_max_right _ _
        linarith
      have hzpos : 0 ≤ (1 + ‖z‖ : ℝ) := by linarith [norm_nonneg z]
      have hmul_rpow :
          (2 * (1 + ‖z‖)) ^ (1 + ε) = (2 : ℝ) ^ (1 + ε) * (1 + ‖z‖) ^ (1 + ε) := by
        simpa [mul_assoc] using
          (Real.mul_rpow (x := (2 : ℝ)) (y := (1 + ‖z‖)) (z := (1 + ε)) (by positivity) hzpos)
      have hdom :
          (10 + CΓ / ε) * (1 + ‖w‖) ^ (1 + ε) ≤ C * (1 + ‖z‖) ^ (1 + ε) := by
        calc
          (10 + CΓ / ε) * (1 + ‖w‖) ^ (1 + ε)
              ≤ (10 + CΓ / ε) * (2 * (1 + ‖z‖)) ^ (1 + ε) := by gcongr
          _ = ((2 : ℝ) ^ (1 + ε)) * (10 + CΓ / ε) * (1 + ‖z‖) ^ (1 + ε) := by
                simp [hmul_rpow]
                ring
          _ ≤ C * (1 + ‖z‖) ^ (1 + ε) := by
                have : ((2 : ℝ) ^ (1 + ε)) * (10 + CΓ / ε) ≤ C := hC_ge
                gcongr
      have : ‖completedRiemannZeta₀ w‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε)) := by
        exact le_trans hbig (Real.exp_le_exp.2 hdom)
      simpa [htransfer] using this
end Complex
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaValues
section
section
open Complex Set
open scoped BigOperators
/-- The functional equation identifies the values of the entire completed zeta function `Λ₀`
at `0` and `1`. -/
theorem completedRiemannZeta₀_zero_eq_one :
    completedRiemannZeta₀ (0 : ℂ) = completedRiemannZeta₀ (1 : ℂ) := by
  have h := completedRiemannZeta₀_one_sub (0 : ℂ)
  simpa using h.symm
end
end
-- Module PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaHadamard
section
section
noncomputable section
open Complex Set
open scoped BigOperators
/-- The completed zeta function `Λ₀` has order at most one. -/
theorem completedRiemannZeta₀_entireOfOrderAtMost_one :
    Complex.Hadamard.EntireOfOrderAtMost (1 : ℝ) completedRiemannZeta₀ := by
  refine ⟨differentiable_completedZeta₀, ?_⟩
  intro ε hε
  simpa [add_comm, add_left_comm, add_assoc] using
    (Complex.completedRiemannZeta₀_order_one ε hε)
/-- The Riemann xi function `ξ` has order at most one. -/
theorem riemannXi_entireOfOrderAtMost_one :
    Complex.Hadamard.EntireOfOrderAtMost (1 : ℝ) riemannXi := by
  refine ⟨differentiable_riemannXi, ?_⟩
  intro ε hε
  rcases completedRiemannZeta₀_entireOfOrderAtMost_one.exists_bound hε with
    ⟨C, hCpos, hΛ⟩
  let b : ℝ := 1 + ε
  let D : ℝ := 4 / b
  let C' : ℝ := C + D + 1
  have hbpos : 0 < b := by dsimp [b]; linarith
  refine ⟨C', by positivity, ?_⟩
  intro z
  let R : ℝ := 1 + ‖z‖
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg z]
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have hRpow1 : 1 ≤ R ^ b :=
    Real.one_le_rpow hR1 hbpos.le
  have hpoly : ‖z * (z - 1)‖ ≤ R ^ 2 := by
    have hz : ‖z‖ ≤ R := by dsimp [R]; linarith [norm_nonneg z]
    have hz1 : ‖z - 1‖ ≤ R := by
      simpa [R] using Complex.norm_sub_one_le_one_add_norm z
    calc
      ‖z * (z - 1)‖ ≤ ‖z‖ * ‖z - 1‖ := norm_mul_le z (z - 1)
      _ ≤ R * R := mul_le_mul hz hz1 (norm_nonneg _) (by positivity)
      _ = R ^ 2 := by ring
  have hquad : R ^ 2 ≤ Real.exp (D * R ^ b) := by
    simpa [D] using Real.sq_le_exp_const_mul_rpow (b := b) (r := R) hbpos hR1
  have hΛz : ‖completedRiemannZeta₀ z‖ ≤ Real.exp (C * R ^ b) := by
    simpa [R, b, add_assoc] using hΛ z
  have hterm :
      ‖z * (z - 1) * completedRiemannZeta₀ z‖ ≤
        Real.exp ((C + D) * R ^ b) := by
    calc
      ‖z * (z - 1) * completedRiemannZeta₀ z‖
          ≤ ‖z * (z - 1)‖ * ‖completedRiemannZeta₀ z‖ := norm_mul_le _ _
      _ ≤ (R ^ 2) * Real.exp (C * R ^ b) :=
          mul_le_mul hpoly hΛz (norm_nonneg _) (by positivity)
      _ ≤ Real.exp (D * R ^ b) * Real.exp (C * R ^ b) :=
          mul_le_mul_of_nonneg_right hquad (by positivity)
      _ = Real.exp ((C + D) * R ^ b) := by
          rw [← Real.exp_add]
          ring_nf
  have hA_nonneg : 0 ≤ (C + D) * R ^ b := by positivity
  have hone_le : (1 : ℝ) ≤ Real.exp ((C + D) * R ^ b) :=
    Real.one_le_exp_iff.mpr hA_nonneg
  have htwo_exp :
      2 * Real.exp ((C + D) * R ^ b) ≤
        Real.exp (((C + D) * R ^ b) + 1) := by
    calc
      2 * Real.exp ((C + D) * R ^ b)
          = Real.exp (Real.log 2) * Real.exp ((C + D) * R ^ b) := by
              have htwo : Real.exp (Real.log 2) = (2 : ℝ) := by
                exact Real.exp_log (by norm_num)
              rw [htwo]
      _ = Real.exp (Real.log 2 + (C + D) * R ^ b) := by
          rw [Real.exp_add]
      _ ≤ Real.exp (((C + D) * R ^ b) + 1) := by
          refine Real.exp_le_exp.2 ?_
          have hlog2 : Real.log 2 ≤ (1 : ℝ) := by
            rw [Real.log_le_iff_le_exp (by norm_num)]
            have h := Real.add_one_le_exp (1 : ℝ)
            norm_num at h
            exact h
          linarith
  have hxi :
      ‖riemannXi z‖ ≤ Real.exp (((C + D) * R ^ b) + 1) := by
    calc
      ‖riemannXi z‖
          = ‖z * (z - 1) * completedRiemannZeta₀ z + 1‖ / 2 := by
              simp [riemannXi]
      _ ≤ (‖z * (z - 1) * completedRiemannZeta₀ z‖ + 1) / 2 := by
          gcongr
          simpa using norm_add_le (z * (z - 1) * completedRiemannZeta₀ z) (1 : ℂ)
      _ ≤ ‖z * (z - 1) * completedRiemannZeta₀ z‖ + 1 := by
          nlinarith [norm_nonneg (z * (z - 1) * completedRiemannZeta₀ z)]
      _ ≤ Real.exp ((C + D) * R ^ b) + 1 := by
          gcongr
      _ ≤ 2 * Real.exp ((C + D) * R ^ b) := by
          linarith
      _ ≤ Real.exp (((C + D) * R ^ b) + 1) := htwo_exp
  exact hxi.trans (Real.exp_le_exp.2 (by
    calc
      ((C + D) * R ^ b) + 1 ≤ ((C + D) * R ^ b) + R ^ b := by
          gcongr
      _ = C' * R ^ b := by
          ring))
end
end
end
section
section
noncomputable section
open Complex Set
/-- ASCII-facing expansion of the completed zeta factor away from zero. -/
theorem completedRiemannZeta_eq_cpow_mul_Gamma_mul_riemannZeta
    {s : ℂ} (hs0 : s ≠ 0) (hGamma : Gamma (s / 2) ≠ 0) :
    completedRiemannZeta s =
      (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s := by
  rw [riemannZeta_def_of_ne_zero hs0, Gammaℝ_def]
  field_simp [hGamma]
theorem neg_two_mul_logDeriv_riemannXi_zero_eq :
    (-2 : ℂ) * logDeriv riemannXi 0 =
      (Real.eulerMascheroniConstant : ℂ) + 2 -
        (Real.log (4 * Real.pi) : ℂ) := by
  have hCompletedDeriv :
      HasDerivAt completedRiemannZeta₀
        (deriv completedRiemannZeta₀ 0) 0 :=
    differentiable_completedZeta₀.differentiableAt.hasDerivAt
  have hQuadratic :
      HasDerivAt (fun s : ℂ => s * (s - 1)) (-1) 0 := by
    have hRaw :=
      (hasDerivAt_id (0 : ℂ)).mul
        ((hasDerivAt_id (0 : ℂ)).sub
          (hasDerivAt_const (0 : ℂ) (1 : ℂ)))
    refine
      (hRaw.congr_of_eventuallyEq
        (Filter.Eventually.of_forall ?_)).congr_deriv ?_
    . intro s
      rfl
    . simp [id_eq]
  have hXiDeriv :
      HasDerivAt riemannXi (-completedRiemannZeta₀ 0 / 2) 0 := by
    have hRaw :=
      (((hQuadratic.mul hCompletedDeriv).add
        (hasDerivAt_const (0 : ℂ) (1 : ℂ))).div_const 2)
    refine
      (hRaw.congr_of_eventuallyEq
        (Filter.Eventually.of_forall ?_)).congr_deriv ?_
    . intro s
      rfl
    . ring
  rw [logDeriv_apply, hXiDeriv.deriv, riemannXi_zero,
    completedRiemannZeta₀_zero_eq_one, completedRiemannZeta₀_one]
  rw [Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
  push_cast
  ring
end
end
end
-- Module Robin1984.NicolasLandau.XiDivisorCriticalLine
section
namespace Robin1984
noncomputable section
open Complex
/-- Away from zero and one, a zero of xi is a zero of completed zeta. -/
theorem completedRiemannZeta_eq_zero_of_riemannXi_eq_zero
    {z : Complex} (hzZero : Not (z = 0)) (hzOne : Not (z = 1))
    (hXi : riemannXi z = 0) :
    completedRiemannZeta z = 0 := by
  rw [riemannXi_eq_mul_completedRiemannZeta hzZero hzOne] at hXi
  have hNumerator :
      z * (z - 1) * completedRiemannZeta z = 0 :=
    (div_eq_zero_iff.mp hXi).resolve_right (by norm_num)
  rcases mul_eq_zero.mp hNumerator with hFactor | hCompleted
  . rcases mul_eq_zero.mp hFactor with hz | hzSub
    . exact (hzZero hz).elim
    . exact (hzOne (sub_eq_zero.mp hzSub)).elim
  . exact hCompleted
/-- Away from zero and one, a zero of xi is a zero of zeta. -/
theorem riemannZeta_eq_zero_of_riemannXi_eq_zero
    {z : Complex} (hzZero : Not (z = 0)) (hzOne : Not (z = 1))
    (hXi : riemannXi z = 0) :
    riemannZeta z = 0 := by
  have hCompleted :
      completedRiemannZeta z = 0 :=
    completedRiemannZeta_eq_zero_of_riemannXi_eq_zero
      hzZero hzOne hXi
  rw [riemannZeta_def_of_ne_zero hzZero, hCompleted, zero_div]
end
end Robin1984
end
-- Module Robin1984.NicolasLandau.XiLogDerivative
section
namespace Robin1984
noncomputable section
open Complex
open scoped BigOperators
/-- Kadiri's exponential pi factor is the usual complex power. -/
theorem zetaPiFactor_eq_cpow_ascii (s : Complex) :
    Kadiri.zetaPiFactor s = (Real.pi : Complex) ^ (-(s / 2)) := by
  unfold Kadiri.zetaPiFactor
  rw [Complex.cpow_def_of_ne_zero, Complex.ofReal_log Real.pi_pos.le]
  . ring_nf
  . exact_mod_cast Real.pi_ne_zero
/-- In the Euler-product half-plane, Kadiri's completed factor is xi. -/
theorem completedZetaFactor_eq_riemannXi_of_one_lt_re
    {s : Complex} (hs : 1 < s.re) :
    Kadiri.completedZetaFactor s = riemannXi s := by
  have hsZero : Not (s = 0) := by
    intro h
    have hRe := congrArg Complex.re h
    norm_num at hRe
    linarith
  have hsOne : Not (s = 1) := by
    intro h
    have hRe := congrArg Complex.re h
    norm_num at hRe
    linarith
  have hHalfRe : 0 < (s / 2).re := by
    simp
    linarith
  have hGammaHalf : Not (Gamma (s / 2) = 0) :=
    Complex.Gamma_ne_zero_of_re_pos hHalfRe
  have hGammaShift :
      Gamma (s / 2 + 1) = (s / 2) * Gamma (s / 2) :=
    Gamma_add_one (s / 2) (div_ne_zero hsZero two_ne_zero)
  have hCompleted :=
    completedRiemannZeta_eq_cpow_mul_Gamma_mul_riemannZeta
      hsZero hGammaHalf
  calc
    Kadiri.completedZetaFactor s =
        (s * (s - 1) / 2) *
          ((Real.pi : Complex) ^ (-s / 2) *
            Gamma (s / 2) * riemannZeta s) := by
      rw [Kadiri.completedZetaFactor, Kadiri.zetaPoleFactor,
        Kadiri.zetaGammaFactor, zetaPiFactor_eq_cpow_ascii,
        hGammaShift]
      rw [show (-(s / 2)) = -s / 2 by ring]
      ring
    _ = (s * (s - 1) / 2) * completedRiemannZeta s := by
      rw [hCompleted]
    _ = riemannXi s := by
      rw [riemannXi_eq_mul_completedRiemannZeta hsZero hsOne]
      ring
/-- The logarithmic derivatives of Kadiri's completed factor and xi agree in
the Euler-product half-plane. -/
theorem logDeriv_completedZetaFactor_eq_riemannXi_of_one_lt_re
    {s : Complex} (hs : 1 < s.re) :
    logDeriv Kadiri.completedZetaFactor s = logDeriv riemannXi s := by
  have hEventually :
      Filter.EventuallyEq (nhds s)
        Kadiri.completedZetaFactor riemannXi := by
    filter_upwards [
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs]
      with w hw
    exact completedZetaFactor_eq_riemannXi_of_one_lt_re hw
  exact (logDeriv_congr_nhds hEventually).self_of_nhds
end
end Robin1984
end
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/RiemannHypothesis.robin_criterion.R2.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @lee-pedri
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a1b5f10131167148e58866a13e9dff838ec803c/proofs/RiemannHypothesis.robin_criterion.R1.H1.R3.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a1b5f10131167148e58866a13e9dff838ec803c/proofs/RiemannHypothesis.robin_criterion.R1.H1.R3.H2.R2.H3.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a1b5f10131167148e58866a13e9dff838ec803c/proofs/RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a1b5f10131167148e58866a13e9dff838ec803c/reductions/RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.lean (via LTS Wiki)
-- Adapted from the Mathlib extension in PrimeNumberTheoremAnd, DigammaSeries.
-- Module PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries
section
section
open Filter Topology Finset Nat
namespace Complex
/-- The norm of `(n : ℂ) + 1` is `n + 1`. -/
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, norm_natCast]
  push_cast
  ring
/-- The partial sums of the series `∑ 1 / (m + 1)` are the harmonic numbers. -/
lemma sum_inv_natCast_add_one (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℂ) + 1)⁻¹ = ((harmonic n : ℚ) : ℂ) := by
  rw [harmonic]
  push_cast
  rfl
/-- The summand of the digamma series, in closed form. -/
lemma inv_add_one_sub_inv_eq {z : ℂ} {m : ℕ} (hzm : z + m ≠ 0) :
    ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ = (z - 1) * (((m : ℂ) + 1) * (z + m))⁻¹ := by
  have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  field_simp
  ring
/-- The Weierstrass bound for the digamma series summand on a bounded substrip of the
right half-plane. -/
lemma norm_inv_add_one_sub_inv_le {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (hzR : ‖z‖ ≤ R) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR0 : (0 : ℝ) ≤ R := le_trans (norm_nonneg z) hzR
  have hrepos : 0 < (z + m).re := by
    rw [add_re, natCast_re]
    linarith
  have hzm : z + m ≠ 0 := fun h => by simp [h] at hrepos
  have hnorm_zm : a * ((m : ℝ) + 1) ≤ ‖z + m‖ := by
    have h1 : (z + m).re ≤ ‖z + m‖ := re_le_norm _
    rw [add_re, natCast_re] at h1
    nlinarith
  have hz1 : ‖z - 1‖ ≤ R + 1 := le_trans (norm_sub_le z 1) (by rw [norm_one]; linarith)
  rw [inv_add_one_sub_inv_eq hzm, norm_mul, norm_inv, norm_mul, norm_natCast_add_one,
    ← div_eq_mul_inv]
  calc ‖z - 1‖ / (((m : ℝ) + 1) * ‖z + m‖)
      ≤ (R + 1) / (((m : ℝ) + 1) * (a * ((m : ℝ) + 1))) := by
        gcongr
    _ = (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by ring_nf
/-- Summability of the comparison series `∑ 1 / (m + 1) ^ 2`. -/
lemma summable_one_div_natCast_add_one_sq :
    Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
  have h := Real.summable_one_div_nat_pow.mpr (one_lt_two : (1 : ℕ) < 2)
  exact ((summable_nat_add_iff 1).mpr h).congr fun n => by push_cast; ring
/-- A summable telescoping series whose terms tend to zero sums to its first term. -/
lemma hasSum_sub_succ_of_tendsto_zero {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] {a : ℕ → E} (h0 : Tendsto a atTop (𝓝 0))
    (hs : Summable fun n => a n - a (n + 1)) :
    HasSum (fun n => a n - a (n + 1)) (a 0) := by
  have h1 : Tendsto (fun n => ∑ i ∈ Finset.range n, (a i - a (i + 1))) atTop (𝓝 (a 0)) := by
    have he : ∀ n, ∑ i ∈ Finset.range n, (a i - a (i + 1)) = a 0 - a n :=
      fun n => Finset.sum_range_sub' a n
    simp only [he]
    simpa using tendsto_const_nhds.sub h0
  have h2 := hs.hasSum
  rwa [tendsto_nhds_unique h2.tendsto_sum_nat h1] at h2
/-- The sequence of approximations to a logarithm of `Gamma z`, the complex analogue of
`Real.BohrMollerup.logGammaSeq`. For `0 < z.re` it converges to a logarithm of `Gamma z`,
and its derivative sequence converges, uniformly on bounded substrips of the half-plane,
to `digamma z`. -/
noncomputable def logGammaSeq (z : ℂ) (n : ℕ) : ℂ :=
  z * (Real.log n : ℂ) + (Real.log (n !) : ℂ) - ∑ m ∈ Finset.range (n + 1), log (z + m)
/-- The increment of `logGammaSeq` in closed form. -/
lemma logGammaSeq_succ_sub {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    logGammaSeq z (n + 1) - logGammaSeq z n
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnC : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hx : 1 + z / ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have hzval : z = -((n : ℂ) + 1) := by
      field_simp at h
      linear_combination h
    rw [hzval] at hz
    simp only [neg_re, add_re, natCast_re, one_re] at hz
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hfacC : (Real.log ((n + 1)!) : ℂ)
      = (Real.log ((n : ℝ) + 1) : ℂ) + (Real.log (n !) : ℂ) := by
    have hfac : Real.log (((n + 1)! : ℕ) : ℝ)
        = Real.log ((n : ℝ) + 1) + Real.log ((n ! : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [Real.log_mul (by positivity) (by exact_mod_cast n.factorial_ne_zero)]
    rw [← ofReal_add]
    exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hfac
  have hlog : log (z + ((n + 1 : ℕ) : ℂ))
      = (Real.log ((n : ℝ) + 1) : ℂ) + log (1 + z / ((n : ℂ) + 1)) := by
    have hxx : ((((n : ℝ) + 1) : ℝ) : ℂ) * (1 + z / ((n : ℂ) + 1)) = z + ((n + 1 : ℕ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [← hxx, log_ofReal_mul hn1 hx]
  unfold logGammaSeq
  rw [Finset.sum_range_succ, hfacC, hlog]
  push_cast
  ring
/-- For `0 < z.re`, the sequence `logGammaSeq z` is Cauchy. -/
lemma cauchySeq_logGammaSeq {z : ℂ} (hz : 0 < z.re) : CauchySeq (logGammaSeq z) := by
  apply cauchySeq_of_summable_dist
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun n => (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2))
    (summable_one_div_natCast_add_one_sq.mul_left _)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn1 hn2
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : 2 * ‖z‖ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn2)
  have hw : ‖z / ((n : ℂ) + 1)‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [norm_div, norm_natCast_add_one]
  have hw2 : ‖z / ((n : ℂ) + 1)‖ ≤ 1 / 2 := by
    rw [hw, div_le_iff₀ (by positivity)]
    linarith
  simp only [Nat.succ_eq_add_one]
  rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm, ← norm_neg, neg_sub,
    logGammaSeq_succ_sub hz n]
  have key : z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1))
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))) := by
    push_cast
    ring
  rw [key]
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog_est : |Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹|
      ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
    have hdiv : Real.log ((n : ℝ) + 1) - Real.log n = Real.log (((n : ℝ) + 1) / n) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have l1 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
      rw [hdiv]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
      have he : ((n : ℝ) + 1) / n - 1 = 1 / n := by
        field_simp
        ring
      linarith
    have l2 : ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at h
      have he : (n : ℝ) / ((n : ℝ) + 1) - 1 = -((n : ℝ) + 1)⁻¹ := by
        field_simp
        ring
      rw [he] at h
      linarith
    have hcomp : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
      have he : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [he, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [abs_le]
    constructor
    · have : (0 : ℝ) ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by positivity
      linarith
    · linarith
  calc ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1)))‖
      ≤ ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖
        + ‖z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))‖ := norm_add_le _ _
    _ ≤ ‖z‖ * (2 * (1 / ((n : ℝ) + 1) ^ 2)) + ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
        apply _root_.add_le_add
        · rw [norm_mul, norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hlog_est (norm_nonneg z)
        · have hlt : ‖z / ((n : ℂ) + 1)‖ < 1 := lt_of_le_of_lt hw2 (by norm_num)
          have hb := norm_log_one_add_sub_self_le hlt
          rw [← norm_neg, neg_sub]
          calc ‖log (1 + z / ((n : ℂ) + 1)) - z / ((n : ℂ) + 1)‖
              ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ / 2 := hb
            _ ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * 2 / 2 := by
                have h2 : (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ ≤ 2 := by
                  rw [← one_div]
                  have h3 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
                    (by linarith : (1 : ℝ) / 2 ≤ 1 - ‖z / ((n : ℂ) + 1)‖)
                  simpa using h3
                gcongr
            _ = ‖z / ((n : ℂ) + 1)‖ ^ 2 := by ring
            _ = ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
                rw [hw, div_pow]
                ring
    _ = (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by ring
/-- On the right half-plane, `exp (logGammaSeq z n) = GammaSeq z n` for `n ≠ 0`. -/
lemma exp_logGammaSeq {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    exp (logGammaSeq z n) = GammaSeq z n := by
  have hne : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := by
    intro m h
    have hpos : 0 < (z + (m : ℂ)).re := by
      rw [add_re, natCast_re]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    simp [h] at hpos
  unfold logGammaSeq GammaSeq
  rw [exp_sub, exp_add, exp_sum]
  congr 1
  · congr 1
    · rw [natCast_log, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), mul_comm z (log (n : ℂ))]
    · rw [natCast_log, exp_log (by exact_mod_cast n.factorial_ne_zero)]
  · exact Finset.prod_congr rfl fun m _ => exp_log (hne m)
/-- The digamma series on the right half-plane. -/
lemma hasSum_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      (digamma z₀ + Real.eulerMascheroniConstant) := by
  set a : ℝ := min (z₀.re / 2) 1 with ha_def
  set R : ℝ := ‖z₀‖ + 1 with hR_def
  have ha : 0 < a := lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  set s : Set ℂ := {w : ℂ | a < w.re} ∩ {w : ℂ | ‖w‖ < R} with hs_def
  have hs_open : IsOpen s :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have haz : a < z₀.re := by
    rw [ha_def]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hz₀R : ‖z₀‖ < R := by rw [hR_def]; linarith
  have hz₀s : z₀ ∈ s := ⟨haz, hz₀R⟩
  have hmem : ∀ w ∈ s, a ≤ w.re ∧ ‖w‖ ≤ R := fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
  have hre_pos : ∀ w ∈ s, 0 < w.re := fun w hw => lt_trans ha hw.1
  have hu : Summable (fun m : ℕ => (R + 1) / (a * ((m : ℝ) + 1) ^ 2)) := by
    refine (summable_one_div_natCast_add_one_sq.mul_left ((R + 1) / a)).congr fun m => ?_
    rw [mul_one_div, div_div]
  have hM : TendstoUniformlyOn
      (fun (N : ℕ) (w : ℂ) => ∑ m ∈ Finset.range N, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s :=
    tendstoUniformlyOn_tsum_nat hu fun m w hw =>
      norm_inv_add_one_sub_inv_le ha ha1 (hmem w hw).1 (hmem w hw).2 m
  have hM1 : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => ∑ m ∈ Finset.range (n + 1), (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    intro u hu'
    exact (tendsto_add_atTop_nat 1).eventually (hM u hu')
  have hcR : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h1 : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ)) atTop
        (𝓝 (-Real.eulerMascheroniConstant)) :=
      Real.tendsto_harmonic_sub_log.neg.congr fun n => by ring
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      apply Filter.Tendsto.inv_tendsto_atTop
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa using h1.sub h2
  have hcC : Tendsto (fun n : ℕ => ((Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))
      atTop (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    have h := (continuous_ofReal.tendsto (-Real.eulerMascheroniConstant)).comp hcR
    have hval : ((-Real.eulerMascheroniConstant : ℝ) : ℂ) = -(Real.eulerMascheroniConstant : ℂ) := by
      push_cast
      ring
    rw [← hval]
    exact h
  have hcU := hcC.tendstoUniformlyOn_const s
  have hF' : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => (Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (w + m)⁻¹)
      (fun (w : ℂ) => -(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    have hadd := hcU.add hM1
    refine hadd.congr ?_
    filter_upwards with n
    intro w hw
    simp only [Pi.add_apply]
    rw [Finset.sum_sub_distrib, sum_inv_natCast_add_one (n + 1)]
    push_cast [harmonic_succ]
    ring
  have hderiv : ∀ n : ℕ, ∀ x : ℂ, x ∈ s →
      HasDerivAt (fun w => logGammaSeq w n)
        ((Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
    intro n x hx
    have hre : 0 < x.re := hre_pos x hx
    have h1 : HasDerivAt (fun w : ℂ => w * (Real.log n : ℂ) + (Real.log (n !) : ℂ))
        ((Real.log n : ℂ)) x := (hasDerivAt_mul_const _).add_const _
    have h2 : HasDerivAt (fun w : ℂ => ∑ m ∈ Finset.range (n + 1), log (w + m))
        (∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
      apply HasDerivAt.fun_sum
        (A := fun (m : ℕ) (w : ℂ) => log (w + m)) (A' := fun m : ℕ => (x + m)⁻¹)
      intro m _
      have hmem : x + (m : ℂ) ∈ slitPlane := by
        rw [mem_slitPlane_iff]
        left
        rw [add_re, natCast_re]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hinner : HasDerivAt (fun w : ℂ => w + (m : ℂ)) 1 x := (hasDerivAt_id x).add_const _
      simpa using! (hasDerivAt_log hmem).comp x hinner
    simpa only [logGammaSeq] using! h1.sub h2
  have hptw : ∀ x : ℂ, x ∈ s →
      Tendsto (fun n => logGammaSeq x n) atTop (𝓝 (limUnder atTop (logGammaSeq x))) :=
    fun x hx => (cauchySeq_logGammaSeq (hre_pos x hx)).tendsto_limUnder
  have hkey : HasDerivAt (fun w => limUnder atTop (logGammaSeq w))
      (-(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)) z₀ :=
    hasDerivAt_of_tendstoUniformlyOn hs_open hF'
      (Filter.Eventually.of_forall fun n x hx => hderiv n x hx) hptw hz₀s
  have hEq : ∀ w ∈ s, exp (limUnder atTop (logGammaSeq w)) = Gamma w := by
    intro w hw
    have h2 := (continuous_exp.tendsto _).comp (hptw w hw)
    have h3 : Tendsto (fun n => GammaSeq w n) atTop
        (𝓝 (exp (limUnder atTop (logGammaSeq w)))) := by
      apply h2.congr'
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact exp_logGammaSeq (hre_pos w hw) hn
    exact tendsto_nhds_unique h3 (GammaSeq_tendsto_Gamma w)
  have hGd : HasDerivAt Gamma (Gamma z₀ * (-(Real.eulerMascheroniConstant : ℂ)
      + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹))) z₀ := by
    have hexp := hkey.cexp
    rw [hEq z₀ hz₀s] at hexp
    exact hexp.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hs_open.mem_nhds hz₀s) fun w hw => (hEq w hw).symm)
  have hne : ∀ m : ℕ, z₀ ≠ -(m : ℂ) := by
    intro m h
    rw [h] at hz₀
    simp only [neg_re, natCast_re] at hz₀
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hdig : digamma z₀ = -(Real.eulerMascheroniConstant : ℂ)
      + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) := by
    rw [digamma_def, logDeriv_apply, hGd.deriv, mul_div_cancel_left₀ _ (Gamma_ne_zero hne)]
  have hsm : Summable (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) :=
    Summable.of_norm_bounded hu fun m =>
      norm_inv_add_one_sub_inv_le ha ha1 haz.le hz₀R.le m
  have ht : ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      = digamma z₀ + Real.eulerMascheroniConstant := by
    rw [hdig]
    ring
  exact ht ▸ hsm.hasSum
end Complex
end
end
open Complex
theorem riemannXi_one_eq_half :
    riemannXi (1 : Complex) = 1 / 2 := by
  simpa [riemannXi_zero] using (riemannXi_one_sub (0 : Complex))
/-- The xi functional equation reverses the logarithmic derivative at the
endpoints zero and one. -/
theorem logDeriv_riemannXi_one_eq_neg_zero :
    logDeriv riemannXi (1 : Complex) = -logDeriv riemannXi 0 := by
  have hOuter :
      HasDerivAt riemannXi
        (deriv riemannXi (1 - (0 : Complex))) (1 - (0 : Complex)) :=
    differentiable_riemannXi.differentiableAt.hasDerivAt
  have hInner :
      HasDerivAt (fun z : Complex => 1 - z) (-1) 0 :=
    (hasDerivAt_id (0 : Complex)).const_sub 1
  have hRaw := hOuter.comp (0 : Complex) hInner
  have hComposite :
      HasDerivAt (fun z : Complex => riemannXi (1 - z))
        (-deriv riemannXi (1 : Complex)) 0 := by
    refine
      (hRaw.congr_of_eventuallyEq
        (Filter.Eventually.of_forall ?_)).congr_deriv ?_
    . intro z
      rfl
    . simp
  have hFunction :
      (fun z : Complex => riemannXi (1 - z)) = riemannXi := by
    funext z
    exact riemannXi_one_sub z
  have hDerivZero :
      deriv riemannXi 0 = -deriv riemannXi (1 : Complex) := by
    have h := hComposite.deriv
    rw [hFunction] at h
    exact h
  have hDerivOne :
      deriv riemannXi (1 : Complex) = -deriv riemannXi 0 := by
    have h := congrArg Neg.neg hDerivZero
    simpa using h.symm
  rw [logDeriv_apply, logDeriv_apply, hDerivOne,
    riemannXi_one_eq_half, riemannXi_zero]
  ring
open Complex Filter Set MeasureTheory Metric
open scoped Topology Classical ComplexConjugate
noncomputable section
namespace LocalFormula

lemma removeZeros (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    (S : Finset ℂ) (hS : ∀ a ∈ S, f a = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ a ∈ S, g a ≠ 0) ∧
      ∀ z, f z = (∏ a ∈ S, (z-a)^(analyticOrderNatAt f a)) * g z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨g,hg,hn,he⟩ := ih fun b hb => hS b (Finset.mem_insert_of_mem hb)
    let P := fun z : ℂ => ∏ b ∈ S, (z-b)^(analyticOrderNatAt f b)
    have hp : AnalyticAt ℂ P a := by unfold P; fun_prop
    have hnP : P a ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun b hb => pow_ne_zero _
        (sub_ne_zero.mpr fun h => ha (h ▸ hb))
    have hne : analyticOrderAt g a ≠ ⊤ := by
      intro h
      have heq := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero a hg.analyticAt).mp h
      apply h0
      rw [he, heq]
      simp
    have horder : analyticOrderNatAt f a = analyticOrderNatAt g a := by
      have hp0 := hp.analyticOrderAt_eq_zero.mpr hnP
      have he' : f = P * g := funext he
      rw [he', analyticOrderNatAt_mul hp (hg.analyticAt _) (by simp [hp0]) hne]
      simp [analyticOrderNatAt, hp0]
    obtain ⟨u,hu,hu0,hue⟩ :=
      ((hg.analyticAt a).analyticOrderNatAt_eq_iff hne).mp horder.symm
    let v (z : ℂ) := if z = a then u a else g z / (z-a)^analyticOrderNatAt f a
    have hv : Differentiable ℂ v := by
      intro z
      by_cases hz : z = a
      · subst z
        apply hu.differentiableAt.congr_of_eventuallyEq
        filter_upwards [hue] with t ht
        simp only [v]
        split
        · exact congrArg u (by assumption : t = a).symm
        · rename_i h
          rw [ht,smul_eq_mul,mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h))]
      · apply ((hg z).div ((differentiableAt_id.sub_const a).pow _)
          (pow_ne_zero (analyticOrderNatAt f a) (sub_ne_zero.mpr hz))).congr_of_eventuallyEq
        filter_upwards [eventually_ne_nhds hz] with t ht
        simp [v,ht]
    refine ⟨v,hv,?_,?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz'
      · simpa [v]
      · have h : z ≠ a := fun e => ha (e ▸ hz')
        simpa only [v,if_neg h] using div_ne_zero (hn z hz') (pow_ne_zero
          (analyticOrderNatAt f a) (sub_ne_zero.mpr h))
    · intro z
      have hez : g z = (z-a)^analyticOrderNatAt f a * v z := by
        by_cases hz : z = a
        · subst z
          simpa [v,smul_eq_mul] using hue.self_of_nhds
        · simp [v,hz,mul_div_cancel₀ _ (pow_ne_zero (analyticOrderNatAt f a) (sub_ne_zero.mpr hz))]
      rw [he,hez,Finset.prod_insert ha]
      ring

lemma getLog (g : ℂ → ℂ) (hg : Differentiable ℂ g) {R : ℝ} (hR : 0 < R)
    (hn : ∀ z ∈ ball (0:ℂ) R, g z ≠ 0) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ (∀ z ∈ ball (0:ℂ) R, HasDerivAt F (logDeriv g z) z) ∧
      ∀ z ∈ ball (0:ℂ) R, Complex.exp (F z) = g z / g 0 := by
  have hd : DifferentiableOn ℂ (logDeriv g) (ball 0 R) :=
    hg.deriv.differentiableOn.div hg.differentiableOn hn
  obtain ⟨F,hF,hF'⟩ := hd.isExactOn_ball.with_val_at 0 0
  refine ⟨F,hF,hF',?_⟩
  let Q (z : ℂ) := g z / Complex.exp (F z)
  have hq (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : HasDerivAt Q 0 z := by
    have he := (hg z).hasDerivAt.div (hF' z hz).cexp (Complex.exp_ne_zero _)
    convert he using 1 <;> try rfl
    rw [logDeriv_apply]
    field_simp [hn z hz]
    ring
  intro z hz
  have h0 := mem_ball_self (x := (0:ℂ)) hR
  have he : Q z = Q 0 := by
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      (fun w hw => (hq w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hq w hw).deriv) hz h0
  simp only [Q,hF,Complex.exp_zero,div_one] at he
  exact (eq_div_iff (hn _ h0)).mpr (by rw [mul_comm]; exact ((div_eq_iff (Complex.exp_ne_zero _)).mp he).symm)

-- Cauchy on the primitive and Schwarz on its derivative.
lemma log_change (g : ℂ → ℂ) (hg : Differentiable ℂ g) {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hn : ∀ z ∈ ball (0:ℂ) (4*R), g z ≠ 0)
    (hb : ∀ z ∈ ball (0:ℂ) (4*R), ‖g z / g 0‖ ≤ Real.exp M)
    {s : ℂ} (hs : ‖s‖ < R) :
    ‖logDeriv g s - logDeriv g 0‖ ≤ (2*M/R + 2*M/R)/R * ‖s‖ := by
  have h4 : 0 < 4*R := by linarith
  obtain ⟨F,hF,hF',he⟩ := getLog g hg h4 hn
  have hf : DifferentiableOn ℂ F (ball 0 (4*R)) :=
    fun z hz => (hF' z hz).differentiableAt.differentiableWithinAt
  have hre : MapsTo F (ball 0 (4*R)) {z | z.re ≤ M} := by
    intro z hz
    exact Real.exp_le_exp.mp (by rw [← Complex.norm_exp, he z hz]; exact hb z hz)
  have hL (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : ‖logDeriv g z‖ ≤ 2*M/R := by
    have hz' := mem_ball_zero_iff.mp hz
    have hsub : closedBall z R ⊆ ball (0:ℂ) (4*R) := by
      intro w hw
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_sub_add w z, show ‖w-z‖ ≤ R from dist_eq_norm w z ▸ mem_closedBall.mp hw]
    rw [← (hF' z (hsub (mem_closedBall_self hR.le))).deriv]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (hf.diffContOnCl_ball hsub)
    intro w hw
    have hw' : ‖w‖ ≤ 2*R := by
      have hw'' := mem_sphere.mp hw
      rw [dist_eq_norm] at hw''
      linarith [norm_le_norm_sub_add w z]
    have hw4 := hsub (sphere_subset_closedBall hw)
    refine (Complex.borelCaratheodory_zero hM hf hre h4 hw4 hF).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 4*R-‖w‖)]
    nlinarith
  have hd : DifferentiableOn ℂ (logDeriv g) (ball 0 R) :=
    hg.deriv.differentiableOn.div hg.differentiableOn
      (fun z hz => hn z (ball_subset_ball (by linarith) hz))
  have hm : MapsTo (logDeriv g) (ball 0 R)
      (closedBall (logDeriv g 0) (2*M/R + 2*M/R)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hL z hz) (hL 0 (mem_ball_self hR)))
  simpa only [dist_eq_norm, sub_zero] using Complex.dist_le_div_mul_dist_of_mapsTo_ball
    hd hm (mem_ball_zero_iff.mpr hs)

lemma finzeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (r : ℝ) :
    {z | ‖z‖ ≤ r ∧ f z = 0}.Finite := by
  have h := (show AnalyticOnNhd ℂ f univ from fun z _ => hf.analyticAt z).preimage_zero_mem_codiscrete h0
  have h' : f ⁻¹' {0}ᶜ ∈ codiscreteWithin (closedBall (0:ℂ) r) :=
    codiscreteWithin_mono (subset_univ _) h
  refine ((isCompact_closedBall (0:ℂ) r).finite_sdiff_of_mem_codiscreteWithin h').subset ?_
  exact fun z hz => ⟨mem_closedBall_zero_iff.mpr hz.1, fun hbad => hbad hz.2⟩

lemma isolate (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    {R M : ℝ} (hR : 0 < R)
    (hb : ∀ z, ‖z‖ = 8*R → ‖f z‖ ≤ Real.exp M * ‖f 0‖)
    (S : Finset ℂ) (hS : ∀ z, z ∈ S ↔ ‖z‖ ≤ 4*R ∧ f z = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z ∈ ball (0:ℂ) (4*R), g z ≠ 0) ∧
      (∀ z ∈ ball (0:ℂ) (4*R), ‖g z / g 0‖ ≤ Real.exp M) ∧
      ∀ z, f z = (∏ a ∈ S, (z-a)^(analyticOrderNatAt f a)) * g z := by
  obtain ⟨g,hg,hn,he⟩ := removeZeros f hf h0 S (fun z hz => ((hS z).mp hz).2)
  have hn' : ∀ z ∈ ball (0:ℂ) (4*R), g z ≠ 0 := by
    intro z hz h
    have hz' : f z = 0 := by rw [he,h,mul_zero]
    exact hn z ((hS z).mpr ⟨(mem_ball_zero_iff.mp hz).le,hz'⟩) h
  refine ⟨g,hg,hn',?_,he⟩
  have hg0 := hn' 0 (mem_ball_self (by positivity))
  intro w hw
  have h8 : 0 < 8*R := by positivity
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0:ℂ)) (r := 8*R))
    (hg.div_const (g 0)).diffContOnCl ?_ (subset_closure (ball_subset_ball (by linarith) hw))
  rw [frontier_ball _ h8.ne']
  intro z hz
  have hz' : ‖z‖ = 8*R := by simpa [mem_sphere] using hz
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h0)
  refine le_trans ?_ (hb z hz')
  rw [he 0, he z, norm_mul, norm_mul, norm_div, norm_prod, norm_prod, mul_comm _ ‖g z‖,
    mul_comm _ ‖g 0‖, ← mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hg0)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro a ha
  rw [norm_pow,norm_pow,zero_sub,norm_neg]
  apply pow_le_pow_left₀ (norm_nonneg _)
  linarith [norm_le_norm_sub_add z a, ((hS a).mp ha).1]

lemma log_product {f g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (S : Finset ℂ) (hS : ∀ a ∈ S, f a = 0)
    (he : ∀ z, f z = (∏ a ∈ S, (z-a)^(analyticOrderNatAt f a)) * g z)
    {z : ℂ} (hz : f z ≠ 0) :
    logDeriv f z = ∑ a ∈ S, (analyticOrderNatAt f a : ℂ) / (z-a) + logDeriv g z := by
  let P (a t : ℂ) := (t-a)^(analyticOrderNatAt f a)
  have hn (a : ℂ) (ha : a ∈ S) : z-a ≠ 0 :=
    sub_ne_zero.mpr fun e => hz (e.symm ▸ hS a ha)
  have hp (a : ℂ) (ha : a ∈ S) : P a z ≠ 0 := pow_ne_zero _ (hn a ha)
  have hq : g z ≠ 0 := right_ne_zero_of_mul (by rwa [← he z] :
    (∏ a ∈ S, (z-a)^(analyticOrderNatAt f a)) * g z ≠ 0)
  have hP (a : ℂ) : Differentiable ℂ (P a) := by unfold P; fun_prop
  have heq : f = fun t => (∏ a ∈ S, P a t) * g t := funext he
  conv_lhs => rw [heq]
  rw [logDeriv_mul z (Finset.prod_ne_zero_iff.mpr hp) hq (by fun_prop) (hg z),
    logDeriv_prod hp (fun a _ => hP a z)]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := ((hasDerivAt_id' z).sub_const a).pow (analyticOrderNatAt f a)
  rw [logDeriv_apply, show deriv (P a) z = _ from hd.deriv]
  unfold P
  cases analyticOrderNatAt f a with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_sub_one, mul_one, pow_succ]
    field_simp [hn a ha]

lemma scale_bound {f : ℂ → ℂ} (h0 : ‖f 0‖ = 1 / 2) {C : ℝ} (hC : 0 < C)
    (hb : ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖)^((1:ℝ)+1/2)))
    {T : ℝ} (hT : 1 ≤ T) (z : ℂ) (hz : ‖z‖ = 8*T^2) :
    ‖f z‖ ≤ Real.exp ((27*C+1)*T^3) * ‖f 0‖ := by
  have htp : 0 < T := by linarith
  have he : (1+‖z‖)^((1:ℝ)+1/2) ≤ 27*T^3 := by
    calc
      _ ≤ ((3*T)^2)^((1:ℝ)+1/2) := Real.rpow_le_rpow (by positivity)
        (by nlinarith) (by norm_num)
      _ = 27*T^3 := by
        rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 3*T),
          show (↑(2:ℕ):ℝ)*(1+1/2) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
        ring
  rw [h0]
  have h : C * (1+‖z‖)^((1:ℝ)+1/2) + 1 ≤ (27*C+1)*T^3 := by
    nlinarith [one_le_pow₀ hT (n := 3)]
  have h' := Real.exp_le_exp.mpr h
  rw [Real.exp_add] at h'
  nlinarith [hb z, Real.add_one_le_exp 1, norm_nonneg (f z)]

def disk (f : ℂ → ℂ) (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (T : ℝ) : Finset ℂ :=
  (finzeros hf h0 (4*T^2)).toFinset

lemma disk_mem {f : ℂ → ℂ} {hf : Differentiable ℂ f} {h0 : f 0 ≠ 0} {T : ℝ} (z : ℂ) :
    z ∈ disk f hf h0 T ↔ ‖z‖ ≤ 4*T^2 ∧ f z = 0 :=
  Set.Finite.mem_toFinset _

lemma finite_expansion {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    (h0' : ‖f 0‖ = 1 / 2) {C : ℝ} (hC : 0 < C)
    (hb : ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖)^((1:ℝ)+1/2)))
    {s : ℂ} (hs : f s ≠ 0) :
    Tendsto (fun T : ℝ => ∑ a ∈ disk f hf h0 T, ((analyticOrderNatAt f a : ℂ) / (s-a) +
      (analyticOrderNatAt f a : ℂ) / a)) atTop (𝓝 (logDeriv f s - logDeriv f 0)) := by
  have hl : Tendsto (fun T : ℝ => (4*(27*C+1)*‖s‖)/T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ hl
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_gt_atTop ‖s‖] with T hT ht
  have htp : 0 < T := by linarith
  have ht2 : ‖s‖ < T^2 := by nlinarith
  let S := disk f hf h0 T
  have hS (a : ℂ) (ha : a ∈ S) := ((disk_mem a).mp ha).2
  obtain ⟨g,hg,hn,he,hfg⟩ := isolate f hf h0 (by positivity)
    (scale_bound h0' hC hb hT) S disk_mem
  have hl' := log_change g hg (by positivity) (by positivity) hn he ht2
  rw [dist_comm,dist_eq_norm,log_product hg S hS hfg hs,log_product hg S hS hfg h0]
  simp only [zero_sub, div_neg, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  dsimp [S] at *
  ring_nf at hl' ⊢
  convert hl' using 1
  field_simp

lemma xi0 : riemannXi 0 ≠ 0 := by rw [riemannXi_zero]; norm_num

lemma xi1 : riemannXi 1 ≠ 0 := by simp [riemannXi_one_eq_half]

def Z (T : ℝ) := disk riemannXi differentiable_riemannXi xi0 T

lemma memZ {T : ℝ} {z : ℂ} : z ∈ Z T ↔ ‖z‖ ≤ 4*T^2 ∧ riemannXi z = 0 :=
  disk_mem z

lemma xi_right {z : ℂ} (hz : 1 ≤ z.re) : riemannXi z ≠ 0 := by
  intro h
  have hn : z ≠ 0 := fun e => xi0 (e ▸ h)
  have ho : z ≠ 1 := fun e => xi1 (e ▸ h)
  exact riemannZeta_ne_zero_of_one_le_re hz
    (Robin1984.riemannZeta_eq_zero_of_riemannXi_eq_zero hn ho h)

lemma strip {T : ℝ} {z : ℂ} (hz : z ∈ Z T) :
    riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 := by
  have h := (memZ.mp hz).2
  have hn : z ≠ 0 := fun e => xi0 (e ▸ h)
  have ho : z ≠ 1 := fun e => xi1 (e ▸ h)
  refine ⟨Robin1984.riemannZeta_eq_zero_of_riemannXi_eq_zero hn ho h, ?_, lt_of_not_ge fun he => xi_right he h⟩
  by_contra! hneg
  have hm : 1 ≤ (1-z).re := by simp [hneg]
  exact xi_right hm ((riemannXi_one_sub z).trans h)

abbrev mult (z : ℂ) := analyticOrderNatAt riemannXi z

lemma mult_pos {T : ℝ} {z : ℂ} (hz : z ∈ Z T) : 0 < mult z := by
  have hn : analyticOrderAt riemannXi z ≠ ⊤ := by
    intro h
    have he := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z differentiable_riemannXi.analyticAt).mp h
    exact xi0 (by rw [he];rfl)
  apply Nat.pos_of_ne_zero
  intro h
  apply ((differentiable_riemannXi.analyticAt z).analyticOrderAt_eq_zero.mp ?_) (memZ.mp hz).2
  rw [← Nat.cast_analyticOrderNatAt hn, show analyticOrderNatAt riemannXi z = 0 from h]
  simp

lemma mult_zeta {T : ℝ} {z : ℂ} (hz : z ∈ Z T) : mult z = analyticOrderNatAt riemannZeta z := by
  obtain ⟨hz0,hpos,hlt⟩ := strip hz
  have hn : z ≠ 0 := by intro e; simp [e] at hpos
  have ho : z ≠ 1 := by intro e; simp [e] at hlt
  let G (s : ℂ) := s * (s - 1) * Gammaℝ s / 2
  have hG : AnalyticAt ℂ G z := by
    have hG' : DifferentiableOn ℂ G {s | 0 < s.re} := by
      intro s hs
      exact (((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (show DifferentiableAt ℂ Gammaℝ s by
          have hi : DifferentiableAt ℂ (Gammaℝ⁻¹)⁻¹ s :=
            (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
          simpa only [inv_inv] using hi)).div_const 2).differentiableWithinAt
    exact hG'.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos)
  have hG0 : G z ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hn (sub_ne_zero.mpr ho))
    (Gammaℝ_ne_zero_of_re_pos hpos)) (by norm_num)
  have hE : riemannXi =ᶠ[𝓝 z] G * riemannZeta := by
    filter_upwards [eventually_ne_nhds hn, eventually_ne_nhds ho,
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos] with s hs hs' hr
    rw [riemannXi_eq_mul_completedRiemannZeta hs hs', Pi.mul_apply, riemannZeta_def_of_ne_zero hs]
    unfold G
    field_simp [Gammaℝ_ne_zero_of_re_pos hr]
  have hZ : AnalyticAt ℂ riemannZeta z :=
    (show DifferentiableOn ℂ riemannZeta {1}ᶜ from fun s hs =>
      (differentiableAt_riemannZeta hs).differentiableWithinAt).analyticAt (isOpen_compl_singleton.mem_nhds ho)
  unfold mult analyticOrderNatAt
  rw [analyticOrderAt_congr hE, analyticOrderAt_mul hG hZ,hG.analyticOrderAt_eq_zero.mpr hG0,zero_add]

-- Charge at s = 1 controls both the zero locations and the L² cross terms.
def charge (z : ℂ) : ℝ := ((mult z : ℂ) / (1-z) + (mult z : ℂ) / z).re

lemma charge_lower {T : ℝ} {z : ℂ} (hz : z ∈ Z T) :
    (mult z : ℝ)/(1+‖z‖)^2 ≤ charge z := by
  obtain ⟨_,h0,h1⟩ := strip hz
  have hn : z ≠ 0 := fun e => xi0 (e ▸ (memZ.mp hz).2)
  have ho : 1-z ≠ 0 := sub_ne_zero.mpr fun e => xi1 (e.symm ▸ (memZ.mp hz).2)
  have hle : ‖1-z‖ ≤ 1 + ‖z‖ := by simpa only [norm_one] using norm_sub_le (1:ℂ) z
  simp only [charge, Complex.add_re, Complex.div_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, zero_div, add_zero, sub_re, one_re, normSq_eq_norm_sq]
  calc
    _ = (mult z : ℝ)*(1-z.re)/(1+‖z‖)^2 + (mult z : ℝ)*z.re/(1+‖z‖)^2 := by ring
    _ ≤ _ := add_le_add
      (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (pow_pos (norm_pos_iff.mpr ho) 2) (pow_le_pow_left₀ (norm_nonneg _) hle 2))
      (div_le_div_of_nonneg_left (by positivity) (pow_pos (norm_pos_iff.mpr hn) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2))

lemma charge_nonneg {T : ℝ} {z : ℂ} (hz : z ∈ Z T) : 0 ≤ charge z :=
  le_trans (by positivity) (charge_lower hz)

lemma Z_mono {T U : ℝ} (hT : 0 ≤ T) (htu : T ≤ U) : Z T ⊆ Z U := by
  intro z hz
  obtain ⟨hn,h0⟩ := memZ.mp hz
  exact memZ.mpr ⟨by nlinarith,h0⟩

lemma small_const :
    Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) < 1/4 := by
  have hlog : (5:ℝ)/2 < Real.log (4*Real.pi) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have he := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide : (5:ℕ) ≠ 0)
    rw [← Real.exp_nat_mul] at he
    norm_num at he
    have he' : Real.exp (5/2)^2 = Real.exp 5 := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.pi_gt_d2]
  linarith [Real.eulerMascheroniConstant_lt_two_thirds]

lemma xi_expansion {s : ℂ} (hs : 1 ≤ s.re) :
    Tendsto (fun T : ℝ => ∑ a ∈ Z T, ((mult a : ℂ) / (s-a) + (mult a : ℂ) / a))
      atTop (𝓝 (logDeriv riemannXi s - logDeriv riemannXi 0)) := by
  obtain ⟨C,hC,hb⟩ := riemannXi_entireOfOrderAtMost_one.exists_bound
    (show (0:ℝ) < 1/2 by norm_num)
  exact finite_expansion differentiable_riemannXi xi0 (by rw [riemannXi_zero];norm_num)
    hC hb (xi_right hs)

def total := Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)

lemma charge_limit : Tendsto (fun T : ℝ => ∑ a ∈ Z T, charge a) atTop (𝓝 total) := by
  have h := xi_expansion (s:=1) (by simp)
  rw [logDeriv_riemannXi_one_eq_neg_zero,show -logDeriv riemannXi 0 - logDeriv riemannXi 0 =
    -2 * logDeriv riemannXi 0 by ring, neg_two_mul_logDeriv_riemannXi_zero_eq] at h
  simpa only [Function.comp_def, Complex.re_sum, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.re_ofNat, charge, total] using Complex.continuous_re.continuousAt.tendsto.comp h

lemma charge_lt {T : ℝ} {z : ℂ} (hz : z ∈ Z T) : charge z < 1/4 := by
  obtain ⟨U,hU,h⟩ := ((eventually_ge_atTop |T|).and
    (charge_limit.eventually (gt_mem_nhds small_const))).exists
  apply lt_of_le_of_lt _ h
  have hz' : z ∈ Z U := by
    apply Z_mono (abs_nonneg T) hU
    exact memZ.mpr ⟨by simpa only [sq_abs] using (memZ.mp hz).1,(memZ.mp hz).2⟩
  exact Finset.single_le_sum (f := charge) (fun _ ha => charge_nonneg ha) hz'

lemma large {T : ℝ} {z : ℂ} (hz : z ∈ Z T) : 1 < ‖z‖ := by
  have h := (div_lt_iff₀ (by positivity)).mp ((charge_lower hz).trans_lt (charge_lt hz))
  have hn : (1:ℝ) ≤ mult z := by exact_mod_cast mult_pos hz
  by_contra! hle
  nlinarith [norm_nonneg z]

lemma genuine {T : ℝ} {z : ℂ} (hz : z ∈ Z T) :
    riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0 := by
  obtain ⟨h0,h1,h2⟩ := strip hz
  refine ⟨h0,h1,h2,?_⟩
  intro he
  have heq : (z.re:ℂ) = z := by apply Complex.ext <;> simp [he]
  have hh := large hz
  have : ‖(z.re:ℂ)‖ = z.re := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h1]
  rw [heq] at this
  linarith
end LocalFormula
end

open Complex Filter Set MeasureTheory Metric
open scoped Topology Classical ComplexConjugate
noncomputable section
namespace LocalFormula

-- The real part of each pair of zero terms is bounded below by
-- a product of summable weights, even when the ordinates have opposite signs.
lemma raw_cross {z w : ℂ} (hz : 0 < z.re) (hz' : z.re < 1)
    (hw : 0 < w.re) (hw' : w.re < 1) :
    -5 ≤ (conj z * w / (5-z-conj w)).re := by
  let a := z.re
  let b := z.im
  let c := w.re
  let d := w.im
  have h : 0 ≤ 5-2*a-2*c := by unfold a c; linarith
  have hv : 5 - a - c > 0 := by unfold a c; linarith
  have ha : 0 ≤ a := hz.le
  have hc : 0 ≤ c := hw.le
  have h1 : 0 ≤ a*c*(5-a-c) := by positivity
  have h2 : 0 ≤ (5-2*a-2*c) * (b*d + (d-b)^2) := by
    apply mul_nonneg h
    nlinarith [sq_nonneg (d+b)]
  have h3 : 0 ≤ (2*a+2*c)*(d-b)^2 := by positivity
  have h4 : 0 < (5-a-c)*(5-a-c)+(d-b)*(d-b) :=
    add_pos_of_pos_of_nonneg (mul_pos hv hv) (mul_self_nonneg _)
  rw [Complex.div_re, ← add_div, Complex.normSq_apply]
  simp only [mul_re, mul_im, sub_re, sub_im, conj_re, conj_im, Complex.re_ofNat, Complex.im_ofNat,
    zero_sub, sub_neg_eq_add]
  have hx : -5 ≤ ((a*c+b*d)*(5-a-c)+(a*d-b*c)*(d-b)) /
      ((5-a-c)*(5-a-c)+(d-b)*(d-b)) := by
    rw [le_div_iff₀ h4]
    linarith only [h1,h2,h3,mul_nonneg ha (sq_nonneg d),mul_nonneg hc (sq_nonneg b),
      sq_nonneg (5-a-c)]
  dsimp [a,b,c,d] at hx
  convert hx using 1
  ring

def coef (z : ℂ) : ℂ := (mult z : ℂ) / z
def wt (z : ℂ) : ℝ := mult z / ‖z‖^2

lemma coef_eq (z : ℂ) : coef z = (wt z:ℂ) * conj z := by
  rw [coef,wt,div_eq_mul_inv,Complex.inv_def,normSq_eq_norm_sq]
  push_cast
  ring

lemma wt_le {T : ℝ} {z : ℂ} (hz : z ∈ Z T) (hl : 1 < ‖z‖) :
    wt z ≤ 4 * charge z := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (charge_lower hz) (by norm_num : (0:ℝ) ≤ 4))
  unfold wt
  have hn : 0 < ‖z‖ := by linarith
  have : (1+‖z‖)^2 ≤ 4*‖z‖^2 := by nlinarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α:=ℝ) (mult z))]

lemma pair_bound {z w : ℂ} {T U : ℝ} (hz : z ∈ Z T) (hw : w ∈ Z U)
    (hl : 1 < ‖z‖) (hl' : 1 < ‖w‖) :
    -80 * charge z * charge w ≤ (coef z * conj (coef w) / (5-z-conj w)).re := by
  obtain ⟨_,hz0,hz1⟩ := strip hz
  obtain ⟨_,hw0,hw1⟩ := strip hw
  have hz' : 0 ≤ wt z := by unfold wt; positivity
  have hw' : 0 ≤ wt w := by unfold wt; positivity
  have h := mul_le_mul (wt_le hz hl) (wt_le hw hl') hw' (by have := charge_nonneg hz;positivity)
  rw [coef_eq,coef_eq,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  rw [show (wt z:ℂ) * conj z * ((wt w:ℂ) * w) / (5-z-conj w) =
    ((wt z * wt w:ℝ):ℂ) * (conj z * w / (5-z-conj w)) by push_cast;ring,Complex.re_ofReal_mul]
  linarith [mul_le_mul_of_nonneg_left (raw_cross hz0 hz1 hw0 hw1) (mul_nonneg hz' hw')]

open ArithmeticFunction Chebyshev
open scoped ArithmeticFunction ENNReal

abbrev μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
def powC (w : ℂ) (u : ℝ) := (u:ℂ)^w

lemma in_unit : ∀ᵐ u ∂μ, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc

lemma pow_add' (a b : ℂ) {u : ℝ} (hu : 0 < u) :
    powC a u * powC b u = powC (a+b) u :=
  (Complex.cpow_add _ _ (ofReal_ne_zero.mpr hu.ne')).symm

lemma pow_norm (a : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖powC a u‖ = u^a.re := Complex.norm_cpow_eq_rpow_re_of_pos hu a

lemma pow_le_one {a : ℂ} (ha : 0 ≤ a.re) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    ‖powC a u‖ ≤ 1 := by
  rw [pow_norm _ hu.1]
  exact Real.rpow_le_one hu.1.le hu.2 ha

lemma pow_mem {a : ℂ} (ha : 0 ≤ a.re) : MemLp (powC a) 2 μ := by
  have hm : ContinuousOn (powC a) (Ioc (0:ℝ) 1) :=
    Complex.continuous_ofReal.continuousOn.cpow_const (fun _ hu => ofReal_mem_slitPlane.mpr hu.1)
  exact MemLp.of_bound (hm.aestronglyMeasurable measurableSet_Ioc) 1
    (in_unit.mono fun _ hu => pow_le_one ha hu)

lemma pow_int {a : ℂ} (ha : -1 < a.re) {b : ℝ} (hb : 0 ≤ b) :
    (∫ u in Ioc 0 b, powC a u) = powC (a+1) b / (a+1) := by
  have hn : a+1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  unfold powC
  rw [← intervalIntegral.integral_of_le hb,integral_cpow (Or.inl ha),Complex.ofReal_zero,
    Complex.zero_cpow hn,sub_zero]

lemma int_one {a : ℂ} (ha : 0 ≤ a.re) :
    (∫ u, powC a u ∂μ) = 1 / (a+1) := by
  rw [μ, pow_int (by linarith : -1 < a.re) zero_le_one]
  simp [powC]

def primeTerm (s : ℂ) (n : ℕ) := (Ioc (0:ℝ) (n:ℝ)⁻¹).indicator
  (fun u => (Λ n:ℂ) * powC (s-1) u)

lemma prime_int {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    (∫ u, primeTerm s n u ∂μ) = LSeries.term (fun k => (Λ k:ℂ)) s n / s := by
  by_cases hn : n = 0
  · subst n
    simp [primeTerm,LSeries.term]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hsub : Ioc (0:ℝ) (n:ℝ)⁻¹ ⊆ Ioc 0 1 :=
    Ioc_subset_Ioc_right (inv_le_one_of_one_le₀ hn')
  rw [μ,primeTerm,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr hsub,
    integral_const_mul, pow_int (show -1 < (s-1).re by simp; linarith) (by positivity),
    sub_add_cancel, LSeries.term_of_ne_zero hn, powC, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.inv_cpow _ _ (by simp [Real.pi_ne_zero.symm])]
  ring

lemma prime_sum {u : ℝ} (hu : 0 < u) (s : ℂ) :
    HasSum (fun n => primeTerm s n u) ((psi u⁻¹:ℂ) * powC (s-1) u) := by
  rw [psi_eq_sum_Icc,Complex.ofReal_sum, Finset.sum_mul]
  let I := Finset.Icc 0 ⌊u⁻¹⌋₊
  have hi (n : ℕ) (hn : n ≠ 0) : u ∈ Ioc (0:ℝ) (n:ℝ)⁻¹ ↔ n ∈ I := by
    simp only [Set.mem_Ioc,hu,true_and,I,Finset.mem_Icc,Nat.zero_le,
      Nat.le_floor_iff (by positivity : 0 ≤ u⁻¹)]
    rw [le_inv_comm₀ hu (by positivity)]
  have he (n : ℕ) : primeTerm s n u =
      if n ∈ I then (Λ n:ℂ) * powC (s-1) u else 0 := by
    by_cases hn : n = 0
    · subst n; simp [primeTerm,indicator]
    · simp only [primeTerm,indicator,hi n hn]
  simp_rw [he]
  simpa only [Finset.sum_ite_mem, Finset.inter_self] using
    (hasSum_sum_of_ne_finset_zero (s:=I)
      (f := fun n => if n ∈ I then (Λ n:ℂ) * powC (s-1) u else 0) fun n hn => if_neg hn)

lemma prime_norm (s : ℂ) (n : ℕ) (u : ℝ) :
    (‖primeTerm s n u‖ : ℂ) = primeTerm s.re n u := by
  by_cases hu : u ∈ Ioc (0:ℝ) (n:ℝ)⁻¹
  · rw [primeTerm,primeTerm,indicator_of_mem hu, indicator_of_mem hu,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,pow_norm _ hu.1,
      ofReal_mul,ofReal_cpow hu.1.le, sub_re,one_re,ofReal_sub,ofReal_one]
    rfl
  · simp [primeTerm,hu]

lemma mellin_psi {s : ℂ} (hs : 1 < s.re) :
    (∫ u, (psi u⁻¹:ℂ) * powC (s-1) u ∂μ) =
      (-deriv riemannZeta s / riemannZeta s) / s := by
  have hi (n : ℕ) : Integrable (primeTerm s n) μ :=
    (((pow_mem (show 0 ≤ (s-1).re by simp;linarith)).integrable (by norm_num)).const_mul
      (Λ n:ℂ)).indicator measurableSet_Ioc
  have hr : 1 < (s.re:ℂ).re := hs
  have hsum : Summable fun n => ∫ u, ‖primeTerm s n u‖ ∂μ := by
    apply Complex.summable_ofReal.mp
    simp_rw [← integral_complex_ofReal, prime_norm,prime_int hr]
    exact (show Summable _ from LSeriesSummable_vonMangoldt hr).div_const _
  have h := hasSum_integral_of_summable_integral_norm hi hsum
  rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  simp_rw [prime_int hs] at h
  calc
    _ = (∫ u, ∑' n, primeTerm s n u ∂μ) := integral_congr_ae
      (in_unit.mono fun u hu => (prime_sum hu.1 s).tsum_eq.symm)
    _ = _ := h.unique ((show Summable _ from LSeriesSummable_vonMangoldt hs).hasSum.div_const _)

def tailLog (u : ℝ) := -Real.log (1-u^2) / 2

lemma in_open : ∀ᵐ u ∂μ, u ∈ Ioo (0:ℝ) 1 := by
  rw [μ, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

lemma tl_pos {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : 0 ≤ tailLog u := by
  have hu0 := hu.1
  have hu1 := hu.2
  exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by nlinarith) (by nlinarith))) (by norm_num)

lemma tl_mem : MemLp (fun u => (tailLog u:ℂ)) 2 μ := by
  have hm : AEStronglyMeasurable (fun u => (tailLog u:ℂ)) μ := by
    apply Measurable.aestronglyMeasurable
    unfold tailLog
    fun_prop
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  have hi : IntervalIntegrable (fun u => (1-u)^(-(1:ℝ)/2)) volume 0 1 := by
    have hw := (intervalIntegral.intervalIntegrable_rpow'
      (a:=0) (b:=1) (by norm_num : -1 < -(1:ℝ)/2)).comp_sub_left 1
    simpa using hw.symm
  refine ((show Integrable _ μ from hi.1).const_mul 4).mono' (by simp only [sq];exact hm.norm.mul hm.norm) ?_
  filter_upwards [in_open] with u hu
  have hu0 := hu.1
  have hu1 := hu.2
  have hp : 0 < 1-u := by linarith
  have ht : tailLog u ≤ 2 * (1-u)^(-(1:ℝ)/4) := by
    have h := Real.log_le_rpow_div (inv_nonneg.mpr hp.le) (by norm_num : (0:ℝ)<1/4)
    rw [Real.log_inv,Real.inv_rpow hp.le,← Real.rpow_neg hp.le] at h
    have h' := Real.log_le_log hp (show 1-u ≤ 1-u^2 by nlinarith)
    unfold tailLog
    rw [show -(1:ℝ)/4 = -(1/4) by ring]
    linarith
  rw [Real.norm_of_nonneg (sq_nonneg _),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tl_pos hu)]
  refine (pow_le_pow_left₀ (tl_pos hu) ht 2).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast hp.le]
  norm_num

def scaledPsi (u : ℝ) : ℂ := (psi u⁻¹ : ℂ) * powC 2 u

lemma scaled_mem : MemLp scaledPsi 2 μ := by
  have hm : Measurable fun u : ℝ => (psi u⁻¹:ℂ) :=
    Complex.measurable_ofReal.comp (psi_mono.measurable.comp measurable_inv)
  refine MemLp.of_bound (hm.aestronglyMeasurable.mul
    (pow_mem (a:=2) (by norm_num)).aestronglyMeasurable) (Real.log 4+4) ?_
  filter_upwards [in_unit] with u hu
  have h := hu.1
  have hp : 0 ≤ Real.log 4 + 4 := by positivity
  rw [scaledPsi,norm_mul,powC,Complex.cpow_two, norm_pow, Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (psi_nonneg _),abs_of_pos h]
  refine (mul_le_mul_of_nonneg_right (psi_le_const_mul_self (by positivity : 0 ≤ u⁻¹))
    (sq_nonneg u)).trans ?_
  calc
    _ = (Real.log 4+4)*u := by field_simp
    _ ≤ _ := mul_le_of_le_one_right hp hu.2

-- Correct ψ by the constant and the contribution of the trivial zeros.
def A (u : ℝ) : ℂ :=
  powC 1 u - scaledPsi u - (Real.log (2*Real.pi):ℂ)*powC 2 u + (tailLog u:ℂ)*powC 2 u

lemma A_mem : MemLp A 2 μ := by
  have hu : MemLp (powC 2) ∞ μ := MemLp.of_bound (pow_mem
    (a:=2) (by norm_num)).aestronglyMeasurable 1
      (in_unit.mono fun _ h => pow_le_one (by norm_num) h)
  exact (((pow_mem (a:=1) (by norm_num)).sub scaled_mem).sub
    ((pow_mem (a:=2) (by norm_num)).const_mul _)).add (hu.mul tl_mem)

def v (n : ℕ) (u : ℝ) := (u^2)^(n+1) / (n+1:ℝ) / 2

lemma sum_v {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : HasSum (fun n => v n u) (tailLog u) := by
  have hu0 := hu.1
  have hu1 := hu.2
  have h : |u^2| < 1 := by rw [abs_of_nonneg (sq_nonneg _)];nlinarith
  exact (Real.hasSum_pow_div_log_of_abs_lt_one h).div_const 2

lemma log_integral_sum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => ∫ u, (v n u : ℂ) * powC (s-1) u ∂μ)
      (∫ u, (tailLog u:ℂ) * powC (s-1) u ∂μ) := by
  have h : 0 ≤ (s-1).re := by simp;linarith
  apply hasSum_integral_of_dominated_convergence v
  · intro n
    exact (show Continuous (fun u => (v n u : ℂ)) by unfold v; fun_prop).aestronglyMeasurable.mul
      (pow_mem h).aestronglyMeasurable
  · intro n
    filter_upwards [in_unit] with u hu
    have hv : 0 ≤ v n u := by unfold v; positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
    exact mul_le_of_le_one_right hv (pow_le_one h hu)
  · exact in_open.mono fun u hu => (sum_v hu).summable
  · exact (tl_mem.integrable (by norm_num)).re.congr
      (in_open.mono fun u hu => (sum_v hu).tsum_eq.symm)
  · exact in_open.mono fun u hu => (Complex.hasSum_ofReal.mpr (sum_v hu)).mul_right _

lemma log_moment {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    (∫ u, (v n u : ℂ) * powC (s-1) u ∂μ) =
    (((n:ℂ)+1)⁻¹ - (s/2+1+n)⁻¹)/(2*s) := by
  let a : ℂ := 2*((n:ℂ)+1)
  have hp : 0 < a.re := by unfold a; simp; positivity
  have ha : 0 ≤ (a+(s-1)).re := by rw [add_re,sub_re,one_re];linarith
  have he : (fun u => (v n u : ℂ) * powC (s-1) u) =ᵐ[μ]
      fun u => powC (a+(s-1)) u / a := by
    filter_upwards [in_unit] with u hu
    rw [← pow_add' _ _ hu.1]
    have ht : powC a u = ((u:ℂ)^2)^(n+1) := by
      rw [powC, show a = (↑(2*(n+1):ℕ):ℂ) by unfold a;push_cast;rfl,cpow_natCast,pow_mul]
    rw [ht]
    unfold v a
    push_cast
    rw [div_mul_eq_div_div]
    ring
  rw [integral_congr_ae he, integral_div, int_one ha]
  have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hs' : s ≠ 0 := by intro e; norm_num [e] at hs
  have h1 : a+(s-1)+1 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    rw [add_re,zero_re,one_re] at this
    linarith
  rw [show s/2+1+n = (a+(s-1)+1)/2 by unfold a;ring,inv_div]
  field_simp [h1,hn,hs', show a ≠ 0 by intro e; simp [e] at hp]
  unfold a
  ring

lemma mellinA {w : ℂ} (hw : 0 ≤ w.re) :
    (∫ u, A u * powC w u ∂μ) =
      1 / (w+3-1) - (-deriv riemannZeta (w+3) / riemannZeta (w+3)) / (w+3)
      - (Real.log (2*Real.pi):ℂ) / (w+3)
      + (digamma ((w+3)/2+1) + Real.eulerMascheroniConstant) / (2*(w+3)) := by
  let s := w+3
  have hs : 1 < s.re := by unfold s; simp;linarith
  have hG : 0 < (s/2+1).re := by simp;linarith
  have hdg : (∫ u, (tailLog u:ℂ) * powC (s-1) u ∂μ) =
      (digamma (s/2+1) + Real.eulerMascheroniConstant) / (2*s) := by
    refine (log_integral_sum hs).unique ?_
    exact ((Complex.hasSum_digamma_of_re_pos hG).div_const (2*s)).congr_fun (log_moment hs)
  have he : (fun u => A u * powC w u) =ᵐ[μ] fun u =>
      powC (s-1-1) u - ((psi u⁻¹:ℂ)*powC (s-1) u) - (Real.log (2*Real.pi):ℂ) * powC (s-1) u
        + (tailLog u:ℂ) * powC (s-1) u := by
    filter_upwards [in_unit] with u hu
    unfold A scaledPsi
    simp only [sub_mul,add_mul,mul_assoc,pow_add' _ _ hu.1, show 2+w = s-1 by unfold s;ring,
      show 1+w = s-1-1 by unfold s;ring]
  have h1 : 0 ≤ (s-1-1).re := by unfold s; simp; linarith
  have h2 : 0 ≤ (s-1).re := by simp;linarith
  have hi := (pow_mem h1).integrable (by norm_num)
  have hk := (pow_mem h2).integrable (by norm_num)
  have hj : Integrable (fun u => (psi u⁻¹:ℂ)*powC (s-1) u) μ := by
    apply (scaled_mem.integrable_mul (pow_mem hw)).congr
    filter_upwards [in_unit] with u hu
    simp only [Pi.mul_apply,scaledPsi,mul_assoc,pow_add' _ _ hu.1,
      show 2+w = s-1 by unfold s;ring]
  have hl := hk.const_mul (Real.log (2*Real.pi):ℂ)
  have hm : Integrable (fun u => (tailLog u:ℂ) * powC (s-1) u) μ := tl_mem.integrable_mul (pow_mem h2)
  rw [integral_congr_ae he, integral_add ((hi.sub' hj).sub' hl) hm,
    integral_sub (hi.sub' hj) hl, integral_sub hi hj, integral_const_mul, hdg, mellin_psi hs,
    int_one h1,int_one h2,sub_add_cancel,sub_add_cancel,mul_one_div]

lemma A_transform {w : ℂ} (hw : 0 ≤ w.re) :
    (∫ u, A u * powC w u ∂μ) =
      (logDeriv riemannXi (w+3) - logDeriv riemannXi 0) / (w+3) := by
  rw [mellinA hw]
  set s := w+3
  have hs : 1 < s.re := by unfold s;simp;linarith
  have h1 : s ≠ 1 := by intro h; norm_num [h] at hs
  have h0 : s ≠ 0 := by intro h; norm_num [h] at hs
  have hg : 0 < (s/2+1).re := by simp;linarith
  have hgamma : ∀ n : ℕ, s/2+1 ≠ -n := by
    intro n h
    rw [h, neg_re,natCast_re] at hg
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  rw [Kadiri.neg_zeta_logDeriv_eq_neg_completedZeta_logDeriv s h1 hgamma
        (Gamma_ne_zero_of_re_pos hg) (riemannZeta_ne_zero_of_one_le_re hs.le),
      Robin1984.logDeriv_completedZetaFactor_eq_riemannXi_of_one_lt_re hs]
  have hc := neg_two_mul_logDeriv_riemannXi_zero_eq
  rw [show (4:ℝ)*Real.pi = 2*(2*Real.pi) by ring,Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by norm_num) Real.pi_ne_zero] at hc
  rw [Real.log_mul (by norm_num) Real.pi_ne_zero]
  push_cast at hc ⊢
  have h0' : logDeriv riemannXi 0 =
      -((Real.eulerMascheroniConstant:ℂ)+2-(Real.log 2 + ((Real.log 2:ℂ)+Real.log Real.pi)))/2 := by
    linear_combination (-1/2:ℂ) * hc
  rw [h0']
  field_simp [sub_ne_zero.mpr h1,h0]
  ring
end LocalFormula
end

open Complex Filter Set MeasureTheory Metric
open scoped Topology Classical ComplexConjugate
noncomputable section
namespace LocalFormula

open scoped InnerProductSpace
abbrev Space := Lp ℂ 2 μ

def lift (f : ℝ → ℂ) : Space :=
  if h : MemLp f 2 μ then h.toLp f else 0

lemma lift_ae {f : ℝ → ℂ} (h : MemLp f 2 μ) : (⇑(lift f)) =ᵐ[μ] f := by
  rw [lift,dif_pos h]
  exact h.coeFn_toLp

lemma lift_inner {f g : ℝ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪lift f,lift g⟫_ℂ = ∫ u, g u * conj (f u) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lift_ae hf,lift_ae hg] with u h1 h2
  rw [h1,h2]
  exact RCLike.inner_apply _ _

lemma energy_cauchy (S : ℕ → Space) (W : ℕ → ℝ) (a : Space) (w : ℝ)
    (hW : Tendsto W atTop (𝓝 w))
    (hS : ∀ n, Tendsto (fun j => ⟪S n,S j⟫_ℂ) atTop (𝓝 ⟪S n,a⟫_ℂ))
    (hp : ∀ n j, n ≤ j → 0 ≤ (⟪S n,S j-S n⟫_ℂ).re + 80*W n*(W j-W n)) :
    CauchySeq S := by
  let E (n : ℕ) := ‖S n‖^2 + 80*(W n)^2
  have hc (n j : ℕ) (h : n ≤ j) :
      E n ≤ (⟪S n,S j⟫_ℂ).re + 80*W n*W j := by
    have hs := hp n j h
    rw [inner_sub_right, sub_re] at hs
    have ht : (⟪S n,S n⟫_ℂ).re = ‖S n‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
    unfold E
    nlinarith
  have hd (n j : ℕ) (h : n ≤ j) : dist (S j) (S n) ^ 2 ≤ E j - E n := by
    rw [dist_comm,dist_eq_norm,norm_sub_sq (𝕜:=ℂ)]
    change ‖S n‖^2 - 2*(⟪S n,S j⟫_ℂ).re + ‖S j‖^2 ≤ _
    have he := hc n j h
    unfold E at *
    nlinarith [sq_nonneg (W j-W n)]
  have hmono : Monotone E := by
    intro n j h
    exact sub_nonneg.mp ((sq_nonneg _).trans (hd n j h))
  have hbd : BddAbove (Set.range E) := by
    refine ⟨‖a‖^2 + 80*w^2, ?_⟩
    rintro x ⟨n,rfl⟩
    have hlim : Tendsto (fun j => (⟪S n,S j⟫_ℂ).re + 80*W n*W j) atTop
        (𝓝 ((⟪S n,a⟫_ℂ).re + 80*W n*w)) :=
      (continuous_re.continuousAt.tendsto.comp (hS n)).add (hW.const_mul _)
    have he := ge_of_tendsto hlim (eventually_atTop.2 ⟨n,hc n⟩)
    unfold E at *
    have hh := (Complex.re_le_norm ⟪S n,a⟫_ℂ).trans (norm_inner_le_norm _ _)
    nlinarith [sq_nonneg (W n-w), sq_nonneg (‖S n‖-‖a‖)]
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨n,hn⟩ := ((tendsto_atTop_ciSup hmono hbd).eventually
    (lt_mem_nhds (show (⨆ i, E i) - ε^2 < ⨆ i, E i by nlinarith))).exists
  refine ⟨n, fun j hj => ?_⟩
  change (⨆ i, E i) - ε^2 < E n at hn
  nlinarith [hd n j hj, le_ciSup hbd j]

lemma moment_unique (f : ℝ → ℂ) (hf : Integrable f μ)
    (h : ∀ n : ℕ, (∫ u, f u * (u:ℂ)^n ∂μ) = 0) :
    ∀ᵐ u ∂μ, f u = 0 := by
  have hm (g : ℝ → ℝ) (hg : Continuous g) :
      Integrable (fun u => g u • f u) μ := by
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (K:=Icc (0:ℝ) 1) hg.norm.continuousOn
    refine (hf.norm.const_mul M).mono' (hg.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
    filter_upwards [in_unit] with u hu
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM (mem_image_of_mem _ (Ioc_subset_Icc_self hu))) (norm_nonneg _)
  have hP (p : Polynomial ℝ) : (∫ u, p.eval u • f u ∂μ) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q h1 h2 =>
      simp_rw [Polynomial.eval_add,add_smul]
      rw [integral_add (hm _ p.continuous) (hm _ q.continuous), h1,h2,add_zero]
    | monomial n a =>
      have he (u : ℝ) : (Polynomial.monomial n a).eval u • f u =
          (a:ℂ) * (f u * (u:ℂ)^n) := by
        rw [Polynomial.eval_monomial, Complex.real_smul]
        push_cast
        ring
      simp_rw [he]
      rw [integral_const_mul, h,mul_zero]
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg _
  let B := ∫ u, ‖f u‖ ∂μ
  have hb : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  apply norm_le_zero_iff.mp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : 0 < ε/(B+1) := by positivity
  obtain ⟨p,he⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuous.continuousOn _ hp
  rw [← sub_zero (∫ u, g u • f u ∂μ), ← hP p, ← integral_sub (hm _ hg.continuous) (hm _ p.continuous)]
  apply le_trans (norm_integral_le_of_norm_le (hf.norm.const_mul (ε/(B+1))) ?_)
  · rw [integral_const_mul,zero_add]
    change ε/(B+1)*B ≤ ε
    field_simp
    linarith
  · filter_upwards [in_unit] with u hu
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (he u (Ioc_subset_Icc_self hu)).le (norm_nonneg _)

def mode (a w : ℂ) : Space := lift (fun u => a * powC w u)

lemma mode_inner {w : ℂ} (hw : 0 ≤ w.re) (a : ℂ) {f : ℝ → ℂ} (hf : MemLp f 2 μ) :
    ⟪mode a w,lift f⟫_ℂ = conj a * ∫ u, f u * powC (conj w) u ∂μ := by
  rw [mode, lift_inner ((pow_mem hw).const_mul a) hf, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [in_unit] with u hu
  have ha : (u:ℂ).arg ≠ Real.pi := by rw [Complex.arg_ofReal_of_nonneg hu.1.le];exact Real.pi_ne_zero.symm
  rw [map_mul,powC,powC,Complex.cpow_conj _ _ ha,Complex.conj_ofReal]
  ring

lemma mode_pair {w z : ℂ} (hw : 0 ≤ w.re) (hz : 0 ≤ z.re) (a b : ℂ) :
    ⟪mode a w,mode b z⟫_ℂ = b * conj a / (z + conj w + 1) := by
  rw [show mode b z = lift (fun u => b * powC z u) from rfl,
    mode_inner hw a ((pow_mem hz).const_mul b)]
  have he : (fun u => b * powC z u * powC (conj w) u) =ᵐ[μ]
      fun u => b * powC (z + conj w) u := by
    filter_upwards [in_unit] with u hu
    rw [mul_assoc,pow_add' _ _ hu.1]
  rw [integral_congr_ae he,integral_const_mul,int_one (by simp;linarith)]
  ring

lemma mode_ext (F G : Space) (he : ∀ n : ℕ, ⟪mode 1 n,F⟫_ℂ = ⟪mode 1 n,G⟫_ℂ) : F = G := by
  let D := F-G
  have hl : lift (⇑D) = D := Lp.ext (lift_ae (Lp.memLp D))
  have hh : ∀ n : ℕ, (∫ u, D u * (u:ℂ)^n ∂μ) = 0 := by
    intro n
    have h0 : ⟪mode 1 n,lift (⇑D)⟫_ℂ = 0 := by
      rw [hl]
      unfold D
      rw [inner_sub_right,he n,sub_self]
    rw [mode_inner (by simp) _ (Lp.memLp D)] at h0
    simpa [powC] using h0
  have hv := moment_unique D ((Lp.memLp D).integrable (by norm_num)) hh
  apply sub_eq_zero.mp
  apply Lp.ext
  have hzero : ⇑(0:Space) =ᵐ[μ] 0 := Lp.coeFn_zero ℂ 2 μ
  filter_upwards [hv,hzero] with u hu hv'
  exact hu.trans hv'.symm

def atom (z : ℂ) : Space := mode (coef z) (2-z)
def series (n : ℕ) := ∑ z ∈ Z (n:ℝ), atom z
def weight (n : ℕ) := ∑ z ∈ Z (n:ℝ), charge z

lemma atom_re {T : ℝ} {z : ℂ} (hz : z ∈ Z T) : 0 ≤ (2-z).re := by
  simp only [sub_re,re_ofNat]
  linarith [(strip hz).2.2]

lemma project {w : ℂ} (hw : 0 ≤ w.re) (a : ℂ) :
    Tendsto (fun n => ⟪mode a w, series n⟫_ℂ) atTop (𝓝 ⟪mode a w,lift A⟫_ℂ) := by
  let s := conj w+3
  have hs : 1 ≤ s.re := by unfold s; simp;linarith
  have hs0 : s ≠ 0 := by intro e; norm_num [e] at hs
  have he := (((xi_expansion hs).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).div_const s).const_mul (conj a)
  rw [mode_inner hw a A_mem,A_transform (by simpa using hw)]
  apply he.congr'
  filter_upwards with n
  simp only [Function.comp_apply,series,Finset.sum_div,Finset.mul_sum,inner_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz0 : z ≠ 0 := fun e => xi0 (e ▸ (memZ.mp hz).2)
  have hsz : s-z ≠ 0 := sub_ne_zero.mpr (fun h => by rw [h] at hs; linarith [(strip hz).2.2])
  rw [atom,mode_pair hw (atom_re hz),show 2-z+conj w+1 = s-z by unfold s;ring,coef]
  field_simp
  ring

lemma sequence_positive (n j : ℕ) (hj : n ≤ j) :
    0 ≤ (⟪series n,series j-series n⟫_ℂ).re + 80*weight n*(weight j-weight n) := by
  have hsub := Z_mono (Nat.cast_nonneg n) (Nat.cast_le.mpr hj)
  unfold series weight
  rw [← Finset.sum_sdiff_eq_sub hsub, ← Finset.sum_sdiff_eq_sub hsub, sum_inner, Complex.re_sum,
    Finset.mul_sum _ _ (80:ℝ),Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro w hw
  rw [inner_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro z hz
  have h := (Finset.mem_sdiff.mp hz).1
  rw [atom,atom,mode_pair (atom_re hw) (atom_re h),
    show 2-z+conj (2-w)+1 = 5-z-conj w by simp only [map_sub,map_ofNat];ring]
  linarith [pair_bound h hw (large h) (large hw)]

lemma convergence : Tendsto series atTop (𝓝 (lift A)) := by
  have hW : Tendsto weight atTop (𝓝 total) :=
    charge_limit.comp tendsto_natCast_atTop_atTop
  have hs (n : ℕ) : Tendsto (fun j => ⟪series n,series j⟫_ℂ) atTop (𝓝 ⟪series n,lift A⟫_ℂ) := by
    conv => arg 1; ext j; rw [series,sum_inner]
    rw [series,sum_inner]
    exact tendsto_finsetSum _ fun z hz => project (atom_re hz) (coef z)
  obtain ⟨F,hF⟩ := cauchySeq_tendsto_of_complete
    (energy_cauchy _ _ _ _ hW hs sequence_positive)
  have h : F = lift A := by
    apply mode_ext
    intro n
    exact tendsto_nhds_unique (tendsto_const_nhds.inner hF) (project (by simp) _)
  rwa [h] at hF

-- Return to pointwise representatives before changing variables on the two arcs.
def residue (n : ℕ) (u : ℝ) :=
  A u - ∑ z ∈ Z n, coef z * powC (2-z) u

lemma residue_ae (n : ℕ) : (⇑(lift A - series n)) =ᵐ[μ] residue n := by
  have hs : ∀ᵐ u ∂μ, ∀ z ∈ Z n, atom z u = coef z * powC (2-z) u := by
    change ∀ᵐ u ∂μ, ∀ z ∈ (↑(Z n) : Set ℂ), atom z u = coef z * powC (2-z) u
    rw [ae_ball_iff (Z n).countable_toSet]
    intro z hz
    exact lift_ae ((pow_mem (atom_re hz)).const_mul _)
  filter_upwards [Lp.coeFn_sub (lift A) (series n), lift_ae A_mem, hs,
    Lp.coeFn_finsetSum (Z n) atom] with u he ha hu hsum
  rw [he,Pi.sub_apply,ha,series,hsum, Finset.sum_apply]
  exact congrArg (A u - ·) (Finset.sum_congr rfl hu)

lemma residue_integrable (n : ℕ) : Integrable (fun u => ‖residue n u‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp (lift A - series n)).aestronglyMeasurable).mp
    (Lp.memLp _) |>.congr ((residue_ae n).mono fun _ hu => by simp only [hu])

lemma residue_small (ε : ℝ) (hε : 0 < ε) :
    ∃ n, (∫ u, ‖residue n u‖^2 ∂μ) < ε := by
  have h : Tendsto (fun n => ‖lift A - series n‖^2) atTop (𝓝 (0:ℝ)) := by
    simpa using ((tendsto_const_nhds (x := lift A)).sub convergence).norm.pow 2
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
  refine ⟨n,lt_of_eq_of_lt ?_ hn⟩
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),L2.inner_def]
  rw [← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ((residue_ae n).mono ?_)
  intro u hu
  dsimp only
  rw [hu]
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm

def δ : ℝ := 0.0000000000154
def argU (x d t : ℝ) := Real.exp (-(d*t)) / x
def cost (x : ℝ) := 2 * (3*x)^5 / δ

lemma arg_range {x d t : ℝ} (hx : 900000000000000000 ≤ x) (hd : |d| = δ)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    0 < argU x d t ∧ argU x d t ≤ 1/10 ∧ 1 ≤ 3*x*argU x d t := by
  have hx0 : 0 < x := by linarith
  have h : |d*t| ≤ 1 := by
    rw [abs_mul, hd,abs_of_pos ht.1]
    unfold δ
    linarith [ht.2]
  have hexp : Real.exp (-(d*t)) ≤ 3 := by
    exact (Real.exp_le_exp.mpr (by linarith [(abs_le.mp h).1] :
      -(d*t) ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
  have he : Real.exp (d*t) ≤ 3 :=
    (Real.exp_le_exp.mpr (abs_le.mp h).2).trans (by linarith [Real.exp_one_lt_d9])
  unfold argU
  refine ⟨by positivity,(div_le_iff₀ hx0).mpr (by linarith),?_⟩
  rw [Real.exp_neg]
  field_simp
  linarith

lemma subst_weight {x d : ℝ} (hx : 900000000000000000 ≤ x) (hd : |d| = δ)
    (f : ℝ → ℝ) (hi : Integrable f μ) (hp : ∀ u, 0 ≤ f u) :
    Integrable (fun t => |(-d)*argU x d t| * f (argU x d t)) μ ∧
    (∫ t, |(-d)*argU x d t| * f (argU x d t) ∂μ) ≤ ∫ u, f u ∂μ := by
  have hx0 : 0 < x := by linarith
  have hd0 : d ≠ 0 := by intro h;norm_num [h,δ] at hd
  have hder (t : ℝ) (_ht : t ∈ Ioc (0:ℝ) 1) :
      HasDerivWithinAt (argU x d) ((-d)*argU x d t) (Ioc 0 1) t := by
    apply HasDerivAt.hasDerivWithinAt
    convert (((hasDerivAt_id' t).const_mul d).neg.exp.div_const x) using 1 <;> try rfl
    simp only [argU, Pi.neg_apply]
    ring
  have hinj : InjOn (argU x d) (Ioc (0:ℝ) 1) := by
    intro a _ b _ he
    exact mul_left_cancel₀ hd0 (neg_injective (Real.exp_injective (div_left_inj' hx0.ne' |>.mp he)))
  have hsub : argU x d '' (Ioc 0 1) ⊆ Ioc 0 1 := by
    rintro y ⟨t,ht,rfl⟩
    obtain ⟨h0,hu,_⟩ := arg_range hx hd ht
    exact ⟨h0,by linarith⟩
  have h : IntegrableOn f (Ioc (0:ℝ) 1) := hi
  refine ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hder hinj f).mp
    (h.mono_set hsub),?_⟩
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hder hinj f
  simp only [smul_eq_mul] at he
  rw [μ, ← he]
  exact setIntegral_mono_set h (Eventually.of_forall hp) (Eventually.of_forall hsub)

lemma scale_loss {x d t r : ℝ} (hx : 900000000000000000 ≤ x) (hd : |d| = δ)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    r / (argU x d t)^2 ≤ 1/8 + cost x * (|(-d)*argU x d t| * r^2) := by
  let u := argU x d t
  obtain ⟨hu,_,hl⟩ := arg_range hx hd ht
  have h1 : 2/(u^2)^2 ≤ cost x * |(-d)*u| := by
    have hδ : 0 < δ := by unfold δ;norm_num
    change 0 < u at hu
    rw [cost,abs_mul,abs_neg,hd,abs_of_pos hu]
    have ha : 1 ≤ (3*x*u)^5 := one_le_pow₀ hl
    field_simp
    nlinarith
  calc
    _ ≤ 1/8 + 2 / (u^2)^2 * r^2 := by
      change r / u^2 ≤ _
      have he : 2 / (u^2)^2 * r^2 = 2*(r/u^2)^2 := by ring
      rw [he]
      nlinarith [sq_nonneg (r/u^2-1/4)]
    _ ≤ _ := by rw [← mul_assoc];gcongr

lemma rounding {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/10) :
    |Real.log (2*Real.pi) - tailLog u - 2| ≤ 1/4 := by
  have h : Real.exp (9/5) < 2*Real.pi := by
    apply lt_of_pow_lt_pow_left₀ (n:=5) (by positivity)
    rw [← Real.exp_nat_mul,show (↑(5:ℕ):ℝ)*(9/5) = 9 by norm_num,
      show (9:ℝ) = ↑(9:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide : (9:ℕ) ≠ 0)).trans
      (by have ht := pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by decide : (5:ℕ) ≠ 0);nlinarith)
  have h' : 2*Real.pi < Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.pi_lt_d2,Real.exp_one_gt_d9]
  have h0 : 0 < 1-u^2 := by nlinarith
  have hL := Real.log_le_sub_one_of_pos (inv_pos.mpr h0)
  rw [Real.log_inv] at hL
  have hi : (1-u^2)⁻¹ ≤ 11/10 := by
    rw [inv_le_iff_one_le_mul₀ h0];nlinarith
  have htl : 0 ≤ tailLog u := tl_pos ⟨hu,by linarith⟩
  have hlo := (Real.lt_log_iff_exp_lt (by positivity)).mpr h
  have hhi := (Real.log_lt_iff_lt_exp (by positivity)).mpr h'
  unfold tailLog at *
  rw [abs_le]
  constructor <;> linarith

open Chebyshev

def slice (n : ℕ) (u : ℝ) : ℝ :=
  u⁻¹ - psi u⁻¹ - 2 - ∑ z ∈ Z n, (coef z * powC (-z) u).re

lemma residue_re (n : ℕ) {u : ℝ} (hu : 0 < u) :
    slice n u = (residue n u).re / u^2 + (Real.log (2*Real.pi)-tailLog u-2) := by
  have h (z : ℂ) :
      (coef z * powC (2-z) u).re = (coef z * powC (-z) u).re * u^2 := by
    rw [show (2:ℂ)-z = -z+2 by ring, ← pow_add' _ _ hu,← mul_assoc,
      show powC 2 u = ((u^2:ℝ):ℂ) by simp [powC],re_mul_ofReal]
  rw [residue,A,scaledPsi,Complex.sub_re,Complex.re_sum]
  simp_rw [h]
  rw [← Finset.sum_mul, show powC 2 u = ((u^2:ℝ):ℂ) by simp [powC],
    show powC 1 u = (u:ℂ) by simp [powC]]
  simp only [slice,add_re,sub_re,re_mul_ofReal,ofReal_re]
  field_simp
  ring

lemma pow_shift {x : ℝ} (hx : 0 < x) (d t : ℝ) (z : ℂ) :
    powC (-z) (argU x d t) =
      (x:ℂ)^z * Complex.exp ((d:ℂ)*z*t) := by
  have hu : 0 < argU x d t := by unfold argU;positivity
  rw [powC,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.exp_add, ← Complex.ofReal_log hu.le, ← Complex.ofReal_log hx.le,
    argU,Real.log_div (Real.exp_pos _).ne' hx.ne',Real.log_exp]
  push_cast
  ring_nf

def major (n : ℕ) (x d t : ℝ) :=
  3/8 + cost x * (|(-d)*argU x d t| * ‖residue n (argU x d t)‖^2)

lemma loss_le (n : ℕ) {x d t : ℝ} (hx : 900000000000000000 ≤ x) (hd : |d| = δ)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    |slice n (argU x d t)| ≤ major n x d t := by
  obtain ⟨hu,h1,_⟩ := arg_range hx hd ht
  rw [residue_re n hu]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_nonneg (sq_nonneg (argU x d t))]
  have h2 := div_le_div_of_nonneg_right (Complex.abs_re_le_norm (residue n (argU x d t)))
    (sq_nonneg (argU x d t))
  unfold major
  linarith [rounding hu h1,scale_loss (r:=‖residue n (argU x d t)‖) hx hd ht]

lemma major_int {n : ℕ} {x d : ℝ} (hx : 900000000000000000 ≤ x) (hd : |d| = δ)
    (hh : (∫ u, ‖residue n u‖^2 ∂μ) < 1/(8 * cost x)) :
    Integrable (major n x d) μ ∧ (∫ t, major n x d t ∂μ) ≤ 1/2 := by
  have hx0 : 0 < x := by linarith
  have hc : 0 < cost x := by unfold cost δ; positivity
  obtain ⟨hi,hs⟩ := subst_weight hx hd _ (residue_integrable n) (fun _ => sq_nonneg _)
  have he := (lt_div_iff₀ (by positivity)).mp (hs.trans_lt hh)
  have h1 : (∫ _ : ℝ, (3:ℝ)/8 ∂μ) = 3/8 := by simp [μ,measureReal_def]
  refine ⟨(integrable_const _).add (hi.const_mul _), ?_⟩
  unfold major
  rw [integral_add (integrable_const _) (hi.const_mul _),h1,integral_const_mul]
  linarith

lemma result : ∀ x : ℝ, 900000000000000000 ≤ x →
    ∃ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.im ≠ 0) ∧
      (∫ t in (0:ℝ)..1, |x * (Real.exp (0.0000000000154*t) + Real.exp (-(0.0000000000154*t))) -
        (psi (x * Real.exp (0.0000000000154*t)) + psi (x * Real.exp (-(0.0000000000154*t)))) - 4 -
        ∑ z ∈ S, ((analyticOrderNatAt riemannZeta z * (x:ℂ)^z / z) *
          (Complex.exp (0.0000000000154*z*t) + Complex.exp (-(0.0000000000154*z*t)))).re|) ≤ 1 := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have hδ : 0 < δ := by unfold δ;norm_num
  have hc : 0 < cost x := by unfold cost δ; positivity
  obtain ⟨n,hn⟩ := residue_small (1/(8*cost x)) (by positivity)
  refine ⟨Z n,fun _ hz => genuine hz,?_⟩
  have hd : |δ| = δ := abs_of_pos hδ
  have hd' : |-δ| = δ := (abs_neg _).trans hd
  obtain ⟨hi,h1⟩ := major_int hx hd hn
  obtain ⟨hj,h2⟩ := major_int hx hd' hn
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hs : (∫ t, major n x δ t + major n x (-δ) t ∂μ) ≤ 1 := by
    rw [integral_add hi hj]
    linarith
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (show Integrable (fun t => major n x δ t + major n x (-δ) t) μ from hi.add hj) ?_) hs
  · filter_upwards [in_unit] with t ht
    have ht1 : ∀ d, (argU x d t)⁻¹ = x * Real.exp (d*t) := by
      intro d; rw [argU,inv_div,Real.exp_neg,div_inv_eq_mul]
    have he : ∀ z ∈ Z n,
        ((analyticOrderNatAt riemannZeta z * (x:ℂ)^z / z) *
          (Complex.exp (0.0000000000154*z*t) + Complex.exp (-(0.0000000000154*z*t)))).re =
        (coef z * powC (-z) (argU x δ t)).re + (coef z * powC (-z) (argU x (-δ) t)).re := by
      intro z hz
      rw [← Complex.add_re, pow_shift hx0, pow_shift hx0, ← mult_zeta hz, coef, ofReal_neg, neg_mul,neg_mul]
      unfold δ
      push_cast
      congr 1
      ring
    have hbound := (abs_add_le (slice n (argU x δ t)) (slice n (argU x (-δ) t))).trans
      (add_le_add (loss_le n hx hd ht) (loss_le n hx hd' ht))
    simp only [slice,ht1,neg_mul] at hbound
    refine le_trans (le_of_eq ?_) hbound
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib]
    unfold δ
    congr 1
    ring
end LocalFormula
end

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact LocalFormula.result

