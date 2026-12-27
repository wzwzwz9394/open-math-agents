import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Adapted from the checked sibling proof for the same hypothesis.

section

-- Reduction Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1
-- Credit: @bigdegenenergy
-- Reduces the lemniscatic elliptic-zeta-sigma analytic and tau-local-parameter package (H1)
-- to three modular components:
-- (H1) Algebraic power series w, b for u(tau) = 1 + 2v(tau^2) and g'(tau) = -2u/(3u^2 - 1),
-- (H2) Jacobi theta construction of entire E0, E1, E2 with growth bounds, lower bound, and
--      quasi-periodicity, and
-- (H3) Lemniscatic ODE for wp = E1/E0, zeta = E2/E0, period normalization wp(0) = 1,
--      and local uniformizer size bound on |h| <= 1/24.

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.AnalyticInputs

open Real Complex Finset BigOperators Metric

/-- Pillar H1: Integer coefficients w, b and analytic properties of u(tau) and g(tau). -/
def H1 : Prop :=
  let uS (w : ℕ → ℤ) (s : ℕ) : ℚ :=
    if s = 0 then 1 else if s % 2 = 0 then 2 * (w (s / 2) : ℚ) else 0
  let gS (b : ℕ → ℤ) (s : ℕ) : ℚ :=
    if s % 2 = 1 then (b (s / 2) : ℚ) / (s : ℚ) else 0
  ∃ (w b : ℕ → ℤ),
    w 1 = 1 ∧
    (∀ m, 1 ≤ m → |(w m : ℝ)| ≤ (12 : ℝ) ^ m) ∧
    (∀ n, |(b n : ℝ)| ≤ (12 : ℝ) ^ n) ∧
    (∀ τ : ℂ, ‖τ‖ < 1 / 7 →
      Summable (fun s : ℕ => ‖(uS w s : ℂ) * τ ^ s‖) ∧
      Summable (fun s : ℕ => ‖(gS b s : ℂ) * τ ^ s‖)) ∧
    let uFn (τ : ℂ) : ℂ := ∑' s : ℕ, (uS w s : ℂ) * τ ^ s
    let gFn (τ : ℂ) : ℂ := ∑' s : ℕ, (gS b s : ℂ) * τ ^ s
    uFn 0 = 1 ∧ gFn 0 = 0 ∧
    (∀ τ : ℂ, ‖τ‖ < 1 / 7 →
      uFn τ ^ 3 - uFn τ = 4 * τ ^ 2 ∧
      3 * uFn τ ^ 2 - 1 ≠ 0 ∧
      HasDerivAt gFn (-(2 * uFn τ) / (3 * uFn τ ^ 2 - 1)) τ) ∧
    (∀ τ : ℂ, ‖τ‖ ≤ 1 / 8 → (1 : ℝ) ≤ ‖3 * uFn τ ^ 2 - 1‖)

/-- Pillar H2: Entire theta-function construction of E0, E1, E2 with growth bounds,
uniform lower bound on |E0|, and quasi-periodicity. -/
def H2 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  let θ (z : ℂ) : ℂ :=
    Complex.exp (Real.pi * Complex.I * z - Real.pi / 4) *
      jacobiTheta₂ (z + Complex.I / 2) Complex.I
  let E₀ (z : ℂ) : ℂ := Complex.exp (Real.pi * z ^ 2) * θ z ^ 2
  let E₁ (z : ℂ) : ℂ :=
    -(1 / (4 * (ω : ℂ) ^ 2)) * Complex.exp (Real.pi * z ^ 2) *
      (Real.pi * θ z ^ 2 + (deriv (deriv θ) z * θ z - deriv θ z ^ 2))
  let E₂ (z : ℂ) : ℂ :=
    (1 / (2 * (ω : ℂ))) * Complex.exp (Real.pi * z ^ 2) *
      ((Real.pi / 2 + Real.pi * z) * θ z ^ 2 + deriv θ z * θ z)
  1 ≤ ω ∧ ω ≤ 2 ∧
  Differentiable ℂ E₀ ∧ Differentiable ℂ E₁ ∧ Differentiable ℂ E₂ ∧
  (∀ z : ℂ, ‖E₀ z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2)) ∧
  (∀ z : ℂ, ‖E₁ z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2)) ∧
  (∀ z : ℂ, ‖E₂ z‖ ≤ (10 : ℝ) ^ 6 * (1 + ‖z‖) * Real.exp (Real.pi * ‖z‖ ^ 2)) ∧
  (∀ (a b₀ : ℤ) (h : ℂ), ‖h‖ ≤ 1 / 4 →
    (1 / 10 : ℝ) ≤ ‖E₀ ((a : ℂ) + (b₀ : ℂ) * Complex.I + h)‖ ∧
    E₁ ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) / E₀ ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) =
      E₁ h / E₀ h ∧
    E₂ ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) / E₀ ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) =
      E₂ h / E₀ h +
        (((2 * (a : ℂ) - 2 * (b₀ : ℂ) * Complex.I) / 4) * ((Real.pi / ω : ℝ) : ℂ))) ∧
  E₂ 0 / E₀ 0 = ((1 : ℂ) / 4) * ((Real.pi / ω : ℝ) : ℂ)

/-- Pillar H3: Lemniscatic ODE, period normalization wp(0) = 1, and uniformizer bound. -/
def H3 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  let θ (z : ℂ) : ℂ :=
    Complex.exp (Real.pi * Complex.I * z - Real.pi / 4) *
      jacobiTheta₂ (z + Complex.I / 2) Complex.I
  let E₀ (z : ℂ) : ℂ := Complex.exp (Real.pi * z ^ 2) * θ z ^ 2
  let E₁ (z : ℂ) : ℂ :=
    -(1 / (4 * (ω : ℂ) ^ 2)) * Complex.exp (Real.pi * z ^ 2) *
      (Real.pi * θ z ^ 2 + (deriv (deriv θ) z * θ z - deriv θ z ^ 2))
  let E₂ (z : ℂ) : ℂ :=
    (1 / (2 * (ω : ℂ))) * Complex.exp (Real.pi * z ^ 2) *
      ((Real.pi / 2 + Real.pi * z) * θ z ^ 2 + deriv θ z * θ z)
  let wp (z : ℂ) : ℂ := E₁ z / E₀ z
  let zeta (z : ℂ) : ℂ := E₂ z / E₀ z
  wp 0 = 1 ∧
  (∀ h : ℂ, ‖h‖ < 1 / 4 →
    deriv zeta h = -(2 * (ω : ℂ)) * wp h ∧
    (deriv wp h / (2 * (ω : ℂ))) ^ 2 = 4 * wp h ^ 3 - 4 * wp h ∧
    deriv (deriv wp) h = 8 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1)) ∧
  (∀ h : ℂ, ‖h‖ ≤ 1 / 24 → ‖deriv wp h / (8 * (ω : ℂ))‖ ≤ 1 / 8)

section Helpers

private def powSeriesAux (a : ℕ → ℚ) (l : ℕ) : ℕ → ℚ :=
  Nat.rec (fun s => if s = 0 then 1 else 0)
    (fun _ prev s => ∑ r ∈ Finset.range (s + 1), prev r * a (s - r)) l

private lemma hasSum_powSeriesAux {a : ℕ → ℚ} {τ : ℂ}
    (ha : Summable (fun s : ℕ => ‖(a s : ℂ) * τ ^ s‖)) :
    ∀ l : ℕ,
      Summable (fun s : ℕ => ‖(powSeriesAux a l s : ℂ) * τ ^ s‖) ∧
      HasSum (fun s : ℕ => (powSeriesAux a l s : ℂ) * τ ^ s)
        ((∑' s : ℕ, (a s : ℂ) * τ ^ s) ^ l)
  | 0 => by
    constructor
    · refine summable_of_ne_finset_zero (s := {0}) fun s hs => ?_
      have hs0 : s ≠ 0 := by simpa using hs
      simp [powSeriesAux, hs0]
    · rw [pow_zero]
      have heq : (fun s : ℕ => (powSeriesAux a 0 s : ℂ) * τ ^ s) =
          (fun s : ℕ => if s = 0 then (1 : ℂ) else 0) := by
        ext s
        by_cases hs : s = 0 <;> simp [powSeriesAux, hs]
      rw [heq]
      exact hasSum_ite_eq 0 1
  | l + 1 => by
    obtain ⟨hsum_norm, hsum⟩ := hasSum_powSeriesAux ha l
    have hprod_norm := summable_norm_sum_mul_range_of_summable_norm hsum_norm ha
    have hprod_sum := hasSum_sum_range_mul_of_summable_norm'
      hsum_norm hsum_norm.of_norm ha ha.of_norm
    have hfun : (fun s : ℕ => (powSeriesAux a (l + 1) s : ℂ) * τ ^ s) =
        (fun s : ℕ => ∑ r ∈ Finset.range (s + 1),
          ((powSeriesAux a l r : ℂ) * τ ^ r) * ((a (s - r) : ℂ) * τ ^ (s - r))) := by
      ext s
      simp only [powSeriesAux, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrle : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hpow : τ ^ r * τ ^ (s - r) = τ ^ s := by
        rw [← pow_add, Nat.add_sub_cancel' hrle]
      calc (powSeriesAux a l r : ℂ) * (a (s - r) : ℂ) * τ ^ s
          = (powSeriesAux a l r : ℂ) * (a (s - r) : ℂ) * (τ ^ r * τ ^ (s - r)) := by rw [hpow]
        _ = (powSeriesAux a l r : ℂ) * τ ^ r * ((a (s - r) : ℂ) * τ ^ (s - r)) := by ring
    rw [hsum.tsum_eq] at hprod_sum
    exact ⟨hprod_norm.congr fun s => congrArg norm (congrFun hfun s).symm,
      by rw [pow_succ]; exact hprod_sum.congr_fun fun s => congrFun hfun s⟩

private lemma hasFPowerSeriesOnBall_of_summable_norm {A : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r)
    (hsum_norm : ∀ τ : ℂ, ‖τ‖ < r → Summable (fun s : ℕ => ‖A s * τ ^ s‖))
    (hsum : ∀ τ : ℂ, ‖τ‖ < r → HasSum (fun s : ℕ => A s * τ ^ s) (f τ)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ A) 0 (ENNReal.ofReal r) := by
  have hrad : ENNReal.ofReal r ≤ (FormalMultilinearSeries.ofScalars ℂ A).radius := by
    refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
    obtain ⟨r₀, hr₀_pos, hr₀_lt, ht_le⟩ :
        ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < r ∧ t ≤ ENNReal.ofReal r₀ := by
      have ht_ne : t ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le ht ENNReal.ofReal_lt_top.le)
      have ht_lt : t.toReal < r := ENNReal.toReal_lt_of_lt_ofReal ht
      obtain ⟨r₀, hr₀1, hr₀2⟩ := exists_between (max_lt hr ht_lt)
      refine ⟨r₀, lt_of_le_of_lt (le_max_left _ _) hr₀1, hr₀2, ?_⟩
      rw [← ENNReal.ofReal_toReal ht_ne]
      exact ENNReal.ofReal_le_ofReal (le_trans (le_max_right _ _) hr₀1.le)
    refine le_trans ht_le ?_
    have hs := hsum_norm (r₀ : ℂ) (by simpa [abs_of_pos hr₀_pos] using hr₀_lt)
    have hbd : ∃ C : ℝ, ∀ n : ℕ, ‖FormalMultilinearSeries.ofScalars ℂ A n‖ * r₀ ^ n ≤ C := by
      have h0 : Filter.Tendsto (fun n : ℕ => ‖A n * (r₀ : ℂ) ^ n‖) Filter.atTop (nhds 0) :=
        hs.tendsto_atTop_zero
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) 1 zero_lt_one
      refine ⟨max 1 (Finset.sup' (Finset.range (N + 1)) ⟨0, by simp⟩
        (fun n => ‖A n * (r₀ : ℂ) ^ n‖)), fun n => ?_⟩
      have hnorm : ‖FormalMultilinearSeries.ofScalars ℂ A n‖ * r₀ ^ n =
          ‖A n * (r₀ : ℂ) ^ n‖ := by
        rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      rw [hnorm]
      by_cases hn : N ≤ n
      · have hdist := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
        exact le_trans hdist.le (le_max_left _ _)
      · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        exact le_trans (Finset.le_sup' (fun k => ‖A k * (r₀ : ℂ) ^ k‖) hmem) (le_max_right _ _)
    obtain ⟨C, hC⟩ := hbd
    let r₀nn : NNReal := ⟨r₀, hr₀_pos.le⟩
    have hnn : ENNReal.ofReal r₀ = (r₀nn : ENNReal) := ENNReal.ofReal_eq_coe_nnreal hr₀_pos.le
    rw [hnn]
    exact FormalMultilinearSeries.le_radius_of_bound (FormalMultilinearSeries.ofScalars ℂ A) C (r := r₀nn) hC
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hr, fun {y} hy => ?_⟩
  have hy' : ‖y‖ < r := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hy
  rw [zero_add]
  exact (hsum y hy').congr_fun fun n => by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma differentiableOn_of_summable_norm {A : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r)
    (hsum_norm : ∀ τ : ℂ, ‖τ‖ < r → Summable (fun s : ℕ => ‖A s * τ ^ s‖))
    (hsum : ∀ τ : ℂ, ‖τ‖ < r → HasSum (fun s : ℕ => A s * τ ^ s) (f τ)) :
    DifferentiableOn ℂ f (ball 0 r) := by
  have hfp := hasFPowerSeriesOnBall_of_summable_norm hr hsum_norm hsum
  have hd := hfp.differentiableOn
  rwa [Metric.eball_ofReal] at hd

private lemma coeff_eq_iteratedDeriv_div_factorial {A : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r)
    (hsum_norm : ∀ τ : ℂ, ‖τ‖ < r → Summable (fun s : ℕ => ‖A s * τ ^ s‖))
    (hsum : ∀ τ : ℂ, ‖τ‖ < r → HasSum (fun s : ℕ => A s * τ ^ s) (f τ)) (s : ℕ) :
    A s = iteratedDeriv s f 0 / (s.factorial : ℂ) := by
  have hfp := hasFPowerSeriesOnBall_of_summable_norm hr hsum_norm hsum
  have hfac := hfp.factorial_smul (y := (1 : ℂ)) s
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at hfac
  have hiter : iteratedFDeriv ℂ s f 0 (fun _ => (1 : ℂ)) = iteratedDeriv s f 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
  rw [hiter] at hfac
  have hne : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  rw [eq_div_iff hne, mul_comm]
  exact hfac

private lemma iteratedDeriv_pow_mul_eq_zero {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hg : DifferentiableOn ℂ g (ball 0 r))
    (hf0 : f 0 = 0) :
    ∀ (m s : ℕ), s < m → iteratedDeriv s (fun z => f z ^ m * g z) 0 = 0 := by
  intro m s hsm
  induction s generalizing m g with
  | zero =>
    have hm : 1 ≤ m := by omega
    simp [iteratedDeriv_zero, hf0, zero_pow (by omega : m ≠ 0)]
  | succ s ih =>
    have hm : 2 ≤ m := by omega
    have hEq : deriv (fun w => f w ^ m * g w) =ᶠ[nhds (0 : ℂ)]
        fun z => f z ^ (m - 1) * ((m : ℂ) * deriv f z * g z + f z * deriv g z) := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
      have hfz : DifferentiableAt ℂ f z := hf.differentiableAt (isOpen_ball.mem_nhds hz)
      have hgz : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hz)
      have hd1 : HasDerivAt (fun w => f w ^ m) ((m : ℂ) * f z ^ (m - 1) * deriv f z) z := by
        have hpow := hfz.hasDerivAt.pow m
        have hfun : (f ^ m : ℂ → ℂ) = fun w => f w ^ m := rfl
        rwa [hfun] at hpow
      have hd : HasDerivAt (fun w => f w ^ m * g w)
          ((m : ℂ) * f z ^ (m - 1) * deriv f z * g z + f z ^ m * deriv g z) z :=
        hd1.mul hgz.hasDerivAt
      rw [hd.deriv]
      have hm1 : m = (m - 1) + 1 := by omega
      have hpow_m : f z ^ m = f z ^ (m - 1) * f z := by
        conv_lhs => rw [hm1, pow_succ]
      rw [hpow_m]
      ring
    rw [iteratedDeriv_succ', hEq.iteratedDeriv_eq]
    have hf' : DifferentiableOn ℂ (deriv f) (ball 0 r) := hf.deriv isOpen_ball
    have hg' : DifferentiableOn ℂ (deriv g) (ball 0 r) := hg.deriv isOpen_ball
    have hg2 : DifferentiableOn ℂ
        (fun z => (m : ℂ) * deriv f z * g z + f z * deriv g z) (ball 0 r) := by
      exact (((differentiableOn_const _).mul hf').mul hg).add (hf.mul hg')
    exact ih hg2 (m - 1) (by omega)

private lemma exists_antideriv_on_ball {φ : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hφ : DifferentiableOn ℂ φ (closedBall 0 R)) :
    ∃ h : ℂ → ℂ, h 0 = 0 ∧ DifferentiableOn ℂ h (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, HasDerivAt h (φ z) z := by
  let Rnn : NNReal := ⟨R, hR.le⟩
  have hRnn : 0 < Rnn := hR
  have hfp : HasFPowerSeriesOnBall φ (cauchyPowerSeries φ 0 Rnn) 0 (Rnn : ENNReal) :=
    hφ.hasFPowerSeriesOnBall hRnn
  let a : ℕ → ℂ := fun n => cauchyPowerSeries φ 0 Rnn n (fun _ => 1)
  have ha_eval : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ => a n * z ^ n) (φ z) := by
    intro z hz
    have hze : z ∈ Metric.eball (0 : ℂ) (Rnn : ENNReal) := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by simpa [Metric.mem_ball] using hz)
    have hs := hfp.hasSum hze
    simpa [a, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm] using hs
  have ha_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖a n‖ * R ^ n ≤ C := by
    have hcont : ContinuousOn (fun z => ‖φ z‖) (closedBall 0 R) :=
      hφ.continuousOn.norm
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont
    refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
    have hle := norm_cauchyPowerSeries_le φ 0 R n
    have hnorm_a : ‖a n‖ ≤ ‖cauchyPowerSeries φ 0 Rnn n‖ := by
      dsimp [a]
      have := ContinuousMultilinearMap.le_opNorm (cauchyPowerSeries φ 0 Rnn n) (fun _ => (1 : ℂ))
      simpa using this
    have hint : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖ ≤
        (2 * Real.pi) * max C 0 := by
      have h0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      calc ∫ θ in (0 : ℝ)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖
          ≤ ∫ _ in (0 : ℝ)..2 * Real.pi, max C 0 := by
            refine intervalIntegral.integral_mono_on h0 ?_ intervalIntegrable_const fun θ _ => ?_
            · exact (hcont.comp (continuous_circleMap 0 R).continuousOn fun θ _ => by
                rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hR]).intervalIntegrable
            · have hmem : circleMap 0 R θ ∈ closedBall (0 : ℂ) R := by
                rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hR]
              have := hC (circleMap 0 R θ) hmem
              rw [Real.norm_of_nonneg (norm_nonneg _)] at this
              exact le_trans this (le_max_left _ _)
        _ = (2 * Real.pi) * max C 0 := by simp
    have hle2 : ‖a n‖ ≤ max C 0 * R⁻¹ ^ n := by
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have h1 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖ ≤ max C 0 := by
        calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖
            ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * max C 0) :=
              mul_le_mul_of_nonneg_left hint (by positivity)
          _ = max C 0 := by field_simp [h2pi_pos.ne']
      calc ‖a n‖ ≤ ‖cauchyPowerSeries φ 0 Rnn n‖ := hnorm_a
        _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖) * |R|⁻¹ ^ n := hle
        _ ≤ max C 0 * R⁻¹ ^ n := by
            rw [abs_of_pos hR]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
    calc ‖a n‖ * R ^ n ≤ (max C 0 * R⁻¹ ^ n) * R ^ n :=
          mul_le_mul_of_nonneg_right hle2 (pow_nonneg hR.le n)
      _ = max C 0 * (R⁻¹ * R) ^ n := by rw [mul_assoc, ← mul_pow]
      _ = max C 0 := by rw [inv_mul_cancel₀ hR.ne', one_pow, mul_one]
  obtain ⟨C, hC0, hC⟩ := ha_bound
  let h : ℂ → ℂ := fun z => ∑' n : ℕ, (a n / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)
  have h0 : h 0 = 0 := by simp [h]
  have hderiv : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt h (φ z) z := by
    intro z hz
    have hzR : ‖z‖ < R := by simpa [Metric.mem_ball] using hz
    obtain ⟨r, hzr, hrR⟩ := exists_between hzR
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
    let f : ℕ → ℂ → ℂ := fun n w => (a n / ((n + 1 : ℕ) : ℂ)) * w ^ (n + 1)
    let f' : ℕ → ℂ → ℂ := fun n w => a n * w ^ n
    have hfd : ∀ n : ℕ, ∀ w ∈ ball (0 : ℂ) r, HasDerivAt (f n) (f' n w) w := by
      intro n w _
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hd : HasDerivAt (f n) ((a n / ((n + 1 : ℕ) : ℂ)) * (((n + 1 : ℕ) : ℂ) * w ^ n)) w := by
        simpa [f] using (hasDerivAt_pow (n + 1) w).const_mul (a n / ((n + 1 : ℕ) : ℂ))
      have heq : (a n / ((n + 1 : ℕ) : ℂ)) * (((n + 1 : ℕ) : ℂ) * w ^ n) = f' n w := by
        dsimp [f']; field_simp [hne]
      rwa [heq] at hd
    let u : ℕ → ℝ := fun n => C * (r / R) ^ n
    have hu_sum : Summable u :=
      (summable_geometric_of_lt_one (div_nonneg hr_pos.le hR.le)
        ((div_lt_one hR).mpr hrR)).mul_left C
    have hu_bd : ∀ n : ℕ, ∀ w ∈ ball (0 : ℂ) r, ‖f' n w‖ ≤ u n := by
      intro n w hw
      have hwr : ‖w‖ ≤ r := (by simpa [Metric.mem_ball] using hw : ‖w‖ < r).le
      dsimp [f', u]
      rw [norm_mul, norm_pow]
      calc ‖a n‖ * ‖w‖ ^ n
          ≤ ‖a n‖ * r ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwr n) (norm_nonneg _)
        _ = (‖a n‖ * R ^ n) * (r / R) ^ n := by
            rw [div_pow]; field_simp [hR.ne']
        _ ≤ C * (r / R) ^ n := mul_le_mul_of_nonneg_right (hC n) (by positivity)
    have hf_sum0 : Summable (fun n => f n 0) := by simp [f]
    have hres := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_ball
      (convex_ball (0 : ℂ) r).isPreconnected hfd hu_bd (Metric.mem_ball_self hr_pos)
      hf_sum0 (by simpa [Metric.mem_ball] using hzr)
    have htsum_eq : (∑' n : ℕ, f' n z) = φ z := (ha_eval z hz).tsum_eq
    simpa [h, f, htsum_eq] using hres
  refine ⟨h, h0, fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt, hderiv⟩

private lemma combo_hasSum {uS gS : ℕ → ℚ} {K L : ℕ} (c : Fin K × Fin L → ℤ)
    (X τ : ℂ)
    (hu_sum : Summable (fun s : ℕ => ‖(uS s : ℂ) * τ ^ s‖))
    (hg_sum : Summable (fun s : ℕ => ‖(gS s : ℂ) * τ ^ s‖)) :
    let uVal := ∑' s : ℕ, (uS s : ℂ) * τ ^ s
    let gVal := ∑' s : ℕ, (gS s : ℂ) * τ ^ s
    let A (s : ℕ) : ℂ :=
      ∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) *
        ∑ j ∈ Finset.range (k.1 + 1), (k.1.choose j : ℂ) * X ^ (k.1 - j) *
          ∑ r ∈ Finset.range (s + 1),
            (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)
    Summable (fun s : ℕ => ‖A s * τ ^ s‖) ∧
      HasSum (fun s : ℕ => A s * τ ^ s)
        (∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * (X + gVal) ^ k.1 * uVal ^ l.1) := by
  intro uVal gVal A
  have hterm : ∀ (k : Fin K) (l : Fin L),
      Summable (fun s : ℕ => ‖((c (k, l) : ℂ) *
        ∑ j ∈ Finset.range (k.1 + 1), (k.1.choose j : ℂ) * X ^ (k.1 - j) *
          ∑ r ∈ Finset.range (s + 1),
            (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s‖) ∧
      HasSum (fun s : ℕ => ((c (k, l) : ℂ) *
        ∑ j ∈ Finset.range (k.1 + 1), (k.1.choose j : ℂ) * X ^ (k.1 - j) *
          ∑ r ∈ Finset.range (s + 1),
            (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s)
        ((c (k, l) : ℂ) * (X + gVal) ^ k.1 * uVal ^ l.1) := by
    intro k l
    obtain ⟨hu_l_norm, hu_l_sum⟩ := hasSum_powSeriesAux hu_sum l.1
    have hj_term : ∀ j : ℕ,
        Summable (fun s : ℕ => ‖((k.1.choose j : ℂ) * X ^ (k.1 - j) *
          ∑ r ∈ Finset.range (s + 1),
            (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s‖) ∧
        HasSum (fun s : ℕ => ((k.1.choose j : ℂ) * X ^ (k.1 - j) *
          ∑ r ∈ Finset.range (s + 1),
            (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s)
          ((k.1.choose j : ℂ) * X ^ (k.1 - j) * (gVal ^ j * uVal ^ l.1)) := by
      intro j
      obtain ⟨hg_j_norm, hg_j_sum⟩ := hasSum_powSeriesAux hg_sum j
      have hprod_norm := summable_norm_sum_mul_range_of_summable_norm hg_j_norm hu_l_norm
      have hprod_sum := hasSum_sum_range_mul_of_summable_norm'
        hg_j_norm hg_j_norm.of_norm hu_l_norm hu_l_norm.of_norm
      have hrew : (fun s : ℕ => (∑ r ∈ Finset.range (s + 1),
          (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s) =
          (fun s : ℕ => ∑ r ∈ Finset.range (s + 1),
            ((powSeriesAux gS j r : ℂ) * τ ^ r) *
              ((powSeriesAux uS l.1 (s - r) : ℂ) * τ ^ (s - r))) := by
        ext s
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrle : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hpow : τ ^ r * τ ^ (s - r) = τ ^ s := by rw [← pow_add, Nat.add_sub_cancel' hrle]
        calc (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ) * τ ^ s
            = (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ) * (τ ^ r * τ ^ (s - r)) := by rw [hpow]
          _ = (powSeriesAux gS j r : ℂ) * τ ^ r * ((powSeriesAux uS l.1 (s - r) : ℂ) * τ ^ (s - r)) := by ring
      have hprod_norm' : Summable (fun s : ℕ => ‖(∑ r ∈ Finset.range (s + 1),
          (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s‖) :=
        hprod_norm.congr fun s => congrArg norm (congrFun hrew s).symm
      rw [← hrew, hg_j_sum.tsum_eq, hu_l_sum.tsum_eq] at hprod_sum
      constructor
      · have hmul := hprod_norm'.mul_left ‖(k.1.choose j : ℂ) * X ^ (k.1 - j)‖
        refine hmul.congr fun s => ?_
        rw [← norm_mul]
        congr 1
        ring
      · have hmul := hprod_sum.mul_left ((k.1.choose j : ℂ) * X ^ (k.1 - j))
        refine hmul.congr_fun fun s => ?_
        ring
    have hsum_j_norm : Summable (fun s : ℕ => ‖(∑ j ∈ Finset.range (k.1 + 1),
        (k.1.choose j : ℂ) * X ^ (k.1 - j) *
          ∑ r ∈ Finset.range (s + 1),
            (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s‖) := by
      have hfin : Summable (fun s : ℕ => ∑ j ∈ Finset.range (k.1 + 1),
          ‖((k.1.choose j : ℂ) * X ^ (k.1 - j) *
            ∑ r ∈ Finset.range (s + 1),
              (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s‖) :=
        summable_sum fun j _ => (hj_term j).1
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s => ?_) hfin
      rw [Finset.sum_mul]
      exact norm_sum_le _ _
    have hsum_j : HasSum (fun s : ℕ => (∑ j ∈ Finset.range (k.1 + 1),
        (k.1.choose j : ℂ) * X ^ (k.1 - j) *
          ∑ r ∈ Finset.range (s + 1),
            (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s)
        ((X + gVal) ^ k.1 * uVal ^ l.1) := by
      have hs := hasSum_sum (s := Finset.range (k.1 + 1)) fun j _ => (hj_term j).2
      have hbin : (∑ j ∈ Finset.range (k.1 + 1),
          (k.1.choose j : ℂ) * X ^ (k.1 - j) * (gVal ^ j * uVal ^ l.1)) =
          (X + gVal) ^ k.1 * uVal ^ l.1 := by
        rw [add_comm X gVal, add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hbin] at hs
      refine hs.congr_fun fun s => ?_
      rw [Finset.sum_mul]
    constructor
    · have hmul := hsum_j_norm.mul_left ‖(c (k, l) : ℂ)‖
      refine hmul.congr fun s => ?_
      rw [← norm_mul, mul_assoc]
    · have hmul := hsum_j.mul_left (c (k, l) : ℂ)
      rw [← mul_assoc] at hmul
      refine hmul.congr_fun fun s => ?_
      ring
  have hkl_norm : Summable (fun s : ℕ => ‖A s * τ ^ s‖) := by
    have hfin : Summable (fun s : ℕ => ∑ k : Fin K, ∑ l : Fin L,
        ‖((c (k, l) : ℂ) *
          ∑ j ∈ Finset.range (k.1 + 1), (k.1.choose j : ℂ) * X ^ (k.1 - j) *
            ∑ r ∈ Finset.range (s + 1),
              (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s‖) :=
      summable_sum fun k _ => summable_sum fun l _ => (hterm k l).1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s => ?_) hfin
    dsimp [A]
    rw [Finset.sum_mul]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
    rw [Finset.sum_mul]
    exact norm_sum_le _ _
  have hkl_sum : HasSum (fun s : ℕ => A s * τ ^ s)
      (∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * (X + gVal) ^ k.1 * uVal ^ l.1) := by
    have hs := hasSum_sum (s := Finset.univ) fun k : Fin K => fun _ =>
      hasSum_sum (s := Finset.univ) fun l : Fin L => fun _ => (hterm k l).2
    refine hs.congr_fun fun s => ?_
    dsimp [A]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
  exact ⟨hkl_norm, hkl_sum⟩

private lemma forward_bridge_aux {E₀ G F_tau τ_map : ℂ → ℂ} {A : ℕ → ℂ} {z₀ : ℂ}
    {K L S : ℕ} {e : ℝ}
    (hS1 : 1 ≤ S) (he0 : 0 ≤ e)
    (hE₀_diff : Differentiable ℂ E₀)
    (hE₀_bd : ∀ z : ℂ, ‖E₀ z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2))
    (hτ_diff : DifferentiableOn ℂ τ_map (ball 0 (1 / 24)))
    (hτ_zero : τ_map 0 = 0)
    (hτ_bd : ∀ h : ℂ, ‖h‖ ≤ 1 / 24 → ‖τ_map h‖ ≤ 1 / 8)
    (hF_series : ∀ τ : ℂ, ‖τ‖ < 1 / 7 →
      Summable (fun s : ℕ => ‖A s * τ ^ s‖) ∧ HasSum (fun s : ℕ => A s * τ ^ s) (F_tau τ))
    (hG_eq : ∀ h : ℂ, ‖h‖ < 1 / 24 → G (z₀ + h) = E₀ (z₀ + h) ^ (K + L) * F_tau (τ_map h))
    (hA_le : ∀ s < S, ‖A s‖ ≤ e) :
    ∀ s < S, ‖iteratedDeriv s G z₀‖ / (s.factorial : ℝ) ≤
      e * ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2)) ^ (K + L) * (100 : ℝ) ^ S := by
  intro s hs
  let P_S : ℂ → ℂ := fun τ => ∑ j ∈ Finset.range S, A j * τ ^ j
  let R_S : ℂ → ℂ := fun τ => ∑' m : ℕ, A (S + m) * τ ^ m
  have hR_sum : ∀ τ : ℂ, ‖τ‖ < 1 / 7 →
      Summable (fun m : ℕ => ‖A (S + m) * τ ^ m‖) ∧
      HasSum (fun m : ℕ => A (S + m) * τ ^ m) (R_S τ) := by
    intro τ hτ
    have hnorm : Summable (fun m : ℕ => ‖A (S + m) * τ ^ m‖) := by
      by_cases hτ0 : τ = 0
      · subst hτ0
        refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
        have hm0 : m ≠ 0 := by simpa using hm
        simp [zero_pow hm0]
      · have hshift := ((hF_series τ hτ).1.comp_injective (add_right_injective S)).mul_left (‖τ‖ ^ S)⁻¹
        refine hshift.congr fun m => ?_
        simp only [Function.comp_def, pow_add, norm_mul, norm_pow]
        have hne : ‖τ‖ ^ S ≠ 0 := pow_ne_zero S (norm_ne_zero_iff.mpr hτ0)
        field_simp [hne]
    exact ⟨hnorm, hnorm.of_norm.hasSum⟩
  have hR_diff : DifferentiableOn ℂ R_S (ball 0 (1 / 7)) :=
    differentiableOn_of_summable_norm (by norm_num : (0 : ℝ) < 1 / 7)
      (fun τ hτ => (hR_sum τ hτ).1) (fun τ hτ => (hR_sum τ hτ).2)
  have hF_split : ∀ τ : ℂ, ‖τ‖ < 1 / 7 → F_tau τ = P_S τ + τ ^ S * R_S τ := by
    intro τ hτ
    have h1 := (hF_series τ hτ).2
    have h2 := (hR_sum τ hτ).2.mul_left (τ ^ S)
    have h2' : HasSum (fun m : ℕ => A (m + S) * τ ^ (m + S)) (τ ^ S * R_S τ) := by
      refine h2.congr_fun fun m => ?_
      rw [add_comm m S, pow_add]; ring
    have h3 : HasSum (fun n : ℕ => A n * τ ^ n)
        ((∑ j ∈ Finset.range S, A j * τ ^ j) + τ ^ S * R_S τ) :=
      (hasSum_nat_add_iff' S).mp (by
        simpa only [add_sub_cancel_left] using h2')
    exact h1.unique h3
  let G_main : ℂ → ℂ := fun h => E₀ (z₀ + h) ^ (K + L) * P_S (τ_map h)
  let G_rem : ℂ → ℂ := fun h => τ_map h ^ S * (E₀ (z₀ + h) ^ (K + L) * R_S (τ_map h))
  have hG_eq_ev : (fun h => G (z₀ + h)) =ᶠ[nhds (0 : ℂ)] (fun h => G_main h + G_rem h) := by
    filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 24))] with h hh
    have hh24 : ‖h‖ < 1 / 24 := by simpa [Metric.mem_ball] using hh
    have hτ7 : ‖τ_map h‖ < 1 / 7 := by linarith [hτ_bd h hh24.le]
    rw [hG_eq h hh24, hF_split (τ_map h) hτ7]
    dsimp [G_main, G_rem]
    ring
  have hE₀_shift : DifferentiableOn ℂ (fun h => E₀ (z₀ + h) ^ (K + L)) (ball 0 (1 / 24)) :=
    ((hE₀_diff.comp ((differentiable_const z₀).add differentiable_id)).pow (K + L)).differentiableOn
  have hG_main_diff : DifferentiableOn ℂ G_main (ball 0 (1 / 24)) := by
    have hP : Differentiable ℂ P_S :=
      Differentiable.fun_sum fun j _ => (differentiable_const (A j)).mul (differentiable_pow j)
    exact hE₀_shift.mul (hP.differentiableOn.comp hτ_diff (fun _ _ => Set.mem_univ _))
  have hG_rem_inner_diff : DifferentiableOn ℂ (fun h => E₀ (z₀ + h) ^ (K + L) * R_S (τ_map h))
      (ball 0 (1 / 24)) := by
    have hR_comp : DifferentiableOn ℂ (fun h => R_S (τ_map h)) (ball 0 (1 / 24)) := by
      refine hR_diff.comp hτ_diff fun h hh => ?_
      have hh24 : ‖h‖ < 1 / 24 := by simpa [Metric.mem_ball] using hh
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hτ_bd h hh24.le]
    exact hE₀_shift.mul hR_comp
  have hrem_zero : iteratedDeriv s G_rem 0 = 0 :=
    iteratedDeriv_pow_mul_eq_zero (by norm_num : (0 : ℝ) < 1 / 24)
      hτ_diff hG_rem_inner_diff hτ_zero S s hs
  have hiter_eq : iteratedDeriv s G z₀ = iteratedDeriv s G_main 0 := by
    have hshift : iteratedDeriv s G z₀ = iteratedDeriv s (fun h => G (z₀ + h)) 0 := by
      have h := congrFun (iteratedDeriv_comp_const_add s G z₀) 0
      simpa [add_zero] using h.symm
    rw [hshift, hG_eq_ev.iteratedDeriv_eq]
    have hd1 : ContDiffAt ℂ s G_main 0 :=
      (hG_main_diff.analyticOnNhd isOpen_ball 0 (Metric.mem_ball_self (by norm_num))).contDiffAt.of_le le_top
    have hd2 : ContDiffAt ℂ s G_rem 0 := by
      have hrem_diff : DifferentiableOn ℂ G_rem (ball 0 (1 / 24)) :=
        (hτ_diff.pow S).mul hG_rem_inner_diff
      exact (hrem_diff.analyticOnNhd isOpen_ball 0 (Metric.mem_ball_self (by norm_num))).contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_add hd1 hd2, hrem_zero, add_zero]
  let M : ℝ := ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2)) ^ (K + L) * (2 * e)
  have hCauchy : ‖iteratedDeriv s G_main 0‖ ≤ (s.factorial : ℝ) * M / (1 / 25 : ℝ) ^ s := by
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s (by norm_num) ?_ ?_
    · exact hG_main_diff.diffContOnCl_ball (Metric.closedBall_subset_ball (by norm_num : (1 / 25 : ℝ) < 1 / 24))
    · intro h hh
      have hh_norm : ‖h‖ = 1 / 25 := by simpa [Metric.mem_sphere] using hh
      have hh24 : ‖h‖ ≤ 1 / 24 := by linarith
      have hE_le : ‖E₀ (z₀ + h)‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2) := by
        have h1 := hE₀_bd (z₀ + h)
        have h2 : ‖z₀ + h‖ ≤ ‖z₀‖ + 1 := by linarith [norm_add_le z₀ h]
        have hsq : ‖z₀ + h‖ ^ 2 ≤ (‖z₀‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        calc ‖E₀ (z₀ + h)‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z₀ + h‖ ^ 2) := h1
          _ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le)) (by positivity)
      have hP_le : ‖P_S (τ_map h)‖ ≤ 2 * e := by
        dsimp [P_S]
        have hτ8 : ‖τ_map h‖ ≤ 1 / 8 := hτ_bd h hh24
        calc ‖∑ j ∈ Finset.range S, A j * τ_map h ^ j‖
            ≤ ∑ j ∈ Finset.range S, ‖A j * τ_map h ^ j‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range S, e * (1 / 8 : ℝ) ^ j := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [norm_mul, norm_pow]
              exact mul_le_mul (hA_le j (Finset.mem_range.mp hj))
                (pow_le_pow_left₀ (norm_nonneg _) hτ8 j) (by positivity) he0
          _ = e * ∑ j ∈ Finset.range S, (1 / 8 : ℝ) ^ j := by rw [← Finset.mul_sum]
          _ ≤ e * 2 := by
              apply mul_le_mul_of_nonneg_left _ he0
              rw [geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1)]
              have hpow_nn : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ S := by positivity
              have hval : ((1 / 8 : ℝ) ^ S - 1) / (1 / 8 - 1) = (1 - (1 / 8 : ℝ) ^ S) * (8 / 7) := by ring
              linarith
          _ = 2 * e := mul_comm e 2
      dsimp [G_main, M]
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hE_le (K + L)) hP_le (norm_nonneg _) (by positivity)
  rw [hiter_eq]
  have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  rw [div_le_iff₀ hfac_pos]
  have h25_le : 2 * (25 : ℝ) ^ s ≤ (100 : ℝ) ^ S := by
    have h1 : (25 : ℝ) ^ s ≤ (25 : ℝ) ^ (S - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (25 : ℝ) ^ (S - 1) ≤ (100 : ℝ) ^ (S - 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (S - 1)
    have hS_eq : S = (S - 1) + 1 := by omega
    calc 2 * (25 : ℝ) ^ s ≤ 2 * (100 : ℝ) ^ (S - 1) := by linarith
      _ ≤ 100 * (100 : ℝ) ^ (S - 1) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) (S - 1)]
      _ = (100 : ℝ) ^ ((S - 1) + 1) := by rw [pow_succ']
      _ = (100 : ℝ) ^ S := by rw [← hS_eq]
  have hinv25 : M / (1 / 25 : ℝ) ^ s = M * (25 : ℝ) ^ s := by
    rw [one_div, inv_pow, div_inv_eq_mul]
  calc ‖iteratedDeriv s G_main 0‖
      ≤ (s.factorial : ℝ) * M / (1 / 25 : ℝ) ^ s := hCauchy
    _ = (s.factorial : ℝ) * (M / (1 / 25 : ℝ) ^ s) := by rw [mul_div_assoc]
    _ = (s.factorial : ℝ) * (M * (25 : ℝ) ^ s) := by rw [hinv25]
    _ = (s.factorial : ℝ) * (e * ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2)) ^ (K + L) *
          (2 * (25 : ℝ) ^ s)) := by dsimp [M]; ring
    _ ≤ (s.factorial : ℝ) * (e * ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2)) ^ (K + L) *
          (100 : ℝ) ^ S) := by
        apply mul_le_mul_of_nonneg_left _ hfac_pos.le
        apply mul_le_mul_of_nonneg_left h25_le
        positivity
    _ = e * ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2)) ^ (K + L) * (100 : ℝ) ^ S *
          (s.factorial : ℝ) := by ring

private lemma backward_bridge_aux {E₀ G F_tau hInv : ℂ → ℂ} {A : ℕ → ℂ} {z₀ : ℂ}
    {K L S : ℕ} {e : ℝ}
    (he0 : 0 ≤ e)
    (hhInv_bd : ∀ τ : ℂ, ‖τ‖ < 1 / 8 → ‖hInv τ‖ ≤ ‖τ‖)
    (hE₀_ge : ∀ h : ℂ, ‖h‖ ≤ 1 / 4 → (1 / 10 : ℝ) ≤ ‖E₀ (z₀ + h)‖)
    (hG_eq : ∀ τ : ℂ, ‖τ‖ < 1 / 8 → G (z₀ + hInv τ) = E₀ (z₀ + hInv τ) ^ (K + L) * F_tau τ)
    (hF_series : ∀ τ : ℂ, ‖τ‖ < 1 / 7 →
      Summable (fun s : ℕ => ‖A s * τ ^ s‖) ∧ HasSum (fun s : ℕ => A s * τ ^ s) (F_tau τ))
    (hG_small : ∀ z : ℂ, ‖z - z₀‖ ≤ 1 / 4 → ‖G z‖ ≤ e) :
    ∀ s < S, ‖A s‖ ≤ e * (100 : ℝ) ^ (K + L + S) := by
  intro s hs
  have hF_bd : ∀ τ ∈ sphere (0 : ℂ) (1 / 10), ‖F_tau τ‖ ≤ e * (10 : ℝ) ^ (K + L) := by
    intro τ hτ
    have hτ_norm : ‖τ‖ = 1 / 10 := by simpa [Metric.mem_sphere] using hτ
    have hτ8 : ‖τ‖ < 1 / 8 := by linarith
    have hh_le : ‖hInv τ‖ ≤ 1 / 4 := by linarith [hhInv_bd τ hτ8]
    have hG_le : ‖G (z₀ + hInv τ)‖ ≤ e := by
      apply hG_small (z₀ + hInv τ)
      simpa [add_sub_cancel_left] using hh_le
    have hpow_ge : (1 / 10 : ℝ) ^ (K + L) ≤ ‖E₀ (z₀ + hInv τ)‖ ^ (K + L) :=
      pow_le_pow_left₀ (by norm_num) (hE₀_ge (hInv τ) hh_le) (K + L)
    have hprod_le : (1 / 10 : ℝ) ^ (K + L) * ‖F_tau τ‖ ≤ e := by
      calc (1 / 10 : ℝ) ^ (K + L) * ‖F_tau τ‖
          ≤ ‖E₀ (z₀ + hInv τ)‖ ^ (K + L) * ‖F_tau τ‖ :=
            mul_le_mul_of_nonneg_right hpow_ge (norm_nonneg _)
        _ = ‖E₀ (z₀ + hInv τ) ^ (K + L) * F_tau τ‖ := by rw [norm_mul, norm_pow]
        _ = ‖G (z₀ + hInv τ)‖ := by rw [hG_eq τ hτ8]
        _ ≤ e := hG_le
    calc ‖F_tau τ‖ = (10 : ℝ) ^ (K + L) * ((1 / 10 : ℝ) ^ (K + L) * ‖F_tau τ‖) := by
          rw [← mul_assoc, one_div, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ (10 : ℝ) ^ (K + L) * e := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = e * (10 : ℝ) ^ (K + L) := mul_comm _ _
  have hF_diff : DifferentiableOn ℂ F_tau (ball 0 (1 / 7)) :=
    differentiableOn_of_summable_norm (by norm_num : (0 : ℝ) < 1 / 7)
      (fun τ hτ => (hF_series τ hτ).1) (fun τ hτ => (hF_series τ hτ).2)
  have hA_eq : A s = iteratedDeriv s F_tau 0 / (s.factorial : ℂ) :=
    coeff_eq_iteratedDeriv_div_factorial (by norm_num : (0 : ℝ) < 1 / 7)
      (fun τ hτ => (hF_series τ hτ).1) (fun τ hτ => (hF_series τ hτ).2) s
  have hCauchy : ‖iteratedDeriv s F_tau 0‖ ≤
      (s.factorial : ℝ) * (e * (10 : ℝ) ^ (K + L)) / (1 / 10 : ℝ) ^ s := by
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s (by norm_num) ?_ hF_bd
    exact hF_diff.diffContOnCl_ball (Metric.closedBall_subset_ball (by norm_num : (1 / 10 : ℝ) < 1 / 7))
  rw [hA_eq, norm_div, Complex.norm_natCast]
  have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  rw [div_le_iff₀ hfac_pos]
  have h10_le : (10 : ℝ) ^ (K + L + s) ≤ (100 : ℝ) ^ (K + L + S) := by
    calc (10 : ℝ) ^ (K + L + s)
        ≤ (10 : ℝ) ^ (K + L + S) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (100 : ℝ) ^ (K + L + S) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc ‖iteratedDeriv s F_tau 0‖
      ≤ (s.factorial : ℝ) * (e * (10 : ℝ) ^ (K + L)) / (1 / 10 : ℝ) ^ s := hCauchy
    _ = e * ((10 : ℝ) ^ (K + L) * (10 : ℝ) ^ s) * (s.factorial : ℝ) := by
        rw [one_div, inv_pow, div_inv_eq_mul]; ring
    _ = e * (10 : ℝ) ^ (K + L + s) * (s.factorial : ℝ) := by rw [← pow_add]
    _ ≤ e * (100 : ℝ) ^ (K + L + S) * (s.factorial : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hfac_pos.le
        exact mul_le_mul_of_nonneg_left h10_le he0

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro hH1 hH2 hH3
  dsimp only [OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1]
  dsimp only [H1] at hH1
  dsimp only [H2] at hH2
  dsimp only [H3] at hH3
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  set θ : ℂ → ℂ := fun z =>
    Complex.exp (Real.pi * Complex.I * z - Real.pi / 4) *
      jacobiTheta₂ (z + Complex.I / 2) Complex.I
  set E₀ : ℂ → ℂ := fun z => Complex.exp (Real.pi * z ^ 2) * θ z ^ 2
  set E₁ : ℂ → ℂ := fun z =>
    -(1 / (4 * (ω : ℂ) ^ 2)) * Complex.exp (Real.pi * z ^ 2) *
      (Real.pi * θ z ^ 2 + (deriv (deriv θ) z * θ z - deriv θ z ^ 2))
  set E₂ : ℂ → ℂ := fun z =>
    (1 / (2 * (ω : ℂ))) * Complex.exp (Real.pi * z ^ 2) *
      ((Real.pi / 2 + Real.pi * z) * θ z ^ 2 + deriv θ z * θ z)
  set wp : ℂ → ℂ := fun z => E₁ z / E₀ z
  set zeta : ℂ → ℂ := fun z => E₂ z / E₀ z
  obtain ⟨hω1, hω2, hE₀_diff, hE₁_diff, hE₂_diff, hE₀_bd, hE₁_bd, hE₂_bd, hperiod, hzeta0⟩ := hH2
  obtain ⟨hwp0, hode, htau_bd⟩ := hH3
  obtain ⟨w, b, hw1, hwm, hbn, hsum_ug, hu0, hg0, hug_ode, h3u_ge1⟩ := hH1
  set uS : ℕ → ℚ := fun s =>
    if s = 0 then 1 else if s % 2 = 0 then 2 * (w (s / 2) : ℚ) else 0
  set gS : ℕ → ℚ := fun s =>
    if s % 2 = 1 then (b (s / 2) : ℚ) / (s : ℚ) else 0
  set uFn : ℂ → ℂ := fun τ => ∑' s : ℕ, (uS s : ℂ) * τ ^ s
  set gFn : ℂ → ℂ := fun τ => ∑' s : ℕ, (gS s : ℂ) * τ ^ s
  have hω_pos : 0 < ω := by linarith
  have hω_ne_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
  refine ⟨hω1, hω2, E₀, E₁, E₂, w, b, hE₀_diff, hE₁_diff, hE₂_diff,
    hE₀_bd, hE₁_bd, hE₂_bd, hw1, hwm, hbn, ?_⟩
  have hu_diff : DifferentiableOn ℂ uFn (ball 0 (1 / 7)) :=
    differentiableOn_of_summable_norm (by norm_num)
      (fun τ hτ => (hsum_ug τ hτ).1)
      (fun τ hτ => (hsum_ug τ hτ).1.of_norm.hasSum)
  have hg_diff : DifferentiableOn ℂ gFn (ball 0 (1 / 7)) :=
    differentiableOn_of_summable_norm (by norm_num)
      (fun τ hτ => (hsum_ug τ hτ).2)
      (fun τ hτ => (hsum_ug τ hτ).2.of_norm.hasSum)
  have hE₀_ne_ball : ∀ h : ℂ, ‖h‖ ≤ 1 / 4 → E₀ h ≠ 0 := by
    intro h hh
    have hge : (1 / 10 : ℝ) ≤ ‖E₀ ((0 : ℤ) + (0 : ℤ) * Complex.I + h)‖ := (hperiod 0 0 h hh).1
    simp only [Int.cast_zero, zero_mul, add_zero, zero_add] at hge
    intro h0
    rw [h0, norm_zero] at hge
    linarith
  have hwp_diff : DifferentiableOn ℂ wp (ball 0 (1 / 4)) := by
    refine hE₁_diff.differentiableOn.div hE₀_diff.differentiableOn fun h hh => ?_
    exact hE₀_ne_ball h (by simpa [Metric.mem_ball] using hh : ‖h‖ < 1 / 4).le
  have hzeta_diff : DifferentiableOn ℂ zeta (ball 0 (1 / 4)) := by
    refine hE₂_diff.differentiableOn.div hE₀_diff.differentiableOn fun h hh => ?_
    exact hE₀_ne_ball h (by simpa [Metric.mem_ball] using hh : ‖h‖ < 1 / 4).le
  let τ_map : ℂ → ℂ := fun h => deriv wp h / (8 * (ω : ℂ))
  have hτ_diff : DifferentiableOn ℂ τ_map (ball 0 (1 / 4)) :=
    (hwp_diff.deriv isOpen_ball).div_const (8 * (ω : ℂ))
  have hτ_zero : τ_map 0 = 0 := by
    have h1 := (hode 0 (by norm_num)).2.1
    rw [hwp0] at h1
    have h2 : (deriv wp 0 / (2 * (ω : ℂ))) ^ 2 = 0 := by rw [h1]; ring
    have h3 : deriv wp 0 / (2 * (ω : ℂ)) = 0 := sq_eq_zero_iff.mp h2
    have h4 : deriv wp 0 = 0 := (div_eq_zero_iff.mp h3).resolve_right (mul_ne_zero (by norm_num) hω_ne_c)
    dsimp [τ_map]
    rw [h4, zero_div]
  have hτ_deriv : ∀ h : ℂ, ‖h‖ < 1 / 4 →
      HasDerivAt τ_map ((ω : ℂ) * (3 * wp h ^ 2 - 1)) h := by
    intro h hh
    have hdw_diff : DifferentiableAt ℂ (deriv wp) h :=
      (hwp_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (by simpa using hh))
    have hd : HasDerivAt τ_map (deriv (deriv wp) h / (8 * (ω : ℂ))) h :=
      hdw_diff.hasDerivAt.div_const (8 * (ω : ℂ))
    have hode2 : deriv (deriv wp) h = 8 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1) := (hode h hh).2.2
    have heq : deriv (deriv wp) h / (8 * (ω : ℂ)) = (ω : ℂ) * (3 * wp h ^ 2 - 1) := by
      rw [hode2]; field_simp [hω_ne_c]
    rwa [heq] at hd
  have hwp_eq_u : ∀ h : ℂ, ‖h‖ < 1 / 24 → wp h = uFn (τ_map h) := by
    have hcomp_diff : DifferentiableOn ℂ (fun h => uFn (τ_map h)) (ball 0 (1 / 24)) := by
      refine hu_diff.comp (hτ_diff.mono (Metric.ball_subset_ball (by norm_num))) fun h hh => ?_
      have hh' : ‖h‖ ≤ 1 / 24 := (by simpa [Metric.mem_ball] using hh : ‖h‖ < 1 / 24).le
      rw [Metric.mem_ball, dist_zero_right]
      linarith [htau_bd h hh']
    have hwp_an : AnalyticOnNhd ℂ wp (ball 0 (1 / 24)) :=
      (hwp_diff.mono (Metric.ball_subset_ball (by norm_num))).analyticOnNhd isOpen_ball
    have hcomp_an : AnalyticOnNhd ℂ (fun h => uFn (τ_map h)) (ball 0 (1 / 24)) :=
      hcomp_diff.analyticOnNhd isOpen_ball
    have hev : wp =ᶠ[nhds (0 : ℂ)] (fun h => uFn (τ_map h)) := by
      have hcont1 : ContinuousAt wp 0 :=
        (hwp_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))).continuousAt
      have hcont2 : ContinuousAt (fun h => uFn (τ_map h)) 0 :=
        (hcomp_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))).continuousAt
      have hnh1 : ∀ᶠ h in nhds (0 : ℂ), ‖wp h - 1‖ < 1 / 4 := by
        have h1 : Filter.Tendsto (fun h => wp h - 1) (nhds (0 : ℂ)) (nhds (wp 0 - 1)) :=
          hcont1.tendsto.sub tendsto_const_nhds
        have hwp0' : wp 0 = 1 := hwp0
        rw [hwp0', sub_self] at h1
        exact h1.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1 / 4))
      have hnh2 : ∀ᶠ h in nhds (0 : ℂ), ‖uFn (τ_map h) - 1‖ < 1 / 4 := by
        have h2 : Filter.Tendsto (fun h => uFn (τ_map h) - 1) (nhds (0 : ℂ)) (nhds (uFn (τ_map 0) - 1)) :=
          hcont2.tendsto.sub tendsto_const_nhds
        have hu0' : uFn 0 = 1 := hu0
        rw [hτ_zero, hu0', sub_self] at h2
        exact h2.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1 / 4))
      have hnh3 : ∀ᶠ h in nhds (0 : ℂ), h ∈ ball (0 : ℂ) (1 / 24) :=
        isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))
      filter_upwards [hnh1, hnh2, hnh3] with h h1 h2 h3
      have hh24 : ‖h‖ < 1 / 24 := by simpa [Metric.mem_ball] using h3
      have hτ_lt : ‖τ_map h‖ < 1 / 7 := by linarith [htau_bd h hh24.le]
      have hcub1 : wp h ^ 3 - wp h = 4 * τ_map h ^ 2 := by
        have ho := (hode h (by linarith)).2.1
        dsimp [τ_map]
        have heq : 4 * (deriv wp h / (8 * (ω : ℂ))) ^ 2 =
            (deriv wp h / (2 * (ω : ℂ))) ^ 2 / 4 := by field_simp [hω_ne_c]; ring
        rw [heq, ho]; ring
      have hcub2 : uFn (τ_map h) ^ 3 - uFn (τ_map h) = 4 * τ_map h ^ 2 := (hug_ode (τ_map h) hτ_lt).1
      have hfac : (wp h - uFn (τ_map h)) *
          (wp h ^ 2 + wp h * uFn (τ_map h) + uFn (τ_map h) ^ 2 - 1) = 0 := by
        linear_combination hcub1 - hcub2
      have hne_quad : wp h ^ 2 + wp h * uFn (τ_map h) + uFn (τ_map h) ^ 2 - 1 ≠ 0 := by
        intro hq
        set a := wp h - 1
        set b' := uFn (τ_map h) - 1
        have hdecomp : (wp h ^ 2 + wp h * uFn (τ_map h) + uFn (τ_map h) ^ 2 - 1) - 2 =
            a ^ 2 + a * b' + b' ^ 2 + 3 * a + 3 * b' := by
          dsimp [a, b']; ring
        have hnorm_le : ‖a ^ 2 + a * b' + b' ^ 2 + 3 * a + 3 * b'‖ < 2 := by
          have ha : ‖a‖ < 1 / 4 := h1
          have hb : ‖b'‖ < 1 / 4 := h2
          have htri : ‖a ^ 2 + a * b' + b' ^ 2 + 3 * a + 3 * b'‖ ≤
              ‖a‖ ^ 2 + ‖a‖ * ‖b'‖ + ‖b'‖ ^ 2 + 3 * ‖a‖ + 3 * ‖b'‖ := by
            have t1 := norm_add_le (a ^ 2 + a * b' + b' ^ 2 + 3 * a) (3 * b')
            have t2 := norm_add_le (a ^ 2 + a * b' + b' ^ 2) (3 * a)
            have t3 := norm_add_le (a ^ 2 + a * b') (b' ^ 2)
            have t4 := norm_add_le (a ^ 2) (a * b')
            simp only [norm_pow, norm_mul, Complex.norm_ofNat] at t1 t2 t3 t4
            linarith
          nlinarith [norm_nonneg a, norm_nonneg b']
        rw [hq, zero_sub] at hdecomp
        have := congrArg norm hdecomp
        rw [norm_neg, Complex.norm_ofNat] at this
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne_quad)
    have heqOn := hwp_an.eqOn_of_preconnected_of_eventuallyEq hcomp_an
      (convex_ball (0 : ℂ) (1 / 24)).isPreconnected (Metric.mem_ball_self (by norm_num)) hev
    intro h hh
    exact heqOn (by simpa [Metric.mem_ball] using hh)
  have hzeta_eq_g : ∀ h : ℂ, ‖h‖ < 1 / 24 → zeta h - zeta 0 = gFn (τ_map h) := by
    let diff : ℂ → ℂ := fun h => zeta h - zeta 0 - gFn (τ_map h)
    have hdiff_deriv : ∀ h ∈ ball (0 : ℂ) (1 / 24), HasDerivAt diff 0 h := by
      intro h hh
      have hh24 : ‖h‖ < 1 / 24 := by simpa [Metric.mem_ball] using hh
      have hτ_lt : ‖τ_map h‖ < 1 / 7 := by linarith [htau_bd h hh24.le]
      have hz_d : HasDerivAt zeta (-(2 * (ω : ℂ)) * wp h) h := by
        have hd := (hzeta_diff.differentiableAt (isOpen_ball.mem_nhds
          (by simpa [Metric.mem_ball] using (by linarith : ‖h‖ < 1 / 4)))).hasDerivAt
        rwa [(hode h (by linarith)).1] at hd
      have hg_d : HasDerivAt gFn (-(2 * uFn (τ_map h)) / (3 * uFn (τ_map h) ^ 2 - 1)) (τ_map h) :=
        (hug_ode (τ_map h) hτ_lt).2.2
      have hτ_d : HasDerivAt τ_map ((ω : ℂ) * (3 * wp h ^ 2 - 1)) h :=
        hτ_deriv h (by linarith)
      have hsub_d : HasDerivAt diff
          (-(2 * (ω : ℂ)) * wp h -
            (-(2 * uFn (τ_map h)) / (3 * uFn (τ_map h) ^ 2 - 1)) * ((ω : ℂ) * (3 * wp h ^ 2 - 1))) h :=
        (hz_d.sub_const (zeta 0)).sub (hg_d.comp h hτ_d)
      have hu_eq : uFn (τ_map h) = wp h := (hwp_eq_u h hh24).symm
      have hne : 3 * wp h ^ 2 - 1 ≠ 0 := by
        rw [← hu_eq]; exact (hug_ode (τ_map h) hτ_lt).2.1
      have heq : -(2 * (ω : ℂ)) * wp h -
          (-(2 * uFn (τ_map h)) / (3 * uFn (τ_map h) ^ 2 - 1)) * ((ω : ℂ) * (3 * wp h ^ 2 - 1)) = 0 := by
        rw [hu_eq, mul_comm (ω : ℂ) (3 * wp h ^ 2 - 1), ← mul_assoc, div_mul_cancel₀ _ hne]
        ring
      rwa [heq] at hsub_d
    intro h hh
    have hval : diff h = diff 0 :=
      (convex_ball (0 : ℂ) (1 / 24)).is_const_of_fderivWithin_eq_zero
        (fun w hw => (hdiff_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_of_isOpen isOpen_ball hw, (hdiff_deriv w hw).hasFDerivAt.fderiv]
          ext; simp)
        (by simpa [Metric.mem_ball] using hh) (Metric.mem_ball_self (by norm_num))
    dsimp [diff] at hval
    have hg0' : gFn 0 = 0 := hg0
    rw [sub_self, hτ_zero, hg0', sub_zero] at hval
    exact sub_eq_zero.mp hval
  let φ : ℂ → ℂ := fun τ => 1 / ((ω : ℂ) * (3 * uFn τ ^ 2 - 1))
  have hφ_diff : DifferentiableOn ℂ φ (closedBall 0 (1 / 8)) := by
    have hsub : closedBall (0 : ℂ) (1 / 8) ⊆ ball (0 : ℂ) (1 / 7) :=
      Metric.closedBall_subset_ball (by norm_num)
    refine (differentiableOn_const 1).div
      ((differentiableOn_const (ω : ℂ)).mul
        (((differentiableOn_const 3).mul ((hu_diff.mono hsub).pow 2)).sub
          (differentiableOn_const 1))) fun τ hτ => ?_
    exact mul_ne_zero hω_ne_c (hug_ode τ (by simpa [Metric.mem_ball] using hsub hτ)).2.1
  obtain ⟨hInv, hhInv0, hhInv_diff, hhInv_deriv⟩ :=
    exists_antideriv_on_ball (by norm_num : (0 : ℝ) < 1 / 8) hφ_diff
  have hhInv_bound : ∀ τ : ℂ, ‖τ‖ < 1 / 8 → ‖hInv τ‖ ≤ ‖τ‖ := by
    intro τ hτ
    have hconv : Convex ℝ (closedBall (0 : ℂ) ‖τ‖) := convex_closedBall 0 ‖τ‖
    have hsub : closedBall (0 : ℂ) ‖τ‖ ⊆ ball (0 : ℂ) (1 / 8) :=
      Metric.closedBall_subset_ball hτ
    have hle := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := hInv)
      (f' := φ) (C := 1)
      (fun z hz => (hhInv_deriv z (hsub hz)).hasDerivWithinAt)
      (fun z hz => by
        have hz8 : ‖z‖ ≤ 1 / 8 := (by simpa [Metric.mem_ball] using hsub hz : ‖z‖ < 1 / 8).le
        dsimp [φ]
        rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hω_pos.le]
        have h1 : (1 : ℝ) ≤ ω * ‖3 * uFn z ^ 2 - 1‖ :=
          one_le_mul_of_one_le_of_one_le hω1 (h3u_ge1 z hz8)
        exact div_le_one_of_le₀ h1 (by positivity))
      (Metric.mem_closedBall_self (norm_nonneg τ))
      (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
    simpa [hhInv0] using hle
  have hInv_ident : ∀ τ : ℂ, ‖τ‖ < 1 / 8 →
      wp (hInv τ) = uFn τ ∧ zeta (hInv τ) - zeta 0 = gFn τ := by
    have hτ_cont0 : ContinuousAt τ_map 0 :=
      (hτ_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))).continuousAt
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hτ_cont0 (1 / 8) (by norm_num)
    set δ : ℝ := min (min δ₁ (1 / 24)) (1 / 8)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos (by norm_num)) (by norm_num)
    have hcomp_id : ∀ h ∈ ball (0 : ℂ) δ, hInv (τ_map h) = h := by
      have hψ_d : ∀ h ∈ ball (0 : ℂ) δ, HasDerivAt (fun w => hInv (τ_map w) - w) 0 h := by
        intro h hh
        have hhδ : ‖h‖ < δ := by rw [Metric.mem_ball, dist_zero_right] at hh; exact hh
        have hh24 : ‖h‖ < 1 / 24 := lt_of_lt_of_le hhδ (le_trans (min_le_left _ _) (min_le_right _ _))
        have hhδ1 : ‖h‖ < δ₁ := lt_of_lt_of_le hhδ (le_trans (min_le_left _ _) (min_le_left _ _))
        have hτ8 : ‖τ_map h‖ < 1 / 8 := by
          have := hδ₁ (by simpa [dist_zero_right] using hhδ1)
          simpa [dist_eq_norm, hτ_zero] using this
        have hd1 := hhInv_deriv (τ_map h) (by simpa [Metric.mem_ball] using hτ8)
        have hd2 := hτ_deriv h (by linarith)
        have hdc : HasDerivAt (fun w => hInv (τ_map w) - w)
            (φ (τ_map h) * ((ω : ℂ) * (3 * wp h ^ 2 - 1)) - 1) h :=
          (hd1.comp h hd2).sub (hasDerivAt_id h)
        have hne : 3 * wp h ^ 2 - 1 ≠ 0 := by
          rw [hwp_eq_u h hh24]
          exact (hug_ode (τ_map h) (by linarith)).2.1
        have heq : φ (τ_map h) * ((ω : ℂ) * (3 * wp h ^ 2 - 1)) - 1 = 0 := by
          dsimp [φ]
          rw [← hwp_eq_u h hh24]
          field_simp [hω_ne_c, hne]
          ring
        rwa [heq] at hdc
      intro h hh
      have hval : hInv (τ_map h) - h = hInv (τ_map 0) - 0 :=
        (convex_ball (0 : ℂ) δ).is_const_of_fderivWithin_eq_zero
          (fun w hw => (hψ_d w hw).differentiableAt.differentiableWithinAt)
          (fun w hw => by
            rw [fderivWithin_of_isOpen isOpen_ball hw, (hψ_d w hw).hasFDerivAt.fderiv]
            ext; simp)
          hh (Metric.mem_ball_self hδ_pos)
      simp only [hτ_zero, hhInv0, sub_self] at hval
      exact sub_eq_zero.mp hval
    have hu0' : uFn 0 = 1 := hu0
    have hφ0 : φ 0 = 1 / (2 * (ω : ℂ)) := by dsimp [φ]; rw [hu0']; ring
    have hφ0_norm : ‖φ 0‖ = 1 / (2 * ω) := by
      rw [hφ0, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hω_pos.le]
    have hφ_cont0 : ContinuousAt φ 0 :=
      (hφ_diff.differentiableAt (Metric.closedBall_mem_nhds 0 (by norm_num))).continuousAt
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hφ_cont0 (1 / (4 * ω)) (by positivity)
    set ε : ℝ := min (min δ₂ δ) (1 / 8)
    have hε_pos : 0 < ε := lt_min (lt_min hδ₂_pos hδ_pos) (by norm_num)
    have hhInv_inj : ∀ τ₁ ∈ ball (0 : ℂ) ε, ∀ τ₂ ∈ ball (0 : ℂ) ε,
        hInv τ₁ = hInv τ₂ → τ₁ = τ₂ := by
      intro τ₁ h1 τ₂ h2 heq
      have hsub : ball (0 : ℂ) ε ⊆ ball (0 : ℂ) (1 / 8) :=
        Metric.ball_subset_ball (min_le_right _ _)
      have hlip := (convex_ball (0 : ℂ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z => hInv z - φ 0 * z) (f' := fun z => φ z - φ 0) (C := 1 / (4 * ω))
        (fun z hz => ((hhInv_deriv z (hsub hz)).sub
          ((hasDerivAt_id z).const_mul (φ 0) |> fun hd => by simpa using hd)).hasDerivWithinAt)
        (fun z hz => by
          have hzε : ‖z‖ < ε := by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz
          have hz2 : ‖z‖ < δ₂ := lt_of_lt_of_le hzε
            (le_trans (min_le_left _ _) (min_le_left _ _))
          have hdist := hδ₂ (by rw [dist_zero_right]; exact hz2)
          rw [dist_eq_norm] at hdist
          exact hdist.le)
        h2 h1
      have hdiff_eq : (hInv τ₁ - φ 0 * τ₁) - (hInv τ₂ - φ 0 * τ₂) = -(φ 0 * (τ₁ - τ₂)) := by
        rw [heq]; ring
      rw [hdiff_eq, norm_neg, norm_mul, hφ0_norm] at hlip
      have hnorm0 : ‖τ₁ - τ₂‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖τ₁ - τ₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        have hlt : (1 / (4 * ω)) * ‖τ₁ - τ₂‖ < (1 / (2 * ω)) * ‖τ₁ - τ₂‖ := by
          apply mul_lt_mul_of_pos_right _ hpos
          exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hτ_hInv_cont0 : ContinuousAt (fun τ => τ_map (hInv τ)) 0 := by
      have hc1 : ContinuousAt hInv 0 :=
        (hhInv_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))).continuousAt
      have hc2 : ContinuousAt τ_map (hInv 0) := by rw [hhInv0]; exact hτ_cont0
      exact hc2.comp hc1
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousAt_iff.mp hτ_hInv_cont0 ε hε_pos
    set η : ℝ := min δ₃ ε
    have hη_pos : 0 < η := lt_min hδ₃_pos hε_pos
    have hτ_inv_ev : ∀ τ ∈ ball (0 : ℂ) η, τ_map (hInv τ) = τ := by
      intro τ hτ
      have hτ_η : ‖τ‖ < η := by rw [Metric.mem_ball, dist_zero_right] at hτ; exact hτ
      have hτ_ε : τ ∈ ball (0 : ℂ) ε := Metric.ball_subset_ball (min_le_right _ _) hτ
      have hτ_8 : ‖τ‖ < 1 / 8 := lt_of_lt_of_le hτ_η (le_trans (min_le_right _ _) (min_le_right _ _))
      have hhInv_δ : hInv τ ∈ ball (0 : ℂ) δ := by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt (hhInv_bound τ hτ_8)
          (lt_of_lt_of_le hτ_η (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
      have hτ_hInv_ε : τ_map (hInv τ) ∈ ball (0 : ℂ) ε := by
        have h1 := hδ₃ (by rw [dist_zero_right]; exact lt_of_lt_of_le hτ_η (min_le_left _ _))
        simpa [Metric.mem_ball, dist_eq_norm, hhInv0, hτ_zero] using h1
      exact hhInv_inj (τ_map (hInv τ)) hτ_hInv_ε τ hτ_ε (hcomp_id (hInv τ) hhInv_δ)
    have hwp_hInv_diff : DifferentiableOn ℂ (fun τ => wp (hInv τ)) (ball 0 (1 / 8)) := by
      refine hwp_diff.comp hhInv_diff fun τ hτ => ?_
      have hτ8 : ‖τ‖ < 1 / 8 := by simpa [Metric.mem_ball] using hτ
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hhInv_bound τ hτ8]
    have hzeta_hInv_diff : DifferentiableOn ℂ (fun τ => zeta (hInv τ) - zeta 0) (ball 0 (1 / 8)) := by
      refine (hzeta_diff.comp hhInv_diff fun τ hτ => ?_).sub (differentiableOn_const _)
      have hτ8 : ‖τ‖ < 1 / 8 := by simpa [Metric.mem_ball] using hτ
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hhInv_bound τ hτ8]
    have hwp_eqOn := (hwp_hInv_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      ((hu_diff.mono (Metric.ball_subset_ball (by norm_num))).analyticOnNhd isOpen_ball)
      (convex_ball (0 : ℂ) (1 / 8)).isPreconnected (Metric.mem_ball_self (by norm_num)) (by
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos)] with τ hτ
        have hτ_η : ‖τ‖ < η := by rw [Metric.mem_ball, dist_zero_right] at hτ; exact hτ
        have hτ8 : ‖τ‖ < 1 / 8 :=
          lt_of_lt_of_le hτ_η (le_trans (min_le_right _ _) (min_le_right _ _))
        have hh24 : ‖hInv τ‖ < 1 / 24 := by
          have h1 := hhInv_bound τ hτ8
          have h2 : ‖τ‖ < δ := lt_of_lt_of_le hτ_η
            (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
          have h3 : δ ≤ 1 / 24 := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith
        rw [hwp_eq_u (hInv τ) hh24, hτ_inv_ev τ hτ])
    have hzeta_eqOn := (hzeta_hInv_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      ((hg_diff.mono (Metric.ball_subset_ball (by norm_num))).analyticOnNhd isOpen_ball)
      (convex_ball (0 : ℂ) (1 / 8)).isPreconnected (Metric.mem_ball_self (by norm_num)) (by
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos)] with τ hτ
        have hτ_η : ‖τ‖ < η := by rw [Metric.mem_ball, dist_zero_right] at hτ; exact hτ
        have hτ8 : ‖τ‖ < 1 / 8 :=
          lt_of_lt_of_le hτ_η (le_trans (min_le_right _ _) (min_le_right _ _))
        have hh24 : ‖hInv τ‖ < 1 / 24 := by
          have h1 := hhInv_bound τ hτ8
          have h2 : ‖τ‖ < δ := lt_of_lt_of_le hτ_η
            (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
          have h3 : δ ≤ 1 / 24 := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith
        rw [hzeta_eq_g (hInv τ) hh24, hτ_inv_ev τ hτ])
    intro τ hτ
    have hmem : τ ∈ ball (0 : ℂ) (1 / 8) := by simpa [Metric.mem_ball] using hτ
    exact ⟨hwp_eqOn hmem, hzeta_eqOn hmem⟩
  intro K L S c a b₀ e hK1 hL1 hS1 he0
  set z₀ : ℂ := (a : ℂ) + (b₀ : ℂ) * Complex.I
  set X : ℂ := ((1 + 2 * (a : ℂ) - 2 * (b₀ : ℂ) * Complex.I) / 4) * ((Real.pi / ω : ℝ) : ℂ)
  set G : ℂ → ℂ := fun z =>
    ∑ k : Fin K, ∑ l : Fin L,
      (c (k, l) : ℂ) * E₀ z ^ (K - k.1 + (L - l.1)) * E₂ z ^ k.1 * E₁ z ^ l.1
  set F_tau : ℂ → ℂ := fun τ =>
    ∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) * (X + gFn τ) ^ k.1 * uFn τ ^ l.1
  set A : ℕ → ℂ := fun s =>
    ∑ k : Fin K, ∑ l : Fin L, (c (k, l) : ℂ) *
      ∑ j ∈ Finset.range (k.1 + 1), (k.1.choose j : ℂ) * X ^ (k.1 - j) *
        ∑ r ∈ Finset.range (s + 1),
          (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)
  have hG_factor : ∀ (h : ℂ), ‖h‖ ≤ 1 / 4 →
      G (z₀ + h) = E₀ (z₀ + h) ^ (K + L) *
        ∑ k : Fin K, ∑ l : Fin L,
          (c (k, l) : ℂ) * (X + (zeta h - zeta 0)) ^ k.1 * wp h ^ l.1 := by
    intro h hh
    have hper := hperiod a b₀ h hh
    have hE₀_ne : E₀ (z₀ + h) ≠ 0 := by
      intro h0
      have hge : (1 / 10 : ℝ) ≤ ‖E₀ (z₀ + h)‖ := hper.1
      rw [h0, norm_zero] at hge
      linarith
    have hwp_shift : E₁ (z₀ + h) / E₀ (z₀ + h) = wp h := hper.2.1
    have hzeta_shift : E₂ (z₀ + h) / E₀ (z₀ + h) = X + (zeta h - zeta 0) := by
      have h1 : E₂ (z₀ + h) / E₀ (z₀ + h) =
          zeta h + ((2 * (a : ℂ) - 2 * (b₀ : ℂ) * Complex.I) / 4) * ((Real.pi / ω : ℝ) : ℂ) := hper.2.2
      have hzeta0' : zeta 0 = (1 / 4 : ℂ) * ((Real.pi / ω : ℝ) : ℂ) := hzeta0
      dsimp [X]
      rw [h1, hzeta0']
      ring
    dsimp [G]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hk : k.1 ≤ K := k.2.le
    have hl : l.1 ≤ L := l.2.le
    have hexp : K + L = (K - k.1 + (L - l.1)) + k.1 + l.1 := by omega
    have hE1_eq : E₁ (z₀ + h) = E₀ (z₀ + h) * wp h := by
      rw [← hwp_shift, mul_div_cancel₀ _ hE₀_ne]
    have hE2_eq : E₂ (z₀ + h) = E₀ (z₀ + h) * (X + (zeta h - zeta 0)) := by
      rw [← hzeta_shift, mul_div_cancel₀ _ hE₀_ne]
    have hfac : ∀ (c0 e0 x0 w0 : ℂ) (a0 b0 d0 : ℕ),
        c0 * e0 ^ a0 * (e0 * x0) ^ b0 * (e0 * w0) ^ d0 =
          e0 ^ (a0 + b0 + d0) * (c0 * x0 ^ b0 * w0 ^ d0) := fun c0 e0 x0 w0 a0 b0 d0 => by
      rw [mul_pow, mul_pow, pow_add, pow_add]; ring
    change (c (k, l) : ℂ) * E₀ (z₀ + h) ^ (K - k.1 + (L - l.1)) * E₂ (z₀ + h) ^ k.1 * E₁ (z₀ + h) ^ l.1 =
      E₀ (z₀ + h) ^ (K + L) * ((c (k, l) : ℂ) * (X + (zeta h - zeta 0)) ^ k.1 * wp h ^ l.1)
    rw [hE1_eq, hE2_eq, hexp]
    exact hfac (c (k, l) : ℂ) (E₀ (z₀ + h)) (X + (zeta h - zeta 0)) (wp h) (K - k.1 + (L - l.1)) k.1 l.1
  have hF_series : ∀ τ : ℂ, ‖τ‖ < 1 / 7 →
      Summable (fun s : ℕ => ‖A s * τ ^ s‖) ∧ HasSum (fun s : ℕ => A s * τ ^ s) (F_tau τ) :=
    fun τ hτ => combo_hasSum c X τ (hsum_ug τ hτ).1 (hsum_ug τ hτ).2
  constructor
  · intro hA_le
    refine forward_bridge_aux hS1 he0 hE₀_diff hE₀_bd
      (hτ_diff.mono (Metric.ball_subset_ball (by norm_num))) hτ_zero htau_bd hF_series ?_ hA_le
    intro h hh
    rw [hG_factor h (by linarith)]
    congr 1
    dsimp [F_tau]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hwp_eq_u h hh, hzeta_eq_g h hh]
  · intro hG_small
    refine backward_bridge_aux (E₀ := E₀) he0 hhInv_bound (fun h hh => (hperiod a b₀ h hh).1) ?_ hF_series hG_small
    intro τ hτ8
    have hh_le : ‖hInv τ‖ ≤ 1 / 4 := by linarith [hhInv_bound τ hτ8]
    change G (z₀ + hInv τ) = E₀ (z₀ + hInv τ) ^ (K + L) * F_tau τ
    rw [hG_factor (hInv τ) hh_le]
    congr 1
    dsimp [F_tau]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [(hInv_ident τ hτ8).1, (hInv_ident τ hτ8).2]

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.AnalyticInputs

end

section

-- Credit: @bigdegenenergy

namespace OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1

open Real Complex Finset BigOperators Metric

private def wSeq : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | m + 2 =>
      -3 * (∑ i ∈ (Finset.Ico 1 (m + 2)).attach, wSeq i.1 * wSeq (m + 2 - i.1)) -
        2 * (∑ i ∈ (Finset.Ico 1 (m + 2)).attach,
          ∑ j ∈ (Finset.Ico 1 (m + 2 - i.1)).attach, wSeq i.1 * wSeq j.1 * wSeq (m + 2 - i.1 - j.1))
termination_by m => m
decreasing_by
  all_goals simp_wf
  all_goals
    try (have _h1 := (Finset.mem_Ico.mp i.2).1; have _h2 := (Finset.mem_Ico.mp i.2).2; omega)
  all_goals
    try (have _h1 := (Finset.mem_Ico.mp i.2).1; have _h2 := (Finset.mem_Ico.mp i.2).2;
         have _h3 := (Finset.mem_Ico.mp j.2).1; have _h4 := (Finset.mem_Ico.mp j.2).2; omega)

private lemma wSeq_add_two (m : ℕ) :
    wSeq (m + 2) =
      -3 * (∑ i ∈ Finset.Ico 1 (m + 2), wSeq i * wSeq (m + 2 - i)) -
        2 * (∑ i ∈ Finset.Ico 1 (m + 2),
          ∑ j ∈ Finset.Ico 1 (m + 2 - i), wSeq i * wSeq j * wSeq (m + 2 - i - j)) := by
  rw [wSeq]
  have h1 : (∑ i ∈ (Finset.Ico 1 (m + 2)).attach, wSeq i.1 * wSeq (m + 2 - i.1)) =
      ∑ i ∈ Finset.Ico 1 (m + 2), wSeq i * wSeq (m + 2 - i) :=
    Finset.sum_attach (Finset.Ico 1 (m + 2)) (fun i => wSeq i * wSeq (m + 2 - i))
  have h2 : (∑ i ∈ (Finset.Ico 1 (m + 2)).attach,
        ∑ j ∈ (Finset.Ico 1 (m + 2 - i.1)).attach, wSeq i.1 * wSeq j.1 * wSeq (m + 2 - i.1 - j.1)) =
      ∑ i ∈ Finset.Ico 1 (m + 2),
        ∑ j ∈ Finset.Ico 1 (m + 2 - i), wSeq i * wSeq j * wSeq (m + 2 - i - j) := by
    calc (∑ i ∈ (Finset.Ico 1 (m + 2)).attach,
          ∑ j ∈ (Finset.Ico 1 (m + 2 - i.1)).attach, wSeq i.1 * wSeq j.1 * wSeq (m + 2 - i.1 - j.1))
        = ∑ i ∈ (Finset.Ico 1 (m + 2)).attach,
          ∑ j ∈ Finset.Ico 1 (m + 2 - i.1), wSeq i.1 * wSeq j * wSeq (m + 2 - i.1 - j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Finset.sum_attach (Finset.Ico 1 (m + 2 - i.1))
            (fun j => wSeq i.1 * wSeq j * wSeq (m + 2 - i.1 - j))
      _ = ∑ i ∈ Finset.Ico 1 (m + 2),
          ∑ j ∈ Finset.Ico 1 (m + 2 - i), wSeq i * wSeq j * wSeq (m + 2 - i - j) :=
          Finset.sum_attach (Finset.Ico 1 (m + 2))
            (fun i => ∑ j ∈ Finset.Ico 1 (m + 2 - i), wSeq i * wSeq j * wSeq (m + 2 - i - j))
  rw [h1, h2]

private lemma wSeq_zero : wSeq 0 = 0 := by simp [wSeq]

private lemma wSeq_one : wSeq 1 = 1 := by simp [wSeq]

private lemma wSeq_two : wSeq 2 = -3 := by
  rw [wSeq_add_two 0]
  simp [wSeq_one]

private def bSeq (n : ℕ) : ℤ :=
  -((n + 1 : ℤ) * (wSeq (n + 1) + ∑ i ∈ Finset.Ico 1 (n + 1), wSeq i * wSeq (n + 1 - i)))

private lemma bSeq_zero : bSeq 0 = -1 := by
  simp [bSeq, wSeq_one]

private lemma bSeq_one : bSeq 1 = 4 := by
  simp [bSeq, wSeq_one, wSeq_two]

private noncomputable def vPS : PowerSeries ℚ :=
  PowerSeries.mk (fun m => (wSeq m : ℚ))

private noncomputable def uPS : PowerSeries ℚ :=
  1 + 2 * vPS

private noncomputable def bPS : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (bSeq n : ℚ))

private noncomputable abbrev D : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ) :=
  PowerSeries.derivative ℚ

private lemma D_mul (f g : PowerSeries ℚ) : D (f * g) = f * D g + g * D f := by
  simpa [smul_eq_mul] using D.leibniz f g

private lemma D_int (c : ℤ) : D (c : PowerSeries ℚ) = 0 := by
  rw [show (c : PowerSeries ℚ) = PowerSeries.C (c : ℚ) by simp]
  exact PowerSeries.derivative_C

private lemma D_nat (n : ℕ) : D (n : PowerSeries ℚ) = 0 := by
  rw [show (n : PowerSeries ℚ) = PowerSeries.C (n : ℚ) by simp]
  exact PowerSeries.derivative_C

private lemma D_ofNat (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n : PowerSeries ℚ) = 0 := by
  rw [show (OfNat.ofNat n : PowerSeries ℚ) = PowerSeries.C (OfNat.ofNat n : ℚ) from
    (map_ofNat (PowerSeries.C (R := ℚ)) n).symm]
  exact PowerSeries.derivative_C

private lemma D_one : D (1 : PowerSeries ℚ) = 0 := PowerSeries.derivative_one

private lemma D_neg_two : D (-2 : PowerSeries ℚ) = 0 := by
  rw [map_neg, D_ofNat 2, neg_zero]

private lemma coeff_qmul (m : ℕ) (c : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.coeff m (PowerSeries.C c * f) = c * PowerSeries.coeff m f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [PowerSeries.coeff_C, hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h

private lemma coeff_nat_mul (m : ℕ) (n : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.coeff m ((n : PowerSeries ℚ) * f) = (n : ℚ) * PowerSeries.coeff m f := by
  rw [show (n : PowerSeries ℚ) = PowerSeries.C (n : ℚ) by simp, coeff_qmul]

private lemma coeff_int_mul (m : ℕ) (n : ℤ) (f : PowerSeries ℚ) :
    PowerSeries.coeff m ((n : PowerSeries ℚ) * f) = (n : ℚ) * PowerSeries.coeff m f := by
  rw [show (n : PowerSeries ℚ) = PowerSeries.C (n : ℚ) by simp, coeff_qmul]

private lemma ps_four_ne_zero : (4 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  simp only [map_ofNat, map_zero] at this
  norm_num at this

private lemma ps_two_ne_zero : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  simp only [map_ofNat, map_zero] at this
  norm_num at this

private lemma coeff_vPS (m : ℕ) : PowerSeries.coeff m vPS = (wSeq m : ℚ) :=
  PowerSeries.coeff_mk m _

private lemma coeff_bPS (n : ℕ) : PowerSeries.coeff n bPS = (bSeq n : ℚ) :=
  PowerSeries.coeff_mk n _

private lemma coeff_vPS_sq (m : ℕ) :
    PowerSeries.coeff m (vPS ^ 2) =
      ∑ i ∈ Finset.Ico 1 m, (wSeq i : ℚ) * (wSeq (m - i) : ℚ) := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  simp_rw [coeff_vPS]
  symm
  refine Finset.sum_subset (s₁ := Finset.Ico 1 m) (s₂ := Finset.range (m + 1))
    (fun i hi => Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hi).2; omega))
    fun i hi hnot => ?_
  have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcase : i = 0 ∨ i = m := by
    by_contra h
    push Not at h
    exact hnot (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  rcases hcase with rfl | rfl
  · simp [wSeq_zero]
  · simp [wSeq_zero]

private lemma coeff_vPS_cube (m : ℕ) :
    PowerSeries.coeff m (vPS ^ 3) =
      ∑ i ∈ Finset.Ico 1 m, ∑ j ∈ Finset.Ico 1 (m - i),
        (wSeq i : ℚ) * (wSeq j : ℚ) * (wSeq (m - i - j) : ℚ) := by
  rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∑ i ∈ Finset.range (m + 1), PowerSeries.coeff i vPS * PowerSeries.coeff (m - i) (vPS ^ 2) =
      ∑ i ∈ Finset.Ico 1 m, PowerSeries.coeff i vPS * PowerSeries.coeff (m - i) (vPS ^ 2) := by
    symm
    refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (by
      have := (Finset.mem_Ico.mp hi).2; omega)) fun i hi hnot => ?_
    have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcase : i = 0 ∨ i = m := by
      by_contra h; push Not at h
      exact hnot (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rcases hcase with rfl | rfl
    · simp [coeff_vPS, wSeq_zero]
    · simp [coeff_vPS_sq]
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_vPS, coeff_vPS_sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma vPS_cubic_eq : vPS + 3 * vPS ^ 2 + 2 * vPS ^ 3 = PowerSeries.X := by
  ext m
  simp only [map_add, PowerSeries.coeff_X]
  have h3 : PowerSeries.coeff m (3 * vPS ^ 2) = 3 * PowerSeries.coeff m (vPS ^ 2) := by
    simpa using coeff_nat_mul m 3 (vPS ^ 2)
  have h2 : PowerSeries.coeff m (2 * vPS ^ 3) = 2 * PowerSeries.coeff m (vPS ^ 3) := by
    simpa using coeff_nat_mul m 2 (vPS ^ 3)
  rw [h3, h2, coeff_vPS, coeff_vPS_sq, coeff_vPS_cube]
  match m with
  | 0 => simp [wSeq_zero]
  | 1 => simp [wSeq_one]
  | m + 2 =>
    have hne : m + 2 ≠ 1 := by omega
    rw [if_neg hne, wSeq_add_two m]
    push_cast
    ring

private lemma uPS_cubic_eq : uPS ^ 3 - uPS = 4 * PowerSeries.X := by
  have h1 : uPS ^ 3 - uPS = 4 * (vPS + 3 * vPS ^ 2 + 2 * vPS ^ 3) := by
    dsimp [uPS]; ring
  rw [h1, vPS_cubic_eq]

private lemma bPS_eq_neg_deriv : bPS = -D (vPS + vPS ^ 2) := by
  ext n
  rw [coeff_bPS, map_neg, PowerSeries.coeff_derivative, map_add, coeff_vPS, coeff_vPS_sq]
  dsimp [bSeq]
  push_cast
  ring

private lemma uPS_deriv_rel : (3 * uPS ^ 2 - 1) * D uPS = 4 := by
  have hd := congrArg D uPS_cubic_eq
  rw [map_sub, PowerSeries.derivative_pow, D_mul, D_ofNat 4, mul_zero, add_zero,
    PowerSeries.derivative_X, mul_one] at hd
  linear_combination hd

private lemma uPS_deriv2_rel :
    (3 * uPS ^ 2 - 1) ^ 3 * D (D uPS) = -96 * uPS := by
  have hd := congrArg D uPS_deriv_rel
  rw [D_mul, map_sub, D_mul, D_ofNat 3, mul_zero, add_zero,
    PowerSeries.derivative_pow, D_one, sub_zero, D_ofNat 4] at hd
  have hmul : (3 * uPS ^ 2 - 1) ^ 2 *
      ((3 * uPS ^ 2 - 1) * D (D uPS) +
        D uPS * (3 * (2 * uPS * D uPS))) = 0 := by
    have h0 := congrArg (fun x => (3 * uPS ^ 2 - 1) ^ 2 * x) hd
    rw [mul_zero] at h0
    change (3 * uPS ^ 2 - 1) ^ 2 *
      ((3 * uPS ^ 2 - 1) * D (D uPS) +
        D uPS * (3 * (2 * uPS ^ 1 * D uPS))) = 0 at h0
    rwa [pow_one] at h0
  have hA : (3 * uPS ^ 2 - 1) ^ 3 * D (D uPS) +
      6 * uPS * ((3 * uPS ^ 2 - 1) * D uPS) ^ 2 = 0 := by
    rw [← hmul]; generalize D (D uPS) = u2; generalize D uPS = u1; generalize uPS = u; ring
  rw [uPS_deriv_rel] at hA
  linear_combination hA

private lemma uPS_three_sq_sub_one_ne_zero : (3 * uPS ^ 2 - 1 : PowerSeries ℚ) ≠ 0 := by
  intro h0
  have hc := congrArg PowerSeries.constantCoeff h0
  have hv0 : PowerSeries.constantCoeff vPS = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_vPS, wSeq_zero]; simp
  simp only [uPS, map_sub, map_mul, map_pow, map_add, map_one, map_ofNat, map_zero, hv0] at hc
  norm_num at hc

private lemma uPS_ode :
    (1 - 108 * PowerSeries.X ^ 2) * D (D uPS) -
      108 * PowerSeries.X * D uPS + 12 * uPS = 0 := by
  have hne : (4 * (3 * uPS ^ 2 - 1) ^ 3 : PowerSeries ℚ) ≠ 0 :=
    mul_ne_zero ps_four_ne_zero (pow_ne_zero 3 uPS_three_sq_sub_one_ne_zero)
  apply mul_left_cancel₀ hne
  rw [mul_zero]
  have hX : 4 * PowerSeries.X = uPS ^ 3 - uPS := uPS_cubic_eq.symm
  have h1 := uPS_deriv_rel
  have h2 := uPS_deriv2_rel
  linear_combination
    (4 - 27 * (4 * PowerSeries.X) ^ 2) * h2 -
    108 * (4 * PowerSeries.X) * (3 * uPS ^ 2 - 1) ^ 2 * h1 +
    (27 * 96 * uPS * (4 * PowerSeries.X + (uPS ^ 3 - uPS)) -
      432 * (3 * uPS ^ 2 - 1) ^ 2) * hX

private lemma wSeq_recurrence (k : ℕ) (hk : 1 ≤ k) :
    ((k + 2 : ℤ) * (k + 1 : ℤ)) * wSeq (k + 2) =
      12 * (3 * (k : ℤ) - 1) * (3 * (k : ℤ) + 1) * wSeq k := by
  have hq : ((k + 2 : ℚ) * (k + 1 : ℚ)) * (wSeq (k + 2) : ℚ) =
      12 * (3 * (k : ℚ) - 1) * (3 * (k : ℚ) + 1) * (wSeq k : ℚ) := by
    have hc := congrArg (PowerSeries.coeff k) uPS_ode
    rw [map_zero, map_add, map_sub, sub_mul, one_mul, map_sub] at hc
    have hcoeff_u : ∀ m, 1 ≤ m → PowerSeries.coeff m uPS = 2 * (wSeq m : ℚ) := by
      intro m hm
      dsimp [uPS]
      rw [map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add]
      have h2 : PowerSeries.coeff m (2 * vPS) = 2 * PowerSeries.coeff m vPS := by
        simpa using coeff_nat_mul m 2 vPS
      rw [h2, coeff_vPS]
    have hcoeff_u' : ∀ m, PowerSeries.coeff m (D uPS) =
        2 * ((m + 1 : ℕ) : ℚ) * (wSeq (m + 1) : ℚ) := by
      intro m
      rw [PowerSeries.coeff_derivative, hcoeff_u (m + 1) (by omega)]
      push_cast; ring
    have hcoeff_u'' : ∀ m, PowerSeries.coeff m (D (D uPS)) =
        2 * ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (wSeq (m + 2) : ℚ) := by
      intro m
      rw [PowerSeries.coeff_derivative, hcoeff_u' (m + 1)]
      push_cast; ring
    have h12 : PowerSeries.coeff k (12 * uPS) = 12 * PowerSeries.coeff k uPS := by
      simpa using coeff_nat_mul k 12 uPS
    have h108x : PowerSeries.coeff k (108 * PowerSeries.X * D uPS) =
        108 * PowerSeries.coeff (k - 1) (D uPS) := by
      rw [mul_assoc]
      have hs : PowerSeries.coeff k (108 * (PowerSeries.X * D uPS)) =
          108 * PowerSeries.coeff k (PowerSeries.X * D uPS) := by
        simpa using coeff_nat_mul k 108 _
      rw [hs]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [PowerSeries.coeff_succ_X_mul]
      simp
    have h108x2 : PowerSeries.coeff k (108 * PowerSeries.X ^ 2 * D (D uPS)) =
        if 2 ≤ k then 108 * PowerSeries.coeff (k - 2) (D (D uPS)) else 0 := by
      rw [mul_assoc]
      have hs : PowerSeries.coeff k (108 * (PowerSeries.X ^ 2 * D (D uPS))) =
          108 * PowerSeries.coeff k (PowerSeries.X ^ 2 * D (D uPS)) := by
        simpa using coeff_nat_mul k 108 _
      rw [hs, PowerSeries.coeff_X_pow_mul']
      split_ifs <;> ring
    rw [h12, h108x, h108x2, hcoeff_u k hk, hcoeff_u'' k] at hc
    by_cases hk2 : 2 ≤ k
    · rw [if_pos hk2, hcoeff_u' (k - 1), hcoeff_u'' (k - 2)] at hc
      have hk1 : k - 1 + 1 = k := by omega
      have hk2a : k - 2 + 2 = k := by omega
      have hk2b : k - 2 + 1 = k - 1 := by omega
      rw [hk1, hk2a, hk2b] at hc
      have hcast1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub hk
      rw [hcast1] at hc
      push_cast at hc
      linarith
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      rw [if_neg (by omega), hcoeff_u' 0] at hc
      norm_num at hc ⊢
      linarith
  exact_mod_cast hq

private lemma wSeq_bound : ∀ m : ℕ, 1 ≤ m → |(wSeq m : ℝ)| ≤ (12 : ℝ) ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    match m with
    | 0 => omega
    | 1 => rw [wSeq_one]; norm_num
    | 2 => rw [wSeq_two]; norm_num
    | k + 3 =>
      have hk : 1 ≤ k + 1 := by omega
      have hrec := wSeq_recurrence (k + 1) hk
      have hrec_r : (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * (wSeq (k + 3) : ℝ) =
          12 * (3 * ((k + 1 : ℕ) : ℝ) - 1) * (3 * ((k + 1 : ℕ) : ℝ) + 1) * (wSeq (k + 1) : ℝ) := by
        have h1 : (((k + 1 + 2 : ℤ) * (k + 1 + 1 : ℤ)) * wSeq (k + 1 + 2) : ℝ) =
            (12 * (3 * ((k + 1 : ℕ) : ℤ) - 1) * (3 * ((k + 1 : ℕ) : ℤ) + 1) * wSeq (k + 1) : ℝ) := by
          exact_mod_cast hrec
        push_cast at h1 ⊢
        linarith
      have habs := congrArg abs hrec_r
      have hpos1 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) ≤ 12 * (3 * ((k + 1 : ℕ) : ℝ) - 1) * (3 * ((k + 1 : ℕ) : ℝ) + 1) := by
        push_cast; nlinarith
      rw [abs_mul, abs_of_pos hpos1, abs_mul, abs_of_nonneg hpos2] at habs
      have hcoef : 12 * (3 * ((k + 1 : ℕ) : ℝ) - 1) * (3 * ((k + 1 : ℕ) : ℝ) + 1) ≤
          144 * (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
        push_cast; nlinarith
      have hih := ih (k + 1) (by omega) hk
      have h1 : (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * |(wSeq (k + 3) : ℝ)| ≤
          144 * (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * (12 : ℝ) ^ (k + 1) := by
        rw [habs]
        exact mul_le_mul hcoef hih (abs_nonneg _) (by positivity)
      have h2 : (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * |(wSeq (k + 3) : ℝ)| ≤
          (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * (12 : ℝ) ^ (k + 3) := by
        calc (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * |(wSeq (k + 3) : ℝ)|
            ≤ 144 * (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * (12 : ℝ) ^ (k + 1) := h1
          _ = (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * ((12 : ℝ) ^ (k + 1) * 12 * 12) := by ring
          _ = (((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) * (12 : ℝ) ^ (k + 3) := by
              rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; ring
      exact le_of_mul_le_mul_left h2 hpos1

private lemma bPS_alg_rel : (3 * uPS ^ 2 - 1) * bPS = -2 * uPS := by
  have h1 : uPS ^ 2 = 1 + 4 * (vPS + vPS ^ 2) := by dsimp [uPS]; ring
  have hd := congrArg D h1
  rw [PowerSeries.derivative_pow, map_add, D_one, zero_add, D_mul, D_ofNat 4,
    mul_zero, add_zero] at hd
  have h2b : 2 * bPS = -uPS * D uPS := by
    rw [bPS_eq_neg_deriv]
    have hd' : 2 * uPS * D uPS = 4 * D (vPS + vPS ^ 2) := by
      change 2 * uPS ^ 1 * D uPS = 4 * D (vPS + vPS ^ 2) at hd
      rwa [pow_one] at hd
    have h4 : 2 * (2 * -D (vPS + vPS ^ 2)) = 2 * (-uPS * D uPS) := by
      linear_combination hd'
    exact mul_left_cancel₀ ps_two_ne_zero h4
  have h3 : 2 * ((3 * uPS ^ 2 - 1) * bPS) = 2 * (-2 * uPS) := by
    calc 2 * ((3 * uPS ^ 2 - 1) * bPS)
        = (3 * uPS ^ 2 - 1) * (2 * bPS) := by ring
      _ = (3 * uPS ^ 2 - 1) * (-uPS * D uPS) := by rw [h2b]
      _ = -uPS * ((3 * uPS ^ 2 - 1) * D uPS) := by ring
      _ = -uPS * 4 := by rw [uPS_deriv_rel]
      _ = 2 * (-2 * uPS) := by ring
  exact mul_left_cancel₀ ps_two_ne_zero h3

private lemma bPS_deriv1_rel :
    (3 * uPS ^ 2 - 1) ^ 3 * D bPS = 8 * (3 * uPS ^ 2 + 1) := by
  have hd := congrArg D bPS_alg_rel
  rw [D_mul, map_sub, D_mul, D_ofNat 3, mul_zero, add_zero,
    PowerSeries.derivative_pow, D_one, sub_zero, D_mul, D_neg_two, mul_zero, add_zero] at hd
  linear_combination
    (3 * uPS ^ 2 - 1) ^ 2 * hd -
    6 * uPS * (3 * uPS ^ 2 - 1) * D uPS * bPS_alg_rel +
    (12 * uPS ^ 2 - 2 * (3 * uPS ^ 2 - 1)) * uPS_deriv_rel

private lemma bPS_deriv2_rel :
    (3 * uPS ^ 2 - 1) ^ 5 * D (D bPS) =
      -384 * uPS * (3 * uPS ^ 2 + 2) := by
  have hd := congrArg D bPS_deriv1_rel
  rw [D_mul, PowerSeries.derivative_pow, map_sub, D_mul,
    D_ofNat 3, mul_zero, add_zero, PowerSeries.derivative_pow, D_one, sub_zero,
    D_mul, D_ofNat 8, mul_zero, add_zero, map_add, D_mul,
    D_ofNat 3, mul_zero, add_zero, PowerSeries.derivative_pow, D_one, add_zero] at hd
  linear_combination
    (3 * uPS ^ 2 - 1) ^ 2 * hd -
    18 * uPS * (3 * uPS ^ 2 - 1) * D uPS * bPS_deriv1_rel +
    (48 * uPS * (3 * uPS ^ 2 - 1) - 18 * uPS * 8 * (3 * uPS ^ 2 + 1)) * uPS_deriv_rel

private lemma bPS_ode :
    (1 - 108 * PowerSeries.X ^ 2) * D (D bPS) -
      324 * PowerSeries.X * D bPS - 60 * bPS = 0 := by
  have hne : (4 * (3 * uPS ^ 2 - 1) ^ 5 : PowerSeries ℚ) ≠ 0 :=
    mul_ne_zero ps_four_ne_zero (pow_ne_zero 5 uPS_three_sq_sub_one_ne_zero)
  apply mul_left_cancel₀ hne
  rw [mul_zero]
  have hX : 4 * PowerSeries.X = uPS ^ 3 - uPS := uPS_cubic_eq.symm
  have h0 := bPS_alg_rel
  have h1 := bPS_deriv1_rel
  have h2 := bPS_deriv2_rel
  linear_combination
    (4 - 27 * (4 * PowerSeries.X) ^ 2) * h2 -
    324 * (4 * PowerSeries.X) * (3 * uPS ^ 2 - 1) ^ 2 * h1 -
    240 * (3 * uPS ^ 2 - 1) ^ 4 * h0 +
    (27 * 384 * uPS * (3 * uPS ^ 2 + 2) * (4 * PowerSeries.X + (uPS ^ 3 - uPS)) -
      324 * 8 * (3 * uPS ^ 2 + 1) * (3 * uPS ^ 2 - 1) ^ 2) * hX

private lemma bSeq_recurrence (k : ℕ) :
    ((k + 2 : ℤ) * (k + 1 : ℤ)) * bSeq (k + 2) =
      12 * (3 * (k : ℤ) + 1) * (3 * (k : ℤ) + 5) * bSeq k := by
  have hq : ((k + 2 : ℚ) * (k + 1 : ℚ)) * (bSeq (k + 2) : ℚ) =
      12 * (3 * (k : ℚ) + 1) * (3 * (k : ℚ) + 5) * (bSeq k : ℚ) := by
    have hc := congrArg (PowerSeries.coeff k) bPS_ode
    rw [map_zero, map_sub, map_sub, sub_mul, one_mul, map_sub] at hc
    have hcoeff_b' : ∀ m, PowerSeries.coeff m (D bPS) =
        ((m + 1 : ℕ) : ℚ) * (bSeq (m + 1) : ℚ) := by
      intro m
      rw [PowerSeries.coeff_derivative, coeff_bPS]
      push_cast; ring
    have hcoeff_b'' : ∀ m, PowerSeries.coeff m (D (D bPS)) =
        ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * (bSeq (m + 2) : ℚ) := by
      intro m
      rw [PowerSeries.coeff_derivative, hcoeff_b' (m + 1)]
      push_cast; ring
    have h60 : PowerSeries.coeff k (60 * bPS) = 60 * PowerSeries.coeff k bPS := by
      simpa using coeff_nat_mul k 60 bPS
    have h324x : PowerSeries.coeff k (324 * PowerSeries.X * D bPS) =
        if 1 ≤ k then 324 * PowerSeries.coeff (k - 1) (D bPS) else 0 := by
      rw [mul_assoc]
      have hs : PowerSeries.coeff k (324 * (PowerSeries.X * D bPS)) =
          324 * PowerSeries.coeff k (PowerSeries.X * D bPS) := by
        simpa using coeff_nat_mul k 324 _
      rw [hs]
      match k with
      | 0 => simp [PowerSeries.coeff_zero_X_mul]
      | j + 1 => simp [PowerSeries.coeff_succ_X_mul]
    have h108x2 : PowerSeries.coeff k (108 * PowerSeries.X ^ 2 * D (D bPS)) =
        if 2 ≤ k then 108 * PowerSeries.coeff (k - 2) (D (D bPS)) else 0 := by
      rw [mul_assoc]
      have hs : PowerSeries.coeff k (108 * (PowerSeries.X ^ 2 * D (D bPS))) =
          108 * PowerSeries.coeff k (PowerSeries.X ^ 2 * D (D bPS)) := by
        simpa using coeff_nat_mul k 108 _
      rw [hs, PowerSeries.coeff_X_pow_mul']
      split_ifs <;> ring
    rw [h60, h324x, h108x2, coeff_bPS, hcoeff_b'' k] at hc
    match k with
    | 0 =>
      rw [if_neg (by omega)] at hc
      norm_num at hc ⊢; linarith
    | 1 =>
      rw [if_neg (by omega), if_pos (by omega), Nat.sub_self, hcoeff_b' 0] at hc
      norm_num at hc ⊢; linarith
    | j + 2 =>
      simp only [show 1 ≤ j + 2 by omega, show 2 ≤ j + 2 by omega, ↓reduceIte,
        Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega,
        hcoeff_b' (j + 1), hcoeff_b'' j] at hc
      push_cast at hc ⊢
      linarith
  exact_mod_cast hq

private lemma bSeq_bound : ∀ n : ℕ, |(bSeq n : ℝ)| ≤ (12 : ℝ) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [bSeq_zero]; norm_num
    | 1 => rw [bSeq_one]; norm_num
    | k + 2 =>
      have hrec := bSeq_recurrence k
      have hrec_r : (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (bSeq (k + 2) : ℝ) =
          12 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 5) * (bSeq k : ℝ) := by
        have h1 : (((k + 2 : ℤ) * (k + 1 : ℤ)) * bSeq (k + 2) : ℝ) =
            (12 * (3 * (k : ℤ) + 1) * (3 * (k : ℤ) + 5) * bSeq k : ℝ) := by
          exact_mod_cast hrec
        push_cast at h1 ⊢
        linarith
      have habs := congrArg abs hrec_r
      have hpos1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) ≤ 12 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 5) := by positivity
      rw [abs_mul, abs_of_pos hpos1, abs_mul, abs_of_nonneg hpos2] at habs
      have hcoef : 12 * (3 * (k : ℝ) + 1) * (3 * (k : ℝ) + 5) ≤
          144 * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        push_cast; nlinarith
      have hih := ih k (by omega)
      have h1 : (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * |(bSeq (k + 2) : ℝ)| ≤
          144 * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (12 : ℝ) ^ k := by
        rw [habs]
        exact mul_le_mul hcoef hih (abs_nonneg _) (by positivity)
      have h2 : (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * |(bSeq (k + 2) : ℝ)| ≤
          (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (12 : ℝ) ^ (k + 2) := by
        calc (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * |(bSeq (k + 2) : ℝ)|
            ≤ 144 * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (12 : ℝ) ^ k := h1
          _ = (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * ((12 : ℝ) ^ k * 12 * 12) := by ring
          _ = (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (12 : ℝ) ^ (k + 2) := by
              rw [pow_succ, pow_succ]
      exact le_of_mul_le_mul_left h2 hpos1

private lemma tsum_even_eq {f : ℕ → ℂ} (hodd : ∀ s : ℕ, s % 2 = 1 → f s = 0)
    (hs : Summable f) :
    (∑' s : ℕ, f s) = ∑' m : ℕ, f (2 * m) := by
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by dsimp at h; omega
  have hzero : ∀ s ∉ Set.range (fun m : ℕ => 2 * m), f s = 0 := by
    intro s hs_not
    by_cases he : s % 2 = 0
    · exfalso; exact hs_not ⟨s / 2, by dsimp; omega⟩
    · exact hodd s (by omega)
  exact ((hinj.hasSum_iff hzero).mpr hs.hasSum).tsum_eq.symm

private lemma tsum_odd_eq {f : ℕ → ℂ} (heven : ∀ s : ℕ, s % 2 = 0 → f s = 0)
    (hs : Summable f) :
    (∑' s : ℕ, f s) = ∑' n : ℕ, f (2 * n + 1) := by
  have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by dsimp at h; omega
  have hzero : ∀ s ∉ Set.range (fun n : ℕ => 2 * n + 1), f s = 0 := by
    intro s hs_not
    by_cases ho : s % 2 = 1
    · exfalso; exact hs_not ⟨s / 2, by dsimp; omega⟩
    · exact heven s (by omega)
  exact ((hinj.hasSum_iff hzero).mpr hs.hasSum).tsum_eq.symm

private lemma h1_summable (τ : ℂ) (hτ : ‖τ‖ < 1 / 7) :
    Summable (fun s : ℕ => ‖(((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ s‖) ∧
    Summable (fun s : ℕ => ‖(((if s % 2 = 1 then (bSeq (s / 2) : ℚ) / (s : ℚ) else 0) : ℚ) : ℂ) * τ ^ s‖) := by
    have hq_lt : 12 * ‖τ‖ ^ 2 < 1 := by
      have hsq : ‖τ‖ ^ 2 < (1 / 7 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hτ (norm_nonneg τ) (by norm_num)
      linarith
    have hgeom : Summable (fun m : ℕ => (12 * ‖τ‖ ^ 2) ^ m) :=
      summable_geometric_of_lt_one (by positivity) hq_lt
    have hu_even_sum : Summable (fun m : ℕ => ‖(((if 2 * m = 0 then (1 : ℚ) else
        if (2 * m) % 2 = 0 then 2 * (wSeq (2 * m / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ (2 * m)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (hgeom.mul_left 2)
      by_cases hm0 : m = 0
      · subst hm0; norm_num
      · have hm1 : 1 ≤ m := by omega
        have h2m : 2 * m ≠ 0 := by omega
        simp only [h2m, ↓reduceIte, Nat.mul_mod_right, Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]
        push_cast
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_intCast, norm_pow, pow_mul]
        have hw := wSeq_bound m hm1
        calc 2 * |(wSeq m : ℝ)| * (‖τ‖ ^ 2) ^ m
            ≤ 2 * (12 : ℝ) ^ m * (‖τ‖ ^ 2) ^ m := by
              gcongr
          _ = 2 * ((12 : ℝ) ^ m * (‖τ‖ ^ 2) ^ m) := by ring
          _ = 2 * (12 * ‖τ‖ ^ 2) ^ m := by rw [mul_pow]
    have hg_odd_sum : Summable (fun n : ℕ => ‖(((if (2 * n + 1) % 2 = 1 then
        (bSeq ((2 * n + 1) / 2) : ℚ) / ((2 * n + 1 : ℕ) : ℚ) else 0) : ℚ) : ℂ) * τ ^ (2 * n + 1)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hgeom.mul_left ‖τ‖)
      have hmod : (2 * n + 1) % 2 = 1 := by omega
      have hdiv : (2 * n + 1) / 2 = n := by omega
      simp only [hmod, ↓reduceIte, hdiv]
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, norm_mul, norm_div, Complex.norm_intCast,
        Complex.norm_natCast, norm_pow, pow_succ, pow_mul]
      have hden : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
      have hdiv_le : |(bSeq n : ℝ)| / ((2 * n + 1 : ℕ) : ℝ) ≤ |(bSeq n : ℝ)| :=
        div_le_self (abs_nonneg _) hden
      calc |(bSeq n : ℝ)| / ((2 * n + 1 : ℕ) : ℝ) * ((‖τ‖ ^ 2) ^ n * ‖τ‖)
          ≤ (12 : ℝ) ^ n * ((‖τ‖ ^ 2) ^ n * ‖τ‖) := by
            exact mul_le_mul_of_nonneg_right (le_trans hdiv_le (bSeq_bound n)) (by positivity)
        _ = ‖τ‖ * ((12 : ℝ) ^ n * (‖τ‖ ^ 2) ^ n) := by ring
        _ = ‖τ‖ * (12 * ‖τ‖ ^ 2) ^ n := by rw [mul_pow]
    constructor
    · have hsub : ∀ s : ℕ, s % 2 = 1 →
          ‖(((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ s‖ = 0 := by
        intro s hs
        have hs0 : s ≠ 0 := by omega
        have hne : s % 2 ≠ 0 := by omega
        simp [hs0, hne]
      have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by dsimp at h; omega
      exact (hinj.summable_iff (fun s hs => by
          by_cases he : s % 2 = 0
          · exfalso; exact hs ⟨s / 2, by dsimp; omega⟩
          · exact hsub s (by omega))).mp hu_even_sum
    · have hsub : ∀ s : ℕ, s % 2 = 0 →
          ‖(((if s % 2 = 1 then (bSeq (s / 2) : ℚ) / (s : ℚ) else 0) : ℚ) : ℂ) * τ ^ s‖ = 0 := by
        intro s hs
        have hne : s % 2 ≠ 1 := by omega
        simp [hne]
      have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by dsimp at h; omega
      exact (hinj.summable_iff (fun s hs => by
          by_cases ho : s % 2 = 1
          · exfalso; exact hs ⟨s / 2, by dsimp; omega⟩
          · exact hsub s (by omega))).mp hg_odd_sum

private lemma h1_ode_deriv (τ : ℂ) (hτ : ‖τ‖ < 1 / 7) :
    let uFn : ℂ → ℂ := fun z =>
      ∑' s : ℕ, (((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * z ^ s
    let gFn : ℂ → ℂ := fun z =>
      ∑' s : ℕ, (((if s % 2 = 1 then (bSeq (s / 2) : ℚ) / (s : ℚ) else 0) : ℚ) : ℂ) * z ^ s
    uFn τ ^ 3 - uFn τ = 4 * τ ^ 2 ∧
    3 * uFn τ ^ 2 - 1 ≠ 0 ∧
    HasDerivAt gFn (-(2 * uFn τ) / (3 * uFn τ ^ 2 - 1)) τ := by
    dsimp only
    have hq_lt : 12 * ‖τ‖ ^ 2 < 1 := by
      have hsq : ‖τ‖ ^ 2 < (1 / 7 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hτ (norm_nonneg τ) (by norm_num)
      linarith
    have hgeom : Summable (fun m : ℕ => (12 * ‖τ‖ ^ 2) ^ m) :=
      summable_geometric_of_lt_one (by positivity) hq_lt
    -- Evaluate v(τ^2) = ∑' m, wSeq m * (τ^2)^m
    have hv_norm : Summable (fun m : ℕ => ‖(wSeq m : ℂ) * (τ ^ 2) ^ m‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
      by_cases hm0 : m = 0
      · subst hm0; simp [wSeq_zero]
      · rw [norm_mul, Complex.norm_intCast, norm_pow, norm_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right (wSeq_bound m (by omega)) (by positivity)
    set vVal : ℂ := ∑' m : ℕ, (wSeq m : ℂ) * (τ ^ 2) ^ m
    have hu_eq_1add2v :
        (∑' s : ℕ, (((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ s) =
          1 + 2 * vVal := by
      have hu_sum : Summable (fun s : ℕ =>
          (((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ s) :=
        (h1_summable τ hτ).1.of_norm
      rw [tsum_even_eq (fun s hs => by simp [show s ≠ 0 by omega, show s % 2 ≠ 0 by omega]) hu_sum]
      have hsplit : (fun m : ℕ =>
          (((if 2 * m = 0 then (1 : ℚ) else if (2 * m) % 2 = 0 then 2 * (wSeq (2 * m / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ (2 * m)) =
          (fun m : ℕ => (if m = 0 then (1 : ℂ) else 0) + 2 * ((wSeq m : ℂ) * (τ ^ 2) ^ m)) := by
        ext m
        by_cases hm0 : m = 0
        · subst hm0; simp [wSeq_zero]
        · have h2m : 2 * m ≠ 0 := by omega
          simp only [h2m, ↓reduceIte, Nat.mul_mod_right, Nat.mul_div_cancel_left m (by norm_num : 0 < 2),
            hm0, zero_add]
          push_cast; rw [pow_mul]; ring
      rw [hsplit, Summable.tsum_add
        (summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [show m ≠ 0 by simpa using hm])
        (hv_norm.of_norm.mul_left 2), tsum_ite_eq, tsum_mul_left]
    -- Cauchy products for vVal^2 and vVal^3
    have hv2_term : ∀ m : ℕ,
        (∑ i ∈ Finset.range (m + 1),
          ((wSeq i : ℂ) * (τ ^ 2) ^ i) * ((wSeq (m - i) : ℂ) * (τ ^ 2) ^ (m - i))) =
        ((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ m := by
      intro m
      rw [coeff_vPS_sq]
      have hsub : ∑ i ∈ Finset.range (m + 1),
          ((wSeq i : ℂ) * (τ ^ 2) ^ i) * ((wSeq (m - i) : ℂ) * (τ ^ 2) ^ (m - i)) =
          ∑ i ∈ Finset.Ico 1 m,
          ((wSeq i : ℂ) * (τ ^ 2) ^ i) * ((wSeq (m - i) : ℂ) * (τ ^ 2) ^ (m - i)) := by
        symm
        refine Finset.sum_subset (fun i hi => Finset.mem_range.mpr (by
          have := (Finset.mem_Ico.mp hi).2; omega)) fun i hi hnot => ?_
        have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hcase : i = 0 ∨ i = m := by
          by_contra h; push Not at h
          exact hnot (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        rcases hcase with rfl | rfl <;> simp [wSeq_zero]
      rw [hsub, Rat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hile : i ≤ m := (Finset.mem_Ico.mp hi).2.le
      have hpow : (τ ^ 2) ^ i * (τ ^ 2) ^ (m - i) = (τ ^ 2) ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hile]
      push_cast
      calc (wSeq i : ℂ) * (τ ^ 2) ^ i * ((wSeq (m - i) : ℂ) * (τ ^ 2) ^ (m - i))
          = (wSeq i : ℂ) * (wSeq (m - i) : ℂ) * ((τ ^ 2) ^ i * (τ ^ 2) ^ (m - i)) := by ring
        _ = (wSeq i : ℂ) * (wSeq (m - i) : ℂ) * (τ ^ 2) ^ m := by rw [hpow]
    have hv2_norm := summable_norm_sum_mul_range_of_summable_norm hv_norm hv_norm
    have hv2_sum := hasSum_sum_range_mul_of_summable_norm' hv_norm hv_norm.of_norm hv_norm hv_norm.of_norm
    have hv2_eq : vVal ^ 2 = ∑' m : ℕ, ((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ m := by
      rw [sq]
      exact (hv2_sum.congr_fun fun m => (hv2_term m).symm).tsum_eq.symm
    have hv2_coeff_norm : Summable (fun m : ℕ => ‖((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ m‖) :=
      hv2_norm.congr fun m => congrArg norm (hv2_term m)
    have hv3_term : ∀ m : ℕ,
        (∑ i ∈ Finset.range (m + 1),
          (((PowerSeries.coeff i (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ i) *
            ((wSeq (m - i) : ℂ) * (τ ^ 2) ^ (m - i))) =
        ((PowerSeries.coeff m (vPS ^ 3) : ℚ) : ℂ) * (τ ^ 2) ^ m := by
      intro m
      rw [show vPS ^ 3 = vPS ^ 2 * vPS by ring, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Rat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hile : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : (τ ^ 2) ^ i * (τ ^ 2) ^ (m - i) = (τ ^ 2) ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hile]
      rw [coeff_vPS]
      push_cast
      calc ((PowerSeries.coeff i (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ i * ((wSeq (m - i) : ℂ) * (τ ^ 2) ^ (m - i))
          = ((PowerSeries.coeff i (vPS ^ 2) : ℚ) : ℂ) * (wSeq (m - i) : ℂ) * ((τ ^ 2) ^ i * (τ ^ 2) ^ (m - i)) := by ring
        _ = ((PowerSeries.coeff i (vPS ^ 2) : ℚ) : ℂ) * (wSeq (m - i) : ℂ) * (τ ^ 2) ^ m := by rw [hpow]
    have hv3_norm := summable_norm_sum_mul_range_of_summable_norm hv2_coeff_norm hv_norm
    have hv3_sum := hasSum_sum_range_mul_of_summable_norm'
      hv2_coeff_norm hv2_coeff_norm.of_norm hv_norm hv_norm.of_norm
    have hv3_eq : vVal ^ 3 = ∑' m : ℕ, ((PowerSeries.coeff m (vPS ^ 3) : ℚ) : ℂ) * (τ ^ 2) ^ m := by
      rw [pow_succ, hv2_eq]
      exact (hv3_sum.congr_fun fun m => (hv3_term m).symm).tsum_eq.symm
    have hv3_coeff_norm : Summable (fun m : ℕ => ‖((PowerSeries.coeff m (vPS ^ 3) : ℚ) : ℂ) * (τ ^ 2) ^ m‖) :=
      hv3_norm.congr fun m => congrArg norm (hv3_term m)
    have hv_cub : vVal + 3 * vVal ^ 2 + 2 * vVal ^ 3 = τ ^ 2 := by
      rw [hv2_eq, hv3_eq, ← tsum_mul_left, ← tsum_mul_left,
        ← Summable.tsum_add hv_norm.of_norm (hv2_coeff_norm.of_norm.mul_left 3),
        ← Summable.tsum_add (hv_norm.of_norm.add (hv2_coeff_norm.of_norm.mul_left 3))
          (hv3_coeff_norm.of_norm.mul_left 2)]
      have hterm_eq : (fun m : ℕ =>
          (wSeq m : ℂ) * (τ ^ 2) ^ m + 3 * (((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ m) +
            2 * (((PowerSeries.coeff m (vPS ^ 3) : ℚ) : ℂ) * (τ ^ 2) ^ m)) =
          (fun m : ℕ => if m = 1 then τ ^ 2 else 0) := by
        ext m
        have hcm := congrArg (PowerSeries.coeff m) vPS_cubic_eq
        simp only [map_add, PowerSeries.coeff_X] at hcm
        have h3 : PowerSeries.coeff m (3 * vPS ^ 2) = 3 * PowerSeries.coeff m (vPS ^ 2) := by
          simpa using coeff_nat_mul m 3 (vPS ^ 2)
        have h2 : PowerSeries.coeff m (2 * vPS ^ 3) = 2 * PowerSeries.coeff m (vPS ^ 3) := by
          simpa using coeff_nat_mul m 2 (vPS ^ 3)
        rw [h3, h2, coeff_vPS] at hcm
        have hcm_c : ((wSeq m : ℂ) + 3 * ((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) +
            2 * ((PowerSeries.coeff m (vPS ^ 3) : ℚ) : ℂ)) = if m = 1 then (1 : ℂ) else 0 := by
          have := congrArg (fun q : ℚ => (q : ℂ)) hcm
          split_ifs at this ⊢ <;> simpa using this
        calc (wSeq m : ℂ) * (τ ^ 2) ^ m + 3 * (((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ m) +
              2 * (((PowerSeries.coeff m (vPS ^ 3) : ℚ) : ℂ) * (τ ^ 2) ^ m)
            = ((wSeq m : ℂ) + 3 * ((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) +
                2 * ((PowerSeries.coeff m (vPS ^ 3) : ℚ) : ℂ)) * (τ ^ 2) ^ m := by ring
          _ = (if m = 1 then (1 : ℂ) else 0) * (τ ^ 2) ^ m := by rw [hcm_c]
          _ = if m = 1 then τ ^ 2 else 0 := by split_ifs with hm <;> simp [hm]
      rw [hterm_eq, tsum_ite_eq]
    have hu_cub : (1 + 2 * vVal) ^ 3 - (1 + 2 * vVal) = 4 * τ ^ 2 := by
      linear_combination 4 * hv_cub
    -- Bound ‖vVal‖ < 1/10 on ‖τ‖ < 1/7
    have hv_small : ‖vVal‖ < 1 / 10 := by
      have hle : ‖vVal‖ ≤ ∑' m : ℕ, ‖(wSeq m : ℂ) * (τ ^ 2) ^ m‖ := norm_tsum_le_tsum_norm hv_norm
      have hsplit : ∑' m : ℕ, ‖(wSeq m : ℂ) * (τ ^ 2) ^ m‖ =
          ‖τ‖ ^ 2 + ∑' k : ℕ, ‖(wSeq (k + 2) : ℂ) * (τ ^ 2) ^ (k + 2)‖ := by
        have hv_norm1 : Summable (fun k : ℕ => ‖(wSeq (k + 1) : ℂ) * (τ ^ 2) ^ (k + 1)‖) :=
          hv_norm.comp_injective (fun a b h => by omega)
        rw [Summable.tsum_eq_zero_add hv_norm, wSeq_zero, Int.cast_zero, zero_mul, norm_zero, zero_add,
          Summable.tsum_eq_zero_add hv_norm1]
        simp only [zero_add, wSeq_one, Int.cast_one, one_mul, pow_one, norm_pow]
      have htail_le : ∑' k : ℕ, ‖(wSeq (k + 2) : ℂ) * (τ ^ 2) ^ (k + 2)‖ ≤
          (12 * ‖τ‖ ^ 2) ^ 2 * (1 - 12 * ‖τ‖ ^ 2)⁻¹ := by
        rw [← tsum_geometric_of_lt_one (by positivity) hq_lt, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun k => ?_)
          (hv_norm.comp_injective (add_left_injective 2))
          (hgeom.mul_left _)
        rw [norm_mul, Complex.norm_intCast, norm_pow, norm_pow]
        calc |(wSeq (k + 2) : ℝ)| * (‖τ‖ ^ 2) ^ (k + 2)
            ≤ (12 : ℝ) ^ (k + 2) * (‖τ‖ ^ 2) ^ (k + 2) :=
              mul_le_mul_of_nonneg_right (wSeq_bound (k + 2) (by omega)) (by positivity)
          _ = (12 * ‖τ‖ ^ 2) ^ (k + 2) := by rw [mul_pow]
          _ = (12 * ‖τ‖ ^ 2) ^ 2 * (12 * ‖τ‖ ^ 2) ^ k := by rw [pow_add]; ring
      have hτ2 : ‖τ‖ ^ 2 < 1 / 49 := by
        have := pow_lt_pow_left₀ hτ (norm_nonneg τ) (by norm_num : 2 ≠ 0)
        linarith
      have h12τ2 : 12 * ‖τ‖ ^ 2 < 12 / 49 := by linarith
      have hinv : (1 - 12 * ‖τ‖ ^ 2)⁻¹ ≤ (1 - 12 / 49 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      have hsq12 : (12 * ‖τ‖ ^ 2) ^ 2 ≤ (12 / 49 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h12τ2.le 2
      have hprod : (12 * ‖τ‖ ^ 2) ^ 2 * (1 - 12 * ‖τ‖ ^ 2)⁻¹ ≤
          (12 / 49 : ℝ) ^ 2 * (1 - 12 / 49 : ℝ)⁻¹ :=
        mul_le_mul hsq12 hinv (by positivity) (by positivity)
      linarith
    have h3u_ne : 3 * (1 + 2 * vVal) ^ 2 - 1 ≠ 0 := by
      have hfact : 3 * (1 + 2 * vVal) ^ 2 - 1 = 2 * (1 + 6 * vVal + 6 * vVal ^ 2) := by ring
      rw [hfact]
      refine mul_ne_zero (by norm_num) ?_
      intro h0
      have h1 : ‖6 * vVal + 6 * vVal ^ 2‖ < 1 := by
        calc ‖6 * vVal + 6 * vVal ^ 2‖
            ≤ ‖6 * vVal‖ + ‖6 * vVal ^ 2‖ := norm_add_le _ _
          _ = 6 * ‖vVal‖ + 6 * ‖vVal‖ ^ 2 := by simp [norm_pow]
          _ < 6 * (1 / 10) + 6 * (1 / 10) ^ 2 := by nlinarith [norm_nonneg vVal]
          _ < 1 := by norm_num
      have h2 : (1 : ℂ) = -(6 * vVal + 6 * vVal ^ 2) := by linear_combination h0
      have h3 := congrArg norm h2
      rw [norm_one, norm_neg] at h3
      linarith
    -- Derivative of gFn equals B(τ^2) = -(2*u)/(3*u^2 - 1)
    have hb_norm : Summable (fun n : ℕ => ‖(bSeq n : ℂ) * (τ ^ 2) ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
      rw [norm_mul, Complex.norm_intCast, norm_pow, norm_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (bSeq_bound n) (by positivity)
    set bVal : ℂ := ∑' n : ℕ, (bSeq n : ℂ) * (τ ^ 2) ^ n
    have hg_deriv_bVal :
        HasDerivAt (fun z : ℂ => ∑' s : ℕ, (((if s % 2 = 1 then (bSeq (s / 2) : ℚ) / (s : ℚ) else 0) : ℚ) : ℂ) * z ^ s)
          bVal τ := by
      obtain ⟨r, hτr, hr7⟩ := exists_between hτ
      have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg τ) hτr
      have hq_r : 12 * r ^ 2 < 1 := by
        have := pow_lt_pow_left₀ hr7 hr_pos.le (by norm_num : 2 ≠ 0)
        linarith
      let f : ℕ → ℂ → ℂ := fun n z => ((bSeq n : ℂ) / ((2 * n + 1 : ℕ) : ℂ)) * z ^ (2 * n + 1)
      let f' : ℕ → ℂ → ℂ := fun n z => (bSeq n : ℂ) * (z ^ 2) ^ n
      have hfd : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r, HasDerivAt (f n) (f' n z) z := by
        intro n z _
        have hne : ((2 * n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd := (hasDerivAt_pow (2 * n + 1) z).const_mul ((bSeq n : ℂ) / ((2 * n + 1 : ℕ) : ℂ))
        have heq : ((bSeq n : ℂ) / ((2 * n + 1 : ℕ) : ℂ)) * (((2 * n + 1 : ℕ) : ℂ) * z ^ (2 * n + 1 - 1)) = f' n z := by
          dsimp [f']; rw [pow_mul]; field_simp [hne]
        rwa [heq] at hd
      let u : ℕ → ℝ := fun n => (12 * r ^ 2) ^ n
      have hu_sum : Summable u := summable_geometric_of_lt_one (by positivity) hq_r
      have hu_bd : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r, ‖f' n z‖ ≤ u n := by
        intro n z hz
        have hzr : ‖z‖ ≤ r := (by simpa [Metric.mem_ball] using hz : ‖z‖ < r).le
        dsimp [f', u]
        rw [norm_mul, Complex.norm_intCast, norm_pow, norm_pow, mul_pow]
        exact mul_le_mul (bSeq_bound n)
          (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg z) hzr 2) n)
          (by positivity) (by positivity)
      have hf_sum0 : Summable (fun n => f n 0) := by
        have h0 : (fun n : ℕ => f n 0) = 0 := by
          ext n; dsimp [f]; rw [zero_pow (by omega), mul_zero]
        rw [h0]; exact summable_zero
      have hτ_mem : τ ∈ ball (0 : ℂ) r := Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hτr)
      have hres := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_ball
        (convex_ball (0 : ℂ) r).isPreconnected hfd hu_bd (Metric.mem_ball_self hr_pos)
        hf_sum0 hτ_mem
      have hev : (fun z : ℂ => ∑' n : ℕ, f n z) =ᶠ[nhds τ]
          (fun z : ℂ => ∑' s : ℕ, (((if s % 2 = 1 then (bSeq (s / 2) : ℚ) / (s : ℚ) else 0) : ℚ) : ℂ) * z ^ s) := by
        filter_upwards [isOpen_ball.mem_nhds hτ_mem] with z hz
        have hzr : ‖z‖ < r := by simpa [Metric.mem_ball] using hz
        have hgz_sum : Summable (fun s : ℕ =>
            (((if s % 2 = 1 then (bSeq (s / 2) : ℚ) / (s : ℚ) else 0) : ℚ) : ℂ) * z ^ s) :=
          (h1_summable z (lt_trans hzr hr7)).2.of_norm
        rw [tsum_odd_eq (fun s hs => by simp [show s % 2 ≠ 1 by omega]) hgz_sum]
        congr 1; ext n
        have hmod : (2 * n + 1) % 2 = 1 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        simp only [f, hmod, ↓reduceIte, hdiv]
        push_cast; rfl
      exact hres.congr_of_eventuallyEq hev.symm
    -- Show (3 * (1 + 2 * vVal)^2 - 1) * bVal = -2 * (1 + 2 * vVal) via Cauchy product
    have hb_alg : (3 * (1 + 2 * vVal) ^ 2 - 1) * bVal = -(2 * (1 + 2 * vVal)) := by
      have h3u_eq : 3 * (1 + 2 * vVal) ^ 2 - 1 =
          ∑' m : ℕ, ((PowerSeries.coeff m (3 * uPS ^ 2 - 1) : ℚ) : ℂ) * (τ ^ 2) ^ m := by
        have h3u_ps : 3 * uPS ^ 2 - 1 = 2 + 12 * vPS + 12 * vPS ^ 2 := by dsimp [uPS]; ring
        rw [h3u_ps]
        have hconst : (2 : ℂ) = ∑' m : ℕ, (if m = 0 then (2 : ℂ) else 0) := (tsum_ite_eq 0 2).symm
        have h1 : 3 * (1 + 2 * vVal) ^ 2 - 1 = 2 + 12 * vVal + 12 * vVal ^ 2 := by ring
        rw [h1, hv2_eq, hconst, ← tsum_mul_left, ← tsum_mul_left,
          ← Summable.tsum_add
            (summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [show m ≠ 0 by simpa using hm])
            (hv_norm.of_norm.mul_left 12),
          ← Summable.tsum_add
            ((summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [show m ≠ 0 by simpa using hm]).add
              (hv_norm.of_norm.mul_left 12))
            (hv2_coeff_norm.of_norm.mul_left 12)]
        congr 1; ext m
        simp only [map_add]
        have h12v : PowerSeries.coeff m (12 * vPS) = 12 * PowerSeries.coeff m vPS := by
          simpa using coeff_nat_mul m 12 vPS
        have h12v2 : PowerSeries.coeff m (12 * vPS ^ 2) = 12 * PowerSeries.coeff m (vPS ^ 2) := by
          simpa using coeff_nat_mul m 12 (vPS ^ 2)
        have h2c : PowerSeries.coeff m (2 : PowerSeries ℚ) = if m = 0 then 2 else 0 := by
          rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat (PowerSeries.C (R := ℚ)) 2).symm,
            PowerSeries.coeff_C]
        rw [h12v, h12v2, h2c, coeff_vPS]
        by_cases hm0 : m = 0
        · subst hm0; simp [wSeq_zero]
        · simp only [hm0, ↓reduceIte, zero_add]; push_cast; ring
      have h3u_norm : Summable (fun m : ℕ => ‖((PowerSeries.coeff m (3 * uPS ^ 2 - 1) : ℚ) : ℂ) * (τ ^ 2) ^ m‖) := by
        have h3u_ps : 3 * uPS ^ 2 - 1 = 2 + 12 * vPS + 12 * vPS ^ 2 := by dsimp [uPS]; ring
        have hdom : Summable (fun m : ℕ => (if m = 0 then (2 : ℝ) else 0) +
            12 * ‖(wSeq m : ℂ) * (τ ^ 2) ^ m‖ +
            12 * ‖((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ m‖) :=
          ((summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [show m ≠ 0 by simpa using hm]).add
            (hv_norm.mul_left 12)).add (hv2_coeff_norm.mul_left 12)
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hdom
        rw [h3u_ps]
        simp only [map_add]
        have h12v : PowerSeries.coeff m (12 * vPS) = 12 * PowerSeries.coeff m vPS := by
          simpa using coeff_nat_mul m 12 vPS
        have h12v2 : PowerSeries.coeff m (12 * vPS ^ 2) = 12 * PowerSeries.coeff m (vPS ^ 2) := by
          simpa using coeff_nat_mul m 12 (vPS ^ 2)
        have h2c : PowerSeries.coeff m (2 : PowerSeries ℚ) = if m = 0 then 2 else 0 := by
          rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) from (map_ofNat (PowerSeries.C (R := ℚ)) 2).symm,
            PowerSeries.coeff_C]
        rw [h12v, h12v2, h2c, coeff_vPS]
        by_cases hm0 : m = 0
        · subst hm0; simp [wSeq_zero, coeff_vPS_sq]
        · simp only [hm0, ↓reduceIte, zero_add]
          push_cast
          have heq : (12 * (wSeq m : ℂ) + 12 * ((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ)) * (τ ^ 2) ^ m =
              12 * ((wSeq m : ℂ) * (τ ^ 2) ^ m) +
                12 * (((PowerSeries.coeff m (vPS ^ 2) : ℚ) : ℂ) * (τ ^ 2) ^ m) := by ring
          rw [heq]
          refine le_trans (norm_add_le _ _) ?_
          simp [norm_mul]
      have hprod := hasSum_sum_range_mul_of_summable_norm'
        h3u_norm h3u_norm.of_norm hb_norm hb_norm.of_norm
      rw [← h3u_eq] at hprod
      have hprod_eq : (3 * (1 + 2 * vVal) ^ 2 - 1) * bVal =
          ∑' m : ℕ, ((PowerSeries.coeff m (-2 * uPS) : ℚ) : ℂ) * (τ ^ 2) ^ m := by
        refine (hprod.congr_fun fun m => ?_).tsum_eq.symm
        symm
        rw [← bPS_alg_rel, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Rat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hile : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : (τ ^ 2) ^ i * (τ ^ 2) ^ (m - i) = (τ ^ 2) ^ m := by
          rw [← pow_add, Nat.add_sub_cancel' hile]
        rw [coeff_bPS]
        push_cast
        calc ((PowerSeries.coeff i (3 * uPS ^ 2 - 1) : ℚ) : ℂ) * (τ ^ 2) ^ i * ((bSeq (m - i) : ℂ) * (τ ^ 2) ^ (m - i))
            = ((PowerSeries.coeff i (3 * uPS ^ 2 - 1) : ℚ) : ℂ) * (bSeq (m - i) : ℂ) *
                ((τ ^ 2) ^ i * (τ ^ 2) ^ (m - i)) := by ring
          _ = ((PowerSeries.coeff i (3 * uPS ^ 2 - 1) : ℚ) : ℂ) * (bSeq (m - i) : ℂ) * (τ ^ 2) ^ m := by rw [hpow]
      rw [hprod_eq]
      have hconst : (-2 : ℂ) = ∑' m : ℕ, (if m = 0 then (-2 : ℂ) else 0) := (tsum_ite_eq 0 (-2)).symm
      have hrhs : -(2 * (1 + 2 * vVal)) = (-2 : ℂ) + (-4 : ℂ) * vVal := by ring
      rw [hrhs, hconst, ← tsum_mul_left,
        ← Summable.tsum_add
          (summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [show m ≠ 0 by simpa using hm])
          (hv_norm.of_norm.mul_left (-4))]
      congr 1; ext m
      have hps : (-2 * uPS : PowerSeries ℚ) = -2 + (-4) * vPS := by dsimp [uPS]; ring
      rw [hps, map_add]
      have h2c : PowerSeries.coeff m (-2 : PowerSeries ℚ) = if m = 0 then -2 else 0 := by
        rw [show (-2 : PowerSeries ℚ) = PowerSeries.C (-2 : ℚ) by
          rw [map_neg, map_ofNat], PowerSeries.coeff_C]
      have h4v : PowerSeries.coeff m ((-4) * vPS) = (-4) * PowerSeries.coeff m vPS := by
        simpa using coeff_int_mul m (-4) vPS
      rw [h2c, h4v, coeff_vPS]
      by_cases hm0 : m = 0
      · subst hm0; simp [wSeq_zero]
      · simp only [hm0, ↓reduceIte, zero_add]; push_cast; ring
    have hbVal_eq : bVal = -(2 * (1 + 2 * vVal)) / (3 * (1 + 2 * vVal) ^ 2 - 1) := by
      rw [eq_div_iff h3u_ne, mul_comm]
      exact hb_alg
    rw [hu_eq_1add2v]
    refine ⟨hu_cub, h3u_ne, ?_⟩
    rw [← hbVal_eq]
    exact hg_deriv_bVal

private lemma h1_lower_bound (τ : ℂ) (hτ : ‖τ‖ ≤ 1 / 8) :
    (1 : ℝ) ≤ ‖3 * (∑' s : ℕ, (((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ s) ^ 2 - 1‖ := by
    have hτ7 : ‖τ‖ < 1 / 7 := by linarith
    have hq_lt : 12 * ‖τ‖ ^ 2 < 1 := by
      have hsq : ‖τ‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg τ) hτ 2
      linarith
    have hgeom : Summable (fun m : ℕ => (12 * ‖τ‖ ^ 2) ^ m) :=
      summable_geometric_of_lt_one (by positivity) hq_lt
    have hv_norm : Summable (fun m : ℕ => ‖(wSeq m : ℂ) * (τ ^ 2) ^ m‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
      by_cases hm0 : m = 0
      · subst hm0; simp [wSeq_zero]
      · rw [norm_mul, Complex.norm_intCast, norm_pow, norm_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right (wSeq_bound m (by omega)) (by positivity)
    set vVal : ℂ := ∑' m : ℕ, (wSeq m : ℂ) * (τ ^ 2) ^ m
    have hu_eq : (∑' s : ℕ, (((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ s) =
        1 + 2 * vVal := by
      have hu_sum : Summable (fun s : ℕ =>
          (((if s = 0 then (1 : ℚ) else if s % 2 = 0 then 2 * (wSeq (s / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ s) :=
        (h1_summable τ hτ7).1.of_norm
      rw [tsum_even_eq (fun s hs => by simp [show s ≠ 0 by omega, show s % 2 ≠ 0 by omega]) hu_sum]
      have hsplit : (fun m : ℕ =>
          (((if 2 * m = 0 then (1 : ℚ) else if (2 * m) % 2 = 0 then 2 * (wSeq (2 * m / 2) : ℚ) else 0) : ℚ) : ℂ) * τ ^ (2 * m)) =
          (fun m : ℕ => (if m = 0 then (1 : ℂ) else 0) + 2 * ((wSeq m : ℂ) * (τ ^ 2) ^ m)) := by
        ext m
        by_cases hm0 : m = 0
        · subst hm0; simp [wSeq_zero]
        · have h2m : 2 * m ≠ 0 := by omega
          simp only [h2m, ↓reduceIte, Nat.mul_mod_right, Nat.mul_div_cancel_left m (by norm_num : 0 < 2),
            hm0, zero_add]
          push_cast; rw [pow_mul]; ring
      rw [hsplit, Summable.tsum_add
        (summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [show m ≠ 0 by simpa using hm])
        (hv_norm.of_norm.mul_left 2), tsum_ite_eq, tsum_mul_left]
    have hv_le : ‖vVal‖ ≤ 7 / 100 := by
      have hle : ‖vVal‖ ≤ ∑' m : ℕ, ‖(wSeq m : ℂ) * (τ ^ 2) ^ m‖ := norm_tsum_le_tsum_norm hv_norm
      have hsplit : ∑' m : ℕ, ‖(wSeq m : ℂ) * (τ ^ 2) ^ m‖ =
          ‖τ‖ ^ 2 + ∑' k : ℕ, ‖(wSeq (k + 2) : ℂ) * (τ ^ 2) ^ (k + 2)‖ := by
        have hv_norm1 : Summable (fun k : ℕ => ‖(wSeq (k + 1) : ℂ) * (τ ^ 2) ^ (k + 1)‖) :=
          hv_norm.comp_injective (fun a b h => by omega)
        rw [Summable.tsum_eq_zero_add hv_norm, wSeq_zero, Int.cast_zero, zero_mul, norm_zero, zero_add,
          Summable.tsum_eq_zero_add hv_norm1]
        simp only [zero_add, wSeq_one, Int.cast_one, one_mul, pow_one, norm_pow]
      have htail_le : ∑' k : ℕ, ‖(wSeq (k + 2) : ℂ) * (τ ^ 2) ^ (k + 2)‖ ≤
          (12 * ‖τ‖ ^ 2) ^ 2 * (1 - 12 * ‖τ‖ ^ 2)⁻¹ := by
        rw [← tsum_geometric_of_lt_one (by positivity) hq_lt, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun k => ?_)
          (hv_norm.comp_injective (add_left_injective 2))
          (hgeom.mul_left _)
        rw [norm_mul, Complex.norm_intCast, norm_pow, norm_pow]
        calc |(wSeq (k + 2) : ℝ)| * (‖τ‖ ^ 2) ^ (k + 2)
            ≤ (12 : ℝ) ^ (k + 2) * (‖τ‖ ^ 2) ^ (k + 2) :=
              mul_le_mul_of_nonneg_right (wSeq_bound (k + 2) (by omega)) (by positivity)
          _ = (12 * ‖τ‖ ^ 2) ^ (k + 2) := by rw [mul_pow]
          _ = (12 * ‖τ‖ ^ 2) ^ 2 * (12 * ‖τ‖ ^ 2) ^ k := by rw [pow_add]; ring
      have hτ2 : ‖τ‖ ^ 2 ≤ 1 / 64 := by
        have := pow_le_pow_left₀ (norm_nonneg τ) hτ 2
        linarith
      have h12τ2 : 12 * ‖τ‖ ^ 2 ≤ 12 / 64 := by linarith
      have hinv : (1 - 12 * ‖τ‖ ^ 2)⁻¹ ≤ (1 - 12 / 64 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      have hsq12 : (12 * ‖τ‖ ^ 2) ^ 2 ≤ (12 / 64 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h12τ2 2
      have hprod : (12 * ‖τ‖ ^ 2) ^ 2 * (1 - 12 * ‖τ‖ ^ 2)⁻¹ ≤
          (12 / 64 : ℝ) ^ 2 * (1 - 12 / 64 : ℝ)⁻¹ :=
        mul_le_mul hsq12 hinv (by positivity) (by positivity)
      linarith
    rw [hu_eq]
    have hfact : 3 * (1 + 2 * vVal) ^ 2 - 1 = 2 * (1 + (6 * vVal + 6 * vVal ^ 2)) := by ring
    rw [hfact, norm_mul, Complex.norm_ofNat]
    have hpert : ‖6 * vVal + 6 * vVal ^ 2‖ ≤ 1 / 2 := by
      calc ‖6 * vVal + 6 * vVal ^ 2‖
          ≤ ‖6 * vVal‖ + ‖6 * vVal ^ 2‖ := norm_add_le _ _
        _ = 6 * ‖vVal‖ + 6 * ‖vVal‖ ^ 2 := by simp [norm_pow]
        _ ≤ 6 * (7 / 100) + 6 * (7 / 100) ^ 2 := by nlinarith [norm_nonneg vVal]
        _ ≤ 1 / 2 := by norm_num
    have htri : (1 : ℝ) - ‖6 * vVal + 6 * vVal ^ 2‖ ≤ ‖1 + (6 * vVal + 6 * vVal ^ 2)‖ := by
      have h0 := norm_sub_norm_le (1 : ℂ) (-(6 * vVal + 6 * vVal ^ 2))
      rw [sub_neg_eq_add, norm_neg, norm_one] at h0
      linarith
    linarith

end OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1

theorem AnalyticInput1 :
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.AnalyticInputs.H1 := by
  open Real Complex Finset BigOperators Metric
    OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1 in
  dsimp only [OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.AnalyticInputs.H1]
  refine ⟨wSeq, bSeq, wSeq_one, wSeq_bound, bSeq_bound, h1_summable, ?_, ?_, h1_ode_deriv, h1_lower_bound⟩
  · rw [tsum_eq_single 0]
    · simp
    · intro s hs; simp [hs]
  · rw [tsum_eq_single 0]
    · simp
    · intro s hs; simp [hs]

end

section

-- Credit: @bigdegenenergy

namespace OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

open Real Complex MeasureTheory Filter Topology Metric

private noncomputable def θFn (z : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * z - Real.pi / 4) *
    jacobiTheta₂ (z + Complex.I / 2) Complex.I

private lemma integrableOn_rpow_one_sub {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => (1 - t) ^ p) (Set.Ioo (0 : ℝ) 1) volume := by
  have hint : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hint' : IntervalIntegrable (fun t : ℝ => (1 - t) ^ p) volume 0 1 := by
    simpa [sub_zero, sub_self] using (hint.comp_sub_left 1).symm
  have hIoc : IntegrableOn (fun t : ℝ => (1 - t) ^ p) (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint'
  exact hIoc.mono_set Set.Ioo_subset_Ioc_self

private lemma integrableOn_lemniscate :
    IntegrableOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) volume := by
  have hg : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_rpow_one_sub (by norm_num)
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have ht2 : t ^ 2 < 1 := by nlinarith
      have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
  refine hg.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have ht2 : t ^ 2 < 1 := by nlinarith
  have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
  have h1mt : 0 < 1 - t := by linarith
  have h1mt4 : 0 < 1 - t ^ 4 := by linarith
  have hle : 1 - t ≤ 1 - t ^ 4 := by
    have : t ^ 4 ≤ t := by nlinarith [sq_nonneg t]
    linarith
  have hdiv : 1 / Real.sqrt (1 - t ^ 4) ≤ 1 / Real.sqrt (1 - t) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1mt) (Real.sqrt_le_sqrt hle)
  have hrpow : 1 / Real.sqrt (1 - t) = (1 - t) ^ (-(1 : ℝ) / 2) := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt.le, ← Real.sqrt_eq_rpow,
      ← one_div]
  rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr h1mt4)), ← hrpow]
  exact hdiv

private lemma omega_ge_one :
    (1 : ℝ) ≤ ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) := by
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (by simp)
  have hmono :
      (∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ)) ≤
        ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) := by
    refine MeasureTheory.setIntegral_mono_on hconst integrableOn_lemniscate measurableSet_Ioo ?_
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have ht2 : t ^ 2 < 1 := by nlinarith
    have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
    have h1mt4 : 0 < 1 - t ^ 4 := by linarith
    have hsq1 : Real.sqrt (1 - t ^ 4) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [pow_nonneg ht0.le 4])
    exact (le_div_iff₀ (Real.sqrt_pos.mpr h1mt4)).mpr (by linarith)
  have h1 : (∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ)) = 1 := by simp
  linarith

private lemma omega_le_two :
    (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) ≤ (2 : ℝ) := by
  have hg : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_rpow_one_sub (by norm_num)
  have hmono :
      (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) ≤
        ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 : ℝ) / 2) := by
    refine MeasureTheory.setIntegral_mono_on integrableOn_lemniscate hg measurableSet_Ioo ?_
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have ht2 : t ^ 2 < 1 := by nlinarith
    have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
    have h1mt : 0 < 1 - t := by linarith
    have hle : 1 - t ≤ 1 - t ^ 4 := by
      have : t ^ 4 ≤ t := by nlinarith [sq_nonneg t]
      linarith
    have hdiv : 1 / Real.sqrt (1 - t ^ 4) ≤ 1 / Real.sqrt (1 - t) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1mt) (Real.sqrt_le_sqrt hle)
    have hrpow : 1 / Real.sqrt (1 - t) = (1 - t) ^ (-(1 : ℝ) / 2) := by
      rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt.le, ← Real.sqrt_eq_rpow,
        ← one_div]
    rw [← hrpow]
    exact hdiv
  have hval : (∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 : ℝ) / 2)) = 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hsub : (∫ t in (0 : ℝ)..1, (1 - t) ^ (-(1 : ℝ) / 2)) =
        ∫ x in (0 : ℝ)..1, x ^ (-(1 : ℝ) / 2) := by
      simpa [sub_zero, sub_self] using
        (intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 : ℝ) / 2)) (1 : ℝ)
          (a := (0 : ℝ)) (b := (1 : ℝ)))
    rw [hsub, integral_rpow (Or.inl (by norm_num))]
    norm_num
  linarith

private lemma differentiable_θFn : Differentiable ℂ θFn := by
  intro z
  have h1 : DifferentiableAt ℂ (fun w => Complex.exp (Real.pi * Complex.I * w - Real.pi / 4)) z := by
    fun_prop
  have h2 : DifferentiableAt ℂ (fun w => jacobiTheta₂ (w + Complex.I / 2) Complex.I) z := by
    have hjt := differentiableAt_jacobiTheta₂_fst (z + Complex.I / 2) (by norm_num : 0 < Complex.I.im)
    exact hjt.comp z ((differentiableAt_id).add (differentiableAt_const _))
  exact h1.mul h2

private lemma θFn_add_one (z : ℂ) : θFn (z + 1) = -θFn z := by
  dsimp [θFn]
  have h1 : (z + 1) + Complex.I / 2 = (z + Complex.I / 2) + 1 := by ring
  rw [h1, jacobiTheta₂_add_left]
  have h2 : Real.pi * Complex.I * (z + 1) - Real.pi / 4 =
      Real.pi * Complex.I + (Real.pi * Complex.I * z - Real.pi / 4) := by ring
  rw [h2, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma θFn_add_I (z : ℂ) :
    θFn (z + Complex.I) = Complex.exp (Real.pi - 2 * Real.pi * Complex.I * z) * θFn z := by
  dsimp [θFn]
  have h1 : (z + Complex.I) + Complex.I / 2 = (z + Complex.I / 2) + Complex.I := by ring
  rw [h1, jacobiTheta₂_add_left']
  rw [← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma θFn_neg (z : ℂ) : θFn (-z) = θFn z := by
  dsimp [θFn]
  have h1 : -z + Complex.I / 2 = -(z - Complex.I / 2) := by ring
  rw [h1, jacobiTheta₂_neg_left]
  have h2 := jacobiTheta₂_add_left' (z - Complex.I / 2) Complex.I
  have h3 : z - Complex.I / 2 + Complex.I = z + Complex.I / 2 := by ring
  rw [h3] at h2
  have hexp : -↑Real.pi * Complex.I * (Complex.I + 2 * (z - Complex.I / 2)) =
      -(2 * Real.pi * Complex.I * z) := by
    ring_nf
  rw [hexp] at h2
  have hjt : jacobiTheta₂ (z - Complex.I / 2) Complex.I =
      Complex.exp (2 * Real.pi * Complex.I * z) * jacobiTheta₂ (z + Complex.I / 2) Complex.I := by
    rw [h2, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [hjt, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private lemma deriv_θFn_zero : deriv θFn 0 = 0 := by
  have hd : HasDerivAt (fun z => θFn (-z)) (-deriv θFn 0) 0 := by
    have h1 : HasDerivAt θFn (deriv θFn 0) (-0) := by simpa using (differentiable_θFn 0).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => -z) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
    have h3 := HasDerivAt.comp (0 : ℂ) h1 h2
    rw [mul_neg_one] at h3
    exact h3
  have heq : (fun z => θFn (-z)) = θFn := funext θFn_neg
  rw [heq] at hd
  have h4 := hd.unique (differentiable_θFn 0).hasDerivAt
  have h5 : 2 * deriv θFn 0 = 0 := by linear_combination -h4
  exact (mul_eq_zero.mp h5).resolve_left (by norm_num)

private lemma θFn_add_int (a : ℤ) (z : ℂ) :
    θFn (z + (a : ℂ)) = (-1 : ℂ) ^ a * θFn z := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : z + ((n + 1 : ℤ) : ℂ) = (z + ((n : ℤ) : ℂ)) + 1 := by push_cast; ring
    rw [h1, θFn_add_one, ih, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    ring
  | pred n ih =>
    have h1 : z + ((-n : ℤ) : ℂ) = (z + ((-n - 1 : ℤ) : ℂ)) + 1 := by push_cast; ring
    have h2 := θFn_add_one (z + ((-n - 1 : ℤ) : ℂ))
    rw [← h1, ih] at h2
    have h3 : (-1 : ℂ) ^ (-((n : ℤ)) - 1) = -((-1 : ℂ) ^ (-(n : ℤ))) := by
      rw [zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      norm_num
    rw [h3]
    linear_combination h2

private lemma θFn_add_int_I (b₀ : ℤ) (z : ℂ) :
    θFn (z + (b₀ : ℂ) * Complex.I) =
      Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z) * θFn z := by
  induction b₀ using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : z + ((n + 1 : ℤ) : ℂ) * Complex.I = (z + ((n : ℤ) : ℂ) * Complex.I) + Complex.I := by
      push_cast; ring
    rw [h1, θFn_add_I, ih, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  | pred n ih =>
    have h1 : z + ((-n : ℤ) : ℂ) * Complex.I = (z + ((-n - 1 : ℤ) : ℂ) * Complex.I) + Complex.I := by
      push_cast; ring
    have h2 := θFn_add_I (z + ((-n - 1 : ℤ) : ℂ) * Complex.I)
    rw [← h1, ih] at h2
    have hexp_ne : Complex.exp (Real.pi - 2 * Real.pi * Complex.I * (z + ((-n - 1 : ℤ) : ℂ) * Complex.I)) ≠ 0 :=
      Complex.exp_ne_zero _
    apply mul_left_cancel₀ hexp_ne
    rw [← h2, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma θFn_shift (a b₀ : ℤ) (z : ℂ) :
    θFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) =
      ((-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z)) * θFn z := by
  have h1 : (a : ℂ) + (b₀ : ℂ) * Complex.I + z = (z + (b₀ : ℂ) * Complex.I) + (a : ℂ) := by ring
  rw [h1, θFn_add_int, θFn_add_int_I]
  ring

private lemma deriv_θFn_shift (a b₀ : ℤ) (z : ℂ) :
    deriv θFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) =
      ((-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z)) *
        (deriv θFn z - 2 * Real.pi * Complex.I * (b₀ : ℂ) * θFn z) := by
  let z₀ : ℂ := (a : ℂ) + (b₀ : ℂ) * Complex.I
  let c : ℂ → ℂ := fun w =>
    (-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * w)
  have hc_deriv : HasDerivAt c (-(2 * Real.pi * Complex.I * (b₀ : ℂ)) * c z) z := by
    have hlin : HasDerivAt (fun w => Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * w)
        (-(2 * Real.pi * Complex.I * (b₀ : ℂ))) z := by
      have h1 := ((hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * (b₀ : ℂ))).const_sub (Real.pi * (b₀ : ℂ) ^ 2)
      simpa using h1
    have hexp := hlin.cexp.const_mul ((-1 : ℂ) ^ a)
    have hval : (-1 : ℂ) ^ a * (Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z) *
        -(2 * Real.pi * Complex.I * (b₀ : ℂ))) = -(2 * Real.pi * Complex.I * (b₀ : ℂ)) * c z := by
      dsimp [c]; ring
    rw [hval] at hexp
    exact hexp
  have h1 : HasDerivAt (fun w => θFn (z₀ + w)) (deriv θFn (z₀ + z)) z := by
    have hd := (differentiable_θFn (z₀ + z)).hasDerivAt
    have hadd : HasDerivAt (fun w => z₀ + w) 1 z := (hasDerivAt_id z).const_add z₀
    have hc := hd.comp z hadd
    rw [mul_one] at hc
    exact hc
  have h2 : HasDerivAt (fun w => c w * θFn w)
      ((-(2 * Real.pi * Complex.I * (b₀ : ℂ)) * c z) * θFn z + c z * deriv θFn z) z :=
    hc_deriv.mul (differentiable_θFn z).hasDerivAt
  have hfun : (fun w => θFn (z₀ + w)) = (fun w => c w * θFn w) := funext fun w => θFn_shift a b₀ w
  rw [hfun] at h1
  have heq := h1.unique h2
  dsimp [z₀, c] at heq ⊢
  linear_combination heq

private lemma deriv2_θFn_shift (a b₀ : ℤ) (z : ℂ) :
    deriv (deriv θFn) ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) =
      ((-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z)) *
        (deriv (deriv θFn) z - 4 * Real.pi * Complex.I * (b₀ : ℂ) * deriv θFn z -
          4 * Real.pi ^ 2 * (b₀ : ℂ) ^ 2 * θFn z) := by
  let z₀ : ℂ := (a : ℂ) + (b₀ : ℂ) * Complex.I
  let c : ℂ → ℂ := fun w =>
    (-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * w)
  have hc_deriv : HasDerivAt c (-(2 * Real.pi * Complex.I * (b₀ : ℂ)) * c z) z := by
    have hlin : HasDerivAt (fun w => Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * w)
        (-(2 * Real.pi * Complex.I * (b₀ : ℂ))) z := by
      have h1 := ((hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * (b₀ : ℂ))).const_sub (Real.pi * (b₀ : ℂ) ^ 2)
      simpa using h1
    have hexp := hlin.cexp.const_mul ((-1 : ℂ) ^ a)
    have hval : (-1 : ℂ) ^ a * (Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z) *
        -(2 * Real.pi * Complex.I * (b₀ : ℂ))) = -(2 * Real.pi * Complex.I * (b₀ : ℂ)) * c z := by
      dsimp [c]; ring
    rw [hval] at hexp
    exact hexp
  have hd_diff : Differentiable ℂ (deriv θFn) := differentiable_θFn.deriv
  have h1 : HasDerivAt (fun w => deriv θFn (z₀ + w)) (deriv (deriv θFn) (z₀ + z)) z := by
    have hd := (hd_diff (z₀ + z)).hasDerivAt
    have hadd : HasDerivAt (fun w => z₀ + w) 1 z := (hasDerivAt_id z).const_add z₀
    have hc := hd.comp z hadd
    rw [mul_one] at hc
    exact hc
  have hinner : HasDerivAt (fun w => deriv θFn w - 2 * Real.pi * Complex.I * (b₀ : ℂ) * θFn w)
      (deriv (deriv θFn) z - 2 * Real.pi * Complex.I * (b₀ : ℂ) * deriv θFn z) z :=
    (hd_diff z).hasDerivAt.sub ((differentiable_θFn z).hasDerivAt.const_mul _)
  have h2 := hc_deriv.mul hinner
  have hfun : (fun w => deriv θFn (z₀ + w)) =
      (fun w => c w * (deriv θFn w - 2 * Real.pi * Complex.I * (b₀ : ℂ) * θFn w)) :=
    funext fun w => deriv_θFn_shift a b₀ w
  rw [hfun] at h1
  have heq := h1.unique h2
  dsimp [z₀, c] at heq ⊢
  rw [heq]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma norm_shift_factor (a b₀ : ℤ) (h : ℂ) :
    ‖Complex.exp (Real.pi * ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) ^ 2) *
      ((-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * h)) ^ 2‖ =
    Real.exp (Real.pi * (‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖ ^ 2 - ‖h‖ ^ 2)) *
      ‖Complex.exp (Real.pi * h ^ 2)‖ := by
  have hm1 : ‖((-1 : ℂ) ^ a) ^ 2‖ = 1 := by
    rw [norm_pow, norm_zpow, norm_neg, norm_one, one_zpow, one_pow]
  rw [mul_pow, ← mul_assoc, mul_comm (Complex.exp _) (((-1 : ℂ) ^ a) ^ 2), mul_assoc,
    norm_mul, hm1, one_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.norm_exp,
    Complex.norm_exp, ← Real.exp_add]
  congr 1
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, Complex.natCast_re, Complex.natCast_im,
    Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
    Complex.re_ofNat, Complex.im_ofNat, sq]
  ring

private lemma norm_exp_pi_sq_le (h : ℂ) :
    ‖Complex.exp (Real.pi * h ^ 2)‖ ≤ Real.exp (Real.pi * ‖h‖ ^ 2) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, sq]
  nlinarith [Real.pi_pos, sq_nonneg h.im]

private lemma θFn_eq_tsum (z : ℂ) :
    θFn z = ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z -
      Real.pi * ((n : ℂ) + 1 / 2) ^ 2) := by
  dsimp [θFn]
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  dsimp [jacobiTheta₂_term]
  rw [← Complex.exp_add]
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma norm_θFn_term (n : ℤ) (z : ℂ) :
    ‖Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z -
      Real.pi * ((n : ℂ) + 1 / 2) ^ 2)‖ =
    Real.exp (Real.pi * z.im ^ 2) *
      Real.exp (-Real.pi * ((n : ℝ) + 1 / 2 + z.im) ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.re_ofNat, Complex.im_ofNat, sq]
  ring

private lemma exp_neg_pi_lt : Real.exp (-Real.pi) < 1 / 20 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he2718 : (2718 / 1000 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have he3 : (20 : ℝ) < Real.exp 3 := by
    have h3 : (2718 / 1000 : ℝ) ^ 3 < Real.exp 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he2718 (by norm_num) (by norm_num)
    have h4 : (20 : ℝ) < (2718 / 1000 : ℝ) ^ 3 := by norm_num
    linarith
  have hepi : (20 : ℝ) < Real.exp Real.pi := lt_trans he3 (Real.exp_lt_exp.mpr hpi)
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos Real.pi) (by norm_num)]
  linarith

private lemma summable_θFn_term (z : ℂ) :
    Summable (fun n : ℤ => ‖Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z -
      Real.pi * ((n : ℂ) + 1 / 2) ^ 2)‖) := by
  have hs := ((summable_jacobiTheta₂_term_iff (z + Complex.I / 2) Complex.I).mpr (by simp)).norm
  have hs2 := hs.mul_left ‖Complex.exp (Real.pi * Complex.I * z - Real.pi / 4)‖
  refine hs2.congr fun n => ?_
  rw [← norm_mul]
  congr 1
  dsimp [jacobiTheta₂_term]
  rw [← Complex.exp_add]
  congr 1
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma norm_θFn_le_strip {z : ℂ} (him : |z.im| ≤ 3 / 4) : ‖θFn z‖ ≤ 40 := by
  rw [θFn_eq_tsum]
  have hs := summable_θFn_term z
  have h1 : ‖∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z -
      Real.pi * ((n : ℂ) + 1 / 2) ^ 2)‖ ≤
      ∑' n : ℤ, Real.exp (Real.pi * z.im ^ 2) *
        Real.exp (-Real.pi * ((n : ℝ) + 1 / 2 + z.im) ^ 2) := by
    have hle := norm_tsum_le_tsum_norm hs
    simpa only [norm_θFn_term] using hle
  rw [tsum_mul_left] at h1
  -- Bound exp(π * z.im^2) ≤ 8
  have hexp_im : Real.exp (Real.pi * z.im ^ 2) ≤ 8 := by
    have hsq : z.im ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) him 2
    have hpi : Real.pi < 32 / 10 := by linarith [Real.pi_lt_d2]
    have harg : Real.pi * z.im ^ 2 ≤ 2 := by nlinarith [Real.pi_pos]
    have he2 : Real.exp 2 ≤ 8 := by
      have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 2 ≤ (272 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 2
        _ ≤ 8 := by norm_num
    exact le_trans (Real.exp_le_exp.mpr harg) he2
  -- Bound ∑' n : ℤ, exp(-π * (n + 1/2 + z.im)^2) ≤ 5
  have hsum_gauss : ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2 + z.im) ^ 2) ≤ 5 := by
    let g : ℤ → ℝ := fun n => Real.exp (-Real.pi * ((n : ℝ) + 1 / 2 + z.im) ^ 2)
    have hg_sum : Summable g := by
      have hs' : Summable (fun n : ℤ => Real.exp (Real.pi * z.im ^ 2) * g n) := by
        simpa only [norm_θFn_term, g] using hs
      have := hs'.mul_left (Real.exp (Real.pi * z.im ^ 2))⁻¹
      refine this.congr fun n => ?_
      rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
    have hdom_nat : ∀ k : ℕ, (if k < 2 then (1 : ℝ) else (1 / 20 : ℝ) ^ (k - 1)) ≥ g (k : ℤ) := by
      intro k
      by_cases hk : k < 2
      · rw [if_pos hk]
        exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ((k : ℝ) + 1 / 2 + z.im)])
      · rw [if_neg hk]
        have hk2 : 2 ≤ k := by omega
        have him1 : -(3 / 4 : ℝ) ≤ z.im := (abs_le.mp him).1
        have hge : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 / 2 + z.im := by
          have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
          linarith
        have hsq : ((k - 1 : ℕ) : ℝ) ≤ ((k : ℝ) + 1 / 2 + z.im) ^ 2 := by
          have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
          nlinarith
        have hexp1 : g (k : ℤ) ≤ Real.exp (-Real.pi * ((k - 1 : ℕ) : ℝ)) := by
          dsimp [g]
          apply Real.exp_le_exp.mpr
          push_cast
          nlinarith [Real.pi_pos]
        have hexp2 : Real.exp (-Real.pi * ((k - 1 : ℕ) : ℝ)) ≤ (1 / 20 : ℝ) ^ (k - 1) := by
          rw [mul_comm, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_lt.le (k - 1)
        exact le_trans hexp1 hexp2
    have hdom_neg : ∀ k : ℕ, (if k < 2 then (1 : ℝ) else (1 / 20 : ℝ) ^ (k - 1)) ≥ g (-(k : ℤ) - 1) := by
      intro k
      by_cases hk : k < 2
      · rw [if_pos hk]
        exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ((-(k : ℝ) - 1) + 1 / 2 + z.im)])
      · rw [if_neg hk]
        have hk2 : 2 ≤ k := by omega
        have him2 : z.im ≤ 3 / 4 := (abs_le.mp him).2
        have hge : ((k - 1 : ℕ) : ℝ) ≤ -(((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 / 2 + z.im) := by
          have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
          push_cast; linarith
        have hsq : ((k - 1 : ℕ) : ℝ) ≤ (((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 / 2 + z.im) ^ 2 := by
          have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
          nlinarith
        have hexp1 : g (-(k : ℤ) - 1) ≤ Real.exp (-Real.pi * ((k - 1 : ℕ) : ℝ)) := by
          dsimp [g]
          exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        have hexp2 : Real.exp (-Real.pi * ((k - 1 : ℕ) : ℝ)) ≤ (1 / 20 : ℝ) ^ (k - 1) := by
          rw [mul_comm, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_lt.le (k - 1)
        exact le_trans hexp1 hexp2
    let u : ℕ → ℝ := fun k => if k < 2 then (1 : ℝ) else (1 / 20 : ℝ) ^ (k - 1)
    have hu_sum : Summable u := by
      rw [← summable_nat_add_iff 2]
      have hgeom : Summable (fun k : ℕ => (1 / 20 : ℝ) ^ (k + 1)) :=
        ((summable_geometric_of_lt_one (r := (1 / 20 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 20 : ℝ)).congr
          fun k => by rw [pow_succ']
      refine hgeom.congr fun k => ?_
      dsimp [u]
    have hu_val : ∑' k : ℕ, u k ≤ 5 / 2 := by
      have hu1 : Summable (fun k : ℕ => u (k + 1)) :=
        hu_sum.comp_injective (fun a b h => by omega)
      rw [Summable.tsum_eq_zero_add hu_sum, Summable.tsum_eq_zero_add hu1]
      have h0 : u 0 = 1 := by simp [u]
      have h1' : u (0 + 1) = 1 := by simp [u]
      have htail : ∑' k : ℕ, u (k + 1 + 1) = (1 / 20 : ℝ) * (1 - (1 / 20 : ℝ))⁻¹ := by
        rw [← tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1),
          ← tsum_mul_left]
        congr 1; ext k
        dsimp [u]
        rw [pow_succ']
      rw [h0, h1', htail]
      norm_num
    have hsplit : ∑' n : ℤ, g n = (∑' k : ℕ, g (k : ℤ)) + ∑' k : ℕ, g (-(k : ℤ) - 1) := by
      have h1' := tsum_of_nat_of_neg_add_one (f := g)
        (hg_sum.comp_injective (fun a b h => by exact_mod_cast h))
        (hg_sum.comp_injective (fun a b h => by omega))
      convert h1' using 2
      congr 1; ext k; congr 1; omega
    have hs_pos : ∑' k : ℕ, g (k : ℤ) ≤ ∑' k : ℕ, u k :=
      Summable.tsum_le_tsum (fun k => hdom_nat k)
        (hg_sum.comp_injective (fun a b h => by exact_mod_cast h)) hu_sum
    have hs_neg : ∑' k : ℕ, g (-(k : ℤ) - 1) ≤ ∑' k : ℕ, u k :=
      Summable.tsum_le_tsum (fun k => hdom_neg k)
        (hg_sum.comp_injective (fun a b h => by omega)) hu_sum
    change ∑' n : ℤ, g n ≤ 5
    rw [hsplit]
    linarith
  calc ‖∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z -
        Real.pi * ((n : ℂ) + 1 / 2) ^ 2)‖
      ≤ Real.exp (Real.pi * z.im ^ 2) *
          ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2 + z.im) ^ 2) := h1
    _ ≤ 8 * 5 := mul_le_mul hexp_im hsum_gauss (tsum_nonneg fun _ => (Real.exp_pos _).le) (by norm_num)
    _ = 40 := by norm_num

private lemma norm_θFn_derivs_strip {h : ℂ} (him : |h.im| ≤ 1 / 2) :
    ‖θFn h‖ ≤ 40 ∧ ‖deriv θFn h‖ ≤ 160 ∧ ‖deriv (deriv θFn) h‖ ≤ 1280 := by
  have hstrip : ∀ z ∈ sphere h (1 / 4 : ℝ), ‖θFn z‖ ≤ 40 := by
    intro z hz
    have hdist : ‖z - h‖ = 1 / 4 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have him_diff : |z.im - h.im| ≤ 1 / 4 := by
      have := Complex.abs_im_le_norm (z - h)
      simpa [hdist] using this
    have hzim : |z.im| ≤ 3 / 4 := by
      have htri := abs_add_le (z.im - h.im) h.im
      simp only [sub_add_cancel] at htri
      linarith
    exact norm_θFn_le_strip hzim
  refine ⟨norm_θFn_le_strip (by linarith), ?_, ?_⟩
  · have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 (by norm_num : (0 : ℝ) < 1 / 4)
      (differentiable_θFn.differentiableOn.diffContOnCl) hstrip
    rw [iteratedDeriv_one] at hc
    norm_num at hc
    exact hc
  · have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (by norm_num : (0 : ℝ) < 1 / 4)
      (differentiable_θFn.differentiableOn.diffContOnCl) hstrip
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hc
    norm_num at hc
    exact hc

private lemma norm_θFn_ge_half {h : ℂ} (hh : ‖h‖ ≤ 1 / 4) : (1 / 2 : ℝ) ≤ ‖θFn h‖ := by
  rw [θFn_eq_tsum]
  let term : ℤ → ℂ := fun n =>
    Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * h - Real.pi * ((n : ℂ) + 1 / 2) ^ 2)
  have hs := summable_θFn_term h
  have hsplit : ∑' n : ℤ, term n = (term 0 + term (-1)) +
      ((∑' k : ℕ, term ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, term (-((k + 2 : ℕ) : ℤ))) := by
    have h1 := tsum_of_nat_of_neg_add_one (f := term)
      (hs.of_norm.comp_injective (fun a b hab => by exact_mod_cast hab))
      (hs.of_norm.comp_injective (fun a b hab => by omega))
    rw [h1]
    have hpos_sum : Summable (fun k : ℕ => term (k : ℤ)) :=
      hs.of_norm.comp_injective (fun a b hab => by exact_mod_cast hab)
    have hneg_sum : Summable (fun n : ℕ => term (-((n : ℤ) + 1))) :=
      hs.of_norm.comp_injective (fun a b hab => by omega)
    rw [Summable.tsum_eq_zero_add hpos_sum, Summable.tsum_eq_zero_add hneg_sum]
    have hrew2 : (fun k : ℕ => term (-(((k + 1 : ℕ) : ℤ) + 1))) =
        (fun k : ℕ => term (-((k + 2 : ℕ) : ℤ))) := by
      ext k; congr 1
    rw [Nat.cast_zero, zero_add, hrew2]
    ring
  -- Main term: term 0 + term (-1) = 2 * exp(-π/4) * cos(π * h)
  have hmain_eq : term 0 + term (-1) = 2 * Complex.exp (-(Real.pi / 4 : ℂ)) * Complex.cos (Real.pi * h) := by
    dsimp [term]
    rw [Complex.cos]
    have h0 : Real.pi * Complex.I * (2 * (0 : ℂ) + 1) * h - Real.pi * ((0 : ℂ) + 1 / 2) ^ 2 =
        -(Real.pi / 4 : ℂ) + Real.pi * h * Complex.I := by ring
    have hm1 : Real.pi * Complex.I * (2 * (-1 : ℂ) + 1) * h - Real.pi * ((-1 : ℂ) + 1 / 2) ^ 2 =
        -(Real.pi / 4 : ℂ) + -(Real.pi * h * Complex.I) := by ring
    simp only [Int.cast_zero, Int.cast_neg, Int.cast_one]
    rw [h0, hm1, Complex.exp_add, Complex.exp_add]
    ring
  have hmain_ge : (55 / 100 : ℝ) ≤ ‖term 0 + term (-1)‖ := by
    rw [hmain_eq, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
    have hexp_re : (-(Real.pi / 4 : ℂ)).re = -Real.pi / 4 := by
      simp [Complex.div_ofNat_re]; ring
    rw [hexp_re]
    have hexp_ge : (2 / 5 : ℝ) ≤ Real.exp (-Real.pi / 4) := by
      have hpi : Real.pi < 32 / 10 := by linarith [Real.pi_lt_d2]
      have harg : -(4 / 5 : ℝ) ≤ -Real.pi / 4 := by linarith
      have he45 : (2 / 5 : ℝ) ≤ Real.exp (-(4 / 5 : ℝ)) := by
        rw [Real.exp_neg]
        have hlt : Real.exp (4 / 5 : ℝ) ≤ 5 / 2 := by
          have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
          have hpow : (Real.exp (4 / 5 : ℝ)) ^ 5 = Real.exp 4 := by
            rw [← Real.exp_nat_mul]; norm_num
          have h4 : Real.exp 4 < (5 / 2 : ℝ) ^ 5 := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            calc (Real.exp 1) ^ 4 < (272 / 100 : ℝ) ^ 4 :=
                  pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
              _ < (5 / 2 : ℝ) ^ 5 := by norm_num
          by_contra hgt
          push Not at hgt
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) hgt.le 5
          linarith
        rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        linarith
      exact le_trans he45 (Real.exp_le_exp.mpr harg)
    have hcos_ge : (7 / 10 : ℝ) ≤ ‖Complex.cos (Real.pi * h)‖ := by
      have hre_le := Complex.re_le_norm (Complex.cos (Real.pi * h))
      have hcos_re : (Complex.cos (Real.pi * h)).re =
          Real.cos (Real.pi * h.re) * Real.cosh (Real.pi * h.im) := by
        rw [Complex.cos, Real.cosh_eq]
        simp only [Complex.div_ofNat_re, Complex.add_re, Complex.exp_re, Complex.mul_re,
          Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, mul_one, mul_zero, zero_sub]
        rw [Real.cos_neg]
        ring
      have hre_abs : |h.re| ≤ 1 / 4 := le_trans (Complex.abs_re_le_norm h) hh
      have hpi_re : |Real.pi * h.re| ≤ Real.pi / 4 := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        nlinarith [Real.pi_pos]
      have hcos_real : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * h.re) := by
        rw [← Real.cos_abs (Real.pi * h.re)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          hpi_re
      have hsq2 : (7 / 10 : ℝ) ≤ Real.cos (Real.pi / 4) := by
        rw [Real.cos_pi_div_four]
        have : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith
      have hcosh : (1 : ℝ) ≤ Real.cosh (Real.pi * h.im) := Real.one_le_cosh _
      have hprod : (7 / 10 : ℝ) ≤ Real.cos (Real.pi * h.re) * Real.cosh (Real.pi * h.im) := by
        nlinarith
      linarith
    have h2 : (55 / 100 : ℝ) ≤ 2 * (2 / 5 : ℝ) * (7 / 10 : ℝ) := by norm_num
    have h3 : 2 * (2 / 5 : ℝ) * (7 / 10 : ℝ) ≤ 2 * Real.exp (-Real.pi / 4) * ‖Complex.cos (Real.pi * h)‖ := by
      nlinarith [Real.exp_pos (-Real.pi / 4), norm_nonneg (Complex.cos (Real.pi * h))]
    linarith
  -- Tail bound: each tail sum ≤ 2/100
  have htail_bound : ∀ k : ℕ, ‖term ((k + 1 : ℕ) : ℤ)‖ ≤ (1 / 20 : ℝ) ^ (k + 1) ∧
      ‖term (-((k + 2 : ℕ) : ℤ))‖ ≤ (1 / 20 : ℝ) ^ (k + 1) := by
    intro k
    have him : |h.im| ≤ 1 / 4 := le_trans (Complex.abs_im_le_norm h) hh
    have h1 : ∀ (n : ℤ), ((k + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 - |(2 * (n : ℝ) + 1) * h.im| →
        ‖term n‖ ≤ (1 / 20 : ℝ) ^ (k + 1) := by
      intro n hge
      dsimp [term]
      rw [Complex.norm_exp]
      have hre : (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * h - Real.pi * ((n : ℂ) + 1 / 2) ^ 2).re =
          -Real.pi * (((n : ℝ) + 1 / 2) ^ 2 + (2 * (n : ℝ) + 1) * h.im) := by
        simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
          Complex.intCast_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.re_ofNat, Complex.im_ofNat, sq]
        ring
      rw [hre]
      have hle_arg : -Real.pi * (((n : ℝ) + 1 / 2) ^ 2 + (2 * (n : ℝ) + 1) * h.im) ≤
          -Real.pi * ((k + 1 : ℕ) : ℝ) := by
        have habs := neg_abs_le ((2 * (n : ℝ) + 1) * h.im)
        nlinarith [Real.pi_pos]
      calc Real.exp (-Real.pi * (((n : ℝ) + 1 / 2) ^ 2 + (2 * (n : ℝ) + 1) * h.im))
          ≤ Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hle_arg
        _ = (Real.exp (-Real.pi)) ^ (k + 1) := by rw [mul_comm, Real.exp_nat_mul]
        _ ≤ (1 / 20 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_lt.le _
    constructor
    · apply h1
      push_cast
      have habs : |(2 * ((k : ℝ) + 1) + 1) * h.im| ≤ (2 * ((k : ℝ) + 1) + 1) * (1 / 4) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left him (by positivity)
      nlinarith
    · apply h1
      push_cast
      have habs : |(2 * -((k : ℝ) + 2) + 1) * h.im| ≤ (2 * ((k : ℝ) + 1) + 1) * (1 / 4) := by
        rw [abs_mul, show |(2 * -((k : ℝ) + 2) + 1 : ℝ)| = 2 * ((k : ℝ) + 1) + 1 by
          rw [abs_of_neg (by linarith)]; ring]
        exact mul_le_mul_of_nonneg_left him (by positivity)
      nlinarith
  have hgeom : Summable (fun k : ℕ => (1 / 20 : ℝ) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (r := (1 / 20 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 20 : ℝ)).congr
      fun k => by rw [pow_succ']
  have hgeom_val : ∑' k : ℕ, (1 / 20 : ℝ) ^ (k + 1) = 1 / 19 := by
    have h1 : ∑' k : ℕ, (1 / 20 : ℝ) ^ (k + 1) = (1 / 20 : ℝ) * ∑' k : ℕ, (1 / 20 : ℝ) ^ k := by
      rw [← tsum_mul_left]; congr 1; ext k; rw [pow_succ']
    rw [h1, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  -- Actually 2 * (1/19) = 2/19 ≈ 0.105, and 0.55 - 0.105 = 0.445!
  -- Let's use (1/20)^(k+1) * (1/4) using exp(-π/2) < 1/4, OR use k^2 + k/2 ≥ k + 3/2?
  -- Wait: for k = 0, n = 1: (3/2)^2 - 3/4 = 9/4 - 3/4 = 6/4 = 3/2!
  -- And exp(-3*π/2) < (1/20)^(3/2) < 1/80! Even simpler: 2 * (1/19) = 2/19 < 0.11, and
  -- main term ≥ 2 * 0.45 * 0.707 = 0.636, 0.636 - 0.11 = 0.526 > 1/2!
  -- Let's tighten exp(-π/4) ≥ 44/100 (since e^{0.8} < 2.27: 2.72^4 = 54.7 < 2.27^5 = 60.2! YES!)
  have hmain_ge2 : (61 / 100 : ℝ) ≤ ‖term 0 + term (-1)‖ := by
    rw [hmain_eq, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
    have hexp_re : (-(Real.pi / 4 : ℂ)).re = -Real.pi / 4 := by
      simp [Complex.div_ofNat_re]; ring
    rw [hexp_re]
    have hexp_ge : (44 / 100 : ℝ) ≤ Real.exp (-Real.pi / 4) := by
      have hpi : Real.pi < 32 / 10 := by linarith [Real.pi_lt_d2]
      have harg : -(4 / 5 : ℝ) ≤ -Real.pi / 4 := by linarith
      have he45 : (44 / 100 : ℝ) ≤ Real.exp (-(4 / 5 : ℝ)) := by
        rw [Real.exp_neg]
        have hlt : Real.exp (4 / 5 : ℝ) ≤ 100 / 44 := by
          have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
          have hpow : (Real.exp (4 / 5 : ℝ)) ^ 5 = Real.exp 4 := by
            rw [← Real.exp_nat_mul]; norm_num
          have h4 : Real.exp 4 < (100 / 44 : ℝ) ^ 5 := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            calc (Real.exp 1) ^ 4 < (272 / 100 : ℝ) ^ 4 :=
                  pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
              _ < (100 / 44 : ℝ) ^ 5 := by norm_num
          by_contra hgt
          push Not at hgt
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100 / 44) hgt.le 5
          linarith
        rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        linarith
      exact le_trans he45 (Real.exp_le_exp.mpr harg)
    have hcos_ge : (7 / 10 : ℝ) ≤ ‖Complex.cos (Real.pi * h)‖ := by
      have hre_le := Complex.re_le_norm (Complex.cos (Real.pi * h))
      have hcos_re : (Complex.cos (Real.pi * h)).re =
          Real.cos (Real.pi * h.re) * Real.cosh (Real.pi * h.im) := by
        rw [Complex.cos, Real.cosh_eq]
        simp only [Complex.div_ofNat_re, Complex.add_re, Complex.exp_re, Complex.mul_re,
          Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, mul_one, mul_zero, zero_sub]
        rw [Real.cos_neg]
        ring
      have hre_abs : |h.re| ≤ 1 / 4 := le_trans (Complex.abs_re_le_norm h) hh
      have hpi_re : |Real.pi * h.re| ≤ Real.pi / 4 := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        nlinarith [Real.pi_pos]
      have hcos_real : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * h.re) := by
        rw [← Real.cos_abs (Real.pi * h.re)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          hpi_re
      have hsq2 : (7 / 10 : ℝ) ≤ Real.cos (Real.pi / 4) := by
        rw [Real.cos_pi_div_four]
        have : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith
      have hcosh : (1 : ℝ) ≤ Real.cosh (Real.pi * h.im) := Real.one_le_cosh _
      have hprod : (7 / 10 : ℝ) ≤ Real.cos (Real.pi * h.re) * Real.cosh (Real.pi * h.im) := by
        nlinarith
      linarith
    have h2 : (61 / 100 : ℝ) ≤ 2 * (44 / 100 : ℝ) * (7 / 10 : ℝ) := by norm_num
    have h3 : 2 * (44 / 100 : ℝ) * (7 / 10 : ℝ) ≤ 2 * Real.exp (-Real.pi / 4) * ‖Complex.cos (Real.pi * h)‖ := by
      nlinarith [Real.exp_pos (-Real.pi / 4), norm_nonneg (Complex.cos (Real.pi * h))]
    linarith
  have ht1 : ‖∑' k : ℕ, term ((k + 1 : ℕ) : ℤ)‖ ≤ 1 / 19 := by
    have hs1 : Summable (fun k : ℕ => ‖term ((k + 1 : ℕ) : ℤ)‖) :=
      hs.comp_injective (fun a b hab => by omega)
    calc ‖∑' k : ℕ, term ((k + 1 : ℕ) : ℤ)‖
        ≤ ∑' k : ℕ, ‖term ((k + 1 : ℕ) : ℤ)‖ := norm_tsum_le_tsum_norm hs1
      _ ≤ ∑' k : ℕ, (1 / 20 : ℝ) ^ (k + 1) := Summable.tsum_le_tsum (fun k => (htail_bound k).1) hs1 hgeom
      _ = 1 / 19 := hgeom_val
  have ht2 : ‖∑' k : ℕ, term (-((k + 2 : ℕ) : ℤ))‖ ≤ 1 / 19 := by
    have hs2 : Summable (fun k : ℕ => ‖term (-((k + 2 : ℕ) : ℤ))‖) :=
      hs.comp_injective (fun a b hab => by omega)
    calc ‖∑' k : ℕ, term (-((k + 2 : ℕ) : ℤ))‖
        ≤ ∑' k : ℕ, ‖term (-((k + 2 : ℕ) : ℤ))‖ := norm_tsum_le_tsum_norm hs2
      _ ≤ ∑' k : ℕ, (1 / 20 : ℝ) ^ (k + 1) := Summable.tsum_le_tsum (fun k => (htail_bound k).2) hs2 hgeom
      _ = 1 / 19 := hgeom_val
  rw [hsplit]
  have htri : ‖term 0 + term (-1)‖ - ‖(∑' k : ℕ, term ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, term (-((k + 2 : ℕ) : ℤ))‖ ≤
      ‖(term 0 + term (-1)) + ((∑' k : ℕ, term ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, term (-((k + 2 : ℕ) : ℤ)))‖ := by
    have h0 := norm_sub_norm_le (term 0 + term (-1))
      (-((∑' k : ℕ, term ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, term (-((k + 2 : ℕ) : ℤ))))
    rw [sub_neg_eq_add, norm_neg] at h0
    linarith
  have htail_sum : ‖(∑' k : ℕ, term ((k + 1 : ℕ) : ℤ)) + ∑' k : ℕ, term (-((k + 2 : ℕ) : ℤ))‖ ≤ 2 / 19 := by
    linarith [norm_add_le (∑' k : ℕ, term ((k + 1 : ℕ) : ℤ)) (∑' k : ℕ, term (-((k + 2 : ℕ) : ℤ)))]
  linarith

end OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2

theorem AnalyticInput2 :
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.AnalyticInputs.H2 := by
  open Real Complex Metric
    OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2 in
  dsimp only [OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.AnalyticInputs.H2]
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  have hω1 : 1 ≤ ω := omega_ge_one
  have hω2 : ω ≤ 2 := omega_le_two
  have hω_pos : 0 < ω := by linarith
  have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
  have hθ_d : Differentiable ℂ θFn := differentiable_θFn
  have hθ1_d : Differentiable ℂ (deriv θFn) := hθ_d.deriv
  have hθ2_d : Differentiable ℂ (deriv (deriv θFn)) := hθ1_d.deriv
  have hexp_d : Differentiable ℂ (fun z : ℂ => Complex.exp (Real.pi * z ^ 2)) := by fun_prop
  refine ⟨hω1, hω2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Differentiable E₀
    exact hexp_d.mul (hθ_d.pow 2)
  · -- Differentiable E₁
    exact ((differentiable_const _).mul hexp_d).mul
      (((differentiable_const _).mul (hθ_d.pow 2)).add ((hθ2_d.mul hθ_d).sub (hθ1_d.pow 2)))
  · -- Differentiable E₂
    exact ((differentiable_const _).mul hexp_d).mul
      ((((differentiable_const _).add ((differentiable_const _).mul differentiable_id)).mul
        (hθ_d.pow 2)).add (hθ1_d.mul hθ_d))
  · -- Global bound on E₀
    intro z
    set a : ℤ := ⌊z.re + 1 / 2⌋
    set b₀ : ℤ := ⌊z.im + 1 / 2⌋
    set h : ℂ := z - ((a : ℂ) + (b₀ : ℂ) * Complex.I)
    have hz_eq : z = (a : ℂ) + (b₀ : ℂ) * Complex.I + h := by dsimp [h]; ring
    have him : |h.im| ≤ 1 / 2 := by
      have him_eq : h.im = z.im - (b₀ : ℝ) := by dsimp [h]; simp
      rw [him_eq, abs_le]
      have h1 := Int.floor_le (z.im + 1 / 2)
      have h2 := Int.lt_floor_add_one (z.im + 1 / 2)
      constructor <;> linarith
    have hθ_le := (norm_θFn_derivs_strip him).1
    change ‖Complex.exp (Real.pi * z ^ 2) * θFn z ^ 2‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2)
    rw [hz_eq, θFn_shift, mul_pow, ← mul_assoc, norm_mul, norm_shift_factor, norm_pow]
    calc Real.exp (Real.pi * (‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖ ^ 2 - ‖h‖ ^ 2)) *
          ‖Complex.exp (Real.pi * h ^ 2)‖ * ‖θFn h‖ ^ 2
        ≤ Real.exp (Real.pi * (‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖ ^ 2 - ‖h‖ ^ 2)) *
          Real.exp (Real.pi * ‖h‖ ^ 2) * (40 : ℝ) ^ 2 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left (norm_exp_pi_sq_le h) (Real.exp_pos _).le
          · exact pow_le_pow_left₀ (norm_nonneg _) hθ_le 2
          · positivity
          · positivity
      _ = (40 : ℝ) ^ 2 * Real.exp (Real.pi * ‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖ ^ 2) := by
          rw [← Real.exp_add, mul_comm]; congr 2; ring
      _ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖ ^ 2) := by
          exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  · -- Global bound on E₁
    intro z
    set a : ℤ := ⌊z.re + 1 / 2⌋
    set b₀ : ℤ := ⌊z.im + 1 / 2⌋
    set h : ℂ := z - ((a : ℂ) + (b₀ : ℂ) * Complex.I)
    have hz_eq : z = (a : ℂ) + (b₀ : ℂ) * Complex.I + h := by dsimp [h]; ring
    have him : |h.im| ≤ 1 / 2 := by
      have him_eq : h.im = z.im - (b₀ : ℝ) := by dsimp [h]; simp
      rw [him_eq, abs_le]
      have h1 := Int.floor_le (z.im + 1 / 2)
      have h2 := Int.lt_floor_add_one (z.im + 1 / 2)
      constructor <;> linarith
    obtain ⟨hθ0, hθ1, hθ2⟩ := norm_θFn_derivs_strip him
    change ‖-(1 / (4 * (ω : ℂ) ^ 2)) * Complex.exp (Real.pi * z ^ 2) *
        (Real.pi * θFn z ^ 2 + (deriv (deriv θFn) z * θFn z - deriv θFn z ^ 2))‖ ≤
        (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2)
    rw [hz_eq]
    set c : ℂ := (-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * h)
    have hinner :
        Real.pi * θFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) ^ 2 +
          (deriv (deriv θFn) ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) *
            θFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) -
            deriv θFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) ^ 2) =
        c ^ 2 * (Real.pi * θFn h ^ 2 + (deriv (deriv θFn) h * θFn h - deriv θFn h ^ 2)) := by
      rw [θFn_shift, deriv_θFn_shift, deriv2_θFn_shift]
      dsimp [c]; ring_nf; rw [Complex.I_sq]; ring
    rw [hinner]
    have hrearr :
        -(1 / (4 * (ω : ℂ) ^ 2)) * Complex.exp (Real.pi * ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) ^ 2) *
          (c ^ 2 * (Real.pi * θFn h ^ 2 + (deriv (deriv θFn) h * θFn h - deriv θFn h ^ 2))) =
        -(1 / (4 * (ω : ℂ) ^ 2)) *
          (Complex.exp (Real.pi * ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) ^ 2) * c ^ 2) *
          (Real.pi * θFn h ^ 2 + (deriv (deriv θFn) h * θFn h - deriv θFn h ^ 2)) := by ring
    rw [hrearr, norm_mul, norm_mul, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hω_pos.le, norm_shift_factor]
    have hcoef_le : (1 : ℝ) / (4 * ω ^ 2) ≤ 1 := by
      have : (1 : ℝ) ≤ 4 * ω ^ 2 := by nlinarith
      exact div_le_one_of_le₀ this (by positivity)
    have hpi_le : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hmid_le : ‖Real.pi * θFn h ^ 2 + (deriv (deriv θFn) h * θFn h - deriv θFn h ^ 2)‖ ≤ (10 : ℝ) ^ 6 := by
      calc ‖Real.pi * θFn h ^ 2 + (deriv (deriv θFn) h * θFn h - deriv θFn h ^ 2)‖
          ≤ ‖(Real.pi : ℂ) * θFn h ^ 2‖ + ‖deriv (deriv θFn) h * θFn h - deriv θFn h ^ 2‖ := norm_add_le _ _
        _ ≤ ‖(Real.pi : ℂ) * θFn h ^ 2‖ + (‖deriv (deriv θFn) h * θFn h‖ + ‖deriv θFn h ^ 2‖) :=
            add_le_add_right (norm_sub_le _ _) _
        _ = Real.pi * ‖θFn h‖ ^ 2 + (‖deriv (deriv θFn) h‖ * ‖θFn h‖ + ‖deriv θFn h‖ ^ 2) := by
            simp [norm_pow, Real.norm_of_nonneg Real.pi_pos.le]
        _ ≤ 4 * 40 ^ 2 + (1280 * 40 + 160 ^ 2) := by
            have h1 : Real.pi * ‖θFn h‖ ^ 2 ≤ 4 * 40 ^ 2 :=
              mul_le_mul hpi_le (pow_le_pow_left₀ (norm_nonneg _) hθ0 2) (by positivity) (by norm_num)
            have h2 : ‖deriv (deriv θFn) h‖ * ‖θFn h‖ ≤ 1280 * 40 :=
              mul_le_mul hθ2 hθ0 (norm_nonneg _) (by norm_num)
            have h3 : ‖deriv θFn h‖ ^ 2 ≤ 160 ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hθ1 2
            linarith
        _ ≤ (10 : ℝ) ^ 6 := by norm_num
    calc (1 / (4 * ω ^ 2)) *
          (Real.exp (Real.pi * (‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖ ^ 2 - ‖h‖ ^ 2)) *
            ‖Complex.exp (Real.pi * h ^ 2)‖) *
          ‖Real.pi * θFn h ^ 2 + (deriv (deriv θFn) h * θFn h - deriv θFn h ^ 2)‖
        ≤ 1 * (Real.exp (Real.pi * (‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖ ^ 2 - ‖h‖ ^ 2)) *
            Real.exp (Real.pi * ‖h‖ ^ 2)) * (10 : ℝ) ^ 6 := by
          apply mul_le_mul
          · exact mul_le_mul hcoef_le
              (mul_le_mul_of_nonneg_left (norm_exp_pi_sq_le h) (Real.exp_pos _).le)
              (by positivity) (by norm_num)
          · exact hmid_le
          · exact norm_nonneg _
          · positivity
      _ = (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖ ^ 2) := by
          rw [one_mul, ← Real.exp_add, mul_comm]; congr 2; ring
  · -- Global bound on E₂
    intro z
    set a : ℤ := ⌊z.re + 1 / 2⌋
    set b₀ : ℤ := ⌊z.im + 1 / 2⌋
    set h : ℂ := z - ((a : ℂ) + (b₀ : ℂ) * Complex.I)
    have hz_eq : z = (a : ℂ) + (b₀ : ℂ) * Complex.I + h := by dsimp [h]; ring
    have him : |h.im| ≤ 1 / 2 := by
      have him_eq : h.im = z.im - (b₀ : ℝ) := by dsimp [h]; simp
      rw [him_eq, abs_le]
      have h1 := Int.floor_le (z.im + 1 / 2)
      have h2 := Int.lt_floor_add_one (z.im + 1 / 2)
      constructor <;> linarith
    obtain ⟨hθ0, hθ1, _⟩ := norm_θFn_derivs_strip him
    have hb_le : |(b₀ : ℝ)| ≤ ‖z‖ + 1 / 2 := by
      have him_eq : (b₀ : ℝ) = z.im - h.im := by dsimp [h]; simp
      rw [him_eq]
      have h1 := abs_sub_le z.im 0 h.im
      simp only [sub_zero, zero_sub, abs_neg] at h1
      have h2 := Complex.abs_im_le_norm z
      linarith
    change ‖(1 / (2 * (ω : ℂ))) * Complex.exp (Real.pi * z ^ 2) *
        ((Real.pi / 2 + Real.pi * z) * θFn z ^ 2 + deriv θFn z * θFn z)‖ ≤
        (10 : ℝ) ^ 6 * (1 + ‖z‖) * Real.exp (Real.pi * ‖z‖ ^ 2)
    rw [hz_eq]
    set c : ℂ := (-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * h)
    have hinner :
        (Real.pi / 2 + Real.pi * ((a : ℂ) + (b₀ : ℂ) * Complex.I + h)) *
          θFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) ^ 2 +
          deriv θFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) *
            θFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) =
        c ^ 2 * ((Real.pi / 2 + Real.pi * z - 2 * Real.pi * Complex.I * (b₀ : ℂ)) * θFn h ^ 2 +
          deriv θFn h * θFn h) := by
      rw [θFn_shift, deriv_θFn_shift, ← hz_eq]
      dsimp [c]; ring
    rw [hinner]
    have hrearr :
        (1 / (2 * (ω : ℂ))) * Complex.exp (Real.pi * ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) ^ 2) *
          (c ^ 2 * ((Real.pi / 2 + Real.pi * z - 2 * Real.pi * Complex.I * (b₀ : ℂ)) * θFn h ^ 2 +
            deriv θFn h * θFn h)) =
        (1 / (2 * (ω : ℂ))) *
          (Complex.exp (Real.pi * ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) ^ 2) * c ^ 2) *
          ((Real.pi / 2 + Real.pi * z - 2 * Real.pi * Complex.I * (b₀ : ℂ)) * θFn h ^ 2 +
            deriv θFn h * θFn h) := by ring
    rw [hrearr, norm_mul, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg hω_pos.le, norm_shift_factor]
    have hcoef_le : (1 : ℝ) / (2 * ω) ≤ 1 := by
      have : (1 : ℝ) ≤ 2 * ω := by linarith
      exact div_le_one_of_le₀ this (by positivity)
    have hpi_le : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hlin_le : ‖(Real.pi : ℂ) / 2 + (Real.pi : ℂ) * z - 2 * (Real.pi : ℂ) * Complex.I * (b₀ : ℂ)‖ ≤
        12 * (1 + ‖z‖) := by
      calc ‖(Real.pi : ℂ) / 2 + (Real.pi : ℂ) * z - 2 * (Real.pi : ℂ) * Complex.I * (b₀ : ℂ)‖
          ≤ ‖(Real.pi : ℂ) / 2 + (Real.pi : ℂ) * z‖ + ‖2 * (Real.pi : ℂ) * Complex.I * (b₀ : ℂ)‖ := norm_sub_le _ _
        _ ≤ (‖(Real.pi : ℂ) / 2‖ + ‖(Real.pi : ℂ) * z‖) + ‖2 * (Real.pi : ℂ) * Complex.I * (b₀ : ℂ)‖ :=
            add_le_add_left (norm_add_le _ _) _
        _ = Real.pi / 2 + Real.pi * ‖z‖ + 2 * Real.pi * |(b₀ : ℝ)| := by
            simp [Real.norm_of_nonneg Real.pi_pos.le]
        _ ≤ 4 / 2 + 4 * ‖z‖ + 2 * 4 * (‖z‖ + 1 / 2) := by
            have h1 : Real.pi * ‖z‖ ≤ 4 * ‖z‖ := mul_le_mul_of_nonneg_right hpi_le (norm_nonneg z)
            have h2 : 2 * Real.pi * |(b₀ : ℝ)| ≤ 2 * 4 * (‖z‖ + 1 / 2) :=
              mul_le_mul (by linarith) hb_le (abs_nonneg _) (by norm_num)
            linarith
        _ ≤ 12 * (1 + ‖z‖) := by linarith [norm_nonneg z]
    have hmid_le : ‖((Real.pi : ℂ) / 2 + (Real.pi : ℂ) * z - 2 * (Real.pi : ℂ) * Complex.I * (b₀ : ℂ)) *
        θFn h ^ 2 + deriv θFn h * θFn h‖ ≤ (10 : ℝ) ^ 6 * (1 + ‖z‖) := by
      calc ‖((Real.pi : ℂ) / 2 + (Real.pi : ℂ) * z - 2 * (Real.pi : ℂ) * Complex.I * (b₀ : ℂ)) *
            θFn h ^ 2 + deriv θFn h * θFn h‖
          ≤ ‖((Real.pi : ℂ) / 2 + (Real.pi : ℂ) * z - 2 * (Real.pi : ℂ) * Complex.I * (b₀ : ℂ)) *
            θFn h ^ 2‖ + ‖deriv θFn h * θFn h‖ := norm_add_le _ _
        _ = ‖(Real.pi : ℂ) / 2 + (Real.pi : ℂ) * z - 2 * (Real.pi : ℂ) * Complex.I * (b₀ : ℂ)‖ *
            ‖θFn h‖ ^ 2 + ‖deriv θFn h‖ * ‖θFn h‖ := by rw [norm_mul, norm_pow, norm_mul]
        _ ≤ (12 * (1 + ‖z‖)) * 40 ^ 2 + 160 * 40 := by
            have h1 := mul_le_mul hlin_le (pow_le_pow_left₀ (norm_nonneg _) hθ0 2) (by positivity) (by positivity)
            have h2 := mul_le_mul hθ1 hθ0 (norm_nonneg _) (by norm_num)
            linarith
        _ ≤ (10 : ℝ) ^ 6 * (1 + ‖z‖) := by nlinarith [norm_nonneg z]
    calc (1 / (2 * ω)) *
          (Real.exp (Real.pi * (‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖ ^ 2 - ‖h‖ ^ 2)) *
            ‖Complex.exp (Real.pi * h ^ 2)‖) *
          ‖((Real.pi : ℂ) / 2 + (Real.pi : ℂ) * z - 2 * (Real.pi : ℂ) * Complex.I * (b₀ : ℂ)) *
            θFn h ^ 2 + deriv θFn h * θFn h‖
        ≤ 1 * (Real.exp (Real.pi * (‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖ ^ 2 - ‖h‖ ^ 2)) *
            Real.exp (Real.pi * ‖h‖ ^ 2)) * ((10 : ℝ) ^ 6 * (1 + ‖z‖)) := by
          apply mul_le_mul
          · exact mul_le_mul hcoef_le
              (mul_le_mul_of_nonneg_left (norm_exp_pi_sq_le h) (Real.exp_pos _).le)
              (by positivity) (by norm_num)
          · exact hmid_le
          · exact norm_nonneg _
          · positivity
      _ = (10 : ℝ) ^ 6 * (1 + ‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖) *
            Real.exp (Real.pi * ‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖ ^ 2) := by
          rw [one_mul, ← Real.exp_add, ← hz_eq]; ring_nf
  · -- Lower bound on |E₀| and quasi-periodicity on ‖h‖ ≤ 1/4
    intro a b₀ h hh
    set z₀ : ℂ := (a : ℂ) + (b₀ : ℂ) * Complex.I
    set c : ℂ := (-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * h)
    have hθ_ge : (1 / 2 : ℝ) ≤ ‖θFn h‖ := norm_θFn_ge_half hh
    have hθ_ne : θFn h ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hθ_ge; linarith
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (zpow_ne_zero a (by norm_num)) (Complex.exp_ne_zero _)
    have hexp_ne : Complex.exp (Real.pi * (z₀ + h) ^ 2) ≠ 0 := Complex.exp_ne_zero _
    have hexp_h_ne : Complex.exp (Real.pi * h ^ 2) ≠ 0 := Complex.exp_ne_zero _
    refine ⟨?_, ?_, ?_⟩
    · -- 1/10 ≤ ‖E₀ (z₀ + h)‖
      change (1 / 10 : ℝ) ≤ ‖Complex.exp (Real.pi * (z₀ + h) ^ 2) * θFn (z₀ + h) ^ 2‖
      rw [show z₀ + h = (a : ℂ) + (b₀ : ℂ) * Complex.I + h from rfl,
        θFn_shift, mul_pow, ← mul_assoc, norm_mul, norm_shift_factor, norm_pow]
      have hfactor_ge : (1 / 2 : ℝ) ≤
          Real.exp (Real.pi * (‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖ ^ 2 - ‖h‖ ^ 2)) *
            ‖Complex.exp (Real.pi * h ^ 2)‖ := by
        rw [Complex.norm_exp, ← Real.exp_add]
        have him : |h.im| ≤ 1 / 4 := le_trans (Complex.abs_im_le_norm h) hh
        have him2 : h.im ^ 2 ≤ 1 / 16 := by
          rw [← sq_abs]; exact le_trans (pow_le_pow_left₀ (abs_nonneg _) him 2) (by norm_num)
        have harg : -(1 / 2 : ℝ) ≤
            Real.pi * (‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖ ^ 2 - ‖h‖ ^ 2) + (Real.pi * h ^ 2).re := by
          have heq : (Real.pi * h ^ 2).re - Real.pi * ‖h‖ ^ 2 = -(2 * Real.pi * h.im ^ 2) := by
            rw [Complex.sq_norm]
            simp only [Complex.normSq_apply, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, sq]
            ring
          have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
          have hnn : 0 ≤ Real.pi * ‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖ ^ 2 := by positivity
          nlinarith [Real.pi_pos]
        have he_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
          have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
          have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact le_trans he_half (Real.exp_le_exp.mpr harg)
      have hθsq : (1 / 4 : ℝ) ≤ ‖θFn h‖ ^ 2 := by nlinarith
      calc (1 / 10 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) := by norm_num
        _ ≤ (Real.exp (Real.pi * (‖(a : ℂ) + (b₀ : ℂ) * Complex.I + h‖ ^ 2 - ‖h‖ ^ 2)) *
              ‖Complex.exp (Real.pi * h ^ 2)‖) *
            ‖θFn h‖ ^ 2 := mul_le_mul hfactor_ge hθsq (by norm_num) (by positivity)
    · -- E₁ (z₀ + h) / E₀ (z₀ + h) = E₁ h / E₀ h
      change (-(1 / (4 * (ω : ℂ) ^ 2)) * Complex.exp (Real.pi * (z₀ + h) ^ 2) *
          (Real.pi * θFn (z₀ + h) ^ 2 + (deriv (deriv θFn) (z₀ + h) * θFn (z₀ + h) - deriv θFn (z₀ + h) ^ 2))) /
          (Complex.exp (Real.pi * (z₀ + h) ^ 2) * θFn (z₀ + h) ^ 2) =
        (-(1 / (4 * (ω : ℂ) ^ 2)) * Complex.exp (Real.pi * h ^ 2) *
          (Real.pi * θFn h ^ 2 + (deriv (deriv θFn) h * θFn h - deriv θFn h ^ 2))) /
          (Complex.exp (Real.pi * h ^ 2) * θFn h ^ 2)
      rw [show z₀ + h = (a : ℂ) + (b₀ : ℂ) * Complex.I + h from rfl,
        θFn_shift, deriv_θFn_shift, deriv2_θFn_shift]
      have hexp_ne' : Complex.exp (Real.pi * ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) ^ 2) ≠ 0 :=
        Complex.exp_ne_zero _
      field_simp [hexp_ne', hexp_h_ne, hc_ne, hθ_ne, hω_ne]
      ring_nf
      rw [Complex.I_sq]
      ring
    · -- E₂ (z₀ + h) / E₀ (z₀ + h) = E₂ h / E₀ h + ((2*a - 2*b₀*I)/4) * (π / ω)
      change ((1 / (2 * (ω : ℂ))) * Complex.exp (Real.pi * (z₀ + h) ^ 2) *
          ((Real.pi / 2 + Real.pi * (z₀ + h)) * θFn (z₀ + h) ^ 2 + deriv θFn (z₀ + h) * θFn (z₀ + h))) /
          (Complex.exp (Real.pi * (z₀ + h) ^ 2) * θFn (z₀ + h) ^ 2) =
        ((1 / (2 * (ω : ℂ))) * Complex.exp (Real.pi * h ^ 2) *
          ((Real.pi / 2 + Real.pi * h) * θFn h ^ 2 + deriv θFn h * θFn h)) /
          (Complex.exp (Real.pi * h ^ 2) * θFn h ^ 2) +
          ((2 * (a : ℂ) - 2 * (b₀ : ℂ) * Complex.I) / 4) * ((Real.pi / ω : ℝ) : ℂ)
      rw [show z₀ + h = (a : ℂ) + (b₀ : ℂ) * Complex.I + h from rfl,
        θFn_shift, deriv_θFn_shift]
      have hexp_ne' : Complex.exp (Real.pi * ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) ^ 2) ≠ 0 :=
        Complex.exp_ne_zero _
      push_cast
      field_simp [hexp_ne', hexp_h_ne, hc_ne, hθ_ne, hω_ne]
      ring
  · -- E₂ 0 / E₀ 0 = (1/4) * (π / ω)
    have hθ0_ge : (1 / 2 : ℝ) ≤ ‖θFn 0‖ := norm_θFn_ge_half (by simp)
    have hθ0_ne : θFn 0 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hθ0_ge; linarith
    change ((1 / (2 * (ω : ℂ))) * Complex.exp (Real.pi * (0 : ℂ) ^ 2) *
        ((Real.pi / 2 + Real.pi * (0 : ℂ)) * θFn 0 ^ 2 + deriv θFn 0 * θFn 0)) /
        (Complex.exp (Real.pi * (0 : ℂ) ^ 2) * θFn 0 ^ 2) =
      (1 / 4 : ℂ) * ((Real.pi / ω : ℝ) : ℂ)
    rw [deriv_θFn_zero]
    push_cast
    field_simp [hθ0_ne, hω_ne]
    ring

end

section

-- Credit: @bigdegenenergy

namespace OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

open Real Complex MeasureTheory Filter Topology Metric

private noncomputable def θFn (z : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * z - Real.pi / 4) *
    jacobiTheta₂ (z + Complex.I / 2) Complex.I

private noncomputable def PFn (z : ℂ) : ℂ :=
  -(1 / 4 : ℂ) * (Real.pi + (deriv (deriv θFn) z * θFn z - deriv θFn z ^ 2) / θFn z ^ 2)

private noncomputable def SFn (t : ℂ) : ℂ :=
  Complex.exp (Real.pi * t ^ 2 / 2) * θFn (1 / 2 + t)

private lemma differentiable_θFn : Differentiable ℂ θFn := by
  intro z
  have h1 : DifferentiableAt ℂ (fun w => Complex.exp (Real.pi * Complex.I * w - Real.pi / 4)) z := by
    fun_prop
  have h2 : DifferentiableAt ℂ (fun w => jacobiTheta₂ (w + Complex.I / 2) Complex.I) z := by
    have hjt := differentiableAt_jacobiTheta₂_fst (z + Complex.I / 2) (by norm_num : 0 < Complex.I.im)
    exact hjt.comp z ((differentiableAt_id).add (differentiableAt_const _))
  exact h1.mul h2

private lemma differentiable_SFn : Differentiable ℂ SFn := by
  intro t
  have h1 : DifferentiableAt ℂ (fun w => Complex.exp (Real.pi * w ^ 2 / 2)) t := by fun_prop
  have h2 : DifferentiableAt ℂ (fun w => θFn (1 / 2 + w)) t :=
    (differentiable_θFn (1 / 2 + t)).comp t ((differentiableAt_const _).add differentiableAt_id)
  exact h1.mul h2

private lemma θFn_add_one (z : ℂ) : θFn (z + 1) = -θFn z := by
  dsimp [θFn]
  have h1 : (z + 1) + Complex.I / 2 = (z + Complex.I / 2) + 1 := by ring
  rw [h1, jacobiTheta₂_add_left]
  have h2 : Real.pi * Complex.I * (z + 1) - Real.pi / 4 =
      Real.pi * Complex.I + (Real.pi * Complex.I * z - Real.pi / 4) := by ring
  rw [h2, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma θFn_add_I (z : ℂ) :
    θFn (z + Complex.I) = Complex.exp (Real.pi - 2 * Real.pi * Complex.I * z) * θFn z := by
  dsimp [θFn]
  have h1 : (z + Complex.I) + Complex.I / 2 = (z + Complex.I / 2) + Complex.I := by ring
  rw [h1, jacobiTheta₂_add_left']
  rw [← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring_nf; rw [Complex.I_sq]; ring

private lemma θFn_neg (z : ℂ) : θFn (-z) = θFn z := by
  dsimp [θFn]
  have h1 : -z + Complex.I / 2 = -(z - Complex.I / 2) := by ring
  rw [h1, jacobiTheta₂_neg_left]
  have h2 := jacobiTheta₂_add_left' (z - Complex.I / 2) Complex.I
  have h3 : z - Complex.I / 2 + Complex.I = z + Complex.I / 2 := by ring
  rw [h3] at h2
  have hexp : -↑Real.pi * Complex.I * (Complex.I + 2 * (z - Complex.I / 2)) =
      -(2 * Real.pi * Complex.I * z) := by ring
  rw [hexp] at h2
  have hjt : jacobiTheta₂ (z - Complex.I / 2) Complex.I =
      Complex.exp (2 * Real.pi * Complex.I * z) * jacobiTheta₂ (z + Complex.I / 2) Complex.I := by
    rw [h2, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [hjt, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

private lemma θFn_half_zero : θFn (1 / 2) = 0 := by
  have h1 := θFn_add_one (-(1 / 2 : ℂ))
  have h2 : -(1 / 2 : ℂ) + 1 = 1 / 2 := by ring
  rw [h2, θFn_neg] at h1
  have h3 : 2 * θFn (1 / 2) = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

private lemma deriv_θFn_zero : deriv θFn 0 = 0 := by
  have hd : HasDerivAt (fun z => θFn (-z)) (-deriv θFn 0) 0 := by
    have h1 : HasDerivAt θFn (deriv θFn 0) (-0) := by simpa using (differentiable_θFn 0).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => -z) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
    have h3 := HasDerivAt.comp (0 : ℂ) h1 h2
    rw [mul_neg_one] at h3; exact h3
  have heq : (fun z => θFn (-z)) = θFn := funext θFn_neg
  rw [heq] at hd
  have h4 := hd.unique (differentiable_θFn 0).hasDerivAt
  have h5 : 2 * deriv θFn 0 = 0 := by linear_combination -h4
  exact (mul_eq_zero.mp h5).resolve_left (by norm_num)

private lemma θFn_add_int (a : ℤ) (z : ℂ) :
    θFn (z + (a : ℂ)) = (-1 : ℂ) ^ a * θFn z := by
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : z + ((n + 1 : ℤ) : ℂ) = (z + ((n : ℤ) : ℂ)) + 1 := by push_cast; ring
    rw [h1, θFn_add_one, ih, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring
  | pred n ih =>
    have h1 : z + ((-n : ℤ) : ℂ) = (z + ((-n - 1 : ℤ) : ℂ)) + 1 := by push_cast; ring
    have h2 := θFn_add_one (z + ((-n - 1 : ℤ) : ℂ))
    rw [← h1, ih] at h2
    have h3 : (-1 : ℂ) ^ (-((n : ℤ)) - 1) = -((-1 : ℂ) ^ (-(n : ℤ))) := by
      rw [zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; norm_num
    rw [h3]; linear_combination h2

private lemma θFn_add_int_I (b₀ : ℤ) (z : ℂ) :
    θFn (z + (b₀ : ℂ) * Complex.I) =
      Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z) * θFn z := by
  induction b₀ using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : z + ((n + 1 : ℤ) : ℂ) * Complex.I = (z + ((n : ℤ) : ℂ) * Complex.I) + Complex.I := by
      push_cast; ring
    rw [h1, θFn_add_I, ih, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring_nf; rw [Complex.I_sq]; ring
  | pred n ih =>
    have h1 : z + ((-n : ℤ) : ℂ) * Complex.I = (z + ((-n - 1 : ℤ) : ℂ) * Complex.I) + Complex.I := by
      push_cast; ring
    have h2 := θFn_add_I (z + ((-n - 1 : ℤ) : ℂ) * Complex.I)
    rw [← h1, ih] at h2
    apply mul_left_cancel₀ (Complex.exp_ne_zero _)
    rw [← h2, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma θFn_shift (a b₀ : ℤ) (z : ℂ) :
    θFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) =
      ((-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z)) * θFn z := by
  have h1 : (a : ℂ) + (b₀ : ℂ) * Complex.I + z = (z + (b₀ : ℂ) * Complex.I) + (a : ℂ) := by ring
  rw [h1, θFn_add_int, θFn_add_int_I]; ring

private lemma deriv_θFn_shift (a b₀ : ℤ) (z : ℂ) :
    deriv θFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) =
      ((-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z)) *
        (deriv θFn z - 2 * Real.pi * Complex.I * (b₀ : ℂ) * θFn z) := by
  let z₀ : ℂ := (a : ℂ) + (b₀ : ℂ) * Complex.I
  let c : ℂ → ℂ := fun w =>
    (-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * w)
  have hc_deriv : HasDerivAt c (-(2 * Real.pi * Complex.I * (b₀ : ℂ)) * c z) z := by
    have hlin : HasDerivAt (fun w => Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * w)
        (-(2 * Real.pi * Complex.I * (b₀ : ℂ))) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * (b₀ : ℂ))).const_sub (Real.pi * (b₀ : ℂ) ^ 2)
    have hexp := hlin.cexp.const_mul ((-1 : ℂ) ^ a)
    have hval : (-1 : ℂ) ^ a * (Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z) *
        -(2 * Real.pi * Complex.I * (b₀ : ℂ))) = -(2 * Real.pi * Complex.I * (b₀ : ℂ)) * c z := by
      dsimp [c]; ring
    rwa [hval] at hexp
  have h1 : HasDerivAt (fun w => θFn (z₀ + w)) (deriv θFn (z₀ + z)) z := by
    have hc := (differentiable_θFn (z₀ + z)).hasDerivAt.comp z ((hasDerivAt_id z).const_add z₀)
    rw [mul_one] at hc; exact hc
  have h2 := hc_deriv.mul (differentiable_θFn z).hasDerivAt
  have hfun : (fun w => θFn (z₀ + w)) = (fun w => c w * θFn w) := funext fun w => θFn_shift a b₀ w
  rw [hfun] at h1
  have heq := h1.unique h2
  dsimp [z₀, c] at heq ⊢; linear_combination heq

private lemma deriv2_θFn_shift (a b₀ : ℤ) (z : ℂ) :
    deriv (deriv θFn) ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) =
      ((-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z)) *
        (deriv (deriv θFn) z - 4 * Real.pi * Complex.I * (b₀ : ℂ) * deriv θFn z -
          4 * Real.pi ^ 2 * (b₀ : ℂ) ^ 2 * θFn z) := by
  let z₀ : ℂ := (a : ℂ) + (b₀ : ℂ) * Complex.I
  let c : ℂ → ℂ := fun w =>
    (-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * w)
  have hc_deriv : HasDerivAt c (-(2 * Real.pi * Complex.I * (b₀ : ℂ)) * c z) z := by
    have hlin : HasDerivAt (fun w => Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * w)
        (-(2 * Real.pi * Complex.I * (b₀ : ℂ))) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * (b₀ : ℂ))).const_sub (Real.pi * (b₀ : ℂ) ^ 2)
    have hexp := hlin.cexp.const_mul ((-1 : ℂ) ^ a)
    have hval : (-1 : ℂ) ^ a * (Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z) *
        -(2 * Real.pi * Complex.I * (b₀ : ℂ))) = -(2 * Real.pi * Complex.I * (b₀ : ℂ)) * c z := by
      dsimp [c]; ring
    rwa [hval] at hexp
  have hd_diff : Differentiable ℂ (deriv θFn) := differentiable_θFn.deriv
  have h1 : HasDerivAt (fun w => deriv θFn (z₀ + w)) (deriv (deriv θFn) (z₀ + z)) z := by
    have hc := (hd_diff (z₀ + z)).hasDerivAt.comp z ((hasDerivAt_id z).const_add z₀)
    rw [mul_one] at hc; exact hc
  have hinner : HasDerivAt (fun w => deriv θFn w - 2 * Real.pi * Complex.I * (b₀ : ℂ) * θFn w)
      (deriv (deriv θFn) z - 2 * Real.pi * Complex.I * (b₀ : ℂ) * deriv θFn z) z :=
    (hd_diff z).hasDerivAt.sub ((differentiable_θFn z).hasDerivAt.const_mul _)
  have h2 := hc_deriv.mul hinner
  have hfun : (fun w => deriv θFn (z₀ + w)) =
      (fun w => c w * (deriv θFn w - 2 * Real.pi * Complex.I * (b₀ : ℂ) * θFn w)) :=
    funext fun w => deriv_θFn_shift a b₀ w
  rw [hfun] at h1
  have heq := h1.unique h2
  dsimp [z₀, c] at heq ⊢
  rw [heq]; ring_nf; rw [Complex.I_sq]; ring

private lemma PFn_shift (a b₀ : ℤ) (z : ℂ) (hθ : θFn z ≠ 0) :
    PFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) = PFn z := by
  dsimp [PFn]
  rw [θFn_shift, deriv_θFn_shift, deriv2_θFn_shift]
  set c : ℂ := (-1 : ℂ) ^ a * Complex.exp (Real.pi * (b₀ : ℂ) ^ 2 - 2 * Real.pi * Complex.I * (b₀ : ℂ) * z)
  have hc_ne : c ≠ 0 := mul_ne_zero (zpow_ne_zero a (by norm_num)) (Complex.exp_ne_zero _)
  field_simp [hc_ne, hθ]
  ring_nf; rw [Complex.I_sq]; ring

private lemma PFn_neg (z : ℂ) : PFn (-z) = PFn z := by
  have h1 : ∀ w, deriv θFn (-w) = -deriv θFn w := by
    intro w
    have hd1 : HasDerivAt (fun u => θFn (-u)) (-deriv θFn (-w)) w := by
      have hc := (differentiable_θFn (-w)).hasDerivAt.comp w (hasDerivAt_id w).neg
      rw [mul_neg_one] at hc; exact hc
    have hfun : (fun u => θFn (-u)) = θFn := funext θFn_neg
    rw [hfun] at hd1
    have heq := hd1.unique (differentiable_θFn w).hasDerivAt
    linear_combination -heq
  have h2 : deriv (deriv θFn) (-z) = deriv (deriv θFn) z := by
    have hd1 : HasDerivAt (fun u => deriv θFn (-u)) (-deriv (deriv θFn) (-z)) z := by
      have hc := (differentiable_θFn.deriv (-z)).hasDerivAt.comp z (hasDerivAt_id z).neg
      rw [mul_neg_one] at hc; exact hc
    have hfun : (fun u => deriv θFn (-u)) = (fun u => -deriv θFn u) := funext h1
    rw [hfun] at hd1
    have heq := hd1.unique (differentiable_θFn.deriv z).hasDerivAt.neg
    linear_combination -heq
  dsimp [PFn]
  rw [θFn_neg, h1 z, h2]
  ring

private lemma θFn_eq_tsum (z : ℂ) :
    θFn z = ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z -
      Real.pi * ((n : ℂ) + 1 / 2) ^ 2) := by
  dsimp [θFn]
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  dsimp [jacobiTheta₂_term]
  rw [← Complex.exp_add]
  congr 1; ring_nf; rw [Complex.I_sq]; ring

private lemma summable_θFn_term (z : ℂ) :
    Summable (fun n : ℤ => ‖Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z -
      Real.pi * ((n : ℂ) + 1 / 2) ^ 2)‖) := by
  have hs := ((summable_jacobiTheta₂_term_iff (z + Complex.I / 2) Complex.I).mpr (by simp)).norm
  refine (hs.mul_left ‖Complex.exp (Real.pi * Complex.I * z - Real.pi / 4)‖).congr fun n => ?_
  rw [← norm_mul]
  congr 1; dsimp [jacobiTheta₂_term]; rw [← Complex.exp_add]; congr 1; ring_nf; rw [Complex.I_sq]; ring

private lemma θFn_conj (z : ℂ) : starRingEnd ℂ (θFn z) = θFn (starRingEnd ℂ z) := by
  rw [θFn_eq_tsum, θFn_eq_tsum, conj_tsum]
  let e : ℤ ≃ ℤ :=
    { toFun := fun n => -n - 1
      invFun := fun n => -n - 1
      left_inv := fun n => by dsimp; omega
      right_inv := fun n => by dsimp; omega }
  rw [← e.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [← Complex.exp_conj]
  congr 1
  simp only [e, Equiv.coe_fn_mk, map_sub, map_mul, map_add, map_pow, map_div₀, map_ofNat,
    map_one, Complex.conj_ofReal, Complex.conj_I, Int.cast_sub, Int.cast_neg, Int.cast_one,
    map_neg, map_intCast]
  ring

private lemma deriv_conj_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hconj : ∀ z, starRingEnd ℂ (f z) = f (starRingEnd ℂ z)) (z : ℂ) :
    starRingEnd ℂ (deriv f z) = deriv f (starRingEnd ℂ z) := by
  have ht1 : Filter.Tendsto (fun t : ℝ => (f (z + (t : ℂ)) - f z) / (t : ℂ))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (deriv f z)) := by
    have h0 := hasDerivAt_iff_tendsto_slope_zero.mp (hf z).hasDerivAt
    have hcomp : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr ht
    have hc := h0.comp hcomp
    simp only [Function.comp_def, smul_eq_mul, ← div_eq_inv_mul] at hc
    exact hc
  have ht2 : Filter.Tendsto (fun t : ℝ => (f (starRingEnd ℂ z + (t : ℂ)) - f (starRingEnd ℂ z)) / (t : ℂ))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (deriv f (starRingEnd ℂ z))) := by
    have h0 := hasDerivAt_iff_tendsto_slope_zero.mp (hf (starRingEnd ℂ z)).hasDerivAt
    have hcomp : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr ht
    have hc := h0.comp hcomp
    simp only [Function.comp_def, smul_eq_mul, ← div_eq_inv_mul] at hc
    exact hc
  have ht1' := (Complex.continuous_conj.continuousAt.tendsto).comp ht1
  have hfun : (fun t : ℝ => starRingEnd ℂ ((f (z + (t : ℂ)) - f z) / (t : ℂ))) =
      (fun t : ℝ => (f (starRingEnd ℂ z + (t : ℂ)) - f (starRingEnd ℂ z)) / (t : ℂ)) := by
    ext t
    simp only [map_div₀, map_sub, hconj, map_add, Complex.conj_ofReal]
  rw [Function.comp_def, hfun] at ht1'
  exact tendsto_nhds_unique ht1' ht2

private lemma PFn_conj (z : ℂ) : starRingEnd ℂ (PFn z) = PFn (starRingEnd ℂ z) := by
  have hd1 : ∀ w, starRingEnd ℂ (deriv θFn w) = deriv θFn (starRingEnd ℂ w) :=
    deriv_conj_eq differentiable_θFn θFn_conj
  have hd2 : ∀ w, starRingEnd ℂ (deriv (deriv θFn) w) = deriv (deriv θFn) (starRingEnd ℂ w) :=
    deriv_conj_eq differentiable_θFn.deriv hd1
  dsimp [PFn]
  simp only [map_mul, map_neg, map_div₀, map_one, map_ofNat, map_add, map_sub, map_pow,
    Complex.conj_ofReal, θFn_conj, hd1, hd2]

private lemma θFn_eq_tsum_cos (z : ℂ) :
    θFn z = ∑' k : ℕ, 2 * Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
      Complex.cos ((2 * (k : ℂ) + 1) * Real.pi * z) := by
  rw [θFn_eq_tsum]
  let term : ℤ → ℂ := fun n =>
    Complex.exp (Real.pi * Complex.I * (2 * (n : ℂ) + 1) * z - Real.pi * ((n : ℂ) + 1 / 2) ^ 2)
  have hs := (summable_θFn_term z).of_norm
  have hs1 : Summable (fun k : ℕ => term (k : ℤ)) :=
    hs.comp_injective (fun a b h => by exact_mod_cast h)
  have hs2 : Summable (fun k : ℕ => term (-(k : ℤ) - 1)) :=
    hs.comp_injective (fun a b h => by omega)
  have hsplit : ∑' n : ℤ, term n = (∑' k : ℕ, term (k : ℤ)) + ∑' k : ℕ, term (-(k : ℤ) - 1) := by
    have h := tsum_of_nat_of_neg_add_one (f := term) hs1
      (hs.comp_injective (fun a b h => by omega))
    convert h using 2
    congr 1; ext k; congr 1; omega
  rw [hsplit, ← Summable.tsum_add hs1 hs2]
  refine tsum_congr fun k => ?_
  dsimp [term]
  rw [Complex.cos, Int.cast_natCast]
  have h1 : Real.pi * Complex.I * (2 * (k : ℂ) + 1) * z - Real.pi * ((k : ℂ) + 1 / 2) ^ 2 =
      -Real.pi * ((k : ℂ) + 1 / 2) ^ 2 + (2 * (k : ℂ) + 1) * Real.pi * z * Complex.I := by ring
  have h2 : Real.pi * Complex.I * (2 * (-(k : ℤ) - 1 : ℤ) + 1) * z -
      Real.pi * ((-(k : ℤ) - 1 : ℤ) + 1 / 2) ^ 2 =
      -Real.pi * ((k : ℂ) + 1 / 2) ^ 2 + -((2 * (k : ℂ) + 1) * Real.pi * z) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add]
  ring

private lemma exp_neg_pi_lt : Real.exp (-Real.pi) < 1 / 20 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he2718 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (20 : ℝ) < Real.exp 3 := by
    have h3 : (2718 / 1000 : ℝ) ^ 3 < Real.exp 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he2718 (by norm_num) (by norm_num)
    have h4 : (20 : ℝ) < (2718 / 1000 : ℝ) ^ 3 := by norm_num
    linarith
  have hepi : (20 : ℝ) < Real.exp Real.pi := lt_trans he3 (Real.exp_lt_exp.mpr hpi)
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos Real.pi) (by norm_num)]
  linarith

private lemma exp_neg_pi_div_four_ge : (44 / 100 : ℝ) ≤ Real.exp (-Real.pi / 4) := by
  have hpi : Real.pi < 32 / 10 := by linarith [Real.pi_lt_d2]
  have harg : -(4 / 5 : ℝ) ≤ -Real.pi / 4 := by linarith
  have he45 : (44 / 100 : ℝ) ≤ Real.exp (-(4 / 5 : ℝ)) := by
    rw [Real.exp_neg]
    have hlt : Real.exp (4 / 5 : ℝ) ≤ 100 / 44 := by
      have he : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have hpow : (Real.exp (4 / 5 : ℝ)) ^ 5 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 : Real.exp 4 < (100 / 44 : ℝ) ^ 5 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc (Real.exp 1) ^ 4 < (272 / 100 : ℝ) ^ 4 :=
              pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
          _ < (100 / 44 : ℝ) ^ 5 := by norm_num
      by_contra hgt; push Not at hgt
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100 / 44) hgt.le 5; linarith
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]; linarith
  exact le_trans he45 (Real.exp_le_exp.mpr harg)

private lemma norm_cos_le_exp (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.cos, neg_mul]
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    have : (w * Complex.I).re = -w.im := by simp
    rw [this]; linarith [neg_le_abs w.im, Complex.abs_im_le_norm w]
  have h2 : ‖Complex.exp (-(w * Complex.I))‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    have : (-(w * Complex.I)).re = w.im := by simp
    rw [this]; linarith [le_abs_self w.im, Complex.abs_im_le_norm w]
  calc ‖(Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2‖
      = ‖Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))‖ / 2 := by
          rw [norm_div, Complex.norm_ofNat]
    _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by
          linarith [norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-(w * Complex.I)))]
    _ = Real.exp ‖w‖ := by ring

private lemma norm_sin_le_mul_exp (w : ℂ) : ‖Complex.sin w‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have h := (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.sin) (f' := Complex.cos) (C := Real.exp ‖w‖)
    (fun z _ => (Complex.hasDerivAt_sin z).hasDerivWithinAt)
    (fun z hz => le_trans (norm_cos_le_exp z) (Real.exp_le_exp.mpr (by simpa [Metric.mem_closedBall] using hz)))
    (Metric.mem_closedBall_self (norm_nonneg w))
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
  simpa [Complex.sin_zero, mul_comm] using h

private lemma norm_sin_sub_self_le (w : ℂ) : ‖Complex.sin w - w‖ ≤ ‖w‖ ^ 3 * Real.exp ‖w‖ := by
  have hcos : ∀ z : ℂ, ‖z‖ ≤ ‖w‖ → ‖Complex.cos z - 1‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
    intro z hz
    have h1 := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Complex.cos) (f' := fun u => -Complex.sin u) (C := ‖w‖ * Real.exp ‖w‖)
      (fun u _ => (Complex.hasDerivAt_cos u).hasDerivWithinAt)
      (fun u hu => by
        have hu' : ‖u‖ ≤ ‖w‖ := le_trans (by simpa [Metric.mem_closedBall] using hu) hz
        rw [norm_neg]
        exact le_trans (norm_sin_le_mul_exp u)
          (mul_le_mul hu' (Real.exp_le_exp.mpr hu') (Real.exp_pos _).le (norm_nonneg w)))
      (Metric.mem_closedBall_self (norm_nonneg z))
      (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
    simp only [Complex.cos_zero, sub_zero] at h1
    calc ‖Complex.cos z - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ * ‖z‖ := h1
      _ ≤ ‖w‖ * Real.exp ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = ‖w‖ ^ 2 * Real.exp ‖w‖ := by ring
  have h2 := (convex_closedBall (0 : ℂ) ‖w‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => Complex.sin z - z) (f' := fun z => Complex.cos z - 1)
    (C := ‖w‖ ^ 2 * Real.exp ‖w‖)
    (fun z _ => ((Complex.hasDerivAt_sin z).sub (hasDerivAt_id z)).hasDerivWithinAt)
    (fun z hz => hcos z (by simpa [Metric.mem_closedBall] using hz))
    (Metric.mem_closedBall_self (norm_nonneg w))
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
  simp only [Complex.sin_zero, sub_zero] at h2
  calc ‖Complex.sin w - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ * ‖w‖ := h2
    _ = ‖w‖ ^ 3 * Real.exp ‖w‖ := by ring

private lemma cos_add_nat_mul_pi_c (z : ℂ) (k : ℕ) :
    Complex.cos (z + (k : ℂ) * Real.pi) = (-1 : ℂ) ^ k * Complex.cos z := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h1 : z + ((n + 1 : ℕ) : ℂ) * Real.pi = (z + (n : ℂ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [h1, Complex.cos_add_pi, ih, pow_succ]
    ring

private lemma θFn_half_add_eq_tsum_sin (t : ℂ) :
    θFn (1 / 2 + t) = ∑' k : ℕ, (-2) * ((-1 : ℂ) ^ k) *
      Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
      Complex.sin ((2 * (k : ℂ) + 1) * Real.pi * t) := by
  rw [θFn_eq_tsum_cos]
  refine tsum_congr fun k => ?_
  have harg : (2 * (k : ℂ) + 1) * Real.pi * (1 / 2 + t) =
      ((2 * (k : ℂ) + 1) * Real.pi * t + Real.pi / 2) + (k : ℂ) * Real.pi := by ring
  rw [harg, cos_add_nat_mul_pi_c, Complex.cos_add_pi_div_two]
  ring

private lemma norm_θFn_half_sin_ge {t : ℂ} (ht : ‖t‖ ≤ 1 / 10) :
    (3 / 4 : ℝ) * (Real.pi * ‖t‖) ≤ ‖Complex.sin (Real.pi * t)‖ := by
  have hsub := norm_sin_sub_self_le (Real.pi * t)
  have hwn : ‖(Real.pi : ℂ) * t‖ = Real.pi * ‖t‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hwn] at hsub
  have hw_le : Real.pi * ‖t‖ ≤ 32 / 100 := by
    have hpi : Real.pi < 32 / 10 := by linarith [Real.pi_lt_d2]
    nlinarith [norm_nonneg t]
  have hexp_le : Real.exp (Real.pi * ‖t‖) ≤ 2 := by
    have h1 : Real.exp (Real.pi * ‖t‖) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith
  have hcub : (Real.pi * ‖t‖) ^ 3 * Real.exp (Real.pi * ‖t‖) ≤ (1 / 4 : ℝ) * (Real.pi * ‖t‖) := by
    have hsq : (Real.pi * ‖t‖) ^ 2 * Real.exp (Real.pi * ‖t‖) ≤ 1 / 4 := by
      have : (Real.pi * ‖t‖) ^ 2 ≤ (32 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hw_le 2
      nlinarith [Real.exp_pos (Real.pi * ‖t‖)]
    calc (Real.pi * ‖t‖) ^ 3 * Real.exp (Real.pi * ‖t‖)
        = ((Real.pi * ‖t‖) ^ 2 * Real.exp (Real.pi * ‖t‖)) * (Real.pi * ‖t‖) := by ring
      _ ≤ (1 / 4 : ℝ) * (Real.pi * ‖t‖) := mul_le_mul_of_nonneg_right hsq (by positivity)
  have htri := norm_sub_norm_le ((Real.pi : ℂ) * t) (Complex.sin ((Real.pi : ℂ) * t))
  rw [hwn, norm_sub_rev] at htri; linarith

private lemma norm_θFn_half_term_le (t : ℂ) (k : ℕ) :
    ‖(-2) * ((-1 : ℂ) ^ k) * Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
      Complex.sin ((2 * (k : ℂ) + 1) * Real.pi * t)‖ ≤
    2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) *
      ((2 * (k : ℝ) + 1) * Real.exp (-Real.pi * ((k : ℝ) ^ 2 + (k : ℝ)) +
        (2 * (k : ℝ) + 1) * Real.pi * ‖t‖)) := by
  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, norm_neg, norm_one,
    one_pow, mul_one, Complex.norm_exp]
  have hre : (-(Real.pi : ℂ) * ((k : ℂ) + 1 / 2) ^ 2).re =
      -Real.pi / 4 + (-Real.pi * ((k : ℝ) ^ 2 + (k : ℝ))) := by
    rw [show -(Real.pi : ℂ) * ((k : ℂ) + 1 / 2) ^ 2 =
        (((-Real.pi / 4 + (-Real.pi * ((k : ℝ) ^ 2 + (k : ℝ))) : ℝ) : ℂ)) by push_cast; ring,
      Complex.ofReal_re]
  rw [hre, Real.exp_add]
  have hsin := norm_sin_le_mul_exp ((2 * (k : ℂ) + 1) * Real.pi * t)
  have harg_norm : ‖(2 * (k : ℂ) + 1) * Real.pi * t‖ = (2 * (k : ℝ) + 1) * Real.pi * ‖t‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have h1 : ‖(2 * (k : ℂ) + 1)‖ = 2 * (k : ℝ) + 1 := by
      have : (2 * (k : ℂ) + 1) = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h1]
  rw [harg_norm] at hsin
  calc 2 * (Real.exp (-Real.pi / 4) * Real.exp (-Real.pi * ((k : ℝ) ^ 2 + (k : ℝ)))) *
        ‖Complex.sin ((2 * (k : ℂ) + 1) * Real.pi * t)‖
      ≤ 2 * (Real.exp (-Real.pi / 4) * Real.exp (-Real.pi * ((k : ℝ) ^ 2 + (k : ℝ)))) *
        ((2 * (k : ℝ) + 1) * Real.pi * ‖t‖ * Real.exp ((2 * (k : ℝ) + 1) * Real.pi * ‖t‖)) :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
    _ = 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) *
        ((2 * (k : ℝ) + 1) * (Real.exp (-Real.pi * ((k : ℝ) ^ 2 + (k : ℝ))) *
          Real.exp ((2 * (k : ℝ) + 1) * Real.pi * ‖t‖))) := by ring
    _ = 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) *
        ((2 * (k : ℝ) + 1) * Real.exp (-Real.pi * ((k : ℝ) ^ 2 + (k : ℝ)) +
          (2 * (k : ℝ) + 1) * Real.pi * ‖t‖)) := by rw [← Real.exp_add]

private lemma norm_θFn_half_add_ge {t : ℂ} (ht : ‖t‖ ≤ 1 / 10) :
    (1 : ℝ) * ‖t‖ ≤ ‖θFn (1 / 2 + t)‖ := by
  rw [θFn_half_add_eq_tsum_sin]
  let f : ℕ → ℂ := fun k => (-2) * ((-1 : ℂ) ^ k) *
    Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
    Complex.sin ((2 * (k : ℂ) + 1) * Real.pi * t)
  have hf_tail : ∀ k : ℕ, ‖f (k + 1)‖ ≤ 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) *
      ((3 / 20 : ℝ) ^ (k + 1)) := by
    intro k
    refine le_trans (norm_θFn_half_term_le t (k + 1)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h2k : 2 * ((k + 1 : ℕ) : ℝ) + 1 ≤ (3 : ℝ) ^ (k + 1) := by
      induction k with
      | zero => norm_num
      | succ j ih => push_cast at ih ⊢; rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (j + 1)]
    have hexp : Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) +
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * ‖t‖) ≤ (1 / 20 : ℝ) ^ (k + 1) := by
      have harg : -Real.pi * (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ)) +
          (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * ‖t‖ ≤ -Real.pi * ((k + 1 : ℕ) : ℝ) := by
        have h1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * ‖t‖ ≤
            (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 10) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
        have hpoly : ((k + 1 : ℕ) : ℝ) + (2 * ((k + 1 : ℕ) : ℝ) + 1) * (1 / 10) ≤
            ((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) := by
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          push_cast; nlinarith
        nlinarith [Real.pi_pos, h1, hpoly]
      calc Real.exp _ ≤ Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (-Real.pi)) ^ (k + 1) := by rw [mul_comm, Real.exp_nat_mul]
        _ ≤ (1 / 20 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_lt.le _
    calc (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.exp _
        ≤ (3 : ℝ) ^ (k + 1) * (1 / 20 : ℝ) ^ (k + 1) := mul_le_mul h2k hexp (Real.exp_pos _).le (by positivity)
      _ = (3 / 20 : ℝ) ^ (k + 1) := by rw [← mul_pow]; norm_num
  have hgeom : Summable (fun k : ℕ => (3 / 20 : ℝ) ^ (k + 1)) :=
    ((summable_geometric_of_lt_one (r := (3 / 20 : ℝ)) (by norm_num) (by norm_num)).mul_left (3 / 20 : ℝ)).congr
      fun k => by rw [pow_succ']
  have hf_sum_tail : Summable (fun k : ℕ => ‖f (k + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf_tail (hgeom.mul_left _)
  have hf_sum : Summable f := ((summable_nat_add_iff (f := fun k => ‖f k‖) 1).mp hf_sum_tail).of_norm
  have htail_le : ‖∑' k : ℕ, f (k + 1)‖ ≤
      2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) * (3 / 17 : ℝ) := by
    have hgeom_val : ∑' k : ℕ, (3 / 20 : ℝ) ^ (k + 1) = 3 / 17 := by
      have h1 : ∑' k : ℕ, (3 / 20 : ℝ) ^ (k + 1) = (3 / 20 : ℝ) * ∑' k : ℕ, (3 / 20 : ℝ) ^ k := by
        rw [← tsum_mul_left]; congr 1; ext k; rw [pow_succ']
      rw [h1, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    calc ‖∑' k : ℕ, f (k + 1)‖ ≤ ∑' k : ℕ, ‖f (k + 1)‖ := norm_tsum_le_tsum_norm hf_sum_tail
      _ ≤ ∑' k : ℕ, 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) * (3 / 20 : ℝ) ^ (k + 1) :=
          Summable.tsum_le_tsum hf_tail hf_sum_tail (hgeom.mul_left _)
      _ = 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) * (3 / 17 : ℝ) := by rw [tsum_mul_left, hgeom_val]
  have hf0_ge : 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) * (3 / 4 : ℝ) ≤ ‖f 0‖ := by
    have hf0_eq : ‖f 0‖ = 2 * Real.exp (-Real.pi / 4) * ‖Complex.sin (Real.pi * t)‖ := by
      dsimp [f]
      simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_add, one_mul, norm_mul, norm_neg,
        Complex.norm_ofNat, Complex.norm_exp]
      congr 2
      rw [show -(Real.pi : ℂ) * (1 / 2 : ℂ) ^ 2 = ((-Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    rw [hf0_eq]
    calc 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) * (3 / 4 : ℝ)
        = 2 * Real.exp (-Real.pi / 4) * ((3 / 4 : ℝ) * (Real.pi * ‖t‖)) := by ring
      _ ≤ 2 * Real.exp (-Real.pi / 4) * ‖Complex.sin (Real.pi * t)‖ :=
          mul_le_mul_of_nonneg_left (norm_θFn_half_sin_ge ht) (by positivity)
  change (1 : ℝ) * ‖t‖ ≤ ‖∑' k : ℕ, f k‖
  rw [Summable.tsum_eq_zero_add hf_sum]
  have htri : ‖f 0‖ - ‖∑' k : ℕ, f (k + 1)‖ ≤ ‖f 0 + ∑' k : ℕ, f (k + 1)‖ := by
    have := norm_sub_norm_le (f 0) (-(∑' k : ℕ, f (k + 1))); simpa [sub_neg_eq_add] using this
  have hdiff : 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) * (3 / 4 - 3 / 17 : ℝ) ≤
      ‖f 0 + ∑' k : ℕ, f (k + 1)‖ := by linarith
  have hcoef : (1 : ℝ) ≤ 2 * Real.exp (-Real.pi / 4) * Real.pi * (3 / 4 - 3 / 17 : ℝ) := by
    have h1 := exp_neg_pi_div_four_ge; have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three; nlinarith
  calc 1 * ‖t‖ ≤ (2 * Real.exp (-Real.pi / 4) * Real.pi * (3 / 4 - 3 / 17 : ℝ)) * ‖t‖ :=
        mul_le_mul_of_nonneg_right hcoef (norm_nonneg t)
    _ = 2 * Real.exp (-Real.pi / 4) * (Real.pi * ‖t‖) * (3 / 4 - 3 / 17 : ℝ) := by ring
    _ ≤ ‖f 0 + ∑' k : ℕ, f (k + 1)‖ := hdiff

private lemma deriv_SFn_zero_ne : deriv SFn 0 ≠ 0 := by
  have hd : HasDerivAt SFn (deriv SFn 0) 0 := (differentiable_SFn 0).hasDerivAt
  have hSF0 : SFn 0 = 0 := by dsimp [SFn]; rw [add_zero, θFn_half_zero, mul_zero]
  have htend : Filter.Tendsto (fun t : ℂ => ‖(SFn t - SFn 0) / t‖) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds ‖deriv SFn 0‖) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hd).norm
  have hge : ∀ᶠ t : ℂ in nhdsWithin 0 {(0 : ℂ)}ᶜ, (1 / 2 : ℝ) ≤ ‖(SFn t - SFn 0) / t‖ := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 10))),
      self_mem_nhdsWithin] with t ht hne
    have ht10 : ‖t‖ ≤ 1 / 10 := (by simpa [Metric.mem_ball] using ht : ‖t‖ < 1 / 10).le
    have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr hne
    rw [hSF0, sub_zero, norm_div]; dsimp [SFn]; rw [norm_mul, Complex.norm_exp]
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (Real.pi * t ^ 2 / 2).re := by
      have hre_ge : -(1 / 2 : ℝ) ≤ (Real.pi * t ^ 2 / 2).re := by
        have h1 : |(Real.pi * t ^ 2 / 2).re| ≤ ‖(Real.pi : ℂ) * t ^ 2 / 2‖ := Complex.abs_re_le_norm _
        have h2 : ‖(Real.pi : ℂ) * t ^ 2 / 2‖ ≤ 1 / 2 := by
          rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
          have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
          have hsq : ‖t‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg t) ht10 2
          nlinarith
        linarith [(abs_le.mp (le_trans h1 h2)).1]
      have he_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
        have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact le_trans he_half (Real.exp_le_exp.mpr hre_ge)
    rw [le_div_iff₀ ht_pos]
    have hmul := mul_le_mul hexp_ge (norm_θFn_half_add_ge ht10) (by positivity) (by positivity)
    linarith
  have hlim_ge : (1 / 2 : ℝ) ≤ ‖deriv SFn 0‖ := ge_of_tendsto htend hge
  intro h0; rw [h0, norm_zero] at hlim_ge; linarith

private lemma exp_neg_three_fourths_pi_le : Real.exp (-(3 / 4 : ℝ) * Real.pi) ≤ 1 / 9 := by
  have hpow4 : (Real.exp (-(3 / 4 : ℝ) * Real.pi)) ^ 4 = (Real.exp (-Real.pi)) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
  have hlt : (Real.exp (-(3 / 4 : ℝ) * Real.pi)) ^ 4 < (1 / 9 : ℝ) ^ 4 := by
    rw [hpow4]
    calc (Real.exp (-Real.pi)) ^ 3 < (1 / 20 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ exp_neg_pi_lt (Real.exp_pos _).le (by norm_num)
      _ < (1 / 9 : ℝ) ^ 4 := by norm_num
  by_contra hgt; push Not at hgt
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 9) hgt.le 4; linarith

private lemma sinh_ge_self {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hmono : MonotoneOn (fun x : ℝ => Real.sinh x - x) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x _ => by
      have hd : HasDerivAt (fun t : ℝ => Real.sinh t - t) (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]; linarith [Real.one_le_cosh x]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have h1 := hmono h0 hu hu
  simpa [Real.sinh_zero] using h1

private lemma cos_pi_re_im (z : ℂ) :
    (Complex.cos (Real.pi * z)).re = Real.cos (Real.pi * z.re) * Real.cosh (Real.pi * z.im) ∧
    (Complex.cos (Real.pi * z)).im = -Real.sin (Real.pi * z.re) * Real.sinh (Real.pi * z.im) ∧
    ‖Complex.cos (Real.pi * z)‖ ^ 2 = Real.cos (Real.pi * z.re) ^ 2 + Real.sinh (Real.pi * z.im) ^ 2 := by
  have hcos_re : (Complex.cos (Real.pi * z)).re = Real.cos (Real.pi * z.re) * Real.cosh (Real.pi * z.im) := by
    rw [Complex.cos, Real.cosh_eq]
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.exp_re, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, mul_one, mul_zero, zero_sub]
    rw [Real.cos_neg]; ring
  have hcos_im : (Complex.cos (Real.pi * z)).im = -Real.sin (Real.pi * z.re) * Real.sinh (Real.pi * z.im) := by
    rw [Complex.cos, Real.sinh_eq]
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.exp_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, mul_one, mul_zero, zero_sub]
    rw [Real.sin_neg]; ring
  refine ⟨hcos_re, hcos_im, ?_⟩
  rw [Complex.sq_norm, Complex.normSq_apply, hcos_re, hcos_im]
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * z.re)
  have hch := Real.cosh_sq_sub_sinh_sq (Real.pi * z.im)
  nlinarith

private lemma θFn_ne_zero_fund_quad {z : ℂ} (hx0 : 0 ≤ z.re) (hx1 : z.re ≤ 1 / 2)
    (hy0 : 0 ≤ z.im) (hy1 : z.im ≤ 1 / 2) (hne : z ≠ 1 / 2) : θFn z ≠ 0 := by
  by_cases hclose : ‖z - 1 / 2‖ ≤ 1 / 10
  · have hge := norm_θFn_half_add_ge hclose
    have hrew : (1 / 2 : ℂ) + (z - 1 / 2) = z := by ring
    rw [hrew] at hge
    intro h0; rw [h0, norm_zero] at hge
    have hpos : 0 < ‖z - 1 / 2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    linarith
  · push Not at hclose
    rw [θFn_eq_tsum_cos]
    let g : ℕ → ℂ := fun k => 2 * Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
      Complex.cos ((2 * (k : ℂ) + 1) * Real.pi * z)
    have hg_norm : ∀ k : ℕ, ‖g (k + 1)‖ ≤
        2 * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 +
          (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im) := by
      intro k; dsimp [g]
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
      have hre : (-(Real.pi : ℂ) * (((k + 1 : ℕ) : ℂ) + 1 / 2) ^ 2).re =
          -Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 := by
        rw [show -(Real.pi : ℂ) * (((k + 1 : ℕ) : ℂ) + 1 / 2) ^ 2 =
            (((-Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ)) by push_cast; ring,
          Complex.ofReal_re]
      rw [hre]
      have hcos_bd : ‖Complex.cos ((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z)‖ ≤
          Real.exp ((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im) := by
        rw [Complex.cos, neg_mul]
        have him_arg : ((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I).re =
            -((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im) := by
          rw [show (2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I =
              ((((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi : ℝ) : ℂ) * (z * Complex.I)) by push_cast; ring]
          simp
        have hnn : 0 ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im := by positivity
        set M : ℝ := Real.exp ((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im)
        have h1 : ‖Complex.exp ((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I)‖ ≤ M := by
          rw [Complex.norm_exp, him_arg]; exact Real.exp_le_exp.mpr (by linarith)
        have h2 : ‖Complex.exp (-((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I))‖ ≤ M := by
          rw [Complex.norm_exp, Complex.neg_re, him_arg, neg_neg]
        calc ‖(Complex.exp ((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I) +
              Complex.exp (-((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I))) / 2‖
            = ‖Complex.exp ((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I) +
              Complex.exp (-((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I))‖ / 2 := by
              rw [norm_div, Complex.norm_ofNat]
          _ ≤ (M + M) / 2 := by linarith [norm_add_le (Complex.exp ((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I)) (Complex.exp (-((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z * Complex.I)))]
          _ = M := by ring
      calc 2 * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2) *
            ‖Complex.cos ((2 * ((k + 1 : ℕ) : ℂ) + 1) * Real.pi * z)‖
          ≤ 2 * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2) *
            Real.exp ((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im) :=
            mul_le_mul_of_nonneg_left hcos_bd (by positivity)
        _ = 2 * Real.exp (-Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 +
            (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im) := by rw [mul_assoc, ← Real.exp_add]
    have hg_step9 : ∀ k : ℕ, ‖g (k + 1)‖ ≤ 2 * (1 / 9 : ℝ) ^ (k + 1) := by
      intro k
      refine le_trans (hg_norm k) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have harg : -Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 +
          (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im ≤ -(3 / 4 : ℝ) * Real.pi * ((k + 1 : ℕ) : ℝ) := by
        have h1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im ≤
            (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 2) :=
          mul_le_mul_of_nonneg_left hy1 (by positivity)
        have hpoly : (3 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) + (2 * ((k + 1 : ℕ) : ℝ) + 1) * (1 / 2) ≤
            (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 := by
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          push_cast; nlinarith
        nlinarith [Real.pi_pos, h1, hpoly]
      calc Real.exp _ ≤ Real.exp (-(3 / 4 : ℝ) * Real.pi * ((k + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (-(3 / 4 : ℝ) * Real.pi)) ^ (k + 1) := by rw [mul_comm, Real.exp_nat_mul]
        _ ≤ (1 / 9 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three_fourths_pi_le _
    have hgeom9 : Summable (fun k : ℕ => 2 * (1 / 9 : ℝ) ^ (k + 1)) :=
      (((summable_geometric_of_lt_one (r := (1 / 9 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 9 : ℝ)).congr
        fun k => by rw [pow_succ']).mul_left 2
    have hg_sum_tail : Summable (fun k : ℕ => ‖g (k + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg_step9 hgeom9
    have hg_sum : Summable g := ((summable_nat_add_iff (f := fun k => ‖g k‖) 1).mp hg_sum_tail).of_norm
    change ∑' k : ℕ, g k ≠ 0
    rw [Summable.tsum_eq_zero_add hg_sum]
    have hg0_norm : ‖g 0‖ = 2 * Real.exp (-Real.pi / 4) * ‖Complex.cos (Real.pi * z)‖ := by
      dsimp [g]
      simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
      congr 2
      rw [show -(Real.pi : ℂ) * (1 / 2 : ℂ) ^ 2 = ((-Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    obtain ⟨hcos_re, _, hnorm_sq⟩ := cos_pi_re_im z
    have hsinh_ge : Real.pi * z.im ≤ Real.sinh (Real.pi * z.im) :=
      sinh_ge_self (mul_nonneg Real.pi_pos.le hy0)
    by_cases hy4 : z.im ≤ 1 / 4
    · have htail_small : ‖∑' k : ℕ, g (k + 1)‖ ≤ 1 / 20 := by
        have hstep : ∀ k : ℕ, ‖g (k + 1)‖ ≤ 2 * (1 / 20 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) := by
          intro k; refine le_trans (hg_norm k) ?_
          have harg : -Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 +
              (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im ≤
              -Real.pi * ((k + 1 : ℕ) : ℝ) + (-Real.pi / 2) := by
            have h1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * z.im ≤
                (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * (1 / 4) :=
              mul_le_mul_of_nonneg_left hy4 (by positivity)
            have hpoly : ((k + 1 : ℕ) : ℝ) + 1 / 2 + (2 * ((k + 1 : ℕ) : ℝ) + 1) * (1 / 4) ≤
                (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 := by
              have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
              push_cast; nlinarith
            nlinarith [Real.pi_pos, h1, hpoly]
          have hehalf : Real.exp (-Real.pi / 2) ≤ 1 / 4 := by
            have hsq : (Real.exp (-Real.pi / 2)) ^ 2 = Real.exp (-Real.pi) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
            nlinarith [Real.exp_pos (-Real.pi / 2), exp_neg_pi_lt]
          calc 2 * Real.exp _ ≤ 2 * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) + (-Real.pi / 2)) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
            _ = 2 * ((Real.exp (-Real.pi)) ^ (k + 1) * Real.exp (-Real.pi / 2)) := by
                rw [Real.exp_add, mul_comm (-Real.pi), Real.exp_nat_mul]
            _ ≤ 2 * ((1 / 20 : ℝ) ^ (k + 1) * (1 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_lt.le _)
                  hehalf (Real.exp_pos _).le (by positivity)) (by norm_num)
            _ = 2 * (1 / 20 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) := by ring
        have hgeom : Summable (fun k : ℕ => 2 * (1 / 20 : ℝ) ^ (k + 1) * (1 / 4 : ℝ)) :=
          ((((summable_geometric_of_lt_one (r := (1 / 20 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 20 : ℝ)).congr
            fun k => by rw [pow_succ']).mul_left 2).mul_right (1 / 4 : ℝ)
        have hgeom_val : ∑' k : ℕ, 2 * (1 / 20 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) = 1 / 38 := by
          have h1 : (fun k : ℕ => 2 * (1 / 20 : ℝ) ^ (k + 1) * (1 / 4 : ℝ)) =
              (fun k : ℕ => (1 / 40 : ℝ) * (1 / 20 : ℝ) ^ k) := by ext k; rw [pow_succ']; ring
          rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        calc ‖∑' k : ℕ, g (k + 1)‖ ≤ ∑' k : ℕ, ‖g (k + 1)‖ := norm_tsum_le_tsum_norm hg_sum_tail
          _ ≤ ∑' k : ℕ, 2 * (1 / 20 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) := Summable.tsum_le_tsum hstep hg_sum_tail hgeom
          _ = 1 / 38 := hgeom_val
          _ ≤ 1 / 20 := by norm_num
      have hsq_gt : (1 / 100 : ℝ) < (1 / 2 - z.re) ^ 2 + z.im ^ 2 := by
        have h1 : ‖z - 1 / 2‖ ^ 2 = (1 / 2 - z.re) ^ 2 + z.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
            Complex.one_re, Complex.one_im]; ring
        have h2 : (1 / 10 : ℝ) ^ 2 < ‖z - 1 / 2‖ ^ 2 := pow_lt_pow_left₀ hclose (by norm_num) (by norm_num)
        linarith
      have hcos_ge : (1 / 8 : ℝ) ≤ ‖Complex.cos (Real.pi * z)‖ := by
        by_cases hx_far : 1 / 15 ≤ 1 / 2 - z.re
        · have hre_ge : (1 / 8 : ℝ) ≤ Real.cos (Real.pi * z.re) := by
            have h1 : Real.cos (Real.pi * z.re) = Real.sin (Real.pi * (1 / 2 - z.re)) := by
              rw [show Real.pi * (1 / 2 - z.re) = Real.pi / 2 - Real.pi * z.re by ring,
                Real.sin_pi_div_two_sub]
            rw [h1]
            have hsin_lb := Real.mul_le_sin (by nlinarith [Real.pi_pos] : 0 ≤ Real.pi * (1 / 2 - z.re))
              (by nlinarith [Real.pi_pos] : Real.pi * (1 / 2 - z.re) ≤ Real.pi / 2)
            have : (1 / 8 : ℝ) ≤ (2 / Real.pi) * (Real.pi * (1 / 2 - z.re)) := by
              field_simp [Real.pi_pos.ne']; linarith
            linarith
          have hcosh : (1 : ℝ) ≤ Real.cosh (Real.pi * z.im) := Real.one_le_cosh _
          have hre_norm := Complex.re_le_norm (Complex.cos (Real.pi * z))
          rw [hcos_re] at hre_norm; nlinarith
        · push Not at hx_far
          have hy_far : 1 / 15 ≤ z.im := by nlinarith
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have hge15 : (1 / 5 : ℝ) ≤ Real.sinh (Real.pi * z.im) := by nlinarith
          nlinarith [norm_nonneg (Complex.cos (Real.pi * z)), sq_nonneg (Real.cos (Real.pi * z.re))]
      have hg0_ge : (1 / 10 : ℝ) ≤ ‖g 0‖ := by
        rw [hg0_norm]; have h1 := exp_neg_pi_div_four_ge
        nlinarith [Real.exp_pos (-Real.pi / 4), norm_nonneg (Complex.cos (Real.pi * z))]
      intro h0
      have htri := norm_sub_norm_le (g 0) (-(∑' k : ℕ, g (k + 1)))
      simp only [sub_neg_eq_add, h0, norm_zero, norm_neg] at htri; linarith
    · push Not at hy4
      have htail_small : ‖∑' k : ℕ, g (k + 1)‖ ≤ 1 / 4 := by
        have hgeom_val : ∑' k : ℕ, 2 * (1 / 9 : ℝ) ^ (k + 1) = 1 / 4 := by
          have h1 : (fun k : ℕ => 2 * (1 / 9 : ℝ) ^ (k + 1)) =
              (fun k : ℕ => (2 / 9 : ℝ) * (1 / 9 : ℝ) ^ k) := by ext k; rw [pow_succ']; ring
          rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        calc ‖∑' k : ℕ, g (k + 1)‖ ≤ ∑' k : ℕ, ‖g (k + 1)‖ := norm_tsum_le_tsum_norm hg_sum_tail
          _ ≤ ∑' k : ℕ, 2 * (1 / 9 : ℝ) ^ (k + 1) := Summable.tsum_le_tsum hg_step9 hg_sum_tail hgeom9
          _ = 1 / 4 := hgeom_val
      have hcos_ge : (3 / 4 : ℝ) ≤ ‖Complex.cos (Real.pi * z)‖ := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hge : (3 / 4 : ℝ) ≤ Real.sinh (Real.pi * z.im) := by nlinarith
        nlinarith [norm_nonneg (Complex.cos (Real.pi * z)), sq_nonneg (Real.cos (Real.pi * z.re))]
      have hg0_ge : (1 / 2 : ℝ) ≤ ‖g 0‖ := by
        rw [hg0_norm]; have h1 := exp_neg_pi_div_four_ge
        nlinarith [Real.exp_pos (-Real.pi / 4), norm_nonneg (Complex.cos (Real.pi * z))]
      intro h0
      have htri := norm_sub_norm_le (g 0) (-(∑' k : ℕ, g (k + 1)))
      simp only [sub_neg_eq_add, h0, norm_zero, norm_neg] at htri; linarith

private lemma θFn_ne_zero_of_not_half_lattice {z : ℂ}
    (h : ∀ a b₀ : ℤ, z ≠ (a : ℂ) + (b₀ : ℂ) * Complex.I + 1 / 2) : θFn z ≠ 0 := by
  set a : ℤ := ⌊z.re + 1 / 2⌋
  set b₀ : ℤ := ⌊z.im + 1 / 2⌋
  set w : ℂ := z - ((a : ℂ) + (b₀ : ℂ) * Complex.I)
  have hz_eq : z = (a : ℂ) + (b₀ : ℂ) * Complex.I + w := by dsimp [w]; ring
  have hw_re : |w.re| ≤ 1 / 2 := by
    have : w.re = z.re - (a : ℝ) := by dsimp [w]; simp
    rw [this, abs_le]
    constructor <;> linarith [Int.floor_le (z.re + 1 / 2), Int.lt_floor_add_one (z.re + 1 / 2)]
  have hw_im : |w.im| ≤ 1 / 2 := by
    have : w.im = z.im - (b₀ : ℝ) := by dsimp [w]; simp
    rw [this, abs_le]
    constructor <;> linarith [Int.floor_le (z.im + 1 / 2), Int.lt_floor_add_one (z.im + 1 / 2)]
  have hw_ne_pos : w ≠ 1 / 2 := fun hw => h a b₀ (by rw [hz_eq, hw])
  have hw_ne_neg : w ≠ -(1 / 2 : ℂ) := fun hw => h (a - 1) b₀ (by rw [hz_eq, hw]; push_cast; ring)
  rw [hz_eq, θFn_shift]
  refine mul_ne_zero (mul_ne_zero (zpow_ne_zero a (by norm_num)) (Complex.exp_ne_zero _)) ?_
  have h1 : ∀ u : ℂ, |u.re| ≤ 1 / 2 → |u.im| ≤ 1 / 2 → u ≠ 1 / 2 → u ≠ -(1 / 2 : ℂ) → θFn u ≠ 0 := by
    intro u hure huim hune1 hune2
    by_cases hre0 : 0 ≤ u.re
    · by_cases him0 : 0 ≤ u.im
      · exact θFn_ne_zero_fund_quad hre0 (abs_le.mp hure).2 him0 (abs_le.mp huim).2 hune1
      · push Not at him0
        have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by simp [map_ofNat]
        have hconj_ne : starRingEnd ℂ u ≠ 1 / 2 := by
          intro hc; apply hune1
          have := congrArg (starRingEnd ℂ) hc
          rwa [starRingEnd_self_apply, hhalf] at this
        have hne_c := θFn_ne_zero_fund_quad (z := starRingEnd ℂ u) (by simpa using hre0)
          (by simpa using (abs_le.mp hure).2) (by simp; linarith)
          (by simp; linarith [(abs_le.mp huim).1]) hconj_ne
        intro h0; apply hne_c; rw [← θFn_conj, h0, map_zero]
    · push Not at hre0
      have hneg_ne1 : -u ≠ 1 / 2 := by intro hc; apply hune2; linear_combination -hc
      by_cases him0 : 0 ≤ (-u).im
      · rw [← θFn_neg]
        exact θFn_ne_zero_fund_quad (z := -u) (by simp; linarith) (by simp; linarith [(abs_le.mp hure).1])
          him0 (by simp; linarith [(abs_le.mp huim).1]) hneg_ne1
      · push Not at him0
        have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by simp [map_ofNat]
        have hconj_ne : starRingEnd ℂ (-u) ≠ 1 / 2 := by
          intro hc; apply hneg_ne1
          have := congrArg (starRingEnd ℂ) hc
          rwa [starRingEnd_self_apply, hhalf] at this
        have hne_c := θFn_ne_zero_fund_quad (z := starRingEnd ℂ (-u)) (by simp; linarith)
          (by simp; linarith [(abs_le.mp hure).1])
          (by simp at him0 ⊢; linarith) (by simp; linarith [(abs_le.mp huim).2]) hconj_ne
        intro h0; apply hne_c; rw [← θFn_conj, θFn_neg, h0, map_zero]
  exact h1 w hw_re hw_im hw_ne_pos hw_ne_neg

private lemma θFn_ne_zero_of_norm_lt_half {z : ℂ} (hz : ‖z‖ < 1 / 2) : θFn z ≠ 0 := by
  refine θFn_ne_zero_of_not_half_lattice fun a b₀ h => ?_
  have hre : z.re = (a : ℝ) + 1 / 2 := by
    have := congrArg Complex.re h; simpa using this
  have hre_abs : |z.re| < 1 / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm z) hz
  rw [hre] at hre_abs
  have ha1 : (a : ℝ) < 0 := by linarith [(abs_lt.mp hre_abs).2]
  have ha2 : (-1 : ℝ) < (a : ℝ) := by linarith [(abs_lt.mp hre_abs).1]
  have ha1' : a < 0 := by exact_mod_cast ha1
  have ha2' : -1 < a := by exact_mod_cast ha2
  omega

private lemma SFn_mul_I (t : ℂ) : SFn (Complex.I * t) = Complex.I * SFn t := by
  dsimp [SFn, θFn]
  have hfe := jacobiTheta₂_functional_equation (1 / 2 + Complex.I * t + Complex.I / 2) Complex.I
  have h1 : (-Complex.I * Complex.I : ℂ) = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  have h2 : (-1 / Complex.I : ℂ) = Complex.I := by
    rw [div_eq_iff Complex.I_ne_zero, Complex.I_mul_I]
  have h3 : (1 / 2 + Complex.I * t + Complex.I / 2) / Complex.I =
      (1 / 2 + t + Complex.I / 2) - Complex.I := by
    rw [div_eq_iff Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
  rw [h1, Complex.one_cpow, div_one, one_mul, h2, h3] at hfe
  have hshift := jacobiTheta₂_add_left' ((1 / 2 + t + Complex.I / 2) - Complex.I) Complex.I
  rw [sub_add_cancel] at hshift
  have hexp_s : -↑Real.pi * Complex.I * (Complex.I + 2 * (1 / 2 + t + Complex.I / 2 - Complex.I)) =
      -(2 * Real.pi * Complex.I * t + Real.pi * Complex.I) := by
    ring
  rw [hexp_s] at hshift
  have hjt_sub : jacobiTheta₂ (1 / 2 + t + Complex.I / 2 - Complex.I) Complex.I =
      Complex.exp (2 * Real.pi * Complex.I * t + Real.pi * Complex.I) *
        jacobiTheta₂ (1 / 2 + t + Complex.I / 2) Complex.I := by
    rw [hshift, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [hjt_sub] at hfe
  rw [hfe]
  have hI_eq : Complex.I = Complex.exp (Real.pi * Complex.I / 2) := by
    rw [mul_div_right_comm, Complex.exp_pi_div_two_mul_I]
  have hrhs_rew : Complex.I * (Complex.exp (Real.pi * t ^ 2 / 2) *
      (Complex.exp (Real.pi * Complex.I * (1 / 2 + t) - Real.pi / 4) *
        jacobiTheta₂ (1 / 2 + t + Complex.I / 2) Complex.I)) =
      Complex.exp (Real.pi * Complex.I / 2) * (Complex.exp (Real.pi * t ^ 2 / 2) *
      (Complex.exp (Real.pi * Complex.I * (1 / 2 + t) - Real.pi / 4) *
        jacobiTheta₂ (1 / 2 + t + Complex.I / 2) Complex.I)) := by
    rw [← hI_eq]
  rw [hrhs_rew]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  field_simp [Complex.I_ne_zero]
  ring_nf; rw [Complex.I_sq]; ring

private lemma PFn_diff_of_ne {z : ℂ} (hθ : θFn z ≠ 0) : DifferentiableAt ℂ PFn z := by
  have h0 := differentiable_θFn z
  have h1 := differentiable_θFn.deriv z
  have h2 := differentiable_θFn.deriv.deriv z
  change DifferentiableAt ℂ (fun w => -(1 / 4 : ℂ) * (Real.pi + (deriv (deriv θFn) w * θFn w - deriv θFn w ^ 2) / θFn w ^ 2)) z
  refine (differentiableAt_const _).mul ((differentiableAt_const _).add ?_)
  exact ((h2.mul h0).sub (h1.pow 2)).div (h0.pow 2) (pow_ne_zero 2 hθ)

private lemma PFn_laurent_at_half :
    ∃ (r₀ : ℝ) (c₂ : ℂ) (Q : ℂ → ℂ),
      0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      DifferentiableOn ℂ Q (ball 0 r₀) ∧
      (∀ t ∈ ball (0 : ℂ) r₀, t ≠ 0 → PFn (1 / 2 + t) = 1 / (4 * t ^ 2) + Q t) ∧
      Filter.Tendsto (fun t : ℂ =>
        (deriv PFn (1 / 2 + t)) ^ 2 - 16 * PFn (1 / 2 + t) ^ 3 + 20 * c₂ * PFn (1 / 2 + t))
        (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 0) := by
  let g : ℂ → ℂ := dslope SFn 0
  have hg_diff : Differentiable ℂ g :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).mpr
      differentiable_SFn.differentiableOn)
  have hSF0 : SFn 0 = 0 := by dsimp [SFn]; rw [add_zero, θFn_half_zero, mul_zero]
  have hg0 : g 0 = deriv SFn 0 := dslope_same SFn 0
  have hg0_ne : g 0 ≠ 0 := by rw [hg0]; exact deriv_SFn_zero_ne
  have hSF_eq : ∀ t : ℂ, SFn t = t * g t := fun t => by
    simpa [hSF0, smul_eq_mul] using (sub_smul_dslope SFn 0 t).symm
  have hg_mul_I : ∀ t : ℂ, g (Complex.I * t) = g t := by
    intro t; by_cases ht : t = 0
    · subst ht; simp
    · have h1 : Complex.I * t * g (Complex.I * t) = Complex.I * t * g t := by
        rw [← hSF_eq (Complex.I * t), SFn_mul_I, hSF_eq t]; ring
      exact mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero ht) h1
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp
    (hg_diff.continuous.isOpen_preimage _ isOpen_ne) 0 hg0_ne
  set r₀ : ℝ := min r₁ (1 / 4)
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos (by norm_num)
  have hg_ne_ball : ∀ t ∈ ball (0 : ℂ) r₀, g t ≠ 0 := fun t ht =>
    hr₁ (Metric.ball_subset_ball (min_le_left _ _) ht)
  let logDerivG : ℂ → ℂ := fun t => deriv g t / g t
  have hlogG_diff : DifferentiableOn ℂ logDerivG (ball 0 r₀) :=
    hg_diff.deriv.differentiableOn.div hg_diff.differentiableOn hg_ne_ball
  let Q : ℂ → ℂ := fun t => -(1 / 4 : ℂ) * deriv logDerivG t
  have hQ_diff : DifferentiableOn ℂ Q (ball 0 r₀) :=
    (differentiableOn_const _).mul (hlogG_diff.deriv isOpen_ball)
  have hθ_ne_punct : ∀ t ∈ ball (0 : ℂ) r₀, t ≠ 0 → θFn (1 / 2 + t) ≠ 0 := by
    intro t ht ht0
    have ht4 : ‖t‖ < 1 / 4 := lt_of_lt_of_le (by rw [Metric.mem_ball, dist_zero_right] at ht; exact ht) (min_le_right _ _)
    refine θFn_ne_zero_of_not_half_lattice fun a b₀ h => ?_
    have hsub : t = (a : ℂ) + (b₀ : ℂ) * Complex.I := by linear_combination h
    have hnorm_sq : ‖t‖ ^ 2 = (a : ℝ) ^ 2 + (b₀ : ℝ) ^ 2 := by
      rw [hsub, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hlt1 : (a : ℝ) ^ 2 + (b₀ : ℝ) ^ 2 < 1 := by nlinarith [norm_nonneg t]
    have ha0 : a = 0 := by
      by_contra ha
      have ha_sq : (1 : ℤ) ≤ a ^ 2 := by
        have : a ≤ -1 ∨ 1 ≤ a := by omega
        rcases this with h | h <;> nlinarith
      have : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast ha_sq
      nlinarith [sq_nonneg (b₀ : ℝ)]
    have hb0 : b₀ = 0 := by
      by_contra hb
      have hb_sq : (1 : ℤ) ≤ b₀ ^ 2 := by
        have : b₀ ≤ -1 ∨ 1 ≤ b₀ := by omega
        rcases this with h | h <;> nlinarith
      have : (1 : ℝ) ≤ (b₀ : ℝ) ^ 2 := by exact_mod_cast hb_sq
      nlinarith [sq_nonneg (a : ℝ)]
    rw [ha0, hb0] at hsub; simp at hsub; exact ht0 hsub
  have hP_eq : ∀ t ∈ ball (0 : ℂ) r₀, t ≠ 0 → PFn (1 / 2 + t) = 1 / (4 * t ^ 2) + Q t := by
    intro t ht ht0
    have hθ_ne := hθ_ne_punct t ht ht0
    have hU : IsOpen ((ball (0 : ℂ) r₀ ∩ {(0 : ℂ)}ᶜ) ∩ (fun w => θFn (1 / 2 + w)) ⁻¹' {(0 : ℂ)}ᶜ) :=
      (isOpen_ball.inter isOpen_ne).inter
        ((differentiable_θFn.continuous.comp (continuous_const.add continuous_id)).isOpen_preimage _ isOpen_ne)
    have hlog_eq : (fun w => Real.pi * w + deriv θFn (1 / 2 + w) / θFn (1 / 2 + w)) =ᶠ[nhds t]
        (fun w => 1 / w + logDerivG w) := by
      filter_upwards [hU.mem_nhds ⟨⟨ht, ht0⟩, hθ_ne⟩] with w ⟨⟨hw_b, hw0⟩, hwθ⟩
      have hw0' : w ≠ 0 := hw0
      have hwθ' : θFn (1 / 2 + w) ≠ 0 := hwθ
      have hd1 : HasDerivAt SFn (Complex.exp (Real.pi * w ^ 2 / 2) *
          (Real.pi * w * θFn (1 / 2 + w) + deriv θFn (1 / 2 + w))) w := by
        have hA : HasDerivAt (fun u => Complex.exp (Real.pi * u ^ 2 / 2))
            (Complex.exp (Real.pi * w ^ 2 / 2) * (Real.pi * w)) w := by
          have hlin : HasDerivAt (fun u : ℂ => Real.pi * u ^ 2 / 2) (Real.pi * w) w := by
            have h0 := ((hasDerivAt_pow 2 w).const_mul (Real.pi : ℂ)).div_const 2
            have heq : (Real.pi : ℂ) * (((2 : ℕ) : ℂ) * w ^ (2 - 1)) / 2 = Real.pi * w := by push_cast; ring
            rwa [heq] at h0
          simpa [mul_comm] using hlin.cexp
        have hB : HasDerivAt (fun u => θFn (1 / 2 + u)) (deriv θFn (1 / 2 + w)) w := by
          have hc := (differentiable_θFn (1 / 2 + w)).hasDerivAt.comp w ((hasDerivAt_id w).const_add (1 / 2 : ℂ))
          rw [mul_one] at hc; exact hc
        have hm := hA.mul hB
        have heq : Complex.exp (Real.pi * w ^ 2 / 2) * (Real.pi * w) * θFn (1 / 2 + w) +
            Complex.exp (Real.pi * w ^ 2 / 2) * deriv θFn (1 / 2 + w) =
            Complex.exp (Real.pi * w ^ 2 / 2) * (Real.pi * w * θFn (1 / 2 + w) + deriv θFn (1 / 2 + w)) := by ring
        rwa [heq] at hm
      have hd2 : HasDerivAt SFn (g w + w * deriv g w) w := by
        have hfun : SFn = fun u => u * g u := funext hSF_eq
        rw [hfun]
        have hm := (hasDerivAt_id w).mul (hg_diff w).hasDerivAt
        rw [one_mul] at hm
        exact hm
      have hS1 : deriv SFn w / SFn w = Real.pi * w + deriv θFn (1 / 2 + w) / θFn (1 / 2 + w) := by
        rw [hd1.deriv]; dsimp [SFn]
        rw [mul_div_mul_left _ _ (Complex.exp_ne_zero _), add_div, mul_div_cancel_right₀ _ hwθ']
      have hS2 : deriv SFn w / SFn w = 1 / w + logDerivG w := by
        rw [hd2.deriv, hSF_eq w]; dsimp [logDerivG]; field_simp [hw0', hg_ne_ball w hw_b]
      rw [← hS1, hS2]
    have hd_lhs : HasDerivAt (fun w => Real.pi * w + deriv θFn (1 / 2 + w) / θFn (1 / 2 + w))
        (-4 * PFn (1 / 2 + t)) t := by
      have h1 : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) t := by
        have h0 := (hasDerivAt_id t).const_mul (Real.pi : ℂ)
        rw [mul_one] at h0; exact h0
      have h2 : HasDerivAt (fun w => deriv θFn (1 / 2 + w)) (deriv (deriv θFn) (1 / 2 + t)) t := by
        have hc := (differentiable_θFn.deriv (1 / 2 + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add (1 / 2 : ℂ))
        rw [mul_one] at hc; exact hc
      have h3 : HasDerivAt (fun w => θFn (1 / 2 + w)) (deriv θFn (1 / 2 + t)) t := by
        have hc := (differentiable_θFn (1 / 2 + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add (1 / 2 : ℂ))
        rw [mul_one] at hc; exact hc
      have h4 := h1.add (h2.div h3 hθ_ne)
      have heq : (Real.pi : ℂ) + (deriv (deriv θFn) (1 / 2 + t) * θFn (1 / 2 + t) -
          deriv θFn (1 / 2 + t) * deriv θFn (1 / 2 + t)) / θFn (1 / 2 + t) ^ 2 = -4 * PFn (1 / 2 + t) := by
        dsimp [PFn]; ring
      rwa [heq] at h4
    have hd_rhs : HasDerivAt (fun w => 1 / w + logDerivG w) (-1 / t ^ 2 + deriv logDerivG t) t :=
      (by simpa [one_div, neg_div] using hasDerivAt_inv ht0 : HasDerivAt (fun w : ℂ => 1 / w) (-1 / t ^ 2) t).add
        (hlogG_diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
    have hdeq := (hd_lhs.congr_of_eventuallyEq hlog_eq.symm).unique hd_rhs
    dsimp [Q]; linear_combination -(1 / 4 : ℂ) * hdeq
  have hQ_mul_I : ∀ t ∈ ball (0 : ℂ) r₀, Q (Complex.I * t) = -Q t := by
    have hlogG_I : ∀ t ∈ ball (0 : ℂ) r₀, logDerivG (Complex.I * t) = -Complex.I * logDerivG t := by
      intro t ht
      have hd1 : HasDerivAt (fun w => g (Complex.I * w)) (deriv g (Complex.I * t) * Complex.I) t := by
        have hc := (hg_diff (Complex.I * t)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul Complex.I)
        rw [mul_one] at hc; exact hc
      have hfun : (fun w => g (Complex.I * w)) = g := funext hg_mul_I
      rw [hfun] at hd1
      have heq := hd1.unique (hg_diff t).hasDerivAt
      dsimp [logDerivG]; rw [hg_mul_I t]
      have hdg : deriv g (Complex.I * t) = -Complex.I * deriv g t := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        rw [heq]; ring_nf; rw [Complex.I_sq]; ring
      rw [hdg]; ring
    intro t ht
    have htI : Complex.I * t ∈ ball (0 : ℂ) r₀ := by simpa [Metric.mem_ball, norm_mul] using ht
    have hd1 : HasDerivAt (fun w => logDerivG (Complex.I * w)) (deriv logDerivG (Complex.I * t) * Complex.I) t := by
      have hc := (hlogG_diff.differentiableAt (isOpen_ball.mem_nhds htI)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_mul Complex.I)
      rw [mul_one] at hc; exact hc
    have hd2 : HasDerivAt (fun w => -Complex.I * logDerivG w) (-Complex.I * deriv logDerivG t) t :=
      (hlogG_diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt.const_mul (-Complex.I)
    have hev : (fun w => logDerivG (Complex.I * w)) =ᶠ[nhds t] (fun w => -Complex.I * logDerivG w) := by
      filter_upwards [isOpen_ball.mem_nhds ht] with w hw; exact hlogG_I w hw
    have heq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
    have hd_eq : deriv logDerivG (Complex.I * t) = -deriv logDerivG t := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [heq]; ring
    dsimp [Q]; rw [hd_eq]; ring
  set r₂ : ℝ := r₀ / 2
  have hr₂_pos : 0 < r₂ := by positivity
  let Rnn : NNReal := ⟨r₂, hr₂_pos.le⟩
  have hQ_fp : HasFPowerSeriesOnBall Q (cauchyPowerSeries Q 0 Rnn) 0 (Rnn : ENNReal) :=
    (hQ_diff.mono (Metric.closedBall_subset_ball (by change r₀ / 2 < r₀; linarith))).hasFPowerSeriesOnBall hr₂_pos
  let qCoeff : ℕ → ℂ := fun n => cauchyPowerSeries Q 0 Rnn n (fun _ => 1)
  have hiter_I_all : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) r₀,
      iteratedDeriv n (fun w => Q (Complex.I * w)) z = Complex.I ^ n * iteratedDeriv n Q (Complex.I * z) := by
    intro n
    induction n with
    | zero => intro z _; simp
    | succ m ih =>
      intro z hz
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hzI : Complex.I * z ∈ ball (0 : ℂ) r₀ := by simpa [Metric.mem_ball, norm_mul] using hz
      have hdiff_m : DifferentiableOn ℂ (iteratedDeriv m Q) (ball 0 r₀) := by
        clear ih
        induction m with
        | zero => simpa using hQ_diff
        | succ k ihk => rw [iteratedDeriv_succ]; exact ihk.deriv isOpen_ball
      have hev_m : iteratedDeriv m (fun w => Q (Complex.I * w)) =ᶠ[nhds z]
          (fun w => Complex.I ^ m * iteratedDeriv m Q (Complex.I * w)) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact ih w hw
      have hd1 : HasDerivAt (fun w => Complex.I ^ m * iteratedDeriv m Q (Complex.I * w))
          (Complex.I ^ m * (deriv (iteratedDeriv m Q) (Complex.I * z) * Complex.I)) z := by
        have hc := (hdiff_m.differentiableAt (isOpen_ball.mem_nhds hzI)).hasDerivAt.comp z
          ((hasDerivAt_id z).const_mul Complex.I)
        rw [mul_one] at hc
        exact hc.const_mul (Complex.I ^ m)
      rw [hev_m.deriv_eq, hd1.deriv, pow_succ]
      ring
  have hq_sym : ∀ n : ℕ, Complex.I ^ n * qCoeff n = -qCoeff n := by
    intro n
    have hq_eq : (n.factorial : ℂ) * qCoeff n = iteratedDeriv n Q 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
      simpa [qCoeff, nsmul_eq_mul] using hQ_fp.factorial_smul (y := (1 : ℂ)) n
    have hiter_I : iteratedDeriv n (fun w => Q (Complex.I * w)) 0 = Complex.I ^ n * iteratedDeriv n Q 0 := by
      simpa [mul_zero] using hiter_I_all n 0 (Metric.mem_ball_self hr₀_pos)
    have hev : (fun w => Q (Complex.I * w)) =ᶠ[nhds (0 : ℂ)] (-Q) := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos)] with w hw; exact hQ_mul_I w hw
    have h1 : Complex.I ^ n * iteratedDeriv n Q 0 = -iteratedDeriv n Q 0 := by
      rw [← hiter_I, hev.iteratedDeriv_eq, iteratedDeriv_neg]
    have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    apply mul_left_cancel₀ hne
    calc (n.factorial : ℂ) * (Complex.I ^ n * qCoeff n) = Complex.I ^ n * ((n.factorial : ℂ) * qCoeff n) := by ring
      _ = Complex.I ^ n * iteratedDeriv n Q 0 := by rw [hq_eq]
      _ = -iteratedDeriv n Q 0 := h1
      _ = (n.factorial : ℂ) * -qCoeff n := by rw [← hq_eq]; ring
  have hq0 : qCoeff 0 = 0 := by
    have h := hq_sym 0; simp only [pow_zero, one_mul] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * qCoeff 0 = 0)).resolve_left (by norm_num)
  have hq1 : qCoeff 1 = 0 := by
    have h := hq_sym 1; simp only [pow_one] at h
    exact (mul_eq_zero.mp (by linear_combination h : (Complex.I + 1) * qCoeff 1 = 0)).resolve_left
      (by intro hc; have := congrArg Complex.re hc; simp at this)
  have hq3 : qCoeff 3 = 0 := by
    have h := hq_sym 3
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    rw [hI3] at h
    exact (mul_eq_zero.mp (by linear_combination h : (-Complex.I + 1) * qCoeff 3 = 0)).resolve_left
      (by intro hc; have := congrArg Complex.re hc; simp at this)
  have hq4 : qCoeff 4 = 0 := by
    have h := hq_sym 4; rw [Complex.I_pow_four, one_mul] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * qCoeff 4 = 0)).resolve_left (by norm_num)
  let R : ℂ → ℂ := fun t => ∑' m : ℕ, qCoeff (5 + m) * t ^ m
  have hQ_eval : ∀ t ∈ ball (0 : ℂ) r₂, HasSum (fun n : ℕ => qCoeff n * t ^ n) (Q t) := by
    intro t ht
    have hte : t ∈ Metric.eball (0 : ℂ) (Rnn : ENNReal) := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₂_pos).mpr (by simpa [Metric.mem_ball] using ht)
    simpa [qCoeff, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm] using hQ_fp.hasSum hte
  have hQ_norm_sum : ∀ t ∈ ball (0 : ℂ) r₂, Summable (fun n : ℕ => ‖qCoeff n * t ^ n‖) := by
    intro t ht
    have htn : ‖t‖ < r₂ := by simpa [Metric.mem_ball] using ht
    obtain ⟨ρ, htρ, hρr⟩ := exists_between htn
    have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg t) htρ
    have hρ_mem : (ρ : ℂ) ∈ ball (0 : ℂ) r₂ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]; exact hρr
    have hsρ := (hQ_eval (ρ : ℂ) hρ_mem).summable.tendsto_cofinite_zero
    have htend0 : Filter.Tendsto (fun n : ℕ => qCoeff n * (ρ : ℂ) ^ n) Filter.atTop (nhds 0) :=
      hsρ.comp Nat.cofinite_eq_atTop.symm.le
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend0) 1 zero_lt_one
    set C : ℝ := max 1 (Finset.sup' (Finset.range (N + 1)) ⟨0, by simp⟩ (fun k => ‖qCoeff k * (ρ : ℂ) ^ k‖))
    have hC : ∀ n : ℕ, ‖qCoeff n * (ρ : ℂ) ^ n‖ ≤ C := by
      intro n
      by_cases hn : N ≤ n
      · have hd := hN n hn; rw [dist_zero_right] at hd; exact le_trans hd.le (le_max_left _ _)
      · exact le_trans (Finset.le_sup' (fun k => ‖qCoeff k * (ρ : ℂ) ^ k‖)
          (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
    have hgeom : Summable (fun n : ℕ => C * (‖t‖ / ρ) ^ n) :=
      (summable_geometric_of_lt_one (div_nonneg (norm_nonneg t) hρ_pos.le)
        ((div_lt_one hρ_pos).mpr htρ)).mul_left C
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
    have hCn : ‖qCoeff n‖ * ρ ^ n ≤ C := by
      simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le] using hC n
    rw [norm_mul, norm_pow]
    calc ‖qCoeff n‖ * ‖t‖ ^ n
        = (‖qCoeff n‖ * ρ ^ n) * (‖t‖ / ρ) ^ n := by
          rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hρ_pos.ne')]
      _ ≤ C * (‖t‖ / ρ) ^ n := mul_le_mul_of_nonneg_right hCn (by positivity)
  have hR_sum : ∀ t ∈ ball (0 : ℂ) r₂,
      Summable (fun m : ℕ => ‖qCoeff (5 + m) * t ^ m‖) ∧ HasSum (fun m : ℕ => qCoeff (5 + m) * t ^ m) (R t) := by
    intro t ht
    have hn : Summable (fun m : ℕ => ‖qCoeff (5 + m) * t ^ m‖) := by
      by_cases ht0 : t = 0
      · subst ht0; refine summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [zero_pow (show m ≠ 0 by simpa using hm)]
      · have hs := ((hQ_norm_sum t ht).comp_injective (add_right_injective 5)).mul_left (‖t‖ ^ 5)⁻¹
        refine hs.congr fun m => ?_
        simp only [Function.comp_def, pow_add, norm_mul, norm_pow]
        have hne : ‖t‖ ^ 5 ≠ 0 := pow_ne_zero 5 (norm_ne_zero_iff.mpr ht0)
        field_simp [hne]
    exact ⟨hn, hn.of_norm.hasSum⟩
  have hQ_split : ∀ t ∈ ball (0 : ℂ) r₂, Q t = qCoeff 2 * t ^ 2 + t ^ 5 * R t := by
    intro t ht
    have h2 : HasSum (fun m : ℕ => qCoeff (m + 5) * t ^ (m + 5)) (t ^ 5 * R t) :=
      ((hR_sum t ht).2.mul_left (t ^ 5)).congr_fun fun m => by rw [add_comm m 5, pow_add]; ring
    have h3 : HasSum (fun n : ℕ => qCoeff n * t ^ n)
        ((∑ j ∈ Finset.range 5, qCoeff j * t ^ j) + t ^ 5 * R t) :=
      (hasSum_nat_add_iff' 5).mp (by simpa only [add_sub_cancel_left] using h2)
    have hfin : ∑ j ∈ Finset.range 5, qCoeff j * t ^ j = qCoeff 2 * t ^ 2 := by
      simp [Finset.sum_range_succ, hq0, hq1, hq3, hq4]
    rw [hfin] at h3
    exact (hQ_eval t ht).unique h3
  have hR_diff : DifferentiableOn ℂ R (ball 0 r₂) := by
    have hR_eq_div : ∀ t ∈ ball (0 : ℂ) r₂, t ≠ 0 → R t = (Q t - qCoeff 2 * t ^ 2) / t ^ 5 := by
      intro t ht ht0
      have h1 := hQ_split t ht
      field_simp [pow_ne_zero 5 ht0]; linear_combination -h1
    have hR_diff_punct : DifferentiableOn ℂ R (ball 0 r₂ \ {0}) := by
      intro t ⟨ht, ht0⟩
      have hev : R =ᶠ[nhds t] (fun w => (Q w - qCoeff 2 * w ^ 2) / w ^ 5) := by
        filter_upwards [(isOpen_ball.inter isOpen_ne).mem_nhds ⟨ht, ht0⟩] with w ⟨hw, hw0⟩
        exact hR_eq_div w hw hw0
      have hd : DifferentiableAt ℂ (fun w => (Q w - qCoeff 2 * w ^ 2) / w ^ 5) t := by
        have hQ_da : DifferentiableAt ℂ Q t :=
          hQ_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.ball_subset_ball (by change r₀ / 2 ≤ r₀; linarith) ht))
        exact (hQ_da.sub ((differentiableAt_const _).mul (differentiableAt_id.pow 2))).div
          (differentiableAt_id.pow 5) (pow_ne_zero 5 ht0)
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
    -- Removable singularity at 0: R t → qCoeff 5 = R 0 as t → 0
    have hr3_pos : 0 < r₂ / 2 := by positivity
    have hR0 : R 0 = qCoeff 5 := by
      dsimp [R]; rw [tsum_eq_single 0]
      · simp
      · intro m hm; simp [zero_pow hm]
    have hsum_half := (hR_sum ((r₂ / 2 : ℝ) : ℂ) (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr3_pos.le]; linarith)).1
    have hR_cont0 : Filter.Tendsto R (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (qCoeff 5)) := by
      have hbd : ∀ t ∈ ball (0 : ℂ) (r₂ / 2), ‖R t - qCoeff 5‖ ≤
          (2 / r₂) * (∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖) * ‖t‖ := by
        intro t ht
        have htn : ‖t‖ < r₂ / 2 := by simpa [Metric.mem_ball] using ht
        have htr2 : t ∈ ball (0 : ℂ) r₂ := Metric.ball_subset_ball (by linarith) ht
        have hsR := (hR_sum t htr2).1
        have hsub_eq : R t - qCoeff 5 = ∑' m : ℕ, qCoeff (5 + (m + 1)) * t ^ (m + 1) := by
          dsimp [R]
          rw [Summable.tsum_eq_zero_add hsR.of_norm]
          simp
        rw [hsub_eq]
        have hs1 : Summable (fun m : ℕ => ‖qCoeff (5 + (m + 1)) * t ^ (m + 1)‖) :=
          hsR.comp_injective (fun a b h => by omega)
        have hs_half1 : Summable (fun m : ℕ => ‖qCoeff (5 + (m + 1)) * ((r₂ / 2 : ℝ) : ℂ) ^ (m + 1)‖) :=
          hsum_half.comp_injective (fun a b h => by omega)
        calc ‖∑' m : ℕ, qCoeff (5 + (m + 1)) * t ^ (m + 1)‖
            ≤ ∑' m : ℕ, ‖qCoeff (5 + (m + 1)) * t ^ (m + 1)‖ := norm_tsum_le_tsum_norm hs1
          _ ≤ ∑' m : ℕ, (‖t‖ / (r₂ / 2)) * ‖qCoeff (5 + (m + 1)) * ((r₂ / 2 : ℝ) : ℂ) ^ (m + 1)‖ := by
              refine Summable.tsum_le_tsum (fun m => ?_) hs1 (hs_half1.mul_left _)
              rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr3_pos.le]
              have hpow : ‖t‖ ^ (m + 1) ≤ (‖t‖ / (r₂ / 2)) * (r₂ / 2) ^ (m + 1) := by
                rw [pow_succ', pow_succ', ← mul_assoc, div_mul_cancel₀ _ hr3_pos.ne']
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) htn.le m) (norm_nonneg t)
              calc ‖qCoeff (5 + (m + 1))‖ * ‖t‖ ^ (m + 1)
                  ≤ ‖qCoeff (5 + (m + 1))‖ * ((‖t‖ / (r₂ / 2)) * (r₂ / 2) ^ (m + 1)) :=
                    mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
                _ = (‖t‖ / (r₂ / 2)) * (‖qCoeff (5 + (m + 1))‖ * (r₂ / 2) ^ (m + 1)) := by ring
          _ = (‖t‖ / (r₂ / 2)) * ∑' m : ℕ, ‖qCoeff (5 + (m + 1)) * ((r₂ / 2 : ℝ) : ℂ) ^ (m + 1)‖ := by
              rw [tsum_mul_left]
          _ ≤ (‖t‖ / (r₂ / 2)) * ∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖ := by
              have hle : ∑' m : ℕ, ‖qCoeff (5 + (m + 1)) * ((r₂ / 2 : ℝ) : ℂ) ^ (m + 1)‖ ≤
                  ∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖ := by
                rw [Summable.tsum_eq_zero_add hsum_half]; linarith [norm_nonneg (qCoeff (5 + 0) * ((r₂ / 2 : ℝ) : ℂ) ^ 0)]
              exact mul_le_mul_of_nonneg_left hle (div_nonneg (norm_nonneg t) hr3_pos.le)
          _ = (2 / r₂) * (∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖) * ‖t‖ := by
              field_simp [hr₂_pos.ne']
      have hzero : Filter.Tendsto (fun t : ℂ => (2 / r₂) * (∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖) * ‖t‖)
          (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds 0) := by
        have hc : ContinuousAt (fun t : ℂ => (2 / r₂) * (∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖) * ‖t‖) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (Metric.mem_ball_self hr3_pos))] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hbd t ht
    have hbdd : BddAbove (norm ∘ R '' (ball (0 : ℂ) (r₂ / 2) \ {0})) := by
      refine ⟨∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖, ?_⟩
      rintro _ ⟨t, ⟨ht, _⟩, rfl⟩
      have htn : ‖t‖ < r₂ / 2 := by simpa [Metric.mem_ball] using ht
      have hsR := (hR_sum t (Metric.ball_subset_ball (by linarith) ht)).1
      calc ‖R t‖ ≤ ∑' m : ℕ, ‖qCoeff (5 + m) * t ^ m‖ := norm_tsum_le_tsum_norm hsR
        _ ≤ ∑' m : ℕ, ‖qCoeff (5 + m) * ((r₂ / 2 : ℝ) : ℂ) ^ m‖ := by
            refine Summable.tsum_le_tsum (fun m => ?_) hsR hsum_half
            rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr3_pos.le]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) htn.le m) (norm_nonneg _)
    have hrem := Complex.differentiableOn_update_limUnder_of_bddAbove
      (isOpen_ball.mem_nhds (Metric.mem_ball_self hr3_pos))
      (hR_diff_punct.mono (Set.diff_subset_diff_left (Metric.ball_subset_ball (by linarith)))) hbdd
    have hupd : Function.update R 0 (limUnder (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) R) = R := by
      rw [hR_cont0.limUnder_eq, ← hR0, Function.update_eq_self]
    rw [hupd] at hrem
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; exact (hrem.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr3_pos))).differentiableWithinAt
    · exact (hR_diff_punct.differentiableAt ((isOpen_ball.inter isOpen_ne).mem_nhds ⟨ht, ht0⟩)).differentiableWithinAt
  refine ⟨r₀, qCoeff 2, Q, hr₀_pos, min_le_right _ _, hQ_diff, hP_eq, ?_⟩
  let c₂ : ℂ := qCoeff 2
  have hF_expr :
      (fun t : ℂ => (deriv PFn (1 / 2 + t)) ^ 2 - 16 * PFn (1 / 2 + t) ^ 3 + 20 * c₂ * PFn (1 / 2 + t)) =ᶠ[nhdsWithin 0 {(0 : ℂ)}ᶜ]
      (fun t : ℂ => t * (-8 * R t - t * deriv R t +
        t * (2 * c₂ + t ^ 3 * (5 * R t + t * deriv R t)) ^ 2 -
        12 * t * (c₂ + t ^ 3 * R t) ^ 2 -
        16 * t ^ 5 * (c₂ + t ^ 3 * R t) ^ 3 +
        20 * c₂ * t * (c₂ + t ^ 3 * R t))) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂_pos)),
      self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    have htr₀ : t ∈ ball (0 : ℂ) r₀ := Metric.ball_subset_ball (by dsimp [r₂]; linarith) ht
    have hP_val : PFn (1 / 2 + t) = 1 / (4 * t ^ 2) + t ^ 2 * (c₂ + t ^ 3 * R t) := by
      rw [hP_eq t htr₀ ht0', hQ_split t ht]; dsimp [c₂]; ring
    have hdP_val : deriv PFn (1 / 2 + t) =
        -1 / (2 * t ^ 3) + t * (2 * c₂ + t ^ 3 * (5 * R t + t * deriv R t)) := by
      have hev : (fun w => PFn (1 / 2 + w)) =ᶠ[nhds t] (fun w => 1 / (4 * w ^ 2) + c₂ * w ^ 2 + w ^ 5 * R w) := by
        filter_upwards [(isOpen_ball.inter isOpen_ne).mem_nhds ⟨ht, ht0'⟩] with w ⟨hw, hw0⟩
        rw [hP_eq w (Metric.ball_subset_ball (by dsimp [r₂]; linarith) hw) hw0, hQ_split w hw]
        dsimp [c₂]; ring
      have hd1 : HasDerivAt (fun w => PFn (1 / 2 + w)) (deriv PFn (1 / 2 + t)) t := by
        have hc := (PFn_diff_of_ne (hθ_ne_punct t htr₀ ht0')).hasDerivAt.comp t
          ((hasDerivAt_id t).const_add (1 / 2 : ℂ))
        rw [mul_one] at hc; exact hc
      have hd_inv : HasDerivAt (fun w : ℂ => 1 / (4 * w ^ 2)) (-1 / (2 * t ^ 3)) t := by
        have h1 : HasDerivAt (fun w : ℂ => 4 * w ^ 2) (8 * t) t := by
          have h0 := (hasDerivAt_pow 2 t).const_mul (4 : ℂ)
          have heq : (4 : ℂ) * (((2 : ℕ) : ℂ) * t ^ (2 - 1)) = 8 * t := by push_cast; ring
          rwa [heq] at h0
        have h2 := (hasDerivAt_const t (1 : ℂ)).div h1 (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0'))
        have heq : (0 * (4 * t ^ 2) - 1 * (8 * t)) / (4 * t ^ 2) ^ 2 = -1 / (2 * t ^ 3) := by
          field_simp [ht0']; ring
        rwa [heq] at h2
      have hd_c2 : HasDerivAt (fun w : ℂ => c₂ * w ^ 2) (2 * c₂ * t) t := by
        have h0 := (hasDerivAt_pow 2 t).const_mul c₂
        have heq : c₂ * (((2 : ℕ) : ℂ) * t ^ (2 - 1)) = 2 * c₂ * t := by push_cast; ring
        rwa [heq] at h0
      have hd_R : HasDerivAt (fun w : ℂ => w ^ 5 * R w) (5 * t ^ 4 * R t + t ^ 5 * deriv R t) t := by
        have h0 := (hasDerivAt_pow 5 t).mul (hR_diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
        have heq : ((5 : ℕ) : ℂ) * t ^ (5 - 1) * R t + t ^ 5 * deriv R t = 5 * t ^ 4 * R t + t ^ 5 * deriv R t := by
          push_cast; ring
        rwa [heq] at h0
      have heq := (hd1.congr_of_eventuallyEq hev.symm).unique ((hd_inv.add hd_c2).add hd_R)
      rw [heq]; ring
    rw [hP_val, hdP_val]; field_simp [ht0']; ring
  have hcont_rhs : ContinuousAt (fun t : ℂ =>
      t * (-8 * R t - t * deriv R t +
        t * (2 * c₂ + t ^ 3 * (5 * R t + t * deriv R t)) ^ 2 -
        12 * t * (c₂ + t ^ 3 * R t) ^ 2 -
        16 * t ^ 5 * (c₂ + t ^ 3 * R t) ^ 3 +
        20 * c₂ * t * (c₂ + t ^ 3 * R t))) 0 := by
    have hR0 : ContinuousAt R 0 :=
      (hR_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂_pos))).continuousAt
    have hdR0 : ContinuousAt (deriv R) 0 :=
      ((hR_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₂_pos))).continuousAt
    fun_prop
  have htend0 : Filter.Tendsto (fun t : ℂ =>
      t * (-8 * R t - t * deriv R t +
        t * (2 * c₂ + t ^ 3 * (5 * R t + t * deriv R t)) ^ 2 -
        12 * t * (c₂ + t ^ 3 * R t) ^ 2 -
        16 * t ^ 5 * (c₂ + t ^ 3 * R t) ^ 3 +
        20 * c₂ * t * (c₂ + t ^ 3 * R t))) (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 0) := by
    simpa using hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds
  exact htend0.congr' hF_expr.symm

private lemma PFn_zero_re_pos : 0 < (PFn 0).re ∧ (PFn 0).im = 0 := by
  have him0 : (PFn 0).im = 0 := by
    have h := PFn_conj 0
    simp only [map_zero] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    linarith
  refine ⟨?_, him0⟩
  -- Compute θFn 0 and deriv (deriv θFn) 0 from the cosine series on (-1, 1)
  have hθ0_real : (θFn 0).im = 0 := by
    have h := θFn_conj 0; simp only [map_zero] at h
    have him := congrArg Complex.im h; simp only [Complex.conj_im] at him; linarith
  have hθ0_pos : 0 < (θFn 0).re := by
    rw [θFn_eq_tsum_cos]
    have hsum : Summable (fun k : ℕ => 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2)) := by
      have hgeom : Summable (fun k : ℕ => 2 * (1 / 20 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (r := (1 / 20 : ℝ)) (by norm_num) (by norm_num)).mul_left 2
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hgeom
      have harg : -Real.pi * ((k : ℝ) + 1 / 2) ^ 2 ≤ -Real.pi * (k : ℝ) := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [Real.pi_pos, sq_nonneg (k : ℝ)]
      calc 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2)
          ≤ 2 * Real.exp (-Real.pi * (k : ℝ)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
        _ = 2 * (Real.exp (-Real.pi)) ^ k := by rw [mul_comm (-Real.pi), Real.exp_nat_mul]
        _ ≤ 2 * (1 / 20 : ℝ) ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_lt.le k) (by norm_num)
    have hre : (∑' k : ℕ, 2 * Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
        Complex.cos ((2 * (k : ℂ) + 1) * Real.pi * 0)).re =
        ∑' k : ℕ, 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) := by
      have hterm : (fun k : ℕ => 2 * Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
          Complex.cos ((2 * (k : ℂ) + 1) * Real.pi * 0)) =
          (fun k : ℕ => ((2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ)) := by
        ext k; simp only [mul_zero, Complex.cos_zero, mul_one]; push_cast; rfl
      rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
    rw [hre]
    have h0_pos : 0 < 2 * Real.exp (-Real.pi * (((0 : ℕ) : ℝ) + 1 / 2) ^ 2) := by positivity
    exact lt_of_lt_of_le h0_pos (Summable.le_tsum hsum 0 fun k _ => by positivity)
  -- Show (deriv (deriv θFn) 0).re ≤ -π^2 * (θFn 0).re via real 2nd derivative of θFn(x)
  let cTerm : ℕ → ℝ → ℝ := fun k x => 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * Real.cos ((2 * (k : ℝ) + 1) * Real.pi * x)
  let cTerm1 : ℕ → ℝ → ℝ := fun k x => -2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * x)
  let cTerm2 : ℕ → ℝ → ℝ := fun k x => -2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) ^ 2 * Real.cos ((2 * (k : ℝ) + 1) * Real.pi * x)
  have hu2_sum : Summable (fun k : ℕ => 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) ^ 2) := by
    have hgeom : Summable (fun k : ℕ => 2 * Real.pi ^ 2 * (9 / 20 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (r := (9 / 20 : ℝ)) (by norm_num) (by norm_num)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hgeom
    have h2k : (2 * (k : ℝ) + 1) ^ 2 ≤ (9 : ℝ) ^ k := by
      induction k with
      | zero => norm_num
      | succ j ih =>
        push_cast at ih ⊢; rw [pow_succ (9 : ℝ) j]
        have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have hstep : (2 * ((j : ℝ) + 1) + 1) ^ 2 ≤ 9 * (2 * (j : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith
    have harg : -Real.pi * ((k : ℝ) + 1 / 2) ^ 2 ≤ -Real.pi * (k : ℝ) := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith [Real.pi_pos, sq_nonneg (k : ℝ)]
    have hexp : Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) ≤ (1 / 20 : ℝ) ^ k := by
      calc Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) ≤ Real.exp (-Real.pi * (k : ℝ)) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (-Real.pi)) ^ k := by rw [mul_comm (-Real.pi), Real.exp_nat_mul]
        _ ≤ (1 / 20 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_lt.le k
    calc 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) ^ 2
        = 2 * Real.pi ^ 2 * ((2 * (k : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2)) := by ring
      _ ≤ 2 * Real.pi ^ 2 * ((9 : ℝ) ^ k * (1 / 20 : ℝ) ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul h2k hexp (Real.exp_pos _).le (by positivity)
      _ = 2 * Real.pi ^ 2 * (9 / 20 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hu1_sum : Summable (fun k : ℕ => 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hu2_sum
    have h1 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_gt_three]
    have hpos : (0 : ℝ) < 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) := by positivity
    exact mul_le_mul_of_nonneg_left (by nlinarith : (2 * (k : ℝ) + 1) * Real.pi ≤ ((2 * (k : ℝ) + 1) * Real.pi) ^ 2) hpos.le
  have hθ_real_eq : ∀ x : ℝ, (θFn (x : ℂ)).re = ∑' k : ℕ, cTerm k x := by
    intro x
    rw [θFn_eq_tsum_cos]
    have hterm : (fun k : ℕ => 2 * Complex.exp (-Real.pi * ((k : ℂ) + 1 / 2) ^ 2) *
        Complex.cos ((2 * (k : ℂ) + 1) * Real.pi * (x : ℂ))) =
        (fun k : ℕ => ((cTerm k x : ℝ) : ℂ)) := by
      ext k; dsimp [cTerm]
      rw [show (2 * (k : ℂ) + 1) * Real.pi * (x : ℂ) = (((2 * (k : ℝ) + 1) * Real.pi * x : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos, show -(Real.pi : ℂ) * ((k : ℂ) + 1 / 2) ^ 2 = ((-Real.pi * ((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
      push_cast; ring
    rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hd1_real : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (θFn (t : ℂ)).re) (∑' k : ℕ, cTerm1 k x) x := by
    intro x
    have h := hasDerivAt_tsum_of_isPreconnected (t := Set.univ) hu1_sum isOpen_univ isPreconnected_univ
      (fun k t _ => by
        have hlin : HasDerivAt (fun u : ℝ => (2 * (k : ℝ) + 1) * Real.pi * u) ((2 * (k : ℝ) + 1) * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul ((2 * (k : ℝ) + 1) * Real.pi)
        have h0 := (hlin.cos).const_mul (2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2))
        have heq : 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) *
            (-Real.sin ((2 * (k : ℝ) + 1) * Real.pi * t) * ((2 * (k : ℝ) + 1) * Real.pi)) =
            -2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) *
              Real.sin ((2 * (k : ℝ) + 1) * Real.pi * t) := by ring
        rwa [heq] at h0)
      (fun k t _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num),
          abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
      (Set.mem_univ (0 : ℝ))
      (by
        refine Summable.of_nonneg_of_le (fun _ => by simp; positivity) (fun k => ?_) hu1_sum
        simp only [mul_zero, Real.cos_zero, mul_one]
        have h1 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_gt_three]
        have hpos : (0 : ℝ) < 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) := by positivity
        nlinarith)
      (Set.mem_univ x)
    have hfun : (fun t : ℝ => (θFn (t : ℂ)).re) = (fun t : ℝ => ∑' k : ℕ, cTerm k t) := funext hθ_real_eq
    rw [hfun]; exact h
  have hd2_real : HasDerivAt (fun t : ℝ => ∑' k : ℕ, cTerm1 k t) (∑' k : ℕ, cTerm2 k 0) 0 := by
    exact hasDerivAt_tsum_of_isPreconnected (t := Set.univ) hu2_sum isOpen_univ isPreconnected_univ
      (fun k t _ => by
        have hlin : HasDerivAt (fun u : ℝ => (2 * (k : ℝ) + 1) * Real.pi * u) ((2 * (k : ℝ) + 1) * Real.pi) t := by
          simpa using (hasDerivAt_id t).const_mul ((2 * (k : ℝ) + 1) * Real.pi)
        have h0 := (hlin.sin).const_mul (-2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi))
        have heq : -2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) *
            (Real.cos ((2 * (k : ℝ) + 1) * Real.pi * t) * ((2 * (k : ℝ) + 1) * Real.pi)) =
            -2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) ^ 2 *
              Real.cos ((2 * (k : ℝ) + 1) * Real.pi * t) := by ring
        rwa [heq] at h0)
      (fun k t _ => by
        dsimp only [cTerm2]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num),
          abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
      (Set.mem_univ (0 : ℝ))
      (by simp [cTerm1])
      (Set.mem_univ 0)
  have hθ2_re : (deriv (deriv θFn) 0).re = ∑' k : ℕ, cTerm2 k 0 := by
    have h1 : ∀ x : ℝ, (deriv θFn (x : ℂ)).re = ∑' k : ℕ, cTerm1 k x := by
      intro x
      have hd_c : HasDerivAt (fun t : ℝ => θFn (t : ℂ)) (deriv θFn (x : ℂ)) x := by
        simpa using (differentiable_θFn (x : ℂ)).hasDerivAt.comp_ofReal
      have hd_r : HasDerivAt (fun t : ℝ => (θFn (t : ℂ)).re) (deriv θFn (x : ℂ)).re x := by
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_c
      exact hd_r.unique (hd1_real x)
    have hd_c2 : HasDerivAt (fun t : ℝ => deriv θFn (t : ℂ)) (deriv (deriv θFn) 0) 0 := by
      simpa using (differentiable_θFn.deriv 0).hasDerivAt.comp_ofReal
    have hd_r2 : HasDerivAt (fun t : ℝ => (deriv θFn (t : ℂ)).re) (deriv (deriv θFn) 0).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd_c2
    have hfun : (fun t : ℝ => (deriv θFn (t : ℂ)).re) = (fun t : ℝ => ∑' k : ℕ, cTerm1 k t) := funext h1
    rw [hfun] at hd_r2
    exact hd_r2.unique hd2_real
  have hθ2_le : (deriv (deriv θFn) 0).re ≤ -Real.pi ^ 2 * (θFn 0).re := by
    rw [hθ2_re, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hθ_real_eq 0, ← tsum_mul_left]
    have hsum0 : Summable (fun k : ℕ => cTerm k 0) := by
      refine Summable.of_nonneg_of_le (fun _ => by dsimp [cTerm]; simp; positivity) (fun k => ?_) hu1_sum
      dsimp [cTerm]; simp only [mul_zero, Real.cos_zero, mul_one]
      have h1 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_gt_three]
      nlinarith [Real.exp_pos (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2)]
    have hsum2 : Summable (fun k : ℕ => cTerm2 k 0) := by
      have : (fun k : ℕ => cTerm2 k 0) = (fun k : ℕ => -(2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) ^ 2)) := by
        ext k; dsimp [cTerm2]; simp
      rw [this]; exact hu2_sum.neg
    refine Summable.tsum_le_tsum (fun k => ?_) hsum2 (hsum0.mul_left _)
    dsimp [cTerm, cTerm2]; simp only [mul_zero, Real.cos_zero, mul_one]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * Real.pi ^ 2)
    have heq : 2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * ((2 * (k : ℝ) + 1) * Real.pi) ^ 2 =
        2 * Real.exp (-Real.pi * ((k : ℝ) + 1 / 2) ^ 2) * Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 2 := by ring
    linarith
  have hP0_re : (PFn 0).re = -(1 / 4 : ℝ) * (Real.pi + (deriv (deriv θFn) 0).re / (θFn 0).re) := by
    have hθ2_im : (deriv (deriv θFn) 0).im = 0 := by
      have hd1 : ∀ w, starRingEnd ℂ (deriv θFn w) = deriv θFn (starRingEnd ℂ w) :=
        deriv_conj_eq differentiable_θFn θFn_conj
      have hd2 := deriv_conj_eq differentiable_θFn.deriv hd1 0
      simp only [map_zero] at hd2
      have him := congrArg Complex.im hd2; simp only [Complex.conj_im] at him; linarith
    have hθ0_eq : θFn 0 = ((θFn 0).re : ℂ) := Complex.ext rfl (by simp [hθ0_real])
    have hθ2_eq : deriv (deriv θFn) 0 = ((deriv (deriv θFn) 0).re : ℂ) := Complex.ext rfl (by simp [hθ2_im])
    dsimp [PFn]
    rw [deriv_θFn_zero, zero_pow (by norm_num), sub_zero, hθ0_eq, hθ2_eq]
    have hne : ((θFn 0).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ0_pos.ne'
    have hsimp : ((deriv (deriv θFn) 0).re : ℂ) * ((θFn 0).re : ℂ) / ((θFn 0).re : ℂ) ^ 2 =
        (((deriv (deriv θFn) 0).re / (θFn 0).re : ℝ) : ℂ) := by
      push_cast; field_simp [hne]
    rw [hsimp]
    have hcast : -(1 / 4 : ℂ) * ((Real.pi : ℂ) + (((deriv (deriv θFn) 0).re / (θFn 0).re : ℝ) : ℂ)) =
        ((-(1 / 4 : ℝ) * (Real.pi + (deriv (deriv θFn) 0).re / (θFn 0).re) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_re]
    simp only [Complex.ofReal_re]
  rw [hP0_re]
  have hdiv_le : (deriv (deriv θFn) 0).re / (θFn 0).re ≤ -Real.pi ^ 2 := by
    rw [div_le_iff₀ hθ0_pos]; linarith
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

private lemma PFn_ode : ∀ z : ℂ, θFn z ≠ 0 →
    (deriv PFn z) ^ 2 = 16 * PFn z ^ 3 - 16 * PFn 0 ^ 2 * PFn z := by
  obtain ⟨r₀, c₂, Q, hr₀_pos, hr₀_le, hQ_diff, hP_eq, htend0⟩ := PFn_laurent_at_half
  let F : ℂ → ℂ := fun z => (deriv PFn z) ^ 2 - 16 * PFn z ^ 3 + 20 * c₂ * PFn z
  let isPole : ℂ → Prop := fun z => ∃ a b₀ : ℤ, z = (a : ℂ) + (b₀ : ℂ) * Complex.I + 1 / 2
  classical
  let F_ext : ℂ → ℂ := fun z => if isPole z then 0 else F z
  have hF_shift : ∀ (a b₀ : ℤ) (z : ℂ), F_ext ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) = F_ext z := by
    intro a b₀ z
    dsimp [F_ext]
    have hp_iff : isPole ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) ↔ isPole z := by
      constructor
      · rintro ⟨a', b', h⟩
        refine ⟨a' - a, b' - b₀, ?_⟩; push_cast; linear_combination h
      · rintro ⟨a', b', h⟩
        refine ⟨a + a', b₀ + b', ?_⟩; push_cast; linear_combination h
    by_cases hp : isPole z
    · rw [if_pos (hp_iff.mpr hp), if_pos hp]
    · rw [if_neg (mt hp_iff.mp hp), if_neg hp]
      have hθz : θFn z ≠ 0 := θFn_ne_zero_of_not_half_lattice fun a' b' h => hp ⟨a', b', h⟩
      have hP_s : PFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) = PFn z := PFn_shift a b₀ z hθz
      have hdP_s : deriv PFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) = deriv PFn z := by
        have hopen : IsOpen {w : ℂ | θFn w ≠ 0} :=
          differentiable_θFn.continuous.isOpen_preimage _ isOpen_ne
        have hev : (fun w => PFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + w)) =ᶠ[nhds z] PFn := by
          filter_upwards [hopen.mem_nhds hθz] with w hw
          exact PFn_shift a b₀ w hw
        have hd1 : HasDerivAt (fun w => PFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + w))
            (deriv PFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z)) z := by
          have hθs : θFn ((a : ℂ) + (b₀ : ℂ) * Complex.I + z) ≠ 0 := by
            rw [θFn_shift]; exact mul_ne_zero (mul_ne_zero (zpow_ne_zero a (by norm_num)) (Complex.exp_ne_zero _)) hθz
          have hc := (PFn_diff_of_ne hθs).hasDerivAt.comp z ((hasDerivAt_id z).const_add _)
          rw [mul_one] at hc; exact hc
        exact (hd1.congr_of_eventuallyEq hev.symm).unique (PFn_diff_of_ne hθz).hasDerivAt
      dsimp [F]; rw [hP_s, hdP_s]
  have hF_ext_diff : Differentiable ℂ F_ext := by
    intro z
    by_cases hp : isPole z
    · obtain ⟨a, b₀, rfl⟩ := hp
      -- By periodicity, F_ext((a + b₀*I + 1/2) + t) = F_ext(1/2 + t)
      have hdiff_half : DifferentiableAt ℂ F_ext (1 / 2 : ℂ) := by
        have hF_punct : ∀ t ∈ ball (0 : ℂ) r₀, t ≠ 0 → F_ext (1 / 2 + t) = F (1 / 2 + t) := by
          intro t ht ht0
          dsimp [F_ext]
          rw [if_neg]
          rintro ⟨a', b', h⟩
          have ht4 : ‖t‖ < 1 / 4 := lt_of_lt_of_le (by simpa [Metric.mem_ball] using ht) hr₀_le
          have hsub : t = (a' : ℂ) + (b' : ℂ) * Complex.I := by linear_combination h
          have hnorm_sq : ‖t‖ ^ 2 = (a' : ℝ) ^ 2 + (b' : ℝ) ^ 2 := by
            rw [hsub, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
          have hlt1 : (a' : ℝ) ^ 2 + (b' : ℝ) ^ 2 < 1 := by nlinarith [norm_nonneg t]
          have ha0 : a' = 0 := by
            by_contra ha
            have ha_sq : (1 : ℤ) ≤ a' ^ 2 := by
              have : a' ≤ -1 ∨ 1 ≤ a' := by omega
              rcases this with h | h <;> nlinarith
            have : (1 : ℝ) ≤ (a' : ℝ) ^ 2 := by exact_mod_cast ha_sq
            nlinarith [sq_nonneg (b' : ℝ)]
          have hb0 : b' = 0 := by
            by_contra hb
            have hb_sq : (1 : ℤ) ≤ b' ^ 2 := by
              have : b' ≤ -1 ∨ 1 ≤ b' := by omega
              rcases this with h | h <;> nlinarith
            have : (1 : ℝ) ≤ (b' : ℝ) ^ 2 := by exact_mod_cast hb_sq
            nlinarith [sq_nonneg (a' : ℝ)]
          rw [ha0, hb0, Int.cast_zero, zero_mul, add_zero] at hsub; exact ht0 hsub
        have hlim : Filter.Tendsto F_ext (nhdsWithin (1 / 2 : ℂ) {(1 / 2 : ℂ)}ᶜ) (nhds 0) := by
          have hcomp : Filter.Tendsto (fun z : ℂ => z - 1 / 2)
              (nhdsWithin (1 / 2 : ℂ) {(1 / 2 : ℂ)}ᶜ) (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · have h0 : ContinuousAt (fun z : ℂ => z - 1 / 2) (1 / 2) := by fun_prop
              have h0' : Filter.Tendsto (fun z : ℂ => z - 1 / 2) (nhds (1 / 2 : ℂ)) (nhds 0) := by
                simpa [sub_self] using h0.tendsto
              exact h0'.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with w hw
              exact sub_ne_zero.mpr hw
          have ht := htend0.comp hcomp
          refine ht.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (Metric.mem_ball_self (x := (1 / 2 : ℂ)) hr₀_pos)),
            self_mem_nhdsWithin] with w hw hne
          have hsub_mem : w - 1 / 2 ∈ ball (0 : ℂ) r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          have h1 := hF_punct (w - 1 / 2) hsub_mem (sub_ne_zero.mpr hne)
          simp only [Function.comp_def, add_sub_cancel] at h1 ⊢
          exact h1.symm
        obtain ⟨r₃, hr₃_pos, hr₃_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim 1 zero_lt_one
        set r₄ : ℝ := min r₀ r₃
        have hr₄_pos : 0 < r₄ := lt_min hr₀_pos hr₃_pos
        have hd_punct : DifferentiableOn ℂ F_ext (ball (1 / 2 : ℂ) r₄ \ {1 / 2}) := by
          intro w ⟨hw, hne⟩
          have hw_sub : w - 1 / 2 ∈ ball (0 : ℂ) r₀ := by
            have := Metric.ball_subset_ball (min_le_left _ _) hw
            simpa [Metric.mem_ball, dist_eq_norm] using this
          have hw_ne0 : w - 1 / 2 ≠ 0 := sub_ne_zero.mpr hne
          have hθw : θFn w ≠ 0 := by
            have h1 := hF_punct (w - 1 / 2) hw_sub hw_ne0
            -- actually prove directly via not_half_lattice
            refine θFn_ne_zero_of_not_half_lattice fun a' b' h => ?_
            have ht4 : ‖w - 1 / 2‖ < 1 / 4 := lt_of_lt_of_le (by simpa [Metric.mem_ball] using hw_sub) hr₀_le
            have hsub : w - 1 / 2 = (a' : ℂ) + (b' : ℂ) * Complex.I := by linear_combination h
            have hnorm_sq : ‖w - 1 / 2‖ ^ 2 = (a' : ℝ) ^ 2 + (b' : ℝ) ^ 2 := by
              rw [hsub, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
            have hlt1 : (a' : ℝ) ^ 2 + (b' : ℝ) ^ 2 < 1 := by nlinarith [norm_nonneg (w - 1 / 2)]
            have ha0 : a' = 0 := by
              by_contra ha
              have ha_sq : (1 : ℤ) ≤ a' ^ 2 := by
                have : a' ≤ -1 ∨ 1 ≤ a' := by omega
                rcases this with h | h <;> nlinarith
              have : (1 : ℝ) ≤ (a' : ℝ) ^ 2 := by exact_mod_cast ha_sq
              nlinarith [sq_nonneg (b' : ℝ)]
            have hb0 : b' = 0 := by
              by_contra hb
              have hb_sq : (1 : ℤ) ≤ b' ^ 2 := by
                have : b' ≤ -1 ∨ 1 ≤ b' := by omega
                rcases this with h | h <;> nlinarith
              have : (1 : ℝ) ≤ (b' : ℝ) ^ 2 := by exact_mod_cast hb_sq
              nlinarith [sq_nonneg (a' : ℝ)]
            rw [ha0, hb0, Int.cast_zero, zero_mul, add_zero] at hsub; exact hw_ne0 hsub
          have hP_da : DifferentiableOn ℂ PFn {u : ℂ | θFn u ≠ 0} :=
            fun u hu => (PFn_diff_of_ne hu).differentiableWithinAt
          have hopen : IsOpen {u : ℂ | θFn u ≠ 0} :=
            differentiable_θFn.continuous.isOpen_preimage _ isOpen_ne
          have hdP_da : DifferentiableAt ℂ (deriv PFn) w :=
            (hP_da.deriv hopen).differentiableAt (hopen.mem_nhds hθw)
          have hF_da : DifferentiableAt ℂ F w := by
            dsimp [F]
            exact ((hdP_da.pow 2).sub ((differentiableAt_const 16).mul ((PFn_diff_of_ne hθw).pow 3))).add
              ((differentiableAt_const _).mul (PFn_diff_of_ne hθw))
          have hev : F_ext =ᶠ[nhds w] F := by
            filter_upwards [(isOpen_ball.inter isOpen_ne).mem_nhds ⟨hw, hne⟩] with u ⟨hu, hune⟩
            have hu_sub : u - 1 / 2 ∈ ball (0 : ℂ) r₀ := by
              have := Metric.ball_subset_ball (min_le_left _ _) hu
              simpa [Metric.mem_ball, dist_eq_norm] using this
            have := hF_punct (u - 1 / 2) hu_sub (sub_ne_zero.mpr hune)
            simpa only [add_sub_cancel] using this
          exact (hF_da.congr_of_eventuallyEq hev).differentiableWithinAt
        have hbdd : BddAbove (norm ∘ F_ext '' (ball (1 / 2 : ℂ) r₄ \ {1 / 2})) := by
          refine ⟨1, ?_⟩
          rintro _ ⟨w, ⟨hw, hne⟩, rfl⟩
          have hw3 : dist w (1 / 2) < r₃ := lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _)
          have := hr₃_bd hne hw3
          simpa [dist_zero_right] using this.le
        have hrem := Complex.differentiableOn_update_limUnder_of_bddAbove
          (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₄_pos)) hd_punct hbdd
        have hlim_eq : limUnder (nhdsWithin (1 / 2 : ℂ) {(1 / 2 : ℂ)}ᶜ) F_ext = 0 := hlim.limUnder_eq
        have hF_half : F_ext (1 / 2 : ℂ) = 0 := by
          dsimp [F_ext]; rw [if_pos ⟨0, 0, by simp⟩]
        have hupd_eq : Function.update F_ext (1 / 2 : ℂ) (limUnder (nhdsWithin (1 / 2 : ℂ) {(1 / 2 : ℂ)}ᶜ) F_ext) = F_ext := by
          rw [hlim_eq, ← hF_half, Function.update_eq_self]
        rw [hupd_eq] at hrem
        exact hrem.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₄_pos))
      have hfun : F_ext = fun w => F_ext (w - ((a : ℂ) + (b₀ : ℂ) * Complex.I)) := by
        ext w
        have := hF_shift a b₀ (w - ((a : ℂ) + (b₀ : ℂ) * Complex.I))
        simpa [add_sub_cancel] using this
      rw [hfun]
      have hsub_d : DifferentiableAt ℂ (fun w : ℂ => w - ((a : ℂ) + (b₀ : ℂ) * Complex.I))
          ((a : ℂ) + (b₀ : ℂ) * Complex.I + 1 / 2) :=
        differentiableAt_id.sub (differentiableAt_const _)
      have harg : (a : ℂ) + (b₀ : ℂ) * Complex.I + 1 / 2 - ((a : ℂ) + (b₀ : ℂ) * Complex.I) = 1 / 2 := by ring
      have hdiff_at : DifferentiableAt ℂ F_ext
          ((a : ℂ) + (b₀ : ℂ) * Complex.I + 1 / 2 - ((a : ℂ) + (b₀ : ℂ) * Complex.I)) := by
        rwa [harg]
      exact hdiff_at.comp ((a : ℂ) + (b₀ : ℂ) * Complex.I + 1 / 2) hsub_d
    · have hθz : θFn z ≠ 0 := θFn_ne_zero_of_not_half_lattice fun a b₀ h => hp ⟨a, b₀, h⟩
      have hopen : IsOpen {u : ℂ | θFn u ≠ 0} :=
        differentiable_θFn.continuous.isOpen_preimage _ isOpen_ne
      have hP_da : DifferentiableOn ℂ PFn {u : ℂ | θFn u ≠ 0} :=
        fun u hu => (PFn_diff_of_ne hu).differentiableWithinAt
      have hdP_da : DifferentiableAt ℂ (deriv PFn) z :=
        (hP_da.deriv hopen).differentiableAt (hopen.mem_nhds hθz)
      have hF_da : DifferentiableAt ℂ F z := by
        dsimp [F]
        exact ((hdP_da.pow 2).sub ((differentiableAt_const 16).mul ((PFn_diff_of_ne hθz).pow 3))).add
          ((differentiableAt_const _).mul (PFn_diff_of_ne hθz))
      have hev : F_ext =ᶠ[nhds z] F := by
        filter_upwards [hopen.mem_nhds hθz] with u hu
        dsimp [F_ext]; rw [if_neg]
        rintro ⟨a, b₀, rfl⟩
        apply hu
        rw [θFn_shift, θFn_half_zero, mul_zero]
      exact hF_da.congr_of_eventuallyEq hev
  have hF_bdd : Bornology.IsBounded (Set.range F_ext) := by
    have hcomp : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF_ext_diff.continuous.continuousOn
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨z, rfl⟩
    set a : ℤ := ⌊z.re + 1 / 2⌋
    set b₀ : ℤ := ⌊z.im + 1 / 2⌋
    set w : ℂ := z - ((a : ℂ) + (b₀ : ℂ) * Complex.I)
    have hz_eq : z = (a : ℂ) + (b₀ : ℂ) * Complex.I + w := by dsimp [w]; ring
    have hw_re : |w.re| ≤ 1 / 2 := by
      have : w.re = z.re - (a : ℝ) := by dsimp [w]; simp
      rw [this, abs_le]
      constructor <;> linarith [Int.floor_le (z.re + 1 / 2), Int.lt_floor_add_one (z.re + 1 / 2)]
    have hw_im : |w.im| ≤ 1 / 2 := by
      have : w.im = z.im - (b₀ : ℝ) := by dsimp [w]; simp
      rw [this, abs_le]
      constructor <;> linarith [Int.floor_le (z.im + 1 / 2), Int.lt_floor_add_one (z.im + 1 / 2)]
    have hw_mem : w ∈ closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖w‖ ^ 2 ≤ 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have h1 : w.re ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hw_re 2) (by norm_num)
        have h2 : w.im ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hw_im 2) (by norm_num)
        nlinarith
      nlinarith [norm_nonneg w]
    rw [hz_eq, hF_shift, Metric.mem_closedBall, dist_zero_right]
    exact le_trans (hC w hw_mem) (le_max_left _ _)
  have hF_ext_zero : ∀ z : ℂ, F_ext z = 0 := by
    intro z
    have h1 := Complex.liouville_theorem_aux hF_ext_diff hF_bdd z (1 / 2 : ℂ)
    have h2 : F_ext (1 / 2 : ℂ) = 0 := by dsimp [F_ext]; rw [if_pos ⟨0, 0, by simp⟩]
    rw [h1, h2]
  have hF_zero : ∀ z : ℂ, θFn z ≠ 0 → F z = 0 := by
    intro z hθ
    have h1 := hF_ext_zero z
    dsimp [F_ext] at h1
    rw [if_neg] at h1
    · exact h1
    · rintro ⟨a, b₀, rfl⟩; apply hθ; rw [θFn_shift, θFn_half_zero, mul_zero]
  -- Evaluate at z = 0 to identify 20 * c₂ = 16 * PFn 0 ^ 2
  have hθ0_ne : θFn 0 ≠ 0 := θFn_ne_zero_of_norm_lt_half (by simp)
  have hdP0 : deriv PFn 0 = 0 := by
    have hd : HasDerivAt (fun z => PFn (-z)) (-deriv PFn 0) 0 := by
      have h1 : HasDerivAt PFn (deriv PFn 0) (-0) := by simpa using (PFn_diff_of_ne hθ0_ne).hasDerivAt
      have hc := HasDerivAt.comp (0 : ℂ) h1 (hasDerivAt_id (0 : ℂ)).neg
      rw [mul_neg_one] at hc; exact hc
    have hfun : (fun z => PFn (-z)) = PFn := funext PFn_neg
    rw [hfun] at hd
    have heq := hd.unique (PFn_diff_of_ne hθ0_ne).hasDerivAt
    exact (mul_eq_zero.mp (by linear_combination -heq : 2 * deriv PFn 0 = 0)).resolve_left (by norm_num)
  have hP0_ne : PFn 0 ≠ 0 := by
    intro h0; have := PFn_zero_re_pos.1; rw [h0, Complex.zero_re] at this; linarith
  have hc2_eq : 20 * c₂ = 16 * PFn 0 ^ 2 := by
    have h0 := hF_zero 0 hθ0_ne
    dsimp [F] at h0
    rw [hdP0, zero_pow (by norm_num), zero_sub] at h0
    have hfac : (20 * c₂ - 16 * PFn 0 ^ 2) * PFn 0 = 0 := by linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hP0_ne)
  intro z hθ
  have hz := hF_zero z hθ
  dsimp [F] at hz
  rw [hc2_eq] at hz
  linear_combination hz

private lemma PFn_zero_eq_omega_sq :
    PFn 0 = ((∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) : ℝ) : ℂ) ^ 2 := by
  let p : ℝ → ℝ := fun x => (PFn (x : ℂ)).re
  have hP_real : ∀ x : ℝ, PFn (x : ℂ) = (p x : ℂ) := by
    intro x
    apply Complex.ext
    · rfl
    · have h := PFn_conj (x : ℂ)
      simp only [Complex.conj_ofReal] at h
      have him := congrArg Complex.im h; simp only [Complex.conj_im] at him
      simp only [Complex.ofReal_im]; linarith
  have hθ_real_ne : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 → θFn (x : ℂ) ≠ 0 := by
    intro x hx0 hx1
    apply θFn_ne_zero_of_norm_lt_half
    rw [Complex.norm_real, Real.norm_of_nonneg hx0]; exact hx1
  have hp_diff : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 →
      HasDerivAt p (deriv PFn (x : ℂ)).re x ∧ deriv PFn (x : ℂ) = ((deriv p x : ℝ) : ℂ) := by
    intro x hx0 hx1
    have hd_c : HasDerivAt (fun t : ℝ => PFn (t : ℂ)) (deriv PFn (x : ℂ)) x := by
      simpa using (PFn_diff_of_ne (hθ_real_ne x hx0 hx1)).hasDerivAt.comp_ofReal
    have hd_r : HasDerivAt p (deriv PFn (x : ℂ)).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_c
    have hd_c' : HasDerivAt (fun t : ℝ => (p t : ℂ)) ((deriv p x : ℝ) : ℂ) x :=
      hd_r.ofReal_comp.congr_deriv (by rw [hd_r.deriv])
    have hfun : (fun t : ℝ => PFn (t : ℂ)) = (fun t : ℝ => (p t : ℂ)) := funext hP_real
    rw [hfun] at hd_c
    exact ⟨hd_r, hd_c.unique hd_c'⟩
  have hp_ode : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 →
      (deriv p x) ^ 2 = 16 * p x * (p x ^ 2 - p 0 ^ 2) := by
    intro x hx0 hx1
    have h1 := PFn_ode (x : ℂ) (hθ_real_ne x hx0 hx1)
    rw [(hp_diff x hx0 hx1).2, hP_real x, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hP_real 0] at h1
    have h2 : ((deriv p x) ^ 2 : ℝ) = 16 * p x ^ 3 - 16 * p 0 ^ 2 * p x := by
      have := congrArg Complex.re h1
      norm_cast at this
    linarith
  have hp0_pos : 0 < p 0 := PFn_zero_re_pos.1
  have hp_cont : ContinuousOn p (Set.Ico 0 (1 / 2)) :=
    fun x hx => ((hp_diff x hx.1 hx.2).1.continuousAt).continuousWithinAt
  have hp_deriv_cont : ContinuousOn (deriv p) (Set.Ico 0 (1 / 2)) := by
    intro x hx
    have hθ_open : IsOpen {z : ℂ | θFn z ≠ 0} :=
      differentiable_θFn.continuous.isOpen_preimage _ isOpen_ne
    have hP_do : DifferentiableOn ℂ PFn {z : ℂ | θFn z ≠ 0} :=
      fun z hz => (PFn_diff_of_ne hz).differentiableWithinAt
    have hdP_cont : ContinuousAt (deriv PFn) (x : ℂ) :=
      ((hP_do.deriv hθ_open).differentiableAt (hθ_open.mem_nhds (hθ_real_ne x hx.1 hx.2))).continuousAt
    have hc : ContinuousAt (fun t : ℝ => (deriv PFn (t : ℂ)).re) x :=
      Complex.continuous_re.continuousAt.comp (hdP_cont.comp Complex.continuous_ofReal.continuousAt)
    have hev : (fun t : ℝ => (deriv PFn (t : ℂ)).re) =ᶠ[nhdsWithin x (Set.Ico 0 (1 / 2))] deriv p := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hp_diff t ht.1 ht.2).1.deriv.symm
    exact (hc.continuousWithinAt).congr_of_eventuallyEq hev.symm (hp_diff x hx.1 hx.2).1.deriv
  obtain ⟨r₀, _, Q, hr₀_pos, hr₀_le, hQ_diff, hP_eq, _⟩ := PFn_laurent_at_half
  have hQ_cont0 : ContinuousAt Q 0 :=
    (hQ_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos))).continuousAt
  have hp_tend_top : Filter.Tendsto p (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) Filter.atTop := by
    have h1 : Filter.Tendsto (fun x : ℝ => (1 / (4 * (x - 1 / 2) ^ 2) : ℝ) + (Q ((x - 1 / 2 : ℝ) : ℂ)).re)
        (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) Filter.atTop := by
      have hinv : Filter.Tendsto (fun x : ℝ => (1 / (4 * (x - 1 / 2) ^ 2) : ℝ))
          (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) Filter.atTop := by
        have hsq : Filter.Tendsto (fun x : ℝ => (x - 1 / 2) ^ 2)
            (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h0 : ContinuousAt (fun x : ℝ => (x - 1 / 2) ^ 2) (1 / 2) := by fun_prop
            have h0' : Filter.Tendsto (fun x : ℝ => (x - 1 / 2) ^ 2) (nhds (1 / 2 : ℝ)) (nhds 0) := by
              simpa [sub_self] using h0.tendsto
            exact h0'.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with x hx
            have hx' : x < 1 / 2 := hx
            exact sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hx'))
        have hinv0 : Filter.Tendsto (fun x : ℝ => ((x - 1 / 2) ^ 2)⁻¹)
            (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) Filter.atTop :=
          tendsto_inv_nhdsGT_zero.comp hsq
        have hmul := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) hinv0
        refine hmul.congr fun x => by rw [one_div, ← mul_inv, ← one_div]
      have hq : Filter.Tendsto (fun x : ℝ => (Q ((x - 1 / 2 : ℝ) : ℂ)).re)
          (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) (nhds (Q 0).re) := by
        have hsub : Filter.Tendsto (fun x : ℝ => ((x - 1 / 2 : ℝ) : ℂ)) (nhds (1 / 2 : ℝ)) (nhds (0 : ℂ)) := by
          have h0 : ContinuousAt (fun x : ℝ => ((x - 1 / 2 : ℝ) : ℂ)) (1 / 2) := by fun_prop
          simpa [sub_self] using h0.tendsto
        exact (Complex.continuous_re.continuousAt.tendsto.comp (hQ_cont0.tendsto.comp hsub)).mono_left nhdsWithin_le_nhds
      exact Filter.Tendsto.atTop_add hinv hq
    refine h1.congr' ?_
    filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioo (a := 1 / 2 - r₀) (b := 1 / 2 + r₀)).mem_nhds (x := (1 / 2 : ℝ)) ⟨by linarith, by linarith⟩),
      self_mem_nhdsWithin] with x hx hlt
    have hmem : ((x - 1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hne0 : ((x - 1 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (ne_of_lt hlt))
    have heq := hP_eq ((x - 1 / 2 : ℝ) : ℂ) hmem hne0
    have harg : (1 / 2 : ℂ) + ((x - 1 / 2 : ℝ) : ℂ) = (x : ℂ) := by push_cast; ring
    rw [harg] at heq
    dsimp [p]; rw [heq]
    have hcast : (1 : ℂ) / (4 * ((x - 1 / 2 : ℝ) : ℂ) ^ 2) = (((1 / (4 * (x - 1 / 2) ^ 2) : ℝ) : ℂ)) := by push_cast; ring
    rw [hcast, Complex.add_re, Complex.ofReal_re]
  -- Second derivative at 0: deriv (deriv p) 0 = 16 * p 0 ^ 2 > 0
  have hdp_pos_near0 : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < deriv p x := by
    have hP_ne_ball : ∀ z ∈ ball (0 : ℂ) (1 / 2), θFn z ≠ 0 := fun z hz =>
      θFn_ne_zero_of_norm_lt_half (by simpa [Metric.mem_ball] using hz)
    have hP_do : DifferentiableOn ℂ PFn (ball 0 (1 / 2)) :=
      fun z hz => (PFn_diff_of_ne (hP_ne_ball z hz)).differentiableWithinAt
    have hdP_ne_ident : ∃ z ∈ ball (0 : ℂ) (1 / 2), deriv PFn z ≠ 0 := by
      by_contra hall; push Not at hall
      have hconst : ∀ x ∈ ball (0 : ℂ) (1 / 2), ∀ y ∈ ball (0 : ℂ) (1 / 2), PFn x = PFn y :=
        fun x hx y hy => (convex_ball (0 : ℂ) (1 / 2)).is_const_of_fderivWithin_eq_zero hP_do
          (fun z hz => by
            rw [fderivWithin_of_isOpen isOpen_ball hz]
            have := (hP_do.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.hasFDerivAt.fderiv
            rw [this, hall z hz]; ext; simp) hx hy
      obtain ⟨x, ⟨hx_p, hx_pos⟩, hx_lt⟩ := ((hp_tend_top.eventually (Filter.eventually_gt_atTop (p 0))).and
        (nhdsWithin_le_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))) |>.and
        self_mem_nhdsWithin).exists
      have hx_pos' : 0 < x := hx_pos
      have hx_lt' : x < 1 / 2 := hx_lt
      have hmem : (x : ℂ) ∈ ball (0 : ℂ) (1 / 2) := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx_pos'.le]
        exact hx_lt'
      have heq := hconst (x : ℂ) hmem 0 (Metric.mem_ball_self (by norm_num))
      have hre := congrArg Complex.re heq
      change p x = p 0 at hre
      linarith [hx_p]
    have hode2_all : ∀ z ∈ ball (0 : ℂ) (1 / 2), deriv (deriv PFn) z = 8 * (3 * PFn z ^ 2 - PFn 0 ^ 2) := by
      have hprod_zero : ∀ z ∈ ball (0 : ℂ) (1 / 2),
          deriv PFn z * (deriv (deriv PFn) z - 8 * (3 * PFn z ^ 2 - PFn 0 ^ 2)) = 0 := by
        intro z hz
        have hev : (fun w => (deriv PFn w) ^ 2) =ᶠ[nhds z] (fun w => 16 * PFn w ^ 3 - 16 * PFn 0 ^ 2 * PFn w) := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          exact PFn_ode w (hP_ne_ball w hw)
        have hd1 : HasDerivAt (fun w => (deriv PFn w) ^ 2) (2 * deriv PFn z * deriv (deriv PFn) z) z := by
          have h0 := ((hP_do.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.pow 2
          have heq : ((2 : ℕ) : ℂ) * deriv PFn z ^ (2 - 1) * deriv (deriv PFn) z =
              2 * deriv PFn z * deriv (deriv PFn) z := by push_cast; ring
          rwa [heq] at h0
        have hd2 : HasDerivAt (fun w => 16 * PFn w ^ 3 - 16 * PFn 0 ^ 2 * PFn w)
            (16 * (3 * PFn z ^ 2 - PFn 0 ^ 2) * deriv PFn z) z := by
          have hp_d := (hP_do.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
          have h0 := ((hp_d.pow 3).const_mul 16).sub (hp_d.const_mul (16 * PFn 0 ^ 2))
          have heq : 16 * (((3 : ℕ) : ℂ) * PFn z ^ (3 - 1) * deriv PFn z) - 16 * PFn 0 ^ 2 * deriv PFn z =
              16 * (3 * PFn z ^ 2 - PFn 0 ^ 2) * deriv PFn z := by push_cast; ring
          rwa [heq] at h0
        have heq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
        have h2 : 2 * (deriv PFn z * (deriv (deriv PFn) z - 8 * (3 * PFn z ^ 2 - PFn 0 ^ 2))) = 0 := by
          linear_combination heq
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := hdP_ne_ident
      have hev_eq : (deriv (deriv PFn)) =ᶠ[nhds z₀] (fun z => 8 * (3 * PFn z ^ 2 - PFn 0 ^ 2)) := by
        filter_upwards [((hP_do.deriv isOpen_ball).continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne).mem_nhds ⟨hz₀_mem, hz₀_ne⟩] with z ⟨hz_b, hz_ne⟩
        exact sub_eq_zero.mp ((mul_eq_zero.mp (hprod_zero z hz_b)).resolve_left hz_ne)
      have han1 : AnalyticOnNhd ℂ (deriv (deriv PFn)) (ball 0 (1 / 2)) :=
        ((hP_do.deriv isOpen_ball).deriv isOpen_ball).analyticOnNhd isOpen_ball
      have han2 : AnalyticOnNhd ℂ (fun z => 8 * (3 * PFn z ^ 2 - PFn 0 ^ 2)) (ball 0 (1 / 2)) :=
        (((differentiableOn_const 8).mul (((differentiableOn_const 3).mul (hP_do.pow 2)).sub (differentiableOn_const _)))).analyticOnNhd isOpen_ball
      have heqOn := han1.eqOn_of_preconnected_of_eventuallyEq han2 (convex_ball (0 : ℂ) (1 / 2)).isPreconnected hz₀_mem hev_eq
      intro z hz; exact heqOn hz
    have hd2_0 : HasDerivAt (deriv p) (16 * p 0 ^ 2) 0 := by
      have hd_c2 : HasDerivAt (fun t : ℝ => deriv PFn (t : ℂ)) (deriv (deriv PFn) 0) 0 := by
        simpa using ((hP_do.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))).hasDerivAt.comp_ofReal
      have hd_r2 : HasDerivAt (fun t : ℝ => (deriv PFn (t : ℂ)).re) (deriv (deriv PFn) 0).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd_c2
      have hval : (deriv (deriv PFn) 0).re = 16 * p 0 ^ 2 := by
        rw [hode2_all 0 (Metric.mem_ball_self (by norm_num)), show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hP_real 0]
        have hcast : (8 : ℂ) * (3 * (p 0 : ℂ) ^ 2 - (p 0 : ℂ) ^ 2) = (((16 * p 0 ^ 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [hcast, Complex.ofReal_re]
      rw [hval] at hd_r2
      have hev : (fun t : ℝ => (deriv PFn (t : ℂ)).re) =ᶠ[nhds (0 : ℝ)] deriv p := by
        filter_upwards [(isOpen_Ioo (a := -(1 / 2 : ℝ)) (b := 1 / 2)).mem_nhds ⟨by norm_num, by norm_num⟩] with t ht
        have ht_b : (t : ℂ) ∈ ball (0 : ℂ) (1 / 2) := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht
        have hd_ct : HasDerivAt (fun u : ℝ => PFn (u : ℂ)) (deriv PFn (t : ℂ)) t := by
          simpa using (hP_do.differentiableAt (isOpen_ball.mem_nhds ht_b)).hasDerivAt.comp_ofReal
        exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_ct).deriv.symm
      exact hd_r2.congr_of_eventuallyEq hev.symm
    have hdp0 : deriv p 0 = 0 := by
      have hp0_d : HasDerivAt p (deriv p 0) 0 := by
        have h0 := (hp_diff 0 le_rfl (by norm_num)).1
        rwa [← h0.deriv] at h0
      have hd : HasDerivAt (fun t : ℝ => p (-t)) (-deriv p 0) 0 := by
        have h1 : HasDerivAt p (deriv p 0) (-0) := by simpa using hp0_d
        have hc := HasDerivAt.comp (0 : ℝ) h1 (hasDerivAt_id (0 : ℝ)).neg
        rw [mul_neg_one] at hc; exact hc
      have hfun : (fun t : ℝ => p (-t)) = p := by
        ext t; dsimp [p]; rw [Complex.ofReal_neg, PFn_neg]
      rw [hfun] at hd
      have heq := hd.unique hp0_d
      linarith
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd2_0
    have hpos : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t⁻¹ * (deriv p t - deriv p 0) := by
      have hmono := hslope.mono_left (nhdsWithin_mono 0 (fun t (ht : 0 < t) => ne_of_gt ht))
      exact (hmono.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < 16 * p 0 ^ 2))).mono fun t ht => by
        simpa [smul_eq_mul] using ht
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht0
    rw [hdp0, sub_zero] at ht
    have hmul := mul_lt_mul_of_pos_left ht ht0
    rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul] at hmul
  -- Show ∀ x ∈ (0, 1/2), 0 < deriv p x ∧ p 0 < p x
  have hp_pos_inc : ∀ x : ℝ, 0 < x → x < 1 / 2 → 0 < deriv p x ∧ p 0 < p x := by
    have hno_zero : ∀ x : ℝ, 0 < x → x < 1 / 2 → 0 < deriv p x := by
      by_contra h
      push Not at h
      obtain ⟨x₁, hx₁0, hx₁_lt, hle0⟩ := h
      let S : Set ℝ := {x ∈ Set.Ioc 0 x₁ | deriv p x ≤ 0}
      have hSne : S.Nonempty := ⟨x₁, ⟨hx₁0, le_rfl⟩, hle0⟩
      have hSbdd : BddBelow S := ⟨0, fun x hx => hx.1.1.le⟩
      set x₀ : ℝ := sInf S
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hdp_pos_near0
      have hx₀_ge : min δ x₁ ≤ x₀ := by
        refine le_csInf hSne fun x hx => ?_
        by_contra hlt
        push Not at hlt
        have hx_pos : 0 < x := hx.1.1
        have hx_lt_δ : x < δ := lt_of_lt_of_le hlt (min_le_left _ _)
        have hpos_x : 0 < deriv p x :=
          hδ ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx_pos] using hx_lt_δ, hx_pos⟩
        linarith [hx.2]
      have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (lt_min hδ_pos hx₁0) hx₀_ge
      have hx₀_le : x₀ ≤ x₁ := csInf_le hSbdd ⟨⟨hx₁0, le_rfl⟩, hle0⟩
      have hx₀_lt : x₀ < 1 / 2 := lt_of_le_of_lt hx₀_le hx₁_lt
      have hpos_before : ∀ x ∈ Set.Ioo 0 x₀, 0 < deriv p x := by
        intro x hx
        by_contra hle; push Not at hle
        have hmem : x ∈ S := ⟨⟨hx.1, le_trans hx.2.le hx₀_le⟩, hle⟩
        linarith [csInf_le hSbdd hmem, hx.2]
      have hdp_x₀_le : deriv p x₀ ≤ 0 := by
        have hS_eq : S = {x ∈ Set.Icc (min δ x₁) x₁ | deriv p x ≤ 0} := by
          ext x; constructor
          · intro hx; exact ⟨⟨le_trans hx₀_ge (csInf_le hSbdd hx), hx.1.2⟩, hx.2⟩
          · intro hx; exact ⟨⟨lt_of_lt_of_le (lt_min hδ_pos hx₁0) hx.1.1, hx.1.2⟩, hx.2⟩
        have hSclosed : IsClosed S := by
          rw [hS_eq]
          have hc : ContinuousOn (deriv p) (Set.Icc (min δ x₁) x₁) :=
            hp_deriv_cont.mono fun x hx => ⟨le_trans (lt_min hδ_pos hx₁0).le hx.1, lt_of_le_of_lt hx.2 hx₁_lt⟩
          exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        exact (hSclosed.csInf_mem hSne hSbdd).2
      have hdp_x₀_ge : 0 ≤ deriv p x₀ := by
        have ht : Filter.Tendsto (deriv p) (nhdsWithin x₀ (Set.Ioo 0 x₀)) (nhds (deriv p x₀)) :=
          (hp_deriv_cont x₀ ⟨hx₀_pos.le, hx₀_lt⟩).mono_left (nhdsWithin_mono x₀ fun x hx => ⟨hx.1.le, lt_trans hx.2 hx₀_lt⟩)
        have hne_bot : (nhdsWithin x₀ (Set.Ioo 0 x₀)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hx₀_pos.ne]; exact ⟨hx₀_pos.le, le_rfl⟩)
        exact ge_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => (hpos_before x hx).le)
      have hdp_x₀_zero : deriv p x₀ = 0 := le_antisymm hdp_x₀_le hdp_x₀_ge
      have hp_strict : p 0 < p x₀ := by
        have hsm := strictMonoOn_of_deriv_pos (convex_Icc 0 x₀)
          (hp_cont.mono fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 hx₀_lt⟩)
          (fun x hx => by rw [interior_Icc] at hx; exact hpos_before x hx)
        exact hsm ⟨le_rfl, hx₀_pos.le⟩ ⟨hx₀_pos.le, le_rfl⟩ hx₀_pos
      have hode_x₀ := hp_ode x₀ hx₀_pos.le hx₀_lt
      rw [hdp_x₀_zero, zero_pow (by norm_num)] at hode_x₀
      have hpx_pos : 0 < p x₀ := lt_trans hp0_pos hp_strict
      have hsq_pos : 0 < p x₀ ^ 2 - p 0 ^ 2 := by nlinarith
      nlinarith
    intro x hx0 hx1
    refine ⟨hno_zero x hx0 hx1, ?_⟩
    have hsm := strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      (hp_cont.mono fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hx1⟩)
      (fun t ht => by rw [interior_Icc] at ht; exact hno_zero t ht.1 (lt_trans ht.2 hx1))
    exact hsm ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
  -- Change of variables: t(x) = sqrt(p 0 / p x) on (0, 1/2)
  let tFn : ℝ → ℝ := fun x => Real.sqrt (p 0 / p x)
  have ht_deriv : ∀ x : ℝ, 0 < x → x < 1 / 2 →
      HasDerivAt tFn (-(2 * Real.sqrt (p 0) * Real.sqrt (1 - tFn x ^ 4))) x := by
    intro x hx0 hx1
    obtain ⟨hdp_pos, hp_gt⟩ := hp_pos_inc x hx0 hx1
    have hpx_pos : 0 < p x := lt_trans hp0_pos hp_gt
    have hp_d : HasDerivAt p (deriv p x) x := by
      have := (hp_diff x hx0.le hx1).1; rwa [← this.deriv] at this
    have hdiv_d : HasDerivAt (fun u => p 0 / p u) (-(p 0 * deriv p x / p x ^ 2)) x := by
      have h0 := (hasDerivAt_const x (p 0)).div hp_d hpx_pos.ne'
      have heq : (0 * p x - p 0 * deriv p x) / p x ^ 2 = -(p 0 * deriv p x / p x ^ 2) := by ring
      rwa [heq] at h0
    have hsqrt_d : HasDerivAt tFn (-(p 0 * deriv p x / p x ^ 2) / (2 * Real.sqrt (p 0 / p x))) x := by
      have hpos : p 0 / p x ≠ 0 := (div_pos hp0_pos hpx_pos).ne'
      exact hdiv_d.sqrt hpos
    have hder_eq : -(p 0 * deriv p x / p x ^ 2) / (2 * Real.sqrt (p 0 / p x)) =
        -(2 * Real.sqrt (p 0) * Real.sqrt (1 - tFn x ^ 4)) := by
      have hode_x := hp_ode x hx0.le hx1
      have hdp_eq : deriv p x = 4 * Real.sqrt (p x * (p x ^ 2 - p 0 ^ 2)) := by
        have hsq : (deriv p x) ^ 2 = (4 * Real.sqrt (p x * (p x ^ 2 - p 0 ^ 2))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by nlinarith)]; linarith
        nlinarith [Real.sqrt_nonneg (p x * (p x ^ 2 - p 0 ^ 2))]
      have ht4 : tFn x ^ 4 = p 0 ^ 2 / p x ^ 2 := by
        dsimp [tFn]
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (div_pos hp0_pos hpx_pos).le, div_pow]
      have h1mt4 : 1 - tFn x ^ 4 = (p x ^ 2 - p 0 ^ 2) / p x ^ 2 := by
        rw [ht4]; field_simp [hpx_pos.ne']
      rw [h1mt4, hdp_eq, Real.sqrt_div (by nlinarith : 0 ≤ p x ^ 2 - p 0 ^ 2), Real.sqrt_sq hpx_pos.le,
        Real.sqrt_div hp0_pos.le, Real.sqrt_mul hpx_pos.le]
      have hsq_p0 : Real.sqrt (p 0) ≠ 0 := (Real.sqrt_pos.mpr hp0_pos).ne'
      have hsq_px : Real.sqrt (p x) ≠ 0 := (Real.sqrt_pos.mpr hpx_pos).ne'
      have hsq_sq : Real.sqrt (p 0) ^ 2 = p 0 := Real.sq_sqrt hp0_pos.le
      have hsq_px_sq : Real.sqrt (p x) ^ 2 = p x := Real.sq_sqrt hpx_pos.le
      field_simp [hpx_pos.ne', hsq_p0, hsq_px]
      rw [hsq_sq, hsq_px_sq]; ring
    rwa [hder_eq] at hsqrt_d
  -- Integral identity on [ε, 1/2 - ε] for 0 < ε < 1/4
  have hint_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      ∫ u in tFn (1 / 2 - ε)..tFn ε, (1 / Real.sqrt (1 - u ^ 4)) =
        2 * Real.sqrt (p 0) * (1 / 2 - 2 * ε) := by
    intro ε hε0 hε4
    have hle : ε ≤ 1 / 2 - ε := by linarith
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (g := fun u : ℝ => 1 / Real.sqrt (1 - u ^ 4))
      (f := tFn) (f' := fun x => -(2 * Real.sqrt (p 0) * Real.sqrt (1 - tFn x ^ 4)))
      (a := ε) (b := 1 / 2 - ε)
      (fun x hx => by
        rw [Set.uIcc_of_le hle] at hx
        exact ht_deriv x (by linarith [hx.1]) (by linarith [hx.2]))
      (by
        rw [Set.uIcc_of_le hle]
        have ht_cont : ContinuousOn tFn (Set.Icc ε (1 / 2 - ε)) := by
          refine ContinuousOn.sqrt (continuousOn_const.div (hp_cont.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) ?_)
          intro x hx; exact (lt_trans hp0_pos (hp_pos_inc x (by linarith [hx.1]) (by linarith [hx.2])).2).ne'
        exact (continuousOn_const.mul ((continuousOn_const.sub (ht_cont.pow 4)).sqrt)).neg)
      (by
        have ht_img : ∀ x ∈ Set.uIcc ε (1 / 2 - ε), 0 < tFn x ∧ tFn x < 1 := by
          intro x hx
          rw [Set.uIcc_of_le hle] at hx
          have hgt := (hp_pos_inc x (by linarith [hx.1]) (by linarith [hx.2])).2
          have hpx_pos : 0 < p x := lt_trans hp0_pos hgt
          dsimp [tFn]
          exact ⟨Real.sqrt_pos.mpr (div_pos hp0_pos hpx_pos),
            (Real.sqrt_lt' (by norm_num)).mpr (by rw [one_pow, div_lt_one hpx_pos]; exact hgt)⟩
        refine ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) ?_
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hu0, hu1⟩ := ht_img x hx
        have h1 : tFn x ^ 4 < 1 := by
          have : tFn x ^ 2 < 1 := by nlinarith
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; nlinarith [sq_nonneg (tFn x)]
        exact (Real.sqrt_pos.mpr (by linarith)).ne')
    have hlhs : ∫ x in ε..1 / 2 - ε,
        (1 / Real.sqrt (1 - tFn x ^ 4)) * (-(2 * Real.sqrt (p 0) * Real.sqrt (1 - tFn x ^ 4))) =
        -(2 * Real.sqrt (p 0) * (1 / 2 - 2 * ε)) := by
      have hcongr : Set.EqOn
          (fun x => (1 / Real.sqrt (1 - tFn x ^ 4)) * (-(2 * Real.sqrt (p 0) * Real.sqrt (1 - tFn x ^ 4))))
          (fun _ => -(2 * Real.sqrt (p 0))) (Set.uIcc ε (1 / 2 - ε)) := by
        intro x hx
        rw [Set.uIcc_of_le hle] at hx
        have hgt := (hp_pos_inc x (by linarith [hx.1]) (by linarith [hx.2])).2
        have hpx_pos : 0 < p x := lt_trans hp0_pos hgt
        have ht1 : tFn x < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by rw [one_pow, div_lt_one hpx_pos]; exact hgt)
        have ht0 : 0 < tFn x := Real.sqrt_pos.mpr (div_pos hp0_pos hpx_pos)
        have hpos : 0 < 1 - tFn x ^ 4 := by
          have : tFn x ^ 2 < 1 := by nlinarith
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; nlinarith [sq_nonneg (tFn x)]
        have hne : Real.sqrt (1 - tFn x ^ 4) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hne]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    dsimp only [Function.comp_def] at hcomp
    rw [hlhs, intervalIntegral.integral_symm (tFn (1 / 2 - ε)) (tFn ε)] at hcomp
    linarith
  -- Let ε → 0⁺
  have hlim_rhs : Filter.Tendsto (fun ε : ℝ => 2 * Real.sqrt (p 0) * (1 / 2 - 2 * ε))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Real.sqrt (p 0))) := by
    have h : ContinuousAt (fun ε : ℝ => 2 * Real.sqrt (p 0) * (1 / 2 - 2 * ε)) 0 := by fun_prop
    have hval : 2 * Real.sqrt (p 0) * (1 / 2 - 2 * 0) = Real.sqrt (p 0) := by ring
    have h0 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [hval] at h0
  have hint_lem : IntervalIntegrable (fun u : ℝ => 1 / Real.sqrt (1 - u ^ 4)) volume 0 1 := by
    have hg : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-(1 : ℝ) / 2)) volume 0 1 := by
      simpa [sub_zero, sub_self] using
        ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).comp_sub_left 1).symm
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hg ⊢
    have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) := by
      refine ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) fun t ht => ?_
      have : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      exact (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t, ht.1, ht.2])).ne'
    have hIoo : IntegrableOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) volume := by
      refine (hg.mono_set Set.Ioo_subset_Ioc_self).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t, ht.1, ht.2]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hle : 1 - t ≤ 1 - t ^ 4 := by nlinarith [sq_nonneg t, ht.1, ht.2]
      have hdiv : 1 / Real.sqrt (1 - t ^ 4) ≤ 1 / Real.sqrt (1 - t) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1mt) (Real.sqrt_le_sqrt hle)
      have hrpow : 1 / Real.sqrt (1 - t) = (1 - t) ^ (-(1 : ℝ) / 2) := by
        rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt.le, ← Real.sqrt_eq_rpow, ← one_div]
      rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith))), ← hrpow]
      exact hdiv
    exact (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hIoo
  have hlim_lhs : Filter.Tendsto (fun ε : ℝ => ∫ u in tFn (1 / 2 - ε)..tFn ε, (1 / Real.sqrt (1 - u ^ 4)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (∫ u in (0 : ℝ)..1, 1 / Real.sqrt (1 - u ^ 4))) := by
    let F_int : ℝ → ℝ := fun y => ∫ u in (0 : ℝ)..y, 1 / Real.sqrt (1 - u ^ 4)
    have hF_cont : ContinuousOn F_int (Set.Icc 0 1) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hint_lem Set.left_mem_uIcc
      rwa [Set.uIcc_of_le zero_le_one] at h
    have ht_zero : Filter.Tendsto (fun ε : ℝ => tFn ε) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin 1 (Set.Icc 0 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt tFn 0 := by
          have hp0_c : ContinuousAt p 0 := (hp_diff 0 le_rfl (by norm_num)).1.continuousAt
          exact (continuousAt_const.div hp0_c hp0_pos.ne').sqrt
        simpa [tFn, div_self hp0_pos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
          self_mem_nhdsWithin] with ε hε4 hε0
        have hε4' : ε < 1 / 4 := hε4
        have hε0' : 0 < ε := hε0
        have hgt := (hp_pos_inc ε hε0' (by linarith)).2
        exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one.mpr ((div_le_one (lt_trans hp0_pos hgt)).mpr hgt.le))⟩
    have ht_half : Filter.Tendsto (fun ε : ℝ => tFn (1 / 2 - ε)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhdsWithin 0 (Set.Icc 0 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hsub : Filter.Tendsto (fun ε : ℝ => 1 / 2 - ε) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
            (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h0 : ContinuousAt (fun ε : ℝ => 1 / 2 - ε) 0 := by fun_prop
            have h0' : Filter.Tendsto (fun ε : ℝ => 1 / 2 - ε) (nhds 0) (nhds (1 / 2)) := by
              simpa [sub_zero] using h0.tendsto
            exact h0'.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with ε hε0
            have hε0' : 0 < ε := hε0
            show 1 / 2 - ε < 1 / 2; linarith
        have hdiv : Filter.Tendsto (fun x : ℝ => p 0 / p x) (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) (nhds 0) :=
          tendsto_const_nhds.div_atTop hp_tend_top
        have hsq : Filter.Tendsto tFn (nhdsWithin (1 / 2 : ℝ) (Set.Iio (1 / 2))) (nhds 0) := by
          have h0 : Filter.Tendsto Real.sqrt (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
            simpa [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto
          exact h0.comp hdiv
        exact hsq.comp hsub
      · filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
          self_mem_nhdsWithin] with ε hε4 hε0
        have hε4' : ε < 1 / 4 := hε4
        have hε0' : 0 < ε := hε0
        have hgt := (hp_pos_inc (1 / 2 - ε) (by linarith) (by linarith)).2
        exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_one.mpr ((div_le_one (lt_trans hp0_pos hgt)).mpr hgt.le))⟩
    have hsub_lim : Filter.Tendsto (fun ε : ℝ => F_int (tFn ε) - F_int (tFn (1 / 2 - ε)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (F_int 1 - F_int 0)) :=
      ((hF_cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp ht_zero).sub ((hF_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp ht_half)
    have hF0 : F_int 0 = 0 := intervalIntegral.integral_same
    rw [hF0, sub_zero] at hsub_lim
    refine hsub_lim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      self_mem_nhdsWithin] with ε hε4 hε0
    have hε4' : ε < 1 / 4 := hε4
    have hε0' : 0 < ε := hε0
    have hgt1 := (hp_pos_inc ε hε0' (by linarith)).2
    have hgt2 := (hp_pos_inc (1 / 2 - ε) (by linarith) (by linarith)).2
    have hm1 : tFn ε ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ((div_le_one (lt_trans hp0_pos hgt1)).mpr hgt1.le)⟩
    have hm2 : tFn (1 / 2 - ε) ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ((div_le_one (lt_trans hp0_pos hgt2)).mpr hgt2.le)⟩
    have hi1 := hint_lem.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hm2)
    have hi2 := hint_lem.mono_set (Set.uIcc_subset_uIcc hm2 hm1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    dsimp [F_int]; linarith
  have hlim_eq : ∫ u in (0 : ℝ)..1, 1 / Real.sqrt (1 - u ^ 4) = Real.sqrt (p 0) := by
    have hev : (fun ε : ℝ => ∫ u in tFn (1 / 2 - ε)..tFn ε, (1 / Real.sqrt (1 - u ^ 4))) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        (fun ε : ℝ => 2 * Real.sqrt (p 0) * (1 / 2 - 2 * ε)) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        self_mem_nhdsWithin] with ε hε4 hε0
      exact hint_eps ε hε0 hε4
    exact tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs
  have hω_eq : (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) = Real.sqrt (p 0) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact hlim_eq
  rw [hω_eq, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hP_real 0]
  exact_mod_cast (Real.sq_sqrt hp0_pos.le).symm

private lemma omega_le_four_thirds :
    (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) ≤ 4 / 3 := by
  have hint1 : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) volume := by
    have h := ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).comp_sub_left 1).symm
    have hIoc : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 : ℝ) / 2)) (Set.Ioc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (by simpa [sub_zero, sub_self] using h)
    exact (hIoc.mono_set Set.Ioo_subset_Ioc_self).const_mul (1 / 2)
  have hint2 : IntegrableOn (fun t : ℝ => (1 / 2 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) volume := by
    have h := ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (1 : ℝ)) (by norm_num : (-1 : ℝ) < (1 : ℝ) / 2)).comp_sub_left 1).symm
    have hIoc : IntegrableOn (fun t : ℝ => (1 - t) ^ ((1 : ℝ) / 2)) (Set.Ioc (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (by simpa [sub_zero, sub_self] using h)
    exact (hIoc.mono_set Set.Ioo_subset_Ioc_self).const_mul (1 / 2)
  have hpoint : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      1 / Real.sqrt (1 - t ^ 4) ≤ (1 / 2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2) + (1 / 2 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2) := by
    intro t ht
    have ht0 : 0 < t := ht.1; have ht1 : t < 1 := ht.2
    have h1mt : 0 < 1 - t := by linarith
    have ht2 : t ^ 2 < 1 := by nlinarith
    have h1mt4 : 0 < 1 - t ^ 4 := by
      have ht4 : t ^ 4 < 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; nlinarith [sq_nonneg t]
      linarith
    have hpoly : 4 ≤ (2 - t) ^ 2 * (1 + t + t ^ 2 + t ^ 3) := by
      have hid : (2 - t) ^ 2 * (1 + t + t ^ 2 + t ^ 3) - 4 = t ^ 2 * (1 - t) * (1 + 2 * t - t ^ 2) := by ring
      have hpos : 0 < 1 + 2 * t - t ^ 2 := by nlinarith
      have hprod : 0 ≤ t ^ 2 * (1 - t) * (1 + 2 * t - t ^ 2) := by positivity
      linarith
    have hsq : (1 / Real.sqrt (1 - t ^ 4)) ^ 2 ≤ ((2 - t) / (2 * Real.sqrt (1 - t))) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt h1mt4.le, div_pow, mul_pow, Real.sq_sqrt h1mt.le,
        div_le_div_iff₀ h1mt4 (by positivity)]
      have hfac : 1 - t ^ 4 = (1 - t) * (1 + t + t ^ 2 + t ^ 3) := by ring
      rw [hfac]; nlinarith
    have hle : 1 / Real.sqrt (1 - t ^ 4) ≤ (2 - t) / (2 * Real.sqrt (1 - t)) := by
      nlinarith [div_pos zero_lt_one (Real.sqrt_pos.mpr h1mt4),
        div_pos (by linarith : 0 < 2 - t) (mul_pos two_pos (Real.sqrt_pos.mpr h1mt))]
    have hrhs_eq : (2 - t) / (2 * Real.sqrt (1 - t)) =
        (1 / 2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2) + (1 / 2 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2) := by
      rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt.le, ← Real.sqrt_eq_rpow]
      have hne : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1mt).ne'
      have hsq1 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1mt.le
      field_simp [hne]; nlinarith [hsq1]
    rwa [← hrhs_eq]
  have hlem_int : IntegrableOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) := by
      refine ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) fun t ht => ?_
      have : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      have ht4 : t ^ 4 < 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; nlinarith [sq_nonneg t]
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    refine (hint1.add hint2).mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1mt4 : 0 < 1 - t ^ 4 := by
      have : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      have ht4 : t ^ 4 < 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; nlinarith [sq_nonneg t]
      linarith
    change ‖1 / Real.sqrt (1 - t ^ 4)‖ ≤ (1 / 2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2) + (1 / 2 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2)
    rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr h1mt4))]
    exact hpoint t ht
  have hmono : (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) ≤
      ∫ t in Set.Ioo (0 : ℝ) 1, ((1 / 2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2) + (1 / 2 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2)) :=
    MeasureTheory.setIntegral_mono_on hlem_int (hint1.add hint2) measurableSet_Ioo hpoint
  have hval1 : (∫ t in Set.Ioo (0 : ℝ) 1, (1 / 2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 2)) = 1 := by
    rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hsub : (∫ t in (0 : ℝ)..1, (1 - t) ^ (-(1 : ℝ) / 2)) = ∫ x in (0 : ℝ)..1, x ^ (-(1 : ℝ) / 2) := by
      simpa [sub_zero, sub_self] using
        (intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 : ℝ) / 2)) (1 : ℝ) (a := 0) (b := 1))
    rw [hsub, integral_rpow (Or.inl (by norm_num))]; norm_num
  have hval2 : (∫ t in Set.Ioo (0 : ℝ) 1, (1 / 2 : ℝ) * (1 - t) ^ ((1 : ℝ) / 2)) = 1 / 3 := by
    rw [MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hsub : (∫ t in (0 : ℝ)..1, (1 - t) ^ ((1 : ℝ) / 2)) = ∫ x in (0 : ℝ)..1, x ^ ((1 : ℝ) / 2) := by
      simpa [sub_zero, sub_self] using
        (intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ ((1 : ℝ) / 2)) (1 : ℝ) (a := 0) (b := 1))
    rw [hsub, integral_rpow (Or.inl (by norm_num))]; norm_num
  rw [MeasureTheory.integral_add hint1 hint2, hval1, hval2] at hmono
  linarith

end OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3

theorem AnalyticInput3 :
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.AnalyticInputs.H3 := by
  open Real Complex Metric
    OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3 in
  dsimp only [OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.AnalyticInputs.H3]
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  set E₀ : ℂ → ℂ := fun z => Complex.exp (Real.pi * z ^ 2) * θFn z ^ 2
  set E₁ : ℂ → ℂ := fun z =>
    -(1 / (4 * (ω : ℂ) ^ 2)) * Complex.exp (Real.pi * z ^ 2) *
      (Real.pi * θFn z ^ 2 + (deriv (deriv θFn) z * θFn z - deriv θFn z ^ 2))
  set E₂ : ℂ → ℂ := fun z =>
    (1 / (2 * (ω : ℂ))) * Complex.exp (Real.pi * z ^ 2) *
      ((Real.pi / 2 + Real.pi * z) * θFn z ^ 2 + deriv θFn z * θFn z)
  set wp : ℂ → ℂ := fun z => E₁ z / E₀ z
  set zeta : ℂ → ℂ := fun z => E₂ z / E₀ z
  have hP0_eq : PFn 0 = (ω : ℂ) ^ 2 := PFn_zero_eq_omega_sq
  have hω_pos : 0 < ω := by
    have hre : (PFn 0).re = ω ^ 2 := by
      have h1 := congrArg Complex.re hP0_eq
      rw [show (ω : ℂ) ^ 2 = ((ω ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re] at h1
      exact h1
    have hpos_sq : 0 < ω ^ 2 := by linarith [PFn_zero_re_pos.1]
    have hnn : 0 ≤ ω := MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun t _ => by positivity
    nlinarith
  have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
  have hwp_eq_P : ∀ z : ℂ, θFn z ≠ 0 → wp z = PFn z / (ω : ℂ) ^ 2 := by
    intro z hθ
    dsimp [wp, E₁, E₀, PFn]
    have hexp : Complex.exp (Real.pi * z ^ 2) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp, hθ, hω_ne]
  have hzeta_eq : ∀ z : ℂ, θFn z ≠ 0 →
      zeta z = (1 / (2 * (ω : ℂ))) * (Real.pi / 2 + Real.pi * z + deriv θFn z / θFn z) := by
    intro z hθ
    dsimp [zeta, E₂, E₀]
    have hexp : Complex.exp (Real.pi * z ^ 2) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp, hθ, hω_ne]
  have hθ0_ne : θFn 0 ≠ 0 := θFn_ne_zero_of_norm_lt_half (by simp)
  have hwp0 : wp 0 = 1 := by
    rw [hwp_eq_P 0 hθ0_ne, hP0_eq, div_self (pow_ne_zero 2 hω_ne)]
  have hwp_do : DifferentiableOn ℂ wp (ball 0 (1 / 4)) := by
    intro h hh
    have hh4 : ‖h‖ < 1 / 4 := by simpa [Metric.mem_ball] using hh
    have hev : wp =ᶠ[nhds h] (fun z => PFn z / (ω : ℂ) ^ 2) := by
      filter_upwards [isOpen_ball.mem_nhds hh] with z hz
      exact hwp_eq_P z (θFn_ne_zero_of_norm_lt_half (lt_trans (by simpa [Metric.mem_ball] using hz) (by norm_num)))
    exact (((PFn_diff_of_ne (θFn_ne_zero_of_norm_lt_half (by linarith))).div_const ((ω : ℂ) ^ 2)).congr_of_eventuallyEq hev).differentiableWithinAt
  have hode_ball : ∀ h : ℂ, ‖h‖ < 1 / 4 →
      deriv zeta h = -(2 * (ω : ℂ)) * wp h ∧
      (deriv wp h / (2 * (ω : ℂ))) ^ 2 = 4 * wp h ^ 3 - 4 * wp h ∧
      deriv (deriv wp) h = 8 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1) := by
    -- First establish deriv zeta and (deriv wp / (2*ω))^2 on ball 0 (1/4)
    have h12 : ∀ h : ℂ, ‖h‖ < 1 / 4 →
        deriv zeta h = -(2 * (ω : ℂ)) * wp h ∧
        (deriv wp h / (2 * (ω : ℂ))) ^ 2 = 4 * wp h ^ 3 - 4 * wp h := by
      intro h hh
      have hθh : θFn h ≠ 0 := θFn_ne_zero_of_norm_lt_half (by linarith)
      have hopen : IsOpen (ball (0 : ℂ) (1 / 4)) := isOpen_ball
      have hh_mem : h ∈ ball (0 : ℂ) (1 / 4) := by simpa [Metric.mem_ball] using hh
      constructor
      · have hev : zeta =ᶠ[nhds h]
            (fun z => (1 / (2 * (ω : ℂ))) * (Real.pi / 2 + Real.pi * z + deriv θFn z / θFn z)) := by
          filter_upwards [hopen.mem_nhds hh_mem] with z hz
          exact hzeta_eq z (θFn_ne_zero_of_norm_lt_half (lt_trans (by simpa [Metric.mem_ball] using hz) (by norm_num)))
        have hd : HasDerivAt (fun z => (1 / (2 * (ω : ℂ))) * (Real.pi / 2 + Real.pi * z + deriv θFn z / θFn z))
            (-(2 * (ω : ℂ)) * wp h) h := by
          have hd1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) / 2 + (Real.pi : ℂ) * z) (Real.pi : ℂ) h := by
            simpa using ((hasDerivAt_id h).const_mul (Real.pi : ℂ)).const_add ((Real.pi : ℂ) / 2)
          have hd2 := (differentiable_θFn.deriv h).hasDerivAt.div (differentiable_θFn h).hasDerivAt hθh
          have h0 := (hd1.add hd2).const_mul (1 / (2 * (ω : ℂ)))
          have heq : 1 / (2 * (ω : ℂ)) * ((Real.pi : ℂ) +
              (deriv (deriv θFn) h * θFn h - deriv θFn h * deriv θFn h) / θFn h ^ 2) =
              -(2 * (ω : ℂ)) * wp h := by
            rw [hwp_eq_P h hθh]; dsimp [PFn]; field_simp [hω_ne, hθh]; ring
          rwa [heq] at h0
        exact (hd.congr_of_eventuallyEq hev).deriv
      · have hev : wp =ᶠ[nhds h] (fun z => PFn z / (ω : ℂ) ^ 2) := by
          filter_upwards [hopen.mem_nhds hh_mem] with z hz
          exact hwp_eq_P z (θFn_ne_zero_of_norm_lt_half (lt_trans (by simpa [Metric.mem_ball] using hz) (by norm_num)))
        have hdwp : deriv wp h = deriv PFn h / (ω : ℂ) ^ 2 :=
          ((PFn_diff_of_ne hθh).hasDerivAt.div_const ((ω : ℂ) ^ 2)).congr_of_eventuallyEq hev |>.deriv
        rw [hdwp, hwp_eq_P h hθh]
        have hodeP := PFn_ode h hθh
        rw [hP0_eq] at hodeP
        field_simp [hω_ne]
        linear_combination hodeP
    -- Prove deriv (deriv wp) = 8 * ω^2 * (3 * wp^2 - 1) on ball 0 (1/4) by differentiating the ODE
    have hprod_zero : ∀ h ∈ ball (0 : ℂ) (1 / 4),
        deriv wp h * (deriv (deriv wp) h - 8 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1)) = 0 := by
      intro h hh
      have hev : (fun z => (deriv wp z) ^ 2) =ᶠ[nhds h] (fun z => 16 * (ω : ℂ) ^ 2 * (wp z ^ 3 - wp z)) := by
        filter_upwards [isOpen_ball.mem_nhds hh] with z hz
        have h2 := (h12 z (by simpa [Metric.mem_ball] using hz)).2
        have h2ω : (2 * (ω : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hω_ne)
        rw [div_pow] at h2
        have h3 := (div_eq_iff h2ω).mp h2
        linear_combination h3
      have hd1 : HasDerivAt (fun z => (deriv wp z) ^ 2) (2 * deriv wp h * deriv (deriv wp) h) h := by
        have h0 := ((hwp_do.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hh)).hasDerivAt.pow 2
        have heq : ((2 : ℕ) : ℂ) * deriv wp h ^ (2 - 1) * deriv (deriv wp) h =
            2 * deriv wp h * deriv (deriv wp) h := by push_cast; ring
        rwa [heq] at h0
      have hd2 : HasDerivAt (fun z => 16 * (ω : ℂ) ^ 2 * (wp z ^ 3 - wp z))
          (16 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1) * deriv wp h) h := by
        have hwd := (hwp_do.differentiableAt (isOpen_ball.mem_nhds hh)).hasDerivAt
        have h0 := ((hwd.pow 3).sub hwd).const_mul (16 * (ω : ℂ) ^ 2)
        have heq : 16 * (ω : ℂ) ^ 2 * (((3 : ℕ) : ℂ) * wp h ^ (3 - 1) * deriv wp h - deriv wp h) =
            16 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1) * deriv wp h := by push_cast; ring
        rwa [heq] at h0
      have heq := (hd1.congr_of_eventuallyEq hev.symm).unique hd2
      have h2 : 2 * (deriv wp h * (deriv (deriv wp) h - 8 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1))) = 0 := by
        linear_combination heq
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hdwp_ne_ident : ∃ h ∈ ball (0 : ℂ) (1 / 4), deriv wp h ≠ 0 := by
      by_contra hall; push Not at hall
      have hconst : ∀ x ∈ ball (0 : ℂ) (1 / 4), ∀ y ∈ ball (0 : ℂ) (1 / 4), wp x = wp y :=
        fun x hx y hy => (convex_ball (0 : ℂ) (1 / 4)).is_const_of_fderivWithin_eq_zero hwp_do
          (fun z hz => by
            rw [fderivWithin_of_isOpen isOpen_ball hz,
              (hwp_do.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.hasFDerivAt.fderiv, hall z hz]
            ext; simp) hx hy
      -- Use PFn_laurent_at_half: PFn is not constant on ball 0 (1/4), wait: wp(z) = wp(0) = 1 on ball 0 (1/4)
      -- implies PFn(z) = ω^2 on ball 0 (1/4), hence by identity theorem on C \ poles, contradicting PFn → ∞ at 1/2!
      have hP_const_ball : ∀ z ∈ ball (0 : ℂ) (1 / 4), PFn z = (ω : ℂ) ^ 2 := by
        intro z hz
        have h1 := hconst z hz 0 (Metric.mem_ball_self (by norm_num))
        rw [hwp0, hwp_eq_P z (θFn_ne_zero_of_norm_lt_half (lt_trans (by simpa [Metric.mem_ball] using hz) (by norm_num)))] at h1
        exact (div_eq_one_iff_eq (pow_ne_zero 2 hω_ne)).mp h1
      -- Extend PFn = ω^2 to (0, 1/2) by identity theorem on {z | |z.im| < 1/4 ∧ -1/4 < z.re ∧ z.re < 1/2}
      let U : Set ℂ := {z : ℂ | |z.im| < 1 / 4 ∧ -(1 / 4 : ℝ) < z.re ∧ z.re < 1 / 2}
      have hU_open : IsOpen U :=
        ((_root_.continuous_abs.comp Complex.continuous_im).isOpen_preimage _ isOpen_Iio).inter
          ((Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).inter
            (Complex.continuous_re.isOpen_preimage _ isOpen_Iio))
      have hU_conv : Convex ℝ U := by
        intro x hx y hy a b ha hb hab
        have hpos : 0 < a ∨ 0 < b := by by_contra h; push Not at h; linarith
        refine ⟨?_, ?_, ?_⟩
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          have h1 := abs_add_le (a * x.im) (b * y.im)
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
          rcases hpos with ha' | hb' <;> nlinarith [hx.1, hy.1]
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          rcases hpos with ha' | hb' <;> nlinarith [hx.2.1, hy.2.1]
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          rcases hpos with ha' | hb' <;> nlinarith [hx.2.2, hy.2.2]
      have hU_ne : ∀ z ∈ U, θFn z ≠ 0 := by
        intro z hz
        refine θFn_ne_zero_of_not_half_lattice fun a b₀ h => ?_
        have hre : z.re = (a : ℝ) + 1 / 2 := by have := congrArg Complex.re h; simpa using this
        have him : z.im = (b₀ : ℝ) := by have := congrArg Complex.im h; simpa using this
        have hb0 : b₀ = 0 := by
          have : |(b₀ : ℝ)| < 1 / 4 := by rw [← him]; exact hz.1
          have h1 : (-1 : ℤ) < b₀ := by exact_mod_cast (by linarith [(abs_lt.mp this).1] : (-1 : ℝ) < b₀)
          have h2 : b₀ < 1 := by exact_mod_cast (by linarith [(abs_lt.mp this).2] : (b₀ : ℝ) < 1)
          omega
        have ha1 : (a : ℝ) < 0 := by linarith [hz.2.2]
        have ha2 : (-1 : ℝ) < (a : ℝ) := by linarith [hz.2.1]
        have ha1' : a < 0 := by exact_mod_cast ha1
        have ha2' : -1 < a := by exact_mod_cast ha2
        omega
      have hP_an : AnalyticOnNhd ℂ PFn U :=
        DifferentiableOn.analyticOnNhd (fun z hz => (PFn_diff_of_ne (hU_ne z hz)).differentiableWithinAt) hU_open
      have hU0 : (0 : ℂ) ∈ U := by simp [U]
      have hev0 : PFn =ᶠ[nhds (0 : ℂ)] (fun _ => (ω : ℂ) ^ 2) := by
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))] with z hz
        exact hP_const_ball z hz
      have hU_eq := hP_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hU_conv.isPreconnected hU0 hev0
      obtain ⟨r₀, _, Q, hr₀_pos, hr₀_le, hQ_diff, hP_eq, _⟩ := PFn_laurent_at_half
      have hQ_cont0 : ContinuousAt Q 0 :=
        (hQ_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos))).continuousAt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hQ_cont0 1 zero_lt_one
      set t : ℝ := min (min (r₀ / 2) (δ / 2)) (1 / (4 * (‖Q 0‖ + ω ^ 2 + 2)))
      have ht_pos : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      have ht_le_r0 : t < r₀ := by
        have : t ≤ r₀ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      have ht_le_δ : t < δ := by
        have : t ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      have hz_U : ((1 / 2 - t : ℝ) : ℂ) ∈ U := by
        dsimp [U]; simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re]
        exact ⟨by norm_num, by linarith, by linarith⟩
      have h1 := hU_eq hz_U
      have h2 := hP_eq ((-t : ℝ) : ℂ) (by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
        exact ht_le_r0) (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr ht_pos.ne'))
      have harg : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) = ((1 / 2 - t : ℝ) : ℂ) := by push_cast; ring
      rw [harg, h1] at h2
      have hQ_bd : ‖Q ((-t : ℝ) : ℂ)‖ ≤ ‖Q 0‖ + 1 := by
        have hd := hδ (by
          rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
          exact ht_le_δ)
        have htri := norm_sub_norm_le (Q ((-t : ℝ) : ℂ)) (Q 0)
        rw [dist_eq_norm] at hd; linarith
      have hinv_eq : (1 : ℂ) / (4 * ((-t : ℝ) : ℂ) ^ 2) = (ω : ℂ) ^ 2 - Q ((-t : ℝ) : ℂ) := by
        linear_combination -h2
      have hinv_norm : ‖(1 : ℂ) / (4 * ((-t : ℝ) : ℂ) ^ 2)‖ = 1 / (4 * t ^ 2) := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      have hnorm_le : 1 / (4 * t ^ 2) ≤ ω ^ 2 + ‖Q 0‖ + 1 := by
        rw [← hinv_norm, hinv_eq]
        have := norm_sub_le ((ω : ℂ) ^ 2) (Q ((-t : ℝ) : ℂ))
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hω_pos.le] at this
        linarith
      have ht_small : t ≤ 1 / (4 * (‖Q 0‖ + ω ^ 2 + 2)) := min_le_right _ _
      have ht_lt1 : t < 1 := by
        have : 1 / (4 * (‖Q 0‖ + ω ^ 2 + 2)) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [norm_nonneg (Q 0), sq_nonneg ω]
        linarith
      have h4t2 : 4 * t ^ 2 < 4 * t := by nlinarith
      have h4t_le : 4 * t ≤ 1 / (‖Q 0‖ + ω ^ 2 + 2) := by
        have hpos : (0 : ℝ) < ‖Q 0‖ + ω ^ 2 + 2 := by positivity
        rw [le_div_iff₀ hpos]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (‖Q 0‖ + ω ^ 2 + 2))).mp ht_small
        linarith
      have hbig : ‖Q 0‖ + ω ^ 2 + 2 ≤ 1 / (4 * t ^ 2) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * t ^ 2)]
        have hpos : (0 : ℝ) < ‖Q 0‖ + ω ^ 2 + 2 := by positivity
        have h1' : 4 * t * (‖Q 0‖ + ω ^ 2 + 2) ≤ 1 := (le_div_iff₀ hpos).mp h4t_le
        nlinarith
      linarith
    have hode2_ball : ∀ h ∈ ball (0 : ℂ) (1 / 4), deriv (deriv wp) h = 8 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1) := by
      obtain ⟨h₀, hh₀_mem, hh₀_ne⟩ := hdwp_ne_ident
      have hev_eq : deriv (deriv wp) =ᶠ[nhds h₀] (fun z => 8 * (ω : ℂ) ^ 2 * (3 * wp z ^ 2 - 1)) := by
        filter_upwards [((hwp_do.deriv isOpen_ball).continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne).mem_nhds
          ⟨hh₀_mem, hh₀_ne⟩] with z ⟨hz_b, hz_ne⟩
        exact sub_eq_zero.mp ((mul_eq_zero.mp (hprod_zero z hz_b)).resolve_left hz_ne)
      have han1 : AnalyticOnNhd ℂ (deriv (deriv wp)) (ball 0 (1 / 4)) :=
        ((hwp_do.deriv isOpen_ball).deriv isOpen_ball).analyticOnNhd isOpen_ball
      have han2 : AnalyticOnNhd ℂ (fun z => 8 * (ω : ℂ) ^ 2 * (3 * wp z ^ 2 - 1)) (ball 0 (1 / 4)) :=
        ((differentiableOn_const _).mul (((differentiableOn_const 3).mul (hwp_do.pow 2)).sub (differentiableOn_const 1))).analyticOnNhd isOpen_ball
      exact han1.eqOn_of_preconnected_of_eventuallyEq han2 (convex_ball (0 : ℂ) (1 / 4)).isPreconnected hh₀_mem hev_eq
    intro h hh
    exact ⟨(h12 h hh).1, (h12 h hh).2, hode2_ball h (by simpa [Metric.mem_ball] using hh)⟩
  change wp 0 = 1 ∧
    (∀ h : ℂ, ‖h‖ < 1 / 4 →
      deriv zeta h = -(2 * (ω : ℂ)) * wp h ∧
      (deriv wp h / (2 * (ω : ℂ))) ^ 2 = 4 * wp h ^ 3 - 4 * wp h ∧
      deriv (deriv wp) h = 8 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1)) ∧
    (∀ h : ℂ, ‖h‖ ≤ 1 / 24 → ‖deriv wp h / (8 * (ω : ℂ))‖ ≤ 1 / 8)
  refine ⟨hwp0, hode_ball, ?_⟩
  -- ODE bootstrap on closedBall 0 (1/24) using ω ≤ 4/3!
  intro h hh
  have hω_le : ω ≤ 4 / 3 := omega_le_four_thirds
  have hdwp0 : deriv wp 0 = 0 := by
    have h1 := (hode_ball 0 (by norm_num)).2.1
    rw [hwp0] at h1
    have h2 : (deriv wp 0 / (2 * (ω : ℂ))) ^ 2 = 0 := by rw [h1]; ring
    exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp h2)).resolve_right (mul_ne_zero (by norm_num) hω_ne)
  by_cases hh0 : h = 0
  · subst hh0; rw [hdwp0, zero_div, norm_zero]; norm_num
  · set R : ℝ := ‖h‖
    have hR_pos : 0 < R := norm_pos_iff.mpr hh0
    have hR_le : R ≤ 1 / 24 := hh
    set u : ℂ := h / (R : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, div_self hR_pos.ne']
    have hu_mul : (R : ℂ) * u = h := by
      dsimp [u]; exact mul_div_cancel₀ h (Complex.ofReal_ne_zero.mpr hR_pos.ne')
    -- Show ∀ t ∈ [0, R], ‖wp (t * u) - 1‖ ≤ 33 / 1000 via connectedness / supremum contradiction
    have hboot : ∀ t : ℝ, 0 ≤ t → t ≤ R → ‖wp ((t : ℂ) * u) - 1‖ ≤ 33 / 1000 := by
      have hcont_t : ContinuousOn (fun t : ℝ => ‖wp ((t : ℂ) * u) - 1‖) (Set.Icc 0 R) := by
        refine ContinuousOn.norm ((ContinuousOn.comp hwp_do.continuousOn
          (Continuous.continuousOn (by fun_prop)) fun t ht => ?_).sub continuousOn_const)
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one]
        linarith [ht.2]
      by_contra hbad
      push Not at hbad
      obtain ⟨t₁, ht₁0, ht₁R, ht₁_gt⟩ := hbad
      let S : Set ℝ := {t ∈ Set.Icc 0 R | 33 / 1000 ≤ ‖wp ((t : ℂ) * u) - 1‖}
      have hSne : S.Nonempty := ⟨t₁, ⟨ht₁0, ht₁R⟩, ht₁_gt.le⟩
      have hSclosed : IsClosed S := hcont_t.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
      set t₀ : ℝ := sInf S
      have ht₀_mem : t₀ ∈ S := hSclosed.csInf_mem hSne hSbdd
      have ht₀_pos : 0 < t₀ := by
        by_contra h0
        have ht₀_eq : t₀ = 0 := le_antisymm (not_lt.mp h0) ht₀_mem.1.1
        have hge := ht₀_mem.2
        rw [ht₀_eq, Complex.ofReal_zero, zero_mul, hwp0, sub_self, norm_zero] at hge
        norm_num at hge
      have hle_on : ∀ s : ℝ, 0 ≤ s → s ≤ t₀ → ‖wp ((s : ℂ) * u) - 1‖ ≤ 33 / 1000 := by
        intro s hs0 hst₀
        by_cases hlt : s < t₀
        · by_contra hgt; push Not at hgt
          have hmem : s ∈ S := ⟨⟨hs0, le_trans hlt.le ht₀_mem.1.2⟩, hgt.le⟩
          linarith [csInf_le hSbdd hmem]
        · have hs_eq : s = t₀ := le_antisymm hst₀ (not_lt.mp hlt)
          rw [hs_eq]
          -- By continuity from the left on [0, t₀), ‖wp(t₀ * u) - 1‖ ≤ 33/1000
          have htend : Filter.Tendsto (fun y : ℝ => ‖wp ((y : ℂ) * u) - 1‖)
              (nhdsWithin t₀ (Set.Ico 0 t₀)) (nhds ‖wp ((t₀ : ℂ) * u) - 1‖) :=
            (hcont_t t₀ ht₀_mem.1).mono_left (nhdsWithin_mono t₀ fun y hy => ⟨hy.1, le_trans hy.2.le ht₀_mem.1.2⟩)
          have hne_bot : (nhdsWithin t₀ (Set.Ico 0 t₀)).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ico ht₀_pos.ne]; exact ⟨ht₀_pos.le, le_rfl⟩)
          exact le_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => by
            by_contra hgt; push Not at hgt
            linarith [csInf_le hSbdd ⟨⟨hy.1, le_trans hy.2.le ht₀_mem.1.2⟩, hgt.le⟩, hy.2])
      -- Bound ‖deriv wp (s * u)‖ ≤ 8 * ω^2 * (221/100) * s for s ∈ [0, t₀]
      have hdwp_le : ∀ s : ℝ, 0 ≤ s → s ≤ t₀ → ‖deriv wp ((s : ℂ) * u)‖ ≤ 8 * ω ^ 2 * (221 / 100) * s := by
        intro s hs0 hst₀
        have hconv : Convex ℝ (Set.Icc (0 : ℝ) s) := convex_Icc 0 s
        have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun y : ℝ => deriv wp ((y : ℂ) * u))
          (f' := fun y : ℝ => u * deriv (deriv wp) ((y : ℂ) * u))
          (C := 8 * ω ^ 2 * (221 / 100))
          (fun y hy => by
            have hy4 : ‖(y : ℂ) * u‖ < 1 / 4 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1, hu_norm, mul_one]
              linarith [hy.2, hst₀, ht₀_mem.1.2]
            have hd1 := ((hwp_do.deriv isOpen_ball).differentiableAt
              (isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hy4))).hasDerivAt
            have hd2 : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u y := by
              simpa using ((hasDerivAt_id y).ofReal_comp).mul_const u
            have hdc := hd1.scomp y hd2
            dsimp only [Function.comp_def] at hdc
            rw [smul_eq_mul] at hdc
            exact hdc.hasDerivWithinAt)
          (fun y hy => by
            have hy4 : ‖(y : ℂ) * u‖ < 1 / 4 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1, hu_norm, mul_one]
              linarith [hy.2, hst₀, ht₀_mem.1.2]
            rw [norm_mul, hu_norm, one_mul, (hode_ball _ hy4).2.2, norm_mul, norm_mul,
              Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg hω_pos.le]
            set d : ℂ := wp ((y : ℂ) * u) - 1
            have hd_le : ‖d‖ ≤ 33 / 1000 := hle_on y hy.1 (le_trans hy.2 hst₀)
            have h3_eq : 3 * wp ((y : ℂ) * u) ^ 2 - 1 = 2 + 6 * d + 3 * d ^ 2 := by dsimp [d]; ring
            have h3_le : ‖3 * wp ((y : ℂ) * u) ^ 2 - 1‖ ≤ 221 / 100 := by
              rw [h3_eq]
              calc ‖2 + 6 * d + 3 * d ^ 2‖
                  ≤ ‖(2 : ℂ) + 6 * d‖ + ‖3 * d ^ 2‖ := norm_add_le _ _
                _ ≤ (‖(2 : ℂ)‖ + ‖6 * d‖) + ‖3 * d ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
                _ = 2 + 6 * ‖d‖ + 3 * ‖d‖ ^ 2 := by simp [norm_pow]
                _ ≤ 2 + 6 * (33 / 1000) + 3 * (33 / 1000) ^ 2 := by nlinarith [norm_nonneg d]
                _ ≤ 221 / 100 := by norm_num
            exact mul_le_mul_of_nonneg_left h3_le (by positivity))
          ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩
        simpa [hdwp0, Real.norm_of_nonneg hs0] using hmvt
      -- Integrate deriv wp along [0, t₀] using FTC to get ‖wp(t₀ * u) - 1‖ ≤ 8 * ω^2 * (221/100) * t₀^2 / 2 < 33/1000!
      have hftc : wp ((t₀ : ℂ) * u) - 1 = ∫ s in (0 : ℝ)..t₀, u * deriv wp ((s : ℂ) * u) := by
        have hcont_d : ContinuousOn (fun s : ℝ => u * deriv wp ((s : ℂ) * u)) (Set.uIcc 0 t₀) := by
          rw [Set.uIcc_of_le ht₀_pos.le]
          refine continuousOn_const.mul ((hwp_do.deriv isOpen_ball).continuousOn.comp
            (Continuous.continuousOn (by fun_prop)) fun s hs => ?_)
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, hu_norm, mul_one]
          linarith [hs.2, ht₀_mem.1.2]
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => wp ((s : ℂ) * u))
          (f' := fun s : ℝ => u * deriv wp ((s : ℂ) * u))
          (fun s hs => by
            rw [Set.uIcc_of_le ht₀_pos.le] at hs
            have hs4 : ‖(s : ℂ) * u‖ < 1 / 4 := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1, hu_norm, mul_one]
              linarith [hs.2, ht₀_mem.1.2]
            have hd1 := (hwp_do.differentiableAt
              (isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hs4))).hasDerivAt
            have hd2 : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u s := by
              simpa using ((hasDerivAt_id s).ofReal_comp).mul_const u
            have hdc := hd1.scomp s hd2
            dsimp only [Function.comp_def] at hdc
            rwa [smul_eq_mul] at hdc)
          hcont_d.intervalIntegrable
        simpa [hwp0] using h.symm
      have hnorm_lt : ‖wp ((t₀ : ℂ) * u) - 1‖ < 33 / 1000 := by
        rw [hftc]
        have h1 : ‖∫ s in (0 : ℝ)..t₀, u * deriv wp ((s : ℂ) * u)‖ ≤
            ∫ s in (0 : ℝ)..t₀, ‖u * deriv wp ((s : ℂ) * u)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht₀_pos.le
        have h2 : ∫ s in (0 : ℝ)..t₀, ‖u * deriv wp ((s : ℂ) * u)‖ ≤
            ∫ s in (0 : ℝ)..t₀, (8 * ω ^ 2 * (221 / 100) * s) := by
          refine intervalIntegral.integral_mono_on ht₀_pos.le ?_ (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
          · refine (ContinuousOn.norm (continuousOn_const.mul ((hwp_do.deriv isOpen_ball).continuousOn.comp
              (Continuous.continuousOn (by fun_prop)) fun x hx => ?_))).intervalIntegrable_of_Icc ht₀_pos.le
            rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1, hu_norm, mul_one]
            linarith [hx.2, ht₀_mem.1.2]
          · rw [norm_mul, hu_norm, one_mul]
            exact hdwp_le s hs.1 hs.2
        have h3 : ∫ s in (0 : ℝ)..t₀, (8 * ω ^ 2 * (221 / 100) * s) =
            8 * ω ^ 2 * (221 / 100) * (t₀ ^ 2 / 2) := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring
        have ht₀_24 : t₀ ≤ 1 / 24 := le_trans ht₀_mem.1.2 hR_le
        have ht₀_sq : t₀ ^ 2 ≤ (1 / 24 : ℝ) ^ 2 := pow_le_pow_left₀ ht₀_pos.le ht₀_24 2
        have hω_sq : ω ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ hω_pos.le hω_le 2
        have h4 : 8 * ω ^ 2 * (221 / 100) * (t₀ ^ 2 / 2) ≤
            8 * (4 / 3 : ℝ) ^ 2 * (221 / 100) * ((1 / 24 : ℝ) ^ 2 / 2) := by
          have := mul_le_mul hω_sq ht₀_sq (by positivity) (by positivity)
          nlinarith
        have h5 : 8 * (4 / 3 : ℝ) ^ 2 * (221 / 100) * ((1 / 24 : ℝ) ^ 2 / 2) < 33 / 1000 := by norm_num
        linarith
      linarith [ht₀_mem.2]
    -- Now one final MVT on [0, R] gives ‖deriv wp h‖ ≤ 8 * ω^2 * (221/100) * R ≤ ω!
    have hmvt := (convex_Icc (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y : ℝ => deriv wp ((y : ℂ) * u))
      (f' := fun y : ℝ => u * deriv (deriv wp) ((y : ℂ) * u))
      (C := 8 * ω ^ 2 * (221 / 100))
      (fun y hy => by
        have hy4 : ‖(y : ℂ) * u‖ < 1 / 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1, hu_norm, mul_one]; linarith [hy.2]
        have hd1 := ((hwp_do.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hy4))).hasDerivAt
        have hd2 : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u y := by
          simpa using ((hasDerivAt_id y).ofReal_comp).mul_const u
        have hdc := hd1.scomp y hd2
        dsimp only [Function.comp_def] at hdc
        rw [smul_eq_mul] at hdc
        exact hdc.hasDerivWithinAt)
      (fun y hy => by
        have hy4 : ‖(y : ℂ) * u‖ < 1 / 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1, hu_norm, mul_one]; linarith [hy.2]
        rw [norm_mul, hu_norm, one_mul, (hode_ball _ hy4).2.2, norm_mul, norm_mul,
          Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg hω_pos.le]
        set d : ℂ := wp ((y : ℂ) * u) - 1
        have hd_le : ‖d‖ ≤ 33 / 1000 := hboot y hy.1 hy.2
        have h3_eq : 3 * wp ((y : ℂ) * u) ^ 2 - 1 = 2 + 6 * d + 3 * d ^ 2 := by dsimp [d]; ring
        have h3_le : ‖3 * wp ((y : ℂ) * u) ^ 2 - 1‖ ≤ 221 / 100 := by
          rw [h3_eq]
          calc ‖2 + 6 * d + 3 * d ^ 2‖ ≤ ‖(2 : ℂ) + 6 * d‖ + ‖3 * d ^ 2‖ := norm_add_le _ _
            _ ≤ (‖(2 : ℂ)‖ + ‖6 * d‖) + ‖3 * d ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
            _ = 2 + 6 * ‖d‖ + 3 * ‖d‖ ^ 2 := by simp [norm_pow]
            _ ≤ 2 + 6 * (33 / 1000) + 3 * (33 / 1000) ^ 2 := by nlinarith [norm_nonneg d]
            _ ≤ 221 / 100 := by norm_num
        exact mul_le_mul_of_nonneg_left h3_le (by positivity))
      ⟨le_rfl, hR_pos.le⟩ ⟨hR_pos.le, le_rfl⟩
    simp only [Complex.ofReal_zero, zero_mul, hdwp0, sub_zero, hu_mul, Real.norm_of_nonneg hR_pos.le] at hmvt
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hω_pos.le,
      div_le_iff₀ (by positivity)]
    have hprod : 8 * ω ^ 2 * (221 / 100) * R ≤ 8 * ω * (4 / 3) * (221 / 100) * (1 / 24) := by
      have h1 : ω * R ≤ (4 / 3) * (1 / 24) := mul_le_mul hω_le hR_le hR_pos.le (by norm_num)
      nlinarith [hω_pos]
    have hnum : (4 / 3 : ℝ) * (221 / 100) * (1 / 24) ≤ 1 / 8 := by norm_num
    nlinarith [hω_pos]

end

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 :=
  OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.AnalyticInputs.main AnalyticInput1 AnalyticInput2 AnalyticInput3
