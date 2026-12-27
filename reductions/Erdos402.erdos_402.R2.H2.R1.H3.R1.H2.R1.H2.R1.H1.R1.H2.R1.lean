import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
## Lower bounds for psi on three finite logarithmic bands

For the low range we round down to a dyadic mesh. In the middle range
we shift the centre of a symmetric average a little to the left.
For log x above 100 we keep the centre fixed and estimate the cost of
the right half by Brun–Titchmarsh. The first moment follows by a
Gaussian integral. A dyadic argument handles all high zeros using
Jensen, without a hypothesis on their real parts inside the strip.

The explicit formula below is for an average. The desired unsmoothed
inequality is not assumed. The four inputs can be verified separately.
Compare Büthe, arXiv:1410.7015, §§2–5, and Broadbent et al.,
arXiv:2002.11068, Appendix B, Table 8.
-/

section
open Finset Real Chebyshev

/-- Left endpoints only. The initial cutoff includes a small overlap
for downward rounding. Compare Büthe, arXiv:1511.02032. -/
def H1 : Prop := ∀ k j : ℕ, 21 ≤ k → k ≤ 36 → 8388608 ≤ j → j < 16777216 →
    let y := ((2^k*j : ℕ) : ℝ)
    31000000000000 ≤ y → y ≤ 1000000000000000000 → y - psi y ≤ 0.94*√y

/-- A symmetric smoothed explicit formula, in majorant form. A candidate
weight on [0,1] is the positive half of the Logan density with c = 46,
with log-scale width 1.54e-11. Only a finite truncation is needed.
The two multipliers bound the transform below and above height 3e12. -/
def H2 : Prop := ∃ w : ℝ → ℝ, (Continuous w ∧ (∀ t ∈ Set.Icc (0:ℝ) 1,
    0 ≤ w t ∧ w t ≤ 2.75 * exp (-(22.5*t^2))) ∧ (∫ t in (0:ℝ)..1, w t) = 1/2) ∧
    ∀ x : ℝ, 900000000000000000 ≤ x →
    ∃ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1) ∧
    x - (∫ t in (0:ℝ)..1, w t * (psi (x * exp (0.0000000000154*t)) +
        psi (x * exp (-(0.0000000000154*t))))) ≤
      10 + ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * x^z.re / |z.im| *
        (if |z.im| ≤ 3000000000000 then 1.01 else 0.000000000000000002 * 3000000000000 / |z.im|)

/-- Finite-height zero data only, with both signs and multiplicities. -/
def H3 : Prop := ∀ S : Finset ℂ,
    (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 3000000000000) →
    (∀ z ∈ S, z.re = 1/2 ∧ 1 ≤ |z.im|) ∧
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im|) ≤ 200

/-- The modulus-one Brun–Titchmarsh bound on short intervals. -/
def H4 : Prop := ∀ x h : ℝ, 0 < x → 100 ≤ log x → 0.00000000000001*x ≤ h → h ≤ x →
    ((((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter Nat.Prime).card : ℝ) * log h) ≤ 2*h

end

-- The Jensen and reflection lemmas retain their individual source credits.
-- The strip argument is reused from our PR #382732.
section
open Complex Filter Set MeasureTheory Asymptotics Finset PhragmenLindelof MeromorphicOn
open scoped BigOperators Topology ArithmeticFunction.Moebius ComplexOrder
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/DensityHypothesis.guth_maynard_zero_density.R2.H2.R2.H1.R1.H1.lean#L1611-L1818 (via LTS Wiki)
private theorem norm_riemannZeta_le_five_mul_norm {s : ℂ} (hre : (1 / 4 : ℝ) ≤ s.re)
    (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 5 * ‖s‖ := by
  let ker : ℝ → ℂ := fun x => if 1 < x then ((Int.fract x : ℝ) : ℂ) else 0
  have hKerNorm : ∀ x : ℝ, ‖ker x‖ ≤ 1 := by
    intro x
    dsimp [ker]
    split_ifs with hx
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
      exact (Int.fract_lt_one x).le
    · simp
  have hKerMeas : Measurable ker :=
    Measurable.ite measurableSet_Ioi (Complex.measurable_ofReal.comp measurable_fract) measurable_const
  have hKerLoc : LocallyIntegrableOn ker (Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro k _hk hkCompact
    exact IntegrableOn.of_bound hkCompact.measure_lt_top hKerMeas.aestronglyMeasurable.restrict 1
      (Filter.Eventually.of_forall hKerNorm)
  have hKerTop : ker =O[atTop] (fun x : ℝ => x ^ (0 : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _hx
    rw [Real.rpow_zero, norm_one, one_mul]
    exact hKerNorm x
  have hKerZero : ∀ b : ℝ, ker =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-b)) := by
    intro b
    apply IsBigO.of_bound 1
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hle : ¬ 1 < x := not_lt.mpr hx.2.le
    dsimp [ker]
    rw [if_neg hle, norm_zero]
    positivity
  let rem : ℂ → ℂ := fun z => mellin ker (-z)
  have hMellinConv : ∀ {z : ℂ}, 0 < z.re → MellinConvergent ker (-z) := by
    intro z hz
    exact mellinConvergent_of_isBigO_rpow (a := 0) (b := -z.re - 1)
      hKerLoc (by simpa using hKerTop) (by simpa using hz) (hKerZero (-z.re - 1)) (by simp)
  have hRemDiff : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ rem z := by
    intro z hz
    have hM : DifferentiableAt ℂ (mellin ker) (-z) :=
      mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -z.re - 1)
        hKerLoc (by simpa using hKerTop) (by simpa using hz) (hKerZero (-z.re - 1)) (by simp)
    exact hM.comp z (hasDerivAt_neg z).differentiableAt
  have hRemIntEq : ∀ {z : ℂ}, 0 < z.re →
      rem z = ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
    intro z hz
    let F : ℝ → ℂ := fun t => (t : ℂ) ^ (-z - 1) * ker t
    have hF : IntegrableOn F (Ioi (0 : ℝ)) := by
      simpa [MellinConvergent, F, smul_eq_mul] using hMellinConv hz
    have hFleft : IntegrableOn F (Ioc (0 : ℝ) 1) :=
      hF.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num)))
    have hFright : IntegrableOn F (Ioi (1 : ℝ)) :=
      hF.mono_set (Ioi_subset_Ioi (by norm_num))
    dsimp [rem]
    rw [mellin]
    change (∫ t in Ioi (0 : ℝ), F t) = _
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hFleft hFright]
    have hLeft : ∫ t in Ioc (0 : ℝ) 1, F t = 0 := by
      rw [show (∫ t in Ioc (0 : ℝ) 1, F t) = ∫ _t in Ioc (0 : ℝ) 1, (0 : ℂ) by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        dsimp [F, ker]
        rw [if_neg (not_lt.mpr ht.2), mul_zero]]
      simp
    rw [hLeft, zero_add]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht1 : 1 < t := ht
    dsimp [F, ker]
    rw [if_pos ht1, mul_comm]
    congr 1; ring_nf
  have hRemIntegrand : ∀ {z : ℂ}, 0 < z.re →
      IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) (Ioi (1 : ℝ)) := by
    intro z hz
    have hF : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-z - 1) * ker t) (Ioi (0 : ℝ)) := by
      simpa [MellinConvergent, smul_eq_mul] using hMellinConv hz
    have hF' := hF.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num))
    rw [integrableOn_congr_fun (s := Ioi (1 : ℝ))
      (g := fun t : ℝ => (t : ℂ) ^ (-z - 1) * ker t) (fun t ht => by
        have ht1 : 1 < t := ht
        dsimp [ker]
        rw [if_pos ht1, mul_comm]
        congr 1; ring_nf) measurableSet_Ioi]
    exact hF'
  let regZ : ℂ → ℂ := Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1
  let regA : ℂ → ℂ := fun z => z - z * (z - 1) * rem z
  have hRegZDiff : ∀ z : ℂ, DifferentiableAt ℂ regZ z := by
    intro z
    dsimp [regZ]
    by_cases hz : z = 1
    · subst z
      refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have hbase : DifferentiableAt ℂ (fun u : ℂ => (u - 1) * riemannZeta u) w :=
          (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw)
        apply hbase.congr_of_eventuallyEq
        filter_upwards [eventually_ne_nhds hw] with u hu
        simpa using Function.update_of_ne (f := fun u : ℂ => (u - 1) * riemannZeta u) (v := (1 : ℂ)) hu
      · rw [continuousAt_update_same]
        exact riemannZeta_residue_one
    · have hbase : DifferentiableAt ℂ (fun u : ℂ => (u - 1) * riemannZeta u) z :=
        (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz)
      apply hbase.congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz] with u hu
      simpa using Function.update_of_ne (f := fun u : ℂ => (u - 1) * riemannZeta u) (v := (1 : ℂ)) hu
  have hRegADiff : ∀ {z : ℂ}, 0 < z.re → DifferentiableAt ℂ regA z := by
    intro z hz
    dsimp [regA]
    exact differentiableAt_id.sub
      ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul (hRemDiff hz))
  have hSumBigO : (fun n : ℕ => ∑ _k ∈ Finset.Icc 1 n, (1 : ℂ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards with n
    simp
  have hZetaGtOne : ∀ {z : ℂ}, 1 < z.re → riemannZeta z = z * (1 / (z - 1) - rem z) := by
    intro z hz
    have hSeries := LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hz
      (LSeriesSummable_one_iff.mpr hz) hSumBigO
    rw [LSeries_one_eq_riemannZeta hz] at hSeries
    have hPower : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-z)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
    have hRemI := hRemIntegrand (zero_lt_one.trans hz)
    rw [hSeries]
    congr 1
    calc
      (∫ t in Ioi (1 : ℝ), (∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(z + 1))) =
          ∫ t in Ioi (1 : ℝ),
            ((t : ℂ) ^ (-z) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        have hfloor : ((⌊t⌋₊ : ℕ) : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
          have hf : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
            rw [natCast_floor_eq_intCast_floor (zero_le_one.trans ht.le)]
            linarith [Int.floor_add_fract t]
          exact_mod_cast hf
        have hsum1 : ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ) = (⌊t⌋₊ : ℂ) := by simp
        rw [hsum1, hfloor, sub_mul]
        congr 1
        have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans ht))
        calc
          (t : ℂ) * (t : ℂ) ^ (-(z + 1)) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(z + 1)) := by rw [cpow_one]
          _ = (t : ℂ) ^ ((1 : ℂ) + (-(z + 1))) := (cpow_add _ _ ht0).symm
          _ = (t : ℂ) ^ (-z) := by congr 1; ring
      _ = (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-z)) -
          ∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) :=
        integral_sub hPower hRemI
      _ = 1 / (z - 1) - rem z := by
        rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one, hRemIntEq (zero_lt_one.trans hz)]
        simp only [ofReal_one, one_cpow]
        rw [show -z + 1 = -(z - 1) by ring, neg_div_neg_eq]
  have hrePos : 0 < s.re := lt_of_lt_of_le (by norm_num) hre
  have hs1 : s ≠ 1 := by
    intro h; subst s; norm_num at him
  have hRegEq : regZ s = regA s := by
    let U : Set ℂ := {z | 0 < z.re}
    have hUOpen : IsOpen U := isOpen_lt continuous_const continuous_re
    have hZD : DifferentiableOn ℂ regZ U := fun z _hz => (hRegZDiff z).differentiableWithinAt
    have hAD : DifferentiableOn ℂ regA U := fun z hz => (hRegADiff hz).differentiableWithinAt
    have hZAn : AnalyticOnNhd ℂ regZ U := hZD.analyticOnNhd hUOpen
    have hAAn : AnalyticOnNhd ℂ regA U := hAD.analyticOnNhd hUOpen
    have hEv : regZ =ᶠ[𝓝 (2 : ℂ)] regA := by
      have hOpen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
      filter_upwards [hOpen1.mem_nhds (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
      have hz1 : z ≠ 1 := ne_of_apply_ne re (by simp; linarith)
      dsimp [regZ, regA]
      rw [Function.update_of_ne hz1, hZetaGtOne hz]
      have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      field_simp [hsub]
    exact hZAn.eqOn_of_preconnected_of_eventuallyEq hAAn
      (convex_halfSpace_re_gt 0).isPreconnected (by change (0 : ℝ) < 2; norm_num) hEv hrePos
  have hZetaS : riemannZeta s = s / (s - 1) - s * rem s := by
    dsimp [regZ, regA] at hRegEq
    rw [Function.update_of_ne hs1] at hRegEq
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hsub] at hRegEq ⊢
    linear_combination hRegEq
  have hRemNorm : ‖rem s‖ ≤ 4 := by
    have hInt := hRemIntegrand hrePos
    have hPow : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hLe : ‖rem s‖ ≤ 1 / s.re := by
      rw [hRemIntEq hrePos]
      calc
        ‖∫ t in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤
            ∫ t in Ioi (1 : ℝ), ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (1 : ℝ), t ^ (-s.re - 1) := by
          apply setIntegral_mono_on hInt.norm hPow measurableSet_Ioi
          intro t ht
          rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
            norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]
          change Int.fract t * t ^ (-(s.re + 1)) ≤ t ^ (-s.re - 1)
          rw [show -(s.re + 1) = -s.re - 1 by ring]
          exact mul_le_of_le_one_left (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (Int.fract_lt_one t).le
        _ = 1 / s.re := by
          rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
          rw [show -s.re - 1 + 1 = -s.re by ring, neg_div_neg_eq]
    exact hLe.trans ((div_le_iff₀ hrePos).2 (by nlinarith))
  have hDen : 1 ≤ ‖s - 1‖ := (by simpa using him : 1 ≤ |(s - 1).im|).trans (abs_im_le_norm _)
  rw [hZetaS]
  calc
    ‖s / (s - 1) - s * rem s‖ ≤ ‖s / (s - 1)‖ + ‖s * rem s‖ := norm_sub_le _ _
    _ = ‖s‖ / ‖s - 1‖ + ‖s‖ * ‖rem s‖ := by rw [norm_div, norm_mul]
    _ ≤ ‖s‖ + ‖s‖ * 4 := by gcongr; exact div_le_self (norm_nonneg s) hDen
    _ = 5 * ‖s‖ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/DensityHypothesis.guth_maynard_zero_density.R2.H2.R2.H1.R1.H1.lean#L1819-L1867 (via LTS Wiki)
private theorem euler_product_lower_bound_2 (t : ℝ) :
    (0.6 : ℝ) ≤ ‖riemannZeta (2 + Complex.I * (t + 1 / 2))‖ := by
  let s : ℂ := 2 + Complex.I * (t + 1 / 2)
  have hsRe : s.re = 2 := by simp [s]
  have hs : 1 < s.re := by rw [hsRe]; norm_num
  have hprod :
      riemannZeta s * LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs]
    exact LSeries_one_mul_Lseries_moebius hs
  have hnormprod := congrArg norm hprod
  rw [norm_mul, norm_one] at hnormprod
  have hSumM : LSeriesSummable (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hSumTwo : LSeriesSummable 1 (2 : ℂ) := LSeriesSummable_one_iff.mpr (by norm_num)
  have hM : ‖LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖ ≤ 5 / 3 := by
    rw [LSeries]
    calc
      ‖∑' n, LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ ≤
          ∑' n, ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hSumM.norm
      _ ≤ ∑' n, ‖LSeries.term 1 (2 : ℂ) n‖ := by
        apply hSumM.norm.tsum_le_tsum _ hSumTwo.norm
        intro n
        have hmoeb : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ ‖(1 : ℂ)‖ := by
          rw [Complex.norm_intCast, norm_one]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        calc
          ‖LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s n‖ ≤
              ‖LSeries.term 1 s n‖ := LSeries.norm_term_le s hmoeb
          _ = ‖LSeries.term 1 (2 : ℂ) n‖ := by
            rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hsRe]; norm_num
      _ = (LSeries 1 (2 : ℂ)).re := by
        rw [LSeries, Complex.re_tsum hSumTwo]
        apply tsum_congr
        intro n
        have hn : (0 : ℂ) ≤ LSeries.term 1 (2 : ℝ) n := LSeries.term_nonneg (by simp) 2
        simpa using congrArg Complex.re (Complex.norm_of_nonneg' hn)
      _ = Real.pi ^ 2 / 6 := by
        rw [LSeries_one_eq_riemannZeta (by norm_num), riemannZeta_two]
        norm_cast
      _ ≤ 5 / 3 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hone : (1 : ℝ) ≤ ‖riemannZeta s‖ * (5 / 3) := by
    calc
      (1 : ℝ) = ‖riemannZeta s‖ *
          ‖LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖ := hnormprod.symm
      _ ≤ ‖riemannZeta s‖ * (5 / 3) := by gcongr
  change (0.6 : ℝ) ≤ ‖riemannZeta s‖
  nlinarith [norm_nonneg (riemannZeta s)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/DensityHypothesis.guth_maynard_zero_density.R2.H2.R2.H1.R1.H1.lean#L1868-L1906 (via LTS Wiki)
private theorem zeta_jensen_sphere_bound (T t : ℝ) (hT : 8 ≤ T)
    (ht : t ∈ Set.Icc (T - 1) (2 * T)) :
    ∀ z ∈ Metric.sphere (2 + Complex.I * (t + 1 / 2)) (7 / 4),
      ‖riemannZeta z‖ ≤ 100 * T ^ (3 : ℝ) := by
  intro z hz
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  let c : ℂ := 2 + Complex.I * (t + 1 / 2)
  have hzc : ‖z - c‖ = 7 / 4 := by simpa [c] using hz
  have hreDiff : |z.re - 2| ≤ 7 / 4 :=
    (by simp [c] : |z.re - 2| = |(z - c).re|).trans_le ((abs_re_le_norm _).trans_eq hzc)
  have himDiff : |z.im - (t + 1 / 2)| ≤ 7 / 4 :=
    (by simp [c] : |z.im - (t + 1 / 2)| = |(z - c).im|).trans_le ((abs_im_le_norm _).trans_eq hzc)
  have hre : (1 / 4 : ℝ) ≤ z.re := by linarith [(abs_le.mp hreDiff).1]
  have himPos : 1 ≤ z.im := by linarith [(abs_le.mp himDiff).1, ht.1]
  have him : 1 ≤ |z.im| := himPos.trans (le_abs_self z.im)
  have hcNorm : ‖c‖ ≤ t + 5 / 2 := by
    calc
      ‖c‖ ≤ ‖(2 : ℂ)‖ + ‖Complex.I * ((t + 1 / 2 : ℝ) : ℂ)‖ := by
        simpa [c] using norm_add_le (2 : ℂ) (Complex.I * ((t + 1 / 2 : ℝ) : ℂ))
      _ = 2 + ‖((t + 1 / 2 : ℝ) : ℂ)‖ := by simp
      _ = 2 + |t + 1 / 2| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = t + 5 / 2 := by rw [abs_of_nonneg (by linarith [ht.1])]; ring
  have hzNorm : ‖z‖ ≤ 3 * T := by
    calc
      ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ 7 / 4 + (t + 5 / 2) := by rw [hzc]; gcongr
      _ ≤ 3 * T := by linarith [ht.2]
  calc
    ‖riemannZeta z‖ ≤ 5 * ‖z‖ := norm_riemannZeta_le_five_mul_norm hre him
    _ ≤ 15 * T := by nlinarith [norm_nonneg z]
    _ ≤ 100 * T ^ (3 : ℝ) := by
      norm_num [Real.rpow_natCast]
      have hT2 : 1 ≤ T ^ (2 : ℕ) := by nlinarith
      calc
        15 * T ≤ 100 * T := by nlinarith
        _ ≤ 100 * T * T ^ (2 : ℕ) := by nlinarith
        _ = 100 * T ^ (3 : ℕ) := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/DensityHypothesis.guth_maynard_zero_density.R2.H2.R2.H1.R1.H1.lean#L1907-L1952 (via LTS Wiki)
private theorem finset_analyticOrder_le_finsum_divisor {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsCompact U) (hpre : IsPreconnected U)
    {c : ℂ} (hc : c ∈ U) (hcOrder : analyticOrderAt f c ≠ ⊤)
    (S : Finset ℂ) (hSU : ∀ u ∈ S, u ∈ U) :
    ((∑ u ∈ S, analyticOrderNatAt f u : ℕ) : ℝ) ≤
      ((∑ᶠ u, MeromorphicOn.divisor f U u : ℤ) : ℝ) := by
  let g : ℂ → ℝ := fun u => if u ∈ S then (analyticOrderNatAt f u : ℝ) else 0
  let d : ℂ → ℝ := fun u => (MeromorphicOn.divisor f U u : ℝ)
  have hgFin : Function.HasFiniteSupport g := by
    apply Set.Finite.subset S.finite_toSet
    intro u hu
    simp only [Function.mem_support, ne_eq] at hu
    by_contra huS
    have huS' : u ∉ S := by simpa using huS
    exact hu (by simp [g, huS'])
  have hdFin : Function.HasFiniteSupport d := by
    refine ((MeromorphicOn.divisor f U).finiteSupport hU).subset ?_
    intro u hu
    simpa only [Function.mem_support, d, Int.cast_eq_zero, ne_eq] using hu
  have hgd : g ≤ d := by
    intro u
    by_cases huS : u ∈ S
    · have huU := hSU u huS
      have huOrder := hf.analyticOrderAt_ne_top_of_isPreconnected hpre hc huU hcOrder
      simp only [g, d, if_pos huS]
      rw [hf.divisor_apply huU, ← Nat.cast_analyticOrderNatAt huOrder]
      simp
    · simp only [g, if_neg huS]
      change 0 ≤ (MeromorphicOn.divisor f U u : ℝ)
      exact_mod_cast hf.divisor_nonneg u
  have hle := finsum_le_finsum' hgFin hdFin hgd
  have hgSum : ∑ᶠ u, g u = ∑ u ∈ S, g u :=
    finsum_eq_sum_of_support_subset g (by
      intro u hu
      simp only [Function.mem_support, ne_eq] at hu
      by_contra huS
      have huS' : u ∉ S := by simpa using huS
      exact hu (by simp [g, huS']))
  have hdSum : ((∑ᶠ u, MeromorphicOn.divisor f U u : ℤ) : ℝ) = ∑ᶠ u, d u := by
    simpa [d] using map_finsum (Int.castRingHom ℝ) ((MeromorphicOn.divisor f U).finiteSupport hU)
  calc
    ((∑ u ∈ S, analyticOrderNatAt f u : ℕ) : ℝ) = ∑ u ∈ S, g u := by simp [g]
    _ = ∑ᶠ u, g u := hgSum.symm
    _ ≤ ∑ᶠ u, d u := hle
    _ = ((∑ᶠ u, MeromorphicOn.divisor f U u : ℤ) : ℝ) := hdSum.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/DensityHypothesis.guth_maynard_zero_density.R2.H2.R2.H1.R1.H1.lean#L1953-L2034 (via LTS Wiki)
private theorem unit_bin_jensen_bound (σ T : ℝ) (S : Finset ℂ) (z : ℤ)
    (hσLower : 1 / 2 ≤ σ) (hT : 8 ≤ T)
    (hS : ∀ ρ ∈ S, σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ T ≤ ρ.im ∧ ρ.im ≤ 2 * T) :
    ((∑ ρ ∈ S.filter (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1),
        analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
      Real.log ((100 * T ^ (3 : ℝ)) / (0.6 : ℝ)) /
        Real.log ((7 / 4 : ℝ) / (8 / 5 : ℝ)) := by
  let B := S.filter (fun ρ => (z : ℝ) ≤ ρ.im ∧ ρ.im < (z : ℝ) + 1)
  by_cases hBEmpty : B = ∅
  · change ((∑ ρ ∈ B, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤ _
    rw [hBEmpty]
    simp only [Finset.sum_empty, Nat.cast_zero]
    have hLogDen : 0 < Real.log ((7 / 4 : ℝ) / (8 / 5 : ℝ)) := Real.log_pos (by norm_num)
    have hM : 1 ≤ 100 * T ^ (3 : ℝ) := by
      norm_num [Real.rpow_natCast]
      have hT2 : 1 ≤ T ^ (2 : ℕ) := by nlinarith
      nlinarith
    exact div_nonneg (Real.log_nonneg (by norm_num at hM ⊢; nlinarith)) hLogDen.le
  · obtain ⟨ρ₀, hρ₀⟩ := Finset.nonempty_iff_ne_empty.mpr hBEmpty
    rcases Finset.mem_filter.mp hρ₀ with ⟨hρ₀S, hρ₀Bin⟩
    have hρ₀Rect := hS ρ₀ hρ₀S
    have hzRange : (z : ℝ) ∈ Set.Icc (T - 1) (2 * T) :=
      ⟨by linarith [hρ₀Rect.2.2.1, hρ₀Bin.2], by linarith [hρ₀Rect.2.2.2, hρ₀Bin.1]⟩
    let c : ℂ := 2 + Complex.I * (((z : ℝ) + 1 / 2 : ℝ) : ℂ)
    let U : Set ℂ := Metric.closedBall c (7 / 4 : ℝ)
    have hUAnalytic : AnalyticOnNhd ℂ riemannZeta U := by
      apply analyticOn_riemannZeta.mono
      intro w hw
      have hwNorm : ‖w - c‖ ≤ 7 / 4 := by simpa [U, Metric.mem_closedBall, dist_eq_norm] using hw
      have hwImDiff : |w.im - ((z : ℝ) + 1 / 2)| ≤ 7 / 4 :=
        (by simp [c] : |w.im - ((z : ℝ) + 1 / 2)| = |(w - c).im|).trans_le
          ((abs_im_le_norm _).trans hwNorm)
      have hwIm : 1 < w.im := by linarith [(abs_le.mp hwImDiff).1, hzRange.1]
      intro hwOne; subst w; norm_num at hwIm
    have hcLower : (0.6 : ℝ) ≤ ‖riemannZeta c‖ := by
      simpa [c] using euler_product_lower_bound_2 (z : ℝ)
    have hcNe : riemannZeta c ≠ 0 := by
      intro hcZero; rw [hcZero, norm_zero] at hcLower; norm_num at hcLower
    have hcOrder : analyticOrderAt riemannZeta c ≠ ⊤ := by
      rw [analyticOrderAt_eq_zero.mpr (Or.inr hcNe)]; exact ENat.natCast_ne_top 0
    let V : Set ℂ := Metric.closedBall c (8 / 5 : ℝ)
    have hBV : ∀ ρ ∈ B, ρ ∈ V := by
      intro ρ hρ
      rcases Finset.mem_filter.mp hρ with ⟨hρS, hρBin⟩
      have hρR := hS ρ hρS
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hreLower : -(3 / 2 : ℝ) ≤ (ρ - c).re := by norm_num [c]; linarith [hσLower, hρR.1]
      have hreUpper : (ρ - c).re ≤ 0 := by norm_num [c]; linarith [hρR.2.1]
      have himLower : -(1 / 2 : ℝ) ≤ (ρ - c).im := by norm_num [c]; linarith [hρBin.1]
      have himUpper : (ρ - c).im ≤ 1 / 2 := by norm_num [c]; linarith [hρBin.2]
      rw [mul_self_le_mul_self_iff (norm_nonneg _) (by norm_num),
        Complex.norm_mul_self_eq_normSq, normSq_apply]
      nlinarith [sq_nonneg ((ρ - c).re + 3 / 2), sq_nonneg ((ρ - c).im + 1 / 2),
        sq_nonneg ((ρ - c).im - 1 / 2)]
    have hVAnalytic : AnalyticOnNhd ℂ riemannZeta V :=
      hUAnalytic.mono (Metric.closedBall_subset_closedBall (by norm_num : (8 / 5 : ℝ) ≤ 7 / 4))
    have hcV : c ∈ V := by simp only [V, Metric.mem_closedBall, dist_self]; norm_num
    have hBridge := finset_analyticOrder_le_finsum_divisor hVAnalytic
      (isCompact_closedBall c (8 / 5 : ℝ)) (convex_closedBall c (8 / 5 : ℝ)).isPreconnected
      hcV hcOrder B hBV
    have hM : 1 ≤ 100 * T ^ (3 : ℝ) := by
      norm_num [Real.rpow_natCast]
      have hT2 : 1 ≤ T ^ (2 : ℕ) := by nlinarith
      nlinarith
    have hUAnalyticAbs : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c |(7 / 4 : ℝ)|) := by
      simpa [U, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)] using hUAnalytic
    have hJensen := hUAnalyticAbs.sum_divisor_le
      (r := (8 / 5 : ℝ)) (R := (7 / 4 : ℝ)) (M := 100 * T ^ (3 : ℝ))
      (by norm_num) (by norm_num) hM hcNe (fun w hw =>
        zeta_jensen_sphere_bound T (z : ℝ) hT hzRange w
          (by simpa [c, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)] using hw))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 8 / 5)] at hJensen
    change ((∑ ρ ∈ B, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤ _
    refine hBridge.trans (le_trans (by simpa [c, V] using hJensen) ?_)
    have hLogDen : 0 < Real.log ((7 / 4 : ℝ) / (8 / 5 : ℝ)) := Real.log_pos (by norm_num)
    apply div_le_div_of_nonneg_right _ hLogDen.le
    have hMPos : 0 < 100 * T ^ (3 : ℕ) := by positivity
    have hcNormPos : 0 < ‖riemannZeta c‖ := norm_pos_iff.mpr hcNe
    have hRatioLe : (100 * T ^ (3 : ℕ)) / ‖riemannZeta c‖ ≤ (100 * T ^ (3 : ℕ)) / (0.6 : ℝ) :=
      div_le_div_of_nonneg_left hMPos.le (by norm_num) hcLower
    exact Real.log_le_log (div_pos hMPos (by simpa [c] using hcNormPos))
      (by simpa [c] using hRatioLe)
end
section
open Filter Classical Matrix MeasureTheory
open scoped BigOperators Topology ComplexConjugate
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/riemannZeta.distinct_prop_lt.R1.H1.R1.H2.R1.lean#L88-L92 (via LTS Wiki)
lemma tendsto_conj_nhds (w : ℂ) :
    Tendsto (fun z : ℂ => conj z) (nhds (conj w)) (nhds w) := by
  have h := Complex.continuous_conj.tendsto (conj w)
  rwa [Complex.conj_conj] at h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/riemannZeta.distinct_prop_lt.R1.H1.R1.H2.R1.lean#L93-L99 (via LTS Wiki)
lemma analyticAt_conj_conj {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(tendsto_conj_nhds w).eventually hf] with z hz
  have h2 := hz.conj_conj
  rwa [Complex.conj_conj] at h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/riemannZeta.distinct_prop_lt.R1.H1.R1.H2.R1.lean#L100-L124 (via LTS Wiki)
lemma analyticOrderAt_conj_conj (f : ℂ → ℂ) (w : ℂ) :
    analyticOrderAt (fun z => conj (f (conj z))) (conj w) = analyticOrderAt f w := by
  by_cases hf : AnalyticAt ℂ f w
  · by_cases htop : analyticOrderAt f w = ⊤
    · rw [htop, analyticOrderAt_eq_top]
      filter_upwards [(tendsto_conj_nhds w).eventually (analyticOrderAt_eq_top.mp htop)] with z hz
      simp [hz]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hn]
      rw [Eq.comm, hf.analyticOrderAt_eq_natCast] at hn
      obtain ⟨g, hg, hgne, hfg⟩ := hn
      rw [(analyticAt_conj_conj hf).analyticOrderAt_eq_natCast]
      refine ⟨fun z => conj (g (conj z)), analyticAt_conj_conj hg, by simpa using hgne, ?_⟩
      filter_upwards [(tendsto_conj_nhds w).eventually hfg] with z hz
      have h1 : conj (f (conj z)) = conj ((conj z - w) ^ n * g (conj z)) := by
        simpa [smul_eq_mul] using congrArg conj hz
      rw [h1]
      simp only [map_mul, map_pow, map_sub, Complex.conj_conj, smul_eq_mul]
  · have hf' : ¬ AnalyticAt ℂ (fun z => conj (f (conj z))) (conj w) := by
      intro hcon
      apply hf
      have h2 := analyticAt_conj_conj hcon
      rw [Complex.conj_conj] at h2
      exact h2.congr (Eventually.of_forall fun u => by simp)
    rw [analyticOrderAt_of_not_analyticAt hf, analyticOrderAt_of_not_analyticAt hf']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/riemannZeta.distinct_prop_lt.R1.H1.R1.H2.R1.lean#L126-L136 (via LTS Wiki)
lemma analyticOrderAt_zeta_conj (w : ℂ) :
    analyticOrderAt riemannZeta (conj w) = analyticOrderAt riemannZeta w := by
  have hcong : (fun z => conj (riemannZeta (conj z))) =ᶠ[nhds (conj w)] riemannZeta := by
    refine Eventually.of_forall fun z => ?_
    have h := congrArg conj (riemannZeta_conj z)
    simp only [Complex.conj_conj] at h
    exact h
  calc analyticOrderAt riemannZeta (conj w)
      = analyticOrderAt (fun z => conj (riemannZeta (conj z))) (conj w) :=
        (analyticOrderAt_congr hcong).symm
    _ = analyticOrderAt riemannZeta w := analyticOrderAt_conj_conj _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/riemannZeta.distinct_prop_lt.R1.H1.R1.H2.R1.lean#L138-L204 (via LTS Wiki)
lemma analyticOrderAt_zeta_one_sub {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    analyticOrderAt riemannZeta (1 - w) = analyticOrderAt riemannZeta w := by
  let Efac : ℂ → ℂ := fun s =>
    2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2)
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]
    exact ⟨two_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero⟩
  have hEne : Efac w ≠ 0 := by
    have hwne : ∀ m : ℕ, w ≠ -m := fun m h => by
      rw [h] at h0; simp at h0; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hcpow : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero h2pi]; exact Complex.exp_ne_zero _
    have hcos : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
      intro hc
      rw [Complex.cos_eq_zero_iff] at hc
      obtain ⟨k, hk⟩ := hc
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h2 : (Real.pi : ℂ) * w = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
        linear_combination (2 : ℂ) * hk
      have hw_eq : w = ((2 * k + 1 : ℤ) : ℂ) := by
        have h3 := mul_left_cancel₀ hπ h2
        rw [h3]; push_cast; ring
      rw [hw_eq, Complex.intCast_re] at h0 h1
      have h0' : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast h0
      have h1' : (2 * k + 1 : ℤ) < 1 := by exact_mod_cast h1
      omega
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpow)
      (Complex.Gamma_ne_zero hwne)) hcos
  have hEan : AnalyticAt ℂ Efac w := by
    have ha1 : AnalyticAt ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) w := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      filter_upwards with z
      exact differentiableAt_id.neg.const_cpow (Or.inl h2pi)
    have ha2 : AnalyticAt ℂ Complex.Gamma w := by
      rw [Complex.analyticAt_iff_eventually_differentiableAt]
      have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds h0] with z hz
      refine Complex.differentiableAt_Gamma z fun m h => ?_
      rw [h] at hz; simp at hz; linarith [Nat.cast_nonneg (α := ℝ) m]
    have ha3 : AnalyticAt ℂ (fun z : ℂ => Complex.cos ((Real.pi : ℂ) * z / 2)) w :=
      (Complex.differentiable_cos.analyticAt _).comp ((analyticAt_const.mul analyticAt_id).div_const)
    exact ((analyticAt_const.mul ha1).mul ha2).mul ha3
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (riemannZeta ∘ fun z : ℂ => 1 - z) =ᶠ[nhds w] (Efac * riemannZeta) := by
    filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with z hz
    have hzne : ∀ n : ℕ, z ≠ -n := fun n h => by
      rw [h] at hz; simp at hz; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hzne1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
    show riemannZeta (1 - z) = Efac z * riemannZeta z
    rw [riemannZeta_one_sub hzne hzne1]
  have hg : AnalyticAt ℂ (fun z : ℂ => 1 - z) w := analyticAt_const.sub analyticAt_id
  have hg' : deriv (fun z : ℂ => 1 - z) w ≠ 0 := by
    rw [deriv_const_sub]; simp
  have hζw : AnalyticAt ℂ riemannZeta w := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    have hne1 : w ≠ 1 := fun h => by rw [h] at h1; simp at h1
    filter_upwards [isOpen_compl_singleton.mem_nhds (by simpa using hne1 : w ∈ ({(1 : ℂ)}ᶜ))] with z hz
    exact differentiableAt_riemannZeta (by simpa using hz)
  have hEord : analyticOrderAt Efac w = 0 := hEan.analyticOrderAt_eq_zero.mpr hEne
  calc analyticOrderAt riemannZeta (1 - w)
      = analyticOrderAt (riemannZeta ∘ fun z : ℂ => 1 - z) w := by
        rw [analyticOrderAt_comp_of_deriv_ne_zero hg hg']
    _ = analyticOrderAt (Efac * riemannZeta) w := analyticOrderAt_congr hev
    _ = analyticOrderAt Efac w + analyticOrderAt riemannZeta w := analyticOrderAt_mul hEan hζw
    _ = analyticOrderAt riemannZeta w := by rw [hEord, zero_add]
end
open Finset Real Chebyshev
lemma binCost {T : ℝ} (ht : 8 ≤ T) :
    log ((100*T^(3:ℝ))/(0.6:ℝ)) / log ((7/4:ℝ)/(8/5)) ≤ 100*log T := by
  have p : 0 < T := by linarith
  have d : (0.08:ℝ) ≤ log ((7/4:ℝ)/(8/5)) := by
    have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < ((7/4:ℝ)/(8/5))⁻¹)
    rw [log_inv] at e
    norm_num at e ⊢
    linarith
  have l : 0 ≤ log T := log_nonneg (by linarith)
  apply (div_le_iff₀ (by linarith : 0 < log ((7/4:ℝ)/(8/5)))).mpr
  have w : 100*T^(3:ℝ)/0.6 ≤ T^(6:ℕ) := by
    norm_num
    have h := pow_le_pow_left₀ (by norm_num) ht 3
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ T^3 by positivity)]
  have m := Real.log_le_log (by positivity) w
  rw [Real.log_pow] at m
  push_cast at m
  linarith [mul_le_mul_of_nonneg_left d l]

lemma stripCount (N : ℕ) (hn : 8 ≤ (N:ℝ)) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ (N:ℝ) ≤ z.im ∧ z.im < 2*(N:ℝ)) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ 200 * N * log N := by
  have pos : ∀ z ∈ S, 0 ≤ z.im := by
    intro z hz
    linarith [(hs z hz).2.2.1]
  have m : ∀ z ∈ S, ⌊z.im⌋₊ ∈ Finset.range (2*N) := by
    intro z hz
    apply Finset.mem_range.mpr
    exact (Nat.floor_lt (pos z hz)).mpr (by push_cast;exact (hs z hz).2.2.2)
  rw [← Finset.sum_fiberwise_of_maps_to (g:=fun z : ℂ => ⌊z.im⌋₊) m]
  apply le_trans (b:=∑ _k ∈ Finset.range (2*N), 100*log (N:ℝ))
  · apply Finset.sum_le_sum
    intro k _
    have b := unit_bin_jensen_bound (1/2) N S k le_rfl hn (by
      intro z hz
      obtain ⟨a,b,c,d⟩ := hs z hz
      exact ⟨a,b,c,d.le⟩)
    apply le_trans _ (b.trans (binCost hn))
    push_cast
    refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro z hz
    obtain ⟨a,e⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨a,?_⟩
    change ⌊z.im⌋₊ = k at e
    rw [← e]
    exact ⟨Nat.floor_le (pos z a),Nat.lt_floor_add_one z.im⟩
  · simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

open scoped ComplexConjugate
lemma upperStrip (N : ℕ) (hn : 8 ≤ (N:ℝ)) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ (N:ℝ) ≤ |z.im| ∧ |z.im| < 2*(N:ℝ)) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ 400 * N * log N := by
  let A := S.filter fun z => 0 ≤ z.im
  let B := S.filter fun z => ¬ 0 ≤ z.im
  have a := stripCount N hn A (by
    intro z hz
    obtain ⟨m,p⟩ := mem_filter.mp hz
    simpa only [abs_of_nonneg p] using hs z m)
  have b := stripCount N hn (B.image (fun z : ℂ => conj z)) (by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨m,p⟩ := mem_filter.mp hu
    simpa only [abs_of_neg (lt_of_not_ge p), Complex.conj_im, Complex.conj_re] using hs u m)
  rw [Finset.sum_image (by
    intro i _ j _ h
    simpa using congrArg (fun z : ℂ => conj z) h)] at b
  simp only [analyticOrderNatAt, analyticOrderAt_zeta_conj] at b
  rw [← Finset.sum_filter_add_sum_filter_not S (fun z => 0 ≤ z.im)]
  exact (add_le_add a b).trans (le_of_eq (by ring))

lemma fullStrip (N : ℕ) (hn : 8 ≤ (N:ℝ)) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (N:ℝ) ≤ |z.im| ∧ |z.im| < 2*(N:ℝ)) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ 800 * N * log N := by
  let A := S.filter fun z => 1/2 ≤ z.re
  let B := S.filter fun z => ¬ 1/2 ≤ z.re
  have a := upperStrip N hn A (by
    intro z hz
    obtain ⟨m,p⟩ := mem_filter.mp hz
    obtain ⟨_,q,r⟩ := hs z m
    exact ⟨p,q.le,r⟩)
  have b := upperStrip N hn (B.image (fun z : ℂ => 1-z)) (by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨m,p⟩ := mem_filter.mp hy
    obtain ⟨o,_,r⟩ := hs y m
    simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,zero_sub,abs_neg]
    exact ⟨by linarith,by linarith,r⟩)
  rw [Finset.sum_image (by
    intro i _ j _ h
    simpa using congrArg (fun z : ℂ => 1-z) h)] at b
  have e : (∑ z ∈ B, (analyticOrderNatAt riemannZeta (1-z) : ℝ)) =
      ∑ z ∈ B, (analyticOrderNatAt riemannZeta z : ℝ) := by
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨p,q,_⟩ := hs z (mem_filter.mp hz).1
    simp only [analyticOrderNatAt,analyticOrderAt_zeta_one_sub p q]
  rw [e] at b
  rw [← Finset.sum_filter_add_sum_filter_not S (fun z => 1/2 ≤ z.re)]
  exact (add_le_add a b).trans (le_of_eq (by ring))


open Finset Real Chebyshev MeasureTheory
lemma leftEndpoint (n : ℕ) (lo : 32000000000000 < n) (hi : n < 1000000000000000000) :
    ∃ k j : ℕ, 21 ≤ k ∧ k ≤ 36 ∧ 8388608 ≤ j ∧ j < 16777216 ∧
      2^k*j ≤ n ∧ 8388608*n ≤ 8388609*(2^k*j) := by
  let k := Nat.log 2 n - 23
  have l : 44 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have u : Nat.log 2 n < 60 := by
    by_contra! h
    have a := Nat.pow_le_pow_right (by norm_num : 0 < 2) h
    have b := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    norm_num at a
    omega
  have e : Nat.log 2 n = k+23 := by unfold k; omega
  have a := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have b := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  rw [e,pow_add] at a
  rw [e,show (k+23).succ = k+24 by omega,pow_add] at b
  norm_num at a b
  let m : ℕ := 2^k
  have p : 0 < m := by unfold m; positivity
  have v : 8388608 ≤ n/m := (Nat.le_div_iff_mul_le p).2 (by rw [mul_comm]; exact a)
  have w : n/m < 16777216 := (Nat.div_lt_iff_lt_mul p).2 (by rw [mul_comm]; exact b)
  refine ⟨k,n/m,by omega,by omega,v,w,Nat.mul_div_le n m,?_⟩
  change 8388608*n ≤ 8388609*(m*(n/m))
  have d := Nat.lt_mul_div_succ n p
  rw [mul_add,mul_one] at d
  have c := Nat.mul_le_mul_left m v
  omega

lemma initial (grid : ∀ k j : ℕ, 21 ≤ k → k ≤ 36 → 8388608 ≤ j → j < 16777216 →
    let y := ((2^k*j : ℕ) : ℝ)
    31000000000000 ≤ y → y ≤ 1000000000000000000 → y - psi y ≤ 0.94*√y)
    (n : ℕ) (lo : 32000000000000 < n) (hi : n < 1000000000000000000) :
    (n:ℝ) - psi n ≤ 0.00000030*n := by
  obtain ⟨k,j,a,b,c,d,r,s⟩ := leftEndpoint n lo hi
  let y := ((2^k*j : ℕ) : ℝ)
  have ym : y ≤ n := by unfold y; exact_mod_cast r
  have yy : 8388608*(n:ℝ) ≤ 8388609*y := by unfold y; exact_mod_cast s
  have l : 32000000000000 < (n:ℝ) := by exact_mod_cast lo
  have u : (n:ℝ) < 1000000000000000000 := by exact_mod_cast hi
  have g : y - psi y ≤ 0.94*√y := grid k j a b c d (by change _ ≤ y; linarith) (ym.trans u.le)
  have z : √y ≤ 0.00000018*n := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right l.le (Nat.cast_nonneg (α:=ℝ) n)]⟩
  linarith [psi_mono ym]

lemma integralMoment {w : ℝ → ℝ} (hw : Continuous w ∧ (∀ t ∈ Set.Icc (0:ℝ) 1,
    0 ≤ w t ∧ w t ≤ 2.75 * exp (-(22.5*t^2))) ∧ (∫ t in (0:ℝ)..1, w t) = 1/2) :
    (∫ t in (0:ℝ)..1, w t * t) ≤ 0.06112 := by
  let f := fun t : ℝ => -(2.75/45)*exp (-(22.5*t^2))
  let g := fun t : ℝ => 2.75 * exp (-(22.5*t^2)) * t
  have h (t : ℝ) : HasDerivAt f (g t) t := by
    unfold f g
    convert (((((hasDerivAt_id' t).pow 2).const_mul 22.5).neg.exp).const_mul (-(2.75/45))) using 1
    all_goals first | rfl | (simp only [Pi.neg_apply, Pi.pow_apply]; ring)
  have u : Continuous g := by unfold g; fun_prop
  have e := intervalIntegral.integral_deriv_eq_sub' (a:=(0:ℝ)) (b:=1) f
    (funext fun t => (h t).deriv) (fun t _ => (h t).differentiableAt) u.continuousOn
  apply (intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    ((show Continuous (fun t => w t * t) by exact hw.1.mul continuous_id').intervalIntegrable 0 1)
    (u.intervalIntegrable _ _)
    (fun t ht => mul_le_mul_of_nonneg_right (hw.2.1 t ht).2 ht.1)).trans
  rw [e]
  unfold f
  norm_num
  linarith [Real.exp_pos (-22.5)]

lemma spread {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) :
    exp (0.0000000000154*t) ≤ 1 + 0.00000000001541*t := by
  have v := h.1
  have u := h.2
  apply (exp_bound_div_one_sub_of_interval (by positivity) (by linarith : (0.0000000000154:ℝ)*t < 1)).trans
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith [mul_le_mul_of_nonneg_right u v]

lemma thetaGap {x h : ℝ} (xp : 1 ≤ x) (hp : 0 ≤ h) :
    theta (x+h) - theta x ≤
      (((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter Nat.Prime).card : ℝ) * log (x+h) := by
  have le := Nat.floor_mono (show x ≤ x+h by linarith)
  have e : Finset.Ioc 0 ⌊x+h⌋₊ = Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊ := by
    ext p
    simp only [mem_Ioc,mem_union]
    omega
  have d : Disjoint ((Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter Nat.Prime) := by
    simp only [Finset.disjoint_left, mem_filter, mem_Ioc]
    intros
    omega
  unfold theta
  rw [e, Finset.filter_union, Finset.sum_union d, add_sub_cancel_left,
      ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro p h
  obtain ⟨i,j⟩ := mem_filter.mp h
  have u := (mem_Ioc.mp i).2
  exact Real.log_le_log (by exact_mod_cast j.pos) ((Nat.le_floor_iff (by linarith)).mp u)

/-- A linear function stays below this exponential past b, by the
tangent inequality for exp at b. -/
lemma line {a b c t : ℝ} (hb : 0 < b) (ht : b ≤ t) (m : 1 ≤ a*b) (s : b ≤ c * exp (a*b)) :
    t ≤ c * exp (a*t) := by
  have ha : 0 ≤ a := by nlinarith
  have w : 0 ≤ a*(t-b) := mul_nonneg ha (by linarith)
  have e := Real.add_one_le_exp (a*(t-b))
  have y : t ≤ b*(a*(t-b)+1) := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr m)]
  calc
    _ ≤ b * (a*(t-b)+1) := y
    _ ≤ c * exp (a*b) * exp (a*(t-b)) :=
      mul_le_mul s e (by linarith) (by linarith)
    _ = _ := by rw [mul_assoc, ← Real.exp_add];ring_nf

lemma epow (k : ℕ) : (2.718:ℝ)^k ≤ exp k ∧ exp k ≤ (2.72:ℝ)^k := by
  rw [show (k:ℝ) = (k:ℝ)*1 by ring, Real.exp_nat_mul]
  exact ⟨pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) k,
    pow_le_pow_left₀ (le_of_lt (exp_pos _)) (by linarith [Real.exp_one_lt_d9]) k⟩

lemma powers {y : ℝ} (p : 1 ≤ y) (l : 100 ≤ log y) :
    psi y - theta y ≤ 0.00000000000000002*y := by
  have u : log y ≤ 0.00000000000000001*√y := by
    have t := (epow 50).1
    have v : (100:ℝ) ≤ 0.00000000000000001 * exp (1/2*100) := by
      norm_num at t ⊢
      linarith
    have e := line (by norm_num : (0:ℝ) < 100) l (by norm_num : (1:ℝ) ≤ 1/2*100) v
    rw [mul_comm ((1:ℝ)/2) (log y), ← Real.rpow_def_of_pos (by linarith), ← Real.sqrt_eq_rpow] at e
    exact e
  have h := (le_abs_self _).trans (abs_psi_sub_theta_le_sqrt_mul_log p)
  linarith [mul_le_mul_of_nonneg_left u (sqrt_nonneg y), sq_sqrt (by linarith : 0 ≤ y)]

lemma intervalCost (bt : ∀ x h : ℝ, 0 < x → 100 ≤ log x → 0.00000000000001*x ≤ h → h ≤ x →
    ((((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter Nat.Prime).card : ℝ) * log h) ≤ 2*h)
    {x h : ℝ} (p : 0 < x) (l : 100 ≤ log x)
    (a : 0.00000000000001*x ≤ h) (b : h ≤ 0.01*x) : psi (x+h) - psi x ≤ 3*h := by
  have hx : 1 ≤ x := by linarith [log_le_sub_one_of_pos p]
  have hp : 0 < h := by linarith
  have lh : log x - 33 ≤ log h := by
    have d : log (100000000000000:ℝ) ≤ 33 := by
      apply (log_le_iff_le_exp (by norm_num)).mpr
      have v := (epow 33).1
      norm_num at v
      linarith
    have e := log_le_log p (show x ≤ 100000000000000*h by linarith)
    rw [log_mul (by norm_num) hp.ne'] at e
    linarith
  have t : log (x+h) ≤ 1.495 * log h := by
    have e := log_le_log (by linarith : 0 < x+h) (show x+h ≤ 1.01*x by linarith)
    rw [log_mul (by norm_num) p.ne'] at e
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.01)]
  have m := thetaGap hx hp.le
  have c := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ)
    ((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter Nat.Prime).card)
  have w := bt x h p l a (by linarith)
  have r := powers (by linarith : 1 ≤ x+h) (l.trans (log_le_log p (by linarith)))
  linarith [theta_le_psi x]

lemma integrable {w : ℝ → ℝ} (wc : Continuous w) {x : ℝ} (xp : 0 < x) :
    IntervalIntegrable (fun t => w t * (psi (x * exp (0.0000000000154*t)) +
        psi (x * exp (-(0.0000000000154*t))))) volume 0 1 := by
  have m : Monotone (fun t : ℝ => psi (x * exp (0.0000000000154*t))) := by
    intro t u h
    apply psi_mono
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) xp.le
  have a : Antitone (fun t : ℝ => psi (x * exp (-(0.0000000000154*t)))) := by
    intro t u h
    apply psi_mono
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) xp.le
  exact (m.intervalIntegrable.add a.intervalIntegrable).continuousOn_mul wc.continuousOn

lemma averageBound {w : ℝ → ℝ} (hw : Continuous w ∧ (∀ t ∈ Set.Icc (0:ℝ) 1,
    0 ≤ w t ∧ w t ≤ 2.75 * exp (-(22.5*t^2))) ∧ (∫ t in (0:ℝ)..1, w t) = 1/2)
    (bt : ∀ x h : ℝ, 0 < x → 100 ≤ log x → 0.00000000000001*x ≤ h → h ≤ x →
    ((((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter Nat.Prime).card : ℝ) * log h) ≤ 2*h) {x : ℝ} (p : 0 < x) (l : 100 ≤ log x) :
    (∫ t in (0:ℝ)..1, w t * (psi (x * exp (0.0000000000154*t)) +
        psi (x * exp (-(0.0000000000154*t))))) ≤ psi x + 0.00000000000285*x := by
  let a := 2 * psi x + 0.00000000000003*x
  let b := 3 * (0.00000000001541*x)
  have m := hw.1.intervalIntegrable (μ:=volume) 0 1
  have c : IntervalIntegrable (fun t => w t * t) volume 0 1 := m.mul_continuousOn continuous_id'.continuousOn
  apply (intervalIntegral.integral_mono_on zero_le_one (integrable hw.1 p)
    ((m.mul_const a).add (c.mul_const b)) ?_).trans
  · rw [intervalIntegral.integral_add (m.mul_const a) (c.mul_const b),
      intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,hw.2.2]
    have r := mul_le_mul_of_nonneg_right (integralMoment hw) (show 0 ≤ b by unfold b; positivity)
    unfold a b at *
    linarith only [r,p]
  intro t ht
  have d := ht.1
  have e := ht.2
  let h := 0.00000000000001*x + 0.00000000001541*t*x
  have u := intervalCost bt p l (show 0.00000000000001*x ≤ h by unfold h; nlinarith)
    (by unfold h; nlinarith [mul_le_mul_of_nonneg_right e p.le])
  have pos := psi_mono (show x * exp (0.0000000000154*t) ≤ x+h by
    unfold h
    linarith [mul_le_mul_of_nonneg_left (spread ht) p.le])
  have neg := psi_mono (show x * exp (-(0.0000000000154*t)) ≤ x by
    apply mul_le_of_le_one_right p.le
    exact Real.exp_le_one_iff.mpr (by linarith))
  rw [mul_assoc (w t) t b, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw.2.1 t ht).1
  unfold a b
  unfold h at u pos
  linarith only [u,pos,neg]

lemma earlyBound {w : ℝ → ℝ} (hw : Continuous w ∧ (∀ t ∈ Set.Icc (0:ℝ) 1,
    0 ≤ w t ∧ w t ≤ 2.75 * exp (-(22.5*t^2))) ∧ (∫ t in (0:ℝ)..1, w t) = 1/2)
    {x y : ℝ} (p : 0 < x) (l : x * (1 + 0.00000000001541) ≤ y) :
    (∫ t in (0:ℝ)..1, w t * (psi (x * exp (0.0000000000154*t)) +
        psi (x * exp (-(0.0000000000154*t))))) ≤ psi y := by
  apply (intervalIntegral.integral_mono_on zero_le_one (integrable hw.1 p)
    ((hw.1.intervalIntegrable 0 1).mul_const (psi y + psi y)) ?_).trans
  · rw [intervalIntegral.integral_mul_const,hw.2.2]
    linarith
  intro t ht
  have a := ht.1
  have b := ht.2
  have e := psi_mono (show x * exp (0.0000000000154*t) ≤ y by
    exact (mul_le_mul_of_nonneg_left ((spread ht).trans (by linarith)) p.le).trans l)
  have u := psi_mono (show x * exp (-(0.0000000000154*t)) ≤ x * exp (0.0000000000154*t) by
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) p.le)
  exact mul_le_mul_of_nonneg_left (add_le_add e (u.trans e)) (hw.2.1 t ht).1

lemma oneBand (count : ∀ (N : ℕ), 8 ≤ (N:ℝ) → ∀ S : Finset ℂ,
    (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (N:ℝ) ≤ |z.im| ∧ |z.im| < 2*(N:ℝ)) →
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ 800 * N * log N) (N : ℕ) (hn : 8 ≤ (N:ℝ)) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (N:ℝ) ≤ |z.im| ∧ |z.im| < 2*(N:ℝ)) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im|^2) ≤
      800 * log N / N := by
  have p : (0:ℝ) < N := by linarith
  apply le_trans (b:=∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) / (N:ℝ)^2)
  · apply Finset.sum_le_sum
    intro z hz
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ p.le (hs z hz).2.2.1 2)
  rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) p]
  linarith only [mul_le_mul_of_nonneg_right (count N hn S hs) p.le]

lemma inverseSquare (count : ∀ (N : ℕ), 8 ≤ (N:ℝ) → ∀ S : Finset ℂ,
    (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (N:ℝ) ≤ |z.im| ∧ |z.im| < 2*(N:ℝ)) →
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ 800 * N * log N)
    (k N : ℕ) (hn : 8 ≤ (N:ℝ)) (S : Finset ℂ)
    (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (N:ℝ) ≤ |z.im|)
    (hu : ∀ z ∈ S, |z.im| < 2^k*(N:ℝ)) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im|^2) ≤
      1600 * (log N + 1) / N := by
  induction k generalizing N S with
  | zero =>
    have em : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      have d := hu z hz
      rw [pow_zero,one_mul] at d
      exact d.not_ge (hs z hz).2.2
    rw [em,Finset.sum_empty]
    have l := log_nonneg (by linarith : 1 ≤ (N:ℝ))
    positivity
  | succ k ih =>
    have a := oneBand count N hn (S.filter fun z => |z.im| < 2*(N:ℝ)) (by
      intro z hz
      obtain ⟨h,w⟩ := mem_filter.mp hz
      obtain ⟨r,s,t⟩ := hs z h
      exact ⟨r,s,t,w⟩)
    have b := ih (2*N) (by push_cast; linarith)
      (S.filter fun z => ¬ |z.im| < 2*(N:ℝ)) (by
        intro z hz
        obtain ⟨h,w⟩ := mem_filter.mp hz
        obtain ⟨r,s,_⟩ := hs z h
        push_cast
        exact ⟨r,s,le_of_not_gt w⟩) (by
          intro z hz
          push_cast
          rw [← mul_assoc, ← pow_succ]
          exact hu z (mem_filter.mp hz).1)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun z => |z.im| < 2*(N:ℝ))]
    apply (add_le_add a b).trans
    have p : 0 < (N:ℝ) := by linarith
    push_cast
    rw [log_mul (by norm_num) p.ne']
    field_simp
    linarith [log_two_lt_d9]

lemma reciprocalTail (count : ∀ (N : ℕ), 8 ≤ (N:ℝ) → ∀ S : Finset ℂ,
    (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (N:ℝ) ≤ |z.im| ∧ |z.im| < 2*(N:ℝ)) →
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ 800 * N * log N)
    (S : Finset ℂ) (hs : ∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ 3000000000000 ≤ |z.im|) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im|^2) ≤ 0.000000016 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (∑ z ∈ S, |z.im|) (by norm_num : (1:ℝ) < 2)
  have e := inverseSquare count k 3000000000000 (by norm_num) S (by push_cast; exact hs) (by
    intro z hz
    have h := Finset.single_le_sum (f:=fun z : ℂ => |z.im|) (fun _ _ => abs_nonneg _) hz
    push_cast
    exact (h.trans_lt hk).trans_le (by nlinarith [show (0:ℝ) ≤ 2^k by positivity]))
  have w : log (3000000000000:ℝ) ≤ 29 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    have t := (epow 29).1
    norm_num at t
    linarith
  push_cast at e
  linarith

lemma spectralSum (count : ∀ (N : ℕ), 8 ≤ (N:ℝ) → ∀ S : Finset ℂ,
    (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (N:ℝ) ≤ |z.im| ∧ |z.im| < 2*(N:ℝ)) →
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ 800 * N * log N) (low : ∀ S : Finset ℂ,
    (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 3000000000000) →
    (∀ z ∈ S, z.re = 1/2 ∧ 1 ≤ |z.im|) ∧
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im|) ≤ 200)
    {x : ℝ} (hx : 1 ≤ x) (S : Finset ℂ)
    (hs : ∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * x^z.re / |z.im| *
        (if |z.im| ≤ 3000000000000 then 1.01 else 0.000000000000000002 * 3000000000000 / |z.im|)) ≤ 202*√x + 0.000000000000096*x := by
  let A := S.filter fun z => |z.im| ≤ 3000000000000
  let B := S.filter fun z => ¬ |z.im| ≤ 3000000000000
  obtain ⟨e,a⟩ := low A (by
    intro z hz
    obtain ⟨m,w⟩ := mem_filter.mp hz
    obtain ⟨p,q,r⟩ := hs z m
    exact ⟨p,q,r,w⟩)
  have b := reciprocalTail count B (by
    intro z hz
    obtain ⟨m,w⟩ := mem_filter.mp hz
    obtain ⟨_,q,r⟩ := hs z m
    exact ⟨q,r,(lt_of_not_ge w).le⟩)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun z => |z.im| ≤ 3000000000000)]
  apply add_le_add
  · apply le_trans (b:=∑ z ∈ A, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im| * (1.01*√x))
    · apply Finset.sum_le_sum
      intro z hz
      rw [if_pos (mem_filter.mp hz).2,(e z hz).1,← Real.sqrt_eq_rpow]
      exact le_of_eq (by ring)
    rw [← Finset.sum_mul]
    linarith only [mul_le_mul_of_nonneg_right a (sqrt_nonneg x)]
  · apply le_trans (b:=∑ z ∈ B, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im|^2 * (0.000006*x))
    · apply Finset.sum_le_sum
      intro z hz
      obtain ⟨m,w⟩ := mem_filter.mp hz
      rw [if_neg w]
      have q := Real.rpow_le_rpow_of_exponent_le hx (hs z m).2.2.le
      rw [Real.rpow_one] at q
      apply le_trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) (analyticOrderNatAt riemannZeta z)))
          (abs_nonneg z.im)) (by positivity))
      exact le_of_eq (by ring)
    rw [← Finset.sum_mul]
    linarith only [mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ x)]

lemma errorFromAverage {w : ℝ → ℝ} (formula : ∀ x : ℝ, 900000000000000000 ≤ x →
    ∃ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1) ∧
    x - (∫ t in (0:ℝ)..1, w t * (psi (x * exp (0.0000000000154*t)) +
        psi (x * exp (-(0.0000000000154*t))))) ≤
      10 + ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * x^z.re / |z.im| *
        (if |z.im| ≤ 3000000000000 then 1.01 else 0.000000000000000002 * 3000000000000 / |z.im|))
    (low : ∀ S : Finset ℂ,
    (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 3000000000000) →
    (∀ z ∈ S, z.re = 1/2 ∧ 1 ≤ |z.im|) ∧
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im|) ≤ 200) (count : ∀ (N : ℕ), 8 ≤ (N:ℝ) → ∀ S : Finset ℂ,
    (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (N:ℝ) ≤ |z.im| ∧ |z.im| < 2*(N:ℝ)) →
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ 800 * N * log N)
    {x : ℝ} (hx : 900000000000000000 ≤ x) :
    x - (∫ t in (0:ℝ)..1, w t * (psi (x * exp (0.0000000000154*t)) +
        psi (x * exp (-(0.0000000000154*t))))) ≤ 10 + 202*√x + 0.000000000000096*x := by
  obtain ⟨S,hs,e⟩ := formula x hx
  have m := spectralSum count low (by linarith : 1 ≤ x) S hs
  exact e.trans ((add_le_add (le_refl 10) m).trans_eq (by ring))

theorem criterion (grid : ∀ k j : ℕ, 21 ≤ k → k ≤ 36 → 8388608 ≤ j → j < 16777216 →
    let y := ((2^k*j : ℕ) : ℝ)
    31000000000000 ≤ y → y ≤ 1000000000000000000 → y - psi y ≤ 0.94*√y)
    (smooth : ∃ w : ℝ → ℝ, (Continuous w ∧ (∀ t ∈ Set.Icc (0:ℝ) 1,
    0 ≤ w t ∧ w t ≤ 2.75 * exp (-(22.5*t^2))) ∧ (∫ t in (0:ℝ)..1, w t) = 1/2) ∧
    ∀ x : ℝ, 900000000000000000 ≤ x →
    ∃ S : Finset ℂ, (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1) ∧
    x - (∫ t in (0:ℝ)..1, w t * (psi (x * exp (0.0000000000154*t)) +
        psi (x * exp (-(0.0000000000154*t))))) ≤
      10 + ∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) * x^z.re / |z.im| *
        (if |z.im| ≤ 3000000000000 then 1.01 else 0.000000000000000002 * 3000000000000 / |z.im|))
    (low : ∀ S : Finset ℂ,
    (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 3000000000000) →
    (∀ z ∈ S, z.re = 1/2 ∧ 1 ≤ |z.im|) ∧
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ) / |z.im|) ≤ 200)
    (bt : ∀ x h : ℝ, 0 < x → 100 ≤ log x → 0.00000000000001*x ≤ h → h ≤ x →
    ((((Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter Nat.Prime).card : ℝ) * log h) ≤ 2*h)
    (count : ∀ (N : ℕ), 8 ≤ (N:ℝ) → ∀ S : Finset ℂ,
    (∀ z ∈ S, 0 < z.re ∧ z.re < 1 ∧ (N:ℝ) ≤ |z.im| ∧ |z.im| < 2*(N:ℝ)) →
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ 800 * N * log N) :
    ∀ n : ℕ, 32000000000000 < n → log n ≤ 16384 →
    (n : ℝ) - psi n ≤
      (if log n ≤ 50 then 0.00000030 else if log n ≤ 100 then 0.00000009
       else 0.000000000003) * n := by
  intro n lo _
  have p : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have s : 1000000000000000000000 < exp 50 := by
    have h := (epow 50).1
    norm_num at h
    linarith
  have b : 10000000000000000000000000000000000000000 < exp 100 := by
    rw [show (100:ℝ) = 50+50 by norm_num, Real.exp_add]
    nlinarith
  by_cases u : n < 1000000000000000000
  · have d : (n:ℝ) < 1000000000000000000 := by exact_mod_cast u
    rw [if_pos ((log_le_iff_le_exp p).mpr (by linarith : (n:ℝ) ≤ exp 50))]
    exact initial grid n lo u
  have m : 1000000000000000000 ≤ (n:ℝ) := by exact_mod_cast (le_of_not_gt u)
  obtain ⟨w,hw,formula⟩ := smooth
  by_cases h : log (n:ℝ) ≤ 100
  · let x : ℝ := 0.99999999998*n
    have hx : 900000000000000000 ≤ x := by unfold x; linarith
    have d := errorFromAverage formula low count hx
    have e := earlyBound hw (by linarith : 0 < x)
      (by unfold x; linarith : x * (1 + 0.00000000001541) ≤ (n:ℝ))
    have a : (n:ℝ) - psi n ≤ 0.000000000021*n + 202*√(n:ℝ) := by
      have q := sqrt_le_sqrt (show x ≤ (n:ℝ) by unfold x; linarith)
      have v : x = 0.99999999998*n := rfl
      linarith only [d,e,q,v,m]
    rw [if_pos h]
    split_ifs with hn
    · have t : √(n:ℝ) ≤ 0.000000001*n := by
        exact sqrt_le_iff.mpr ⟨by positivity,
          by nlinarith [mul_le_mul_of_nonneg_right m p.le]⟩
      linarith
    have t : 1000000000000000000000 ≤ (n:ℝ) :=
      s.le.trans ((Real.exp_le_exp.mpr (le_of_not_ge hn)).trans_eq (exp_log p))
    have z : √(n:ℝ) ≤ 0.00000000004*n := by
      exact sqrt_le_iff.mpr ⟨by positivity,
        by nlinarith [mul_le_mul_of_nonneg_right t p.le]⟩
    linarith
  rw [if_neg (by linarith : ¬ log (n:ℝ) ≤ 50),if_neg h]
  have e := errorFromAverage formula low count (by linarith : 900000000000000000 ≤ (n:ℝ))
  have d := averageBound hw bt p (le_of_not_ge h)
  have l : 10000000000000000000000000000000000000000 ≤ (n:ℝ) :=
    b.le.trans ((Real.exp_le_exp.mpr (le_of_not_ge h)).trans_eq (exp_log p))
  have t : √(n:ℝ) ≤ 0.00000000000000000001*n := by
    exact sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith [mul_le_mul_of_nonneg_right l p.le]⟩
  linarith only [e,d,l,t]
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  exact fun a b c d => criterion a b c d fullStrip

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
