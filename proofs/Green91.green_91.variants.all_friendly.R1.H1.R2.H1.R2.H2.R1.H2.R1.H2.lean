import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R2_H2_R1_H2_R1
import Mathlib

open Filter MeasureTheory Set
open scoped Topology

namespace Green91H2

noncomputable section

/- Section 1: Core Definitions and Basic Properties of `normalTail` -/

private def phi (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi)

private def normalTail (x : ℝ) : ℝ :=
  (∫ u in Set.Ioi x, Real.exp (-(u ^ 2) / 2)) / Real.sqrt (2 * Real.pi)

private def gaussianPair (β a : ℝ) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ),
    (2 * Real.exp (-(z ^ 2) / 2) / Real.sqrt (2 * Real.pi)) *
      normalTail ((Real.sqrt 2 * (1 / 100 + a) + Real.sqrt (1 - β) * z) / Real.sqrt β)

private def rate (β a b : ℝ) : ℝ :=
  -2 * Real.log 2 - 2 * β * Real.log β - 2 * (1 - β) * Real.log (1 - β)
    - 2 * a ^ 2 - 2 * b ^ 2 + 2 * β * Real.log (gaussianPair β a)
    + 2 * (1 - β) * Real.log (gaussianPair (1 - β) b)

private def K (s t : ℝ) : ℝ :=
  ∫ w in Set.Ioi t, (2 * phi w) * normalTail (s * w)

private lemma sqrt_two_pi_pos : 0 < Real.sqrt (2 * Real.pi) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma phi_pos (x : ℝ) : 0 < phi x :=
  div_pos (Real.exp_pos _) sqrt_two_pi_pos

private lemma phi_neg (x : ℝ) : phi (-x) = phi x := by
  simp [phi]

private lemma continuous_phi : Continuous phi := by
  unfold phi
  fun_prop

private lemma integrable_exp_neg_sq_div_two :
    Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) volume := by
  have h := integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
  refine h.congr (ae_of_all _ fun u => ?_)
  dsimp only
  congr 1; ring

private lemma integrable_phi : Integrable phi volume :=
  integrable_exp_neg_sq_div_two.div_const _

private lemma integrable_abs_mul_exp :
    Integrable (fun w : ℝ => |w| * Real.exp (-(w ^ 2) / 2)) volume := by
  have hdom : Integrable (fun w : ℝ => Real.exp (-(1 / 4 : ℝ) * w ^ 2)) volume :=
    integrable_exp_neg_mul_sq (b := (1 / 4 : ℝ)) (by norm_num)
  refine hdom.mono'
    (by fun_prop : Continuous fun w : ℝ => |w| * Real.exp (-(w ^ 2) / 2)).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg w) (Real.exp_pos _).le)]
  have h1 : |w| ≤ Real.exp (w ^ 2 / 4) := by
    have hsq : 0 ≤ (|w| - 2) ^ 2 := sq_nonneg _
    have h2 : |w| ≤ 1 + w ^ 2 / 4 := by
      have : |w| ^ 2 = w ^ 2 := sq_abs w
      nlinarith
    exact h2.trans (by linarith [Real.add_one_le_exp (w ^ 2 / 4)])
  calc |w| * Real.exp (-(w ^ 2) / 2)
      ≤ Real.exp (w ^ 2 / 4) * Real.exp (-(w ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-(1 / 4 : ℝ) * w ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring

private lemma normalTail_eq_integral_phi (x : ℝ) :
    normalTail x = ∫ u in Set.Ioi x, phi u := by
  unfold normalTail phi
  rw [integral_div]

private lemma integral_phi_univ : ∫ u : ℝ, phi u = 1 := by
  unfold phi
  rw [integral_div]
  have h := integral_gaussian (1 / 2 : ℝ)
  have hEq : (∫ u : ℝ, Real.exp (-(u ^ 2) / 2)) = Real.sqrt (2 * Real.pi) := by
    calc ∫ u : ℝ, Real.exp (-(u ^ 2) / 2)
        = ∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
            congr 1; ext u; congr 1; ring
      _ = Real.sqrt (Real.pi / (1 / 2 : ℝ)) := h
      _ = Real.sqrt (2 * Real.pi) := by congr 1; ring
  rw [hEq, div_self sqrt_two_pi_pos.ne']

private lemma normalTail_zero : normalTail 0 = 1 / 2 := by
  unfold normalTail
  have h := integral_gaussian_Ioi (1 / 2 : ℝ)
  have hEq : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2) / 2)) = Real.sqrt (2 * Real.pi) / 2 := by
    calc ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(u ^ 2) / 2)
        = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
            congr 1; ext u; congr 1; ring
      _ = Real.sqrt (Real.pi / (1 / 2 : ℝ)) / 2 := h
      _ = Real.sqrt (2 * Real.pi) / 2 := by congr 1; congr 1; ring
  have hne : Real.sqrt (2 * Real.pi) ≠ 0 := sqrt_two_pi_pos.ne'
  rw [hEq]
  field_simp

private lemma normalTail_pos (x : ℝ) : 0 < normalTail x := by
  rw [normalTail_eq_integral_phi]
  have hsub : Set.Ioc x (x + 1) ⊆ Set.Ioi x := fun u hu => hu.1
  have hmono : (∫ u in Set.Ioc x (x + 1), phi u) ≤ ∫ u in Set.Ioi x, phi u :=
    setIntegral_mono_set integrable_phi.integrableOn
      (ae_of_all _ fun u => (phi_pos u).le) hsub.eventuallyLE
  have hpos : 0 < ∫ u in Set.Ioc x (x + 1), phi u := by
    let c := Real.exp (-((|x| + 1) ^ 2) / 2) / Real.sqrt (2 * Real.pi)
    have hc : 0 < c := div_pos (Real.exp_pos _) sqrt_two_pi_pos
    have hle : (∫ _ in Set.Ioc x (x + 1), c) ≤ ∫ u in Set.Ioc x (x + 1), phi u := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) integrable_phi.integrableOn
        measurableSet_Ioc fun u hu => ?_
      dsimp [c, phi]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) sqrt_two_pi_pos.le
      have habs : |u| ≤ |x| + 1 := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le x, le_abs_self x, hu.1, hu.2]
      have hsq : u ^ 2 ≤ (|x| + 1) ^ 2 := by
        rw [← sq_abs u]
        exact pow_le_pow_left₀ (abs_nonneg u) habs 2
      linarith
    have hconst : (∫ _ in Set.Ioc x (x + 1), c) = c := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ x + 1 - x)]
      ring
    linarith
  linarith

private lemma normalTail_le_one (x : ℝ) : normalTail x ≤ 1 := by
  rw [normalTail_eq_integral_phi, ← integral_phi_univ]
  exact setIntegral_le_integral integrable_phi (ae_of_all _ fun u => (phi_pos u).le)

private lemma normalTail_antitone : Antitone normalTail := by
  intro x y hxy
  rw [normalTail_eq_integral_phi, normalTail_eq_integral_phi]
  exact setIntegral_mono_set integrable_phi.integrableOn
    (ae_of_all _ fun u => (phi_pos u).le) (Set.Ioi_subset_Ioi hxy).eventuallyLE

private lemma normalTail_eq_half_sub_intervalIntegral (x : ℝ) :
    normalTail x = 1 / 2 - ∫ u in (0 : ℝ)..x, phi u := by
  rw [← normalTail_zero, normalTail_eq_integral_phi, normalTail_eq_integral_phi]
  by_cases hx : 0 ≤ x
  · rw [intervalIntegral.integral_of_le hx]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 x ∪ Set.Ioi x := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; by_cases hux : u ≤ x
        · exact Or.inl ⟨hu, hux⟩
        · exact Or.inr (lt_of_not_ge hux)
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioi x) :=
      Set.disjoint_left.mpr fun u hu1 hu2 => not_lt_of_ge hu1.2 hu2
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
      integrable_phi.integrableOn integrable_phi.integrableOn]
    ring
  · push Not at hx
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx.le]
    have hsplit : Set.Ioi x = Set.Ioc x 0 ∪ Set.Ioi (0 : ℝ) := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; by_cases hu0 : u ≤ 0
        · exact Or.inl ⟨hu, hu0⟩
        · exact Or.inr (lt_of_not_ge hu0)
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · linarith
    have hdisj : Disjoint (Set.Ioc x 0) (Set.Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun u hu1 hu2 => not_lt_of_ge hu1.2 hu2
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
      integrable_phi.integrableOn integrable_phi.integrableOn]
    ring

private lemma normalTail_neg_eq (c : ℝ) :
    normalTail (-c) = 1 / 2 + (∫ u in (0 : ℝ)..c, Real.exp (-(u ^ 2) / 2)) / Real.sqrt (2 * Real.pi) := by
  rw [normalTail_eq_half_sub_intervalIntegral]
  have hsym : (∫ u in (0 : ℝ)..(-c), phi u) = -(∫ u in (0 : ℝ)..c, phi u) := by
    have h := intervalIntegral.integral_comp_neg phi (a := (0 : ℝ)) (b := -c)
    simp only [neg_zero, neg_neg] at h
    have hcongr : (∫ x in (0 : ℝ)..(-c), phi (-x)) = ∫ x in (0 : ℝ)..(-c), phi x :=
      intervalIntegral.integral_congr fun u _ => phi_neg u
    rw [hcongr] at h
    rw [h, intervalIntegral.integral_symm]
  rw [hsym, sub_neg_eq_add]
  unfold phi
  rw [intervalIntegral.integral_div]

private lemma hasDerivAt_normalTail (x : ℝ) : HasDerivAt normalTail (-phi x) x := by
  have h1 : HasDerivAt (fun y => 1 / 2 - ∫ u in (0 : ℝ)..y, phi u) (0 - phi x) x :=
    (hasDerivAt_const x (1 / 2 : ℝ)).fun_sub
      (intervalIntegral.integral_hasDerivAt_right
        (continuous_phi.intervalIntegrable 0 x)
        (continuous_phi.stronglyMeasurableAtFilter volume (𝓝 x))
        continuous_phi.continuousAt)
  rw [zero_sub] at h1
  exact h1.congr_of_eventuallyEq (Eventually.of_forall normalTail_eq_half_sub_intervalIntegral)

private lemma continuous_normalTail : Continuous normalTail :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_normalTail x).continuousAt

private lemma tendsto_normalTail_atTop : Tendsto normalTail atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) integrable_phi.integrableOn tendsto_id
  have h0 : (∫ u in Set.Ioi (0 : ℝ), phi u) = 1 / 2 := by
    rw [← normalTail_eq_integral_phi, normalTail_zero]
  rw [h0] at h
  have hsub := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h
  simp only [sub_self] at hsub
  exact hsub.congr fun x => (normalTail_eq_half_sub_intervalIntegral x).symm

/- Log-concavity of `normalTail` via Mills ratio -/

private lemma integral_Ioi_shift (f : ℝ → ℝ) (a : ℝ) :
    (∫ x in Set.Ioi a, f x) = ∫ u in Set.Ioi (0 : ℝ), f (a + u) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  rw [← integral_add_left_eq_self (fun x => (Set.Ioi a).indicator f x) a]
  congr 1; ext u
  by_cases hu : 0 < u
  · have ha : a < a + u := by linarith
    simp [Set.indicator_of_mem, hu, ha]
  · have ha : ¬ a < a + u := by linarith
    simp [Set.indicator_of_notMem, hu, ha]

private def mills (x : ℝ) : ℝ := normalTail x / phi x

private lemma mills_eq_integral (x : ℝ) :
    mills x = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-x * u - u ^ 2 / 2) := by
  unfold mills normalTail phi
  rw [div_div_div_cancel_right₀ sqrt_two_pi_pos.ne']
  rw [integral_Ioi_shift, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [← Real.exp_sub]
  congr 1; ring

private lemma integrableOn_exp_neg_shift (x : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (-x * u - u ^ 2 / 2)) (Set.Ioi 0) volume := by
  have hEq : (fun u : ℝ => Real.exp (-x * u - u ^ 2 / 2)) =
      fun u => Real.exp (x ^ 2 / 2) * Real.exp (-((u + x) ^ 2) / 2) := by
    ext u; rw [← Real.exp_add]; congr 1; ring
  rw [hEq]
  have h1 : Integrable (fun u : ℝ => Real.exp (-((u + x) ^ 2) / 2)) volume :=
    integrable_exp_neg_sq_div_two.comp_add_right x
  exact (h1.const_mul _).integrableOn

private lemma mills_antitone : Antitone mills := by
  intro x y hxy
  rw [mills_eq_integral, mills_eq_integral]
  refine setIntegral_mono_on (integrableOn_exp_neg_shift y) (integrableOn_exp_neg_shift x)
    measurableSet_Ioi fun u hu => ?_
  refine Real.exp_le_exp.mpr ?_
  have hu0 : 0 < u := hu
  nlinarith

private lemma normalTail_ratio_antitone {δ : ℝ} (hδ : 0 ≤ δ) :
    Antitone (fun x => normalTail (x + δ) / normalTail x) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y => normalTail (y + δ) / normalTail y)
      ((-phi (x + δ) * normalTail x - normalTail (x + δ) * (-phi x)) / normalTail x ^ 2) x := by
    intro x
    have hd1 : HasDerivAt (fun y => normalTail (y + δ)) (-phi (x + δ)) x := by
      have h := (hasDerivAt_normalTail (x + δ)).comp x ((hasDerivAt_id' x).add_const δ)
      refine h.congr_deriv ?_; ring
    exact hd1.fun_div (hasDerivAt_normalTail x) (normalTail_pos x).ne'
  refine antitone_of_deriv_nonpos (fun x => (hderiv x).differentiableAt) (fun x => ?_)
  rw [(hderiv x).deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hm : mills (x + δ) ≤ mills x := mills_antitone (by linarith)
  unfold mills at hm
  have hp1 : 0 < phi (x + δ) := phi_pos _
  have hp2 : 0 < phi x := phi_pos _
  have hmul := (div_le_div_iff₀ hp1 hp2).mp hm
  linarith

private lemma normalTail_log_tangent (x₀ x : ℝ) :
    Real.log (normalTail x) ≤ Real.log (normalTail x₀) - (phi x₀ / normalTail x₀) * (x - x₀) := by
  let ν := phi x₀ / normalTail x₀
  let h := fun y => normalTail y * Real.exp (ν * y)
  have hderiv : ∀ y, HasDerivAt h
      (Real.exp (ν * y) * phi y * (ν * mills y - 1)) y := by
    intro y
    have hexp : HasDerivAt (fun z => Real.exp (ν * z)) (Real.exp (ν * y) * ν) y := by
      have h1 := (Real.hasDerivAt_exp (ν * y)).comp y ((hasDerivAt_id' y).const_mul ν)
      refine h1.congr_deriv ?_; ring
    have h1 := (hasDerivAt_normalTail y).fun_mul hexp
    refine h1.congr_deriv ?_
    unfold mills
    have hpy : phi y ≠ 0 := (phi_pos y).ne'
    field_simp
    ring
  have hle : h x ≤ h x₀ := by
    rcases le_total x x₀ with hxx₀ | hx₀x
    · have hmono : MonotoneOn h (Set.Iic x₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Iic x₀)
          (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
          (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt)
          (fun y hy => ?_)
        rw [interior_Iic] at hy
        rw [(hderiv y).deriv]
        have hm : mills x₀ ≤ mills y := mills_antitone (le_of_lt hy)
        have hνm : 1 ≤ ν * mills y := by
          have h1 : ν * mills x₀ = 1 := by
            dsimp [ν, mills]
            have hp : phi x₀ ≠ 0 := (phi_pos x₀).ne'
            have hn : normalTail x₀ ≠ 0 := (normalTail_pos x₀).ne'
            field_simp
          have hν0 : 0 ≤ ν := div_nonneg (phi_pos x₀).le (normalTail_pos x₀).le
          nlinarith
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (phi_pos y).le) (by linarith)
      exact hmono hxx₀ (Set.mem_Iic.mpr le_rfl) hxx₀
    · have hanti : AntitoneOn h (Set.Ici x₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici x₀)
          (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
          (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt)
          (fun y hy => ?_)
        rw [interior_Ici] at hy
        rw [(hderiv y).deriv]
        have hm : mills y ≤ mills x₀ := mills_antitone (le_of_lt hy)
        have hνm : ν * mills y ≤ 1 := by
          have h1 : ν * mills x₀ = 1 := by
            dsimp [ν, mills]
            have hp : phi x₀ ≠ 0 := (phi_pos x₀).ne'
            have hn : normalTail x₀ ≠ 0 := (normalTail_pos x₀).ne'
            field_simp
          have hν0 : 0 ≤ ν := div_nonneg (phi_pos x₀).le (normalTail_pos x₀).le
          nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.exp_pos _).le (phi_pos y).le) (by linarith)
      exact hanti (Set.mem_Ici.mpr le_rfl) hx₀x hx₀x
  have hlog := Real.log_le_log (mul_pos (normalTail_pos x) (Real.exp_pos _)) hle
  rw [Real.log_mul (normalTail_pos x).ne' (Real.exp_pos _).ne',
      Real.log_mul (normalTail_pos x₀).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at hlog
  dsimp [ν] at hlog
  linarith

/- Section 2: Rotation Identity, Log-Concavity of `K`, and Exact `s`-Integral Formula -/

private lemma integrable_K_integrand (s : ℝ) :
    Integrable (fun w : ℝ => (2 * phi w) * normalTail (s * w)) volume := by
  refine (integrable_phi.const_mul 2).mono'
    ((continuous_const.mul continuous_phi).mul
      (continuous_normalTail.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (phi_pos w).le) (normalTail_pos _).le)]
  have hle : normalTail (s * w) ≤ 1 := normalTail_le_one _
  have hp : 0 ≤ 2 * phi w := mul_nonneg (by norm_num) (phi_pos w).le
  nlinarith

private lemma gaussianPair_eq_K {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (a : ℝ) :
    gaussianPair β a = K (Real.sqrt ((1 - β) / β)) (Real.sqrt 2 * (1 / 100 + a)) := by
  set t := Real.sqrt 2 * (1 / 100 + a)
  set c := Real.sqrt β
  set d := Real.sqrt (1 - β)
  set s := Real.sqrt ((1 - β) / β)
  have hc : 0 < c := Real.sqrt_pos.mpr hβ0
  have hd : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hcsq : c ^ 2 = β := Real.sq_sqrt hβ0.le
  have hdsq : d ^ 2 = 1 - β := Real.sq_sqrt (by linarith)
  have hcd : c ^ 2 + d ^ 2 = 1 := by linarith
  have hs_eq : s = d / c := by
    dsimp [s, c, d]
    rw [Real.sqrt_div (by linarith : 0 ≤ 1 - β)]
  let F : ℝ × ℝ → ℝ := fun p => Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2)
  have hF_eq : ∀ z u : ℝ, F (z, u) = Real.exp (-(z ^ 2) / 2) * Real.exp (-(u ^ 2) / 2) := by
    intro z u; dsimp [F]; rw [← Real.exp_add]; congr 1; ring
  have hF_int : Integrable F (volume.prod volume) := by
    have h1 := integrable_exp_neg_sq_div_two.mul_prod integrable_exp_neg_sq_div_two
    exact h1.congr (ae_of_all _ fun p => (hF_eq p.1 p.2).symm)
  let S : Set (ℝ × ℝ) := { p | 0 < p.1 ∧ (t + d * p.1) / c < p.2 }
  let T : Set (ℝ × ℝ) := { q | t < q.1 ∧ s * q.1 < q.2 }
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet { p : ℝ × ℝ | 0 < p.1 } :=
      measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet { p : ℝ × ℝ | (t + d * p.1) / c < p.2 } :=
      measurableSet_lt (by fun_prop) measurable_snd
    exact h1.inter h2
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet { q : ℝ × ℝ | t < q.1 } :=
      measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet { q : ℝ × ℝ | s * q.1 < q.2 } :=
      measurableSet_lt (by fun_prop) measurable_snd
    exact h1.inter h2
  have hconst : (2 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi)) = 1 / Real.pi := by
    have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := sqrt_two_pi_pos.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
    nlinarith
  have hLHS : gaussianPair β a = (1 / Real.pi) * ∫ p : ℝ × ℝ, S.indicator F p := by
    rw [Measure.volume_eq_prod ℝ ℝ, MeasureTheory.integral_prod _ (hF_int.indicator hS_meas)]
    unfold gaussianPair normalTail
    rw [← MeasureTheory.integral_const_mul]
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; ext z
    by_cases hz : z ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hz]
      have hz' : 0 < z := hz
      have hinner : (∫ u : ℝ, S.indicator F (z, u)) =
          Real.exp (-(z ^ 2) / 2) * ∫ u in Set.Ioi ((t + d * z) / c), Real.exp (-(u ^ 2) / 2) := by
        rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
        congr 1; ext u
        by_cases hu : (t + d * z) / c < u
        · have hmem : (z, u) ∈ S := ⟨hz', hu⟩
          simp [Set.indicator_of_mem, hmem, hu, hF_eq]
        · have hmem : (z, u) ∉ S := fun h => hu h.2
          simp [Set.indicator_of_notMem, hmem, hu]
      rw [hinner]
      dsimp [t, c, d]
      calc (2 * Real.exp (-(z ^ 2) / 2) / Real.sqrt (2 * Real.pi)) *
              ((∫ u in Set.Ioi ((Real.sqrt 2 * (1 / 100 + a) + Real.sqrt (1 - β) * z) / Real.sqrt β),
                Real.exp (-(u ^ 2) / 2)) / Real.sqrt (2 * Real.pi))
          = ((2 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi))) *
              (Real.exp (-(z ^ 2) / 2) *
                ∫ u in Set.Ioi ((Real.sqrt 2 * (1 / 100 + a) + Real.sqrt (1 - β) * z) / Real.sqrt β),
                  Real.exp (-(u ^ 2) / 2)) := by ring
        _ = 1 / Real.pi * (Real.exp (-(z ^ 2) / 2) *
              ∫ u in Set.Ioi ((Real.sqrt 2 * (1 / 100 + a) + Real.sqrt (1 - β) * z) / Real.sqrt β),
                Real.exp (-(u ^ 2) / 2)) := by rw [hconst]
    · rw [Set.indicator_of_notMem hz]
      have hz' : ¬ 0 < z := hz
      have hzero : (fun u : ℝ => S.indicator F (z, u)) = fun _ => 0 := by
        ext u; exact Set.indicator_of_notMem (fun h => hz' h.1) _
      rw [hzero, integral_zero, mul_zero]
  have hRHS : K s t = (1 / Real.pi) * ∫ q : ℝ × ℝ, T.indicator F q := by
    rw [Measure.volume_eq_prod ℝ ℝ, MeasureTheory.integral_prod _ (hF_int.indicator hT_meas)]
    unfold K phi normalTail
    rw [← MeasureTheory.integral_const_mul]
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; ext w
    by_cases hw : w ∈ Set.Ioi t
    · rw [Set.indicator_of_mem hw]
      have hw' : t < w := hw
      have hinner : (∫ v : ℝ, T.indicator F (w, v)) =
          Real.exp (-(w ^ 2) / 2) * ∫ v in Set.Ioi (s * w), Real.exp (-(v ^ 2) / 2) := by
        rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]
        congr 1; ext v
        by_cases hv : s * w < v
        · have hmem : (w, v) ∈ T := ⟨hw', hv⟩
          simp [Set.indicator_of_mem, hmem, hv, hF_eq]
        · have hmem : (w, v) ∉ T := fun h => hv h.2
          simp [Set.indicator_of_notMem, hmem, hv]
      rw [hinner]
      calc 2 * (Real.exp (-(w ^ 2) / 2) / Real.sqrt (2 * Real.pi)) *
              ((∫ v in Set.Ioi (s * w), Real.exp (-(v ^ 2) / 2)) / Real.sqrt (2 * Real.pi))
          = ((2 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt (2 * Real.pi))) *
              (Real.exp (-(w ^ 2) / 2) * ∫ v in Set.Ioi (s * w), Real.exp (-(v ^ 2) / 2)) := by ring
        _ = 1 / Real.pi * (Real.exp (-(w ^ 2) / 2) *
              ∫ v in Set.Ioi (s * w), Real.exp (-(v ^ 2) / 2)) := by rw [hconst]
    · rw [Set.indicator_of_notMem hw]
      have hw' : ¬ t < w := hw
      have hzero : (fun v : ℝ => T.indicator F (w, v)) = fun _ => 0 := by
        ext v; exact Set.indicator_of_notMem (fun h => hw' h.1) _
      rw [hzero, integral_zero, mul_zero]
  rw [hLHS, hRHS]
  congr 1
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (c * p.2 - d * p.1, d * p.2 + c * p.1)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun r p => by ext <;> simp <;> ring
      invFun := fun q => (c * q.2 - d * q.1, c * q.1 + d * q.2)
      left_inv := fun p => by
        ext <;> dsimp
        · calc c * (d * p.2 + c * p.1) - d * (c * p.2 - d * p.1)
              = (c ^ 2 + d ^ 2) * p.1 := by ring
            _ = p.1 := by rw [hcd, one_mul]
        · calc c * (c * p.2 - d * p.1) + d * (d * p.2 + c * p.1)
              = (c ^ 2 + d ^ 2) * p.2 := by ring
            _ = p.2 := by rw [hcd, one_mul]
      right_inv := fun q => by
        ext <;> dsimp
        · calc c * (c * q.1 + d * q.2) - d * (c * q.2 - d * q.1)
              = (c ^ 2 + d ^ 2) * q.1 := by ring
            _ = q.1 := by rw [hcd, one_mul]
        · calc d * (c * q.1 + d * q.2) + c * (c * q.2 - d * q.1)
              = (c ^ 2 + d ^ 2) * q.2 := by ring
            _ = q.2 := by rw [hcd, one_mul] }
  have hdet : |LinearMap.det (e.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| = 1 := by
    let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
      Module.Basis.ofEquivFun
        { toFun := fun p => ![p.1, p.2]
          map_add' := fun p q => by ext i; fin_cases i <;> rfl
          map_smul' := fun r p => by ext i; fin_cases i <;> rfl
          invFun := fun f => (f 0, f 1)
          left_inv := fun p => rfl
          right_inv := fun f => by ext i; fin_cases i <;> rfl }
    have hb0 : b 0 = (1, 0) := by
      apply b.repr.injective
      ext i; fin_cases i
      · simp [b]; rfl
      · simp [b]; rfl
    have hb1 : b 1 = (0, 1) := by
      apply b.repr.injective
      ext i; fin_cases i
      · simp [b]; rfl
      · simp [b]; rfl
    have hdetVal : LinearMap.det (e.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = -1 := by
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      simp only [LinearMap.toMatrix_apply, hb0, hb1]
      have h00 : b.repr (e.symm (1, 0)) 0 = -d := by
        change (c * 0 - d * 1) = -d; ring
      have h10 : b.repr (e.symm (1, 0)) 1 = c := by
        change (c * 1 + d * 0) = c; ring
      have h01 : b.repr (e.symm (0, 1)) 0 = c := by
        change (c * 1 - d * 0) = c; ring
      have h11 : b.repr (e.symm (0, 1)) 1 = d := by
        change (c * 0 + d * 1) = d; ring
      change b.repr (e.symm (1, 0)) 0 * b.repr (e.symm (0, 1)) 1 -
          b.repr (e.symm (0, 1)) 0 * b.repr (e.symm (1, 0)) 1 = -1
      rw [h00, h10, h01, h11]
      linarith
    rw [hdetVal]; norm_num
  have hmeas : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have hmp : MeasurePreserving e volume volume := by
    refine ⟨hmeas, ?_⟩
    ext A hA
    rw [Measure.map_apply hmeas hA]
    rw [Measure.addHaar_preimage_linearEquiv volume e A, hdet, ENNReal.ofReal_one, one_mul]
  have hme : MeasurableEmbedding e :=
    e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← hmp.integral_comp hme (T.indicator F)]
  congr 1; ext p
  have hF_pres : F (e p) = F p := by
    dsimp [F, e]
    congr 1
    have hnorm : (c * p.2 - d * p.1) ^ 2 + (d * p.2 + c * p.1) ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      calc (c * p.2 - d * p.1) ^ 2 + (d * p.2 + c * p.1) ^ 2
          = (c ^ 2 + d ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
        _ = p.1 ^ 2 + p.2 ^ 2 := by rw [hcd, one_mul]
    rw [hnorm]
  have hmem_iff : p ∈ S ↔ e p ∈ T := by
    dsimp [S, T, e]
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : t + d * p.1 < p.2 * c := (div_lt_iff₀ hc).mp h2
      refine ⟨by linarith, ?_⟩
      rw [hs_eq, div_mul_eq_mul_div, div_lt_iff₀ hc]
      have hstep : d * (c * p.2 - d * p.1) < c * (d * p.2 + c * p.1) := by
        have : c * (d * p.2 + c * p.1) - d * (c * p.2 - d * p.1) = (c ^ 2 + d ^ 2) * p.1 := by ring
        rw [hcd, one_mul] at this
        linarith
      linarith
    · rintro ⟨h1, h2⟩
      rw [hs_eq, div_mul_eq_mul_div, div_lt_iff₀ hc] at h2
      have hp1 : 0 < p.1 := by
        have : c * (d * p.2 + c * p.1) - d * (c * p.2 - d * p.1) = (c ^ 2 + d ^ 2) * p.1 := by ring
        rw [hcd, one_mul] at this
        linarith
      refine ⟨hp1, (div_lt_iff₀ hc).mpr (by linarith)⟩
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hmem_iff.mp hp), hF_pres]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hmem_iff.mpr hp)]

private lemma K_pos (s t : ℝ) : 0 < K s t := by
  unfold K
  have hsub : Set.Ioc t (t + 1) ⊆ Set.Ioi t := fun w hw => hw.1
  have hmono : (∫ w in Set.Ioc t (t + 1), (2 * phi w) * normalTail (s * w)) ≤
      ∫ w in Set.Ioi t, (2 * phi w) * normalTail (s * w) :=
    setIntegral_mono_set (integrable_K_integrand s).integrableOn
      (ae_of_all _ fun w => mul_nonneg (mul_nonneg (by norm_num) (phi_pos w).le) (normalTail_pos _).le)
      hsub.eventuallyLE
  have hpos : 0 < ∫ w in Set.Ioc t (t + 1), (2 * phi w) * normalTail (s * w) := by
    let B := |s| * (|t| + 1)
    let c := 2 * (Real.exp (-((|t| + 1) ^ 2) / 2) / Real.sqrt (2 * Real.pi)) * normalTail B
    have hc : 0 < c := by
      dsimp [c]
      exact mul_pos (mul_pos (by norm_num) (div_pos (Real.exp_pos _) sqrt_two_pi_pos)) (normalTail_pos _)
    have hle : (∫ _ in Set.Ioc t (t + 1), c) ≤
        ∫ w in Set.Ioc t (t + 1), (2 * phi w) * normalTail (s * w) := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (integrable_K_integrand s).integrableOn measurableSet_Ioc fun w hw => ?_
      have habs : |w| ≤ |t| + 1 := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le t, le_abs_self t, hw.1, hw.2]
      have hphi_le : Real.exp (-((|t| + 1) ^ 2) / 2) / Real.sqrt (2 * Real.pi) ≤ phi w := by
        unfold phi
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) sqrt_two_pi_pos.le
        have : w ^ 2 ≤ (|t| + 1) ^ 2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg w) habs 2
        linarith
      have hsw : s * w ≤ B := by
        calc s * w ≤ |s * w| := le_abs_self _
          _ = |s| * |w| := abs_mul s w
          _ ≤ |s| * (|t| + 1) := mul_le_mul_of_nonneg_left habs (abs_nonneg s)
      have hnt_le : normalTail B ≤ normalTail (s * w) := normalTail_antitone hsw
      dsimp [c]
      exact mul_le_mul (by linarith) hnt_le (normalTail_pos _).le (by linarith [phi_pos w])
    have hconst : (∫ _ in Set.Ioc t (t + 1), c) = c := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ t + 1 - t)]
      ring
    linarith
  linarith

private lemma gaussianPair_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (a : ℝ) :
    0 < gaussianPair β a := by
  rw [gaussianPair_eq_K hβ0 hβ1]
  exact K_pos _ _

private lemma K_zero (t : ℝ) : K 0 t = normalTail t := by
  unfold K
  rw [normalTail_eq_integral_phi]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
  rw [zero_mul, normalTail_zero]
  ring

private lemma K_one (t : ℝ) : K 1 t = (normalTail t) ^ 2 := by
  unfold K
  have hderiv : ∀ w ∈ Set.Ioi t,
      HasDerivAt (fun x => -((normalTail x) ^ 2)) ((2 * phi w) * normalTail (1 * w)) w := by
    intro w _
    have h1 := ((hasDerivAt_normalTail w).pow 2).fun_neg
    refine h1.congr_deriv ?_
    rw [one_mul]; ring
  have hcont : ContinuousWithinAt (fun x => -((normalTail x) ^ 2)) (Set.Ici t) t :=
    (continuous_normalTail.pow 2).neg.continuousAt.continuousWithinAt
  have htend : Tendsto (fun x => -((normalTail x) ^ 2)) atTop (𝓝 0) := by
    have h := (tendsto_normalTail_atTop.pow 2).neg
    simpa using h
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrable_K_integrand 1).integrableOn htend
  linarith

private lemma K_eq_sub_intervalIntegral (s t : ℝ) :
    K s t = K s 0 - ∫ w in (0 : ℝ)..t, (2 * phi w) * normalTail (s * w) := by
  unfold K
  have hint := integrable_K_integrand s
  by_cases ht : 0 ≤ t
  · rw [intervalIntegral.integral_of_le ht]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; by_cases hut : u ≤ t
        · exact Or.inl ⟨hu, hut⟩
        · exact Or.inr (lt_of_not_ge hut)
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) t) (Set.Ioi t) :=
      Set.disjoint_left.mpr fun u hu1 hu2 => not_lt_of_ge hu1.2 hu2
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
    ring
  · push Not at ht
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht.le]
    have hsplit : Set.Ioi t = Set.Ioc t 0 ∪ Set.Ioi (0 : ℝ) := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; by_cases hu0 : u ≤ 0
        · exact Or.inl ⟨hu, hu0⟩
        · exact Or.inr (lt_of_not_ge hu0)
      · rintro (⟨h1, _⟩ | h2)
        · exact h1
        · linarith
    have hdisj : Disjoint (Set.Ioc t 0) (Set.Ioi (0 : ℝ)) :=
      Set.disjoint_left.mpr fun u hu1 hu2 => not_lt_of_ge hu1.2 hu2
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
    ring

private lemma hasDerivAt_K_t (s t : ℝ) :
    HasDerivAt (fun x => K s x) (-((2 * phi t) * normalTail (s * t))) t := by
  have hcont : Continuous (fun w : ℝ => (2 * phi w) * normalTail (s * w)) :=
    (continuous_const.mul continuous_phi).mul
      (continuous_normalTail.comp (continuous_const.mul continuous_id))
  have h1 : HasDerivAt (fun x => K s 0 - ∫ w in (0 : ℝ)..x, (2 * phi w) * normalTail (s * w))
      (0 - (2 * phi t) * normalTail (s * t)) t :=
    (hasDerivAt_const t (K s 0)).fun_sub
      (intervalIntegral.integral_hasDerivAt_right
        (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
        hcont.continuousAt)
  rw [zero_sub] at h1
  exact h1.congr_of_eventuallyEq (Eventually.of_forall (K_eq_sub_intervalIntegral s))

/- Log-concavity of `K s ·` for `0 < s` -/

private lemma K_ratio_antitone {s : ℝ} (hs : 0 < s) :
    Antitone (fun t => K s t / ((2 * phi t) * normalTail (s * t))) := by
  have hEq : ∀ t : ℝ, K s t / ((2 * phi t) * normalTail (s * t)) =
      ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-t * u - u ^ 2 / 2) * (normalTail (s * t + s * u) / normalTail (s * t)) := by
    intro t
    unfold K
    rw [integral_Ioi_shift, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    unfold phi
    have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := sqrt_two_pi_pos.ne'
    have hnt : normalTail (s * t) ≠ 0 := (normalTail_pos _).ne'
    have hexp : Real.exp (-((t + u) ^ 2) / 2) / Real.exp (-(t ^ 2) / 2) =
        Real.exp (-t * u - u ^ 2 / 2) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [mul_add s t u]
    calc 2 * (Real.exp (-((t + u) ^ 2) / 2) / Real.sqrt (2 * Real.pi)) * normalTail (s * t + s * u) /
          (2 * (Real.exp (-(t ^ 2) / 2) / Real.sqrt (2 * Real.pi)) * normalTail (s * t))
        = (Real.exp (-((t + u) ^ 2) / 2) / Real.exp (-(t ^ 2) / 2)) *
            (normalTail (s * t + s * u) / normalTail (s * t)) := by
          field_simp
      _ = Real.exp (-t * u - u ^ 2 / 2) * (normalTail (s * t + s * u) / normalTail (s * t)) := by
          rw [hexp]
  have hint : ∀ t : ℝ, IntegrableOn
      (fun u => Real.exp (-t * u - u ^ 2 / 2) * (normalTail (s * t + s * u) / normalTail (s * t)))
      (Set.Ioi 0) volume := by
    intro t
    have h1 := ((integrable_K_integrand s).comp_add_left t).div_const ((2 * phi t) * normalTail (s * t))
    refine h1.integrableOn.congr_fun (fun u _ => ?_) measurableSet_Ioi
    dsimp only
    unfold phi
    have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := sqrt_two_pi_pos.ne'
    have hnt : normalTail (s * t) ≠ 0 := (normalTail_pos _).ne'
    have hexp : Real.exp (-((t + u) ^ 2) / 2) / Real.exp (-(t ^ 2) / 2) =
        Real.exp (-t * u - u ^ 2 / 2) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [mul_add s t u]
    calc 2 * (Real.exp (-((t + u) ^ 2) / 2) / Real.sqrt (2 * Real.pi)) * normalTail (s * t + s * u) /
          (2 * (Real.exp (-(t ^ 2) / 2) / Real.sqrt (2 * Real.pi)) * normalTail (s * t))
        = (Real.exp (-((t + u) ^ 2) / 2) / Real.exp (-(t ^ 2) / 2)) *
            (normalTail (s * t + s * u) / normalTail (s * t)) := by
          field_simp
      _ = Real.exp (-t * u - u ^ 2 / 2) * (normalTail (s * t + s * u) / normalTail (s * t)) := by
          rw [hexp]
  intro t₁ t₂ ht
  dsimp only
  rw [hEq t₁, hEq t₂]
  refine setIntegral_mono_on (hint t₂) (hint t₁) measurableSet_Ioi fun u hu => ?_
  have hu0 : 0 < u := hu
  have h1 : Real.exp (-t₂ * u - u ^ 2 / 2) ≤ Real.exp (-t₁ * u - u ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : normalTail (s * t₂ + s * u) / normalTail (s * t₂) ≤
      normalTail (s * t₁ + s * u) / normalTail (s * t₁) :=
    normalTail_ratio_antitone (mul_nonneg hs.le hu0.le) (mul_le_mul_of_nonneg_left ht hs.le)
  exact mul_le_mul h1 h2
    (div_nonneg (normalTail_pos _).le (normalTail_pos _).le) (Real.exp_pos _).le

private lemma K_log_tangent {s : ℝ} (hs : 0 < s) (t₀ t : ℝ) :
    Real.log (K s t) ≤
      Real.log (K s t₀) - ((2 * phi t₀ * normalTail (s * t₀)) / K s t₀) * (t - t₀) := by
  let f := fun x => (2 * phi x) * normalTail (s * x)
  let M := fun x => K s x / f x
  let ν := f t₀ / K s t₀
  let h := fun x => K s x * Real.exp (ν * x)
  have hf_pos : ∀ x, 0 < f x := fun x => mul_pos (mul_pos (by norm_num) (phi_pos x)) (normalTail_pos _)
  have hν_nonneg : 0 ≤ ν := div_nonneg (hf_pos t₀).le (K_pos s t₀).le
  have hνM0 : ν * M t₀ = 1 := by
    dsimp [ν, M]
    have h1 : f t₀ ≠ 0 := (hf_pos t₀).ne'
    have h2 : K s t₀ ≠ 0 := (K_pos s t₀).ne'
    field_simp
  have hderiv : ∀ x, HasDerivAt h (Real.exp (ν * x) * f x * (ν * M x - 1)) x := by
    intro x
    have hexp : HasDerivAt (fun y => Real.exp (ν * y)) (Real.exp (ν * x) * ν) x := by
      have h1 := (Real.hasDerivAt_exp (ν * x)).comp x ((hasDerivAt_id' x).const_mul ν)
      refine h1.congr_deriv ?_; ring
    have h1 := (hasDerivAt_K_t s x).fun_mul hexp
    refine h1.congr_deriv ?_
    dsimp [M, f]
    have hp : phi x ≠ 0 := (phi_pos x).ne'
    have hnt : normalTail (s * x) ≠ 0 := (normalTail_pos _).ne'
    field_simp
    ring
  have hle : h t ≤ h t₀ := by
    rcases le_total t t₀ with htt₀ | ht₀t
    · have hmono : MonotoneOn h (Set.Iic t₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Iic t₀)
          (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        rw [interior_Iic] at hx
        rw [(hderiv x).deriv]
        have hm : M t₀ ≤ M x := K_ratio_antitone hs (le_of_lt hx)
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (hf_pos x).le) (by nlinarith)
      exact hmono htt₀ (Set.mem_Iic.mpr le_rfl) htt₀
    · have hanti : AntitoneOn h (Set.Ici t₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici t₀)
          (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        rw [interior_Ici] at hx
        rw [(hderiv x).deriv]
        have hm : M x ≤ M t₀ := K_ratio_antitone hs (le_of_lt hx)
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.exp_pos _).le (hf_pos x).le) (by nlinarith)
      exact hanti (Set.mem_Ici.mpr le_rfl) ht₀t ht₀t
  have hlog := Real.log_le_log (mul_pos (K_pos s t) (Real.exp_pos _)) hle
  rw [Real.log_mul (K_pos s t).ne' (Real.exp_pos _).ne',
      Real.log_mul (K_pos s t₀).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at hlog
  dsimp [ν, f] at hlog
  linarith

private lemma F_le_tangent_bound {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (a₀ a : ℝ) :
    -2 * a ^ 2 + 2 * β * Real.log (gaussianPair β a) ≤
      -2 * a₀ ^ 2 + 2 * β * Real.log (gaussianPair β a₀) +
        2 * (a₀ + (Real.exp (-((1 / 100 + a₀) ^ 2)) / Real.sqrt Real.pi) * β *
          normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + a₀))) /
            gaussianPair β a₀) ^ 2 := by
  set t₀ := Real.sqrt 2 * (1 / 100 + a₀)
  set s := Real.sqrt ((1 - β) / β)
  set L := (Real.exp (-((1 / 100 + a₀) ^ 2)) / Real.sqrt Real.pi) * β *
      normalTail (s * t₀) / gaussianPair β a₀
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos (by linarith) hβ0)
  have htan := K_log_tangent hs t₀ (Real.sqrt 2 * (1 / 100 + a))
  rw [← gaussianPair_eq_K hβ0 hβ1 a, ← gaussianPair_eq_K hβ0 hβ1 a₀] at htan
  have hphi_simp : Real.sqrt 2 * phi t₀ = Real.exp (-((1 / 100 + a₀) ^ 2)) / Real.sqrt Real.pi := by
    unfold phi
    have htsq : t₀ ^ 2 = 2 * (1 / 100 + a₀) ^ 2 := by
      dsimp [t₀]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [htsq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have harg : -(2 * (1 / 100 + a₀) ^ 2) / 2 = -((1 / 100 + a₀) ^ 2) := by ring
    rw [harg]
    field_simp
  have hslope : β * ((2 * phi t₀ * normalTail (s * t₀)) / gaussianPair β a₀) *
      (Real.sqrt 2 * (1 / 100 + a) - t₀) = 2 * L * (a - a₀) := by
    have hdiff : Real.sqrt 2 * (1 / 100 + a) - t₀ = Real.sqrt 2 * (a - a₀) := by
      dsimp [t₀]; ring
    rw [hdiff]
    dsimp [L]
    rw [← hphi_simp]
    ring
  have hmul : 2 * β * Real.log (gaussianPair β a) ≤
      2 * β * Real.log (gaussianPair β a₀) - 4 * L * (a - a₀) := by
    have h1 := mul_le_mul_of_nonneg_left htan (by linarith : 0 ≤ 2 * β)
    linarith [hslope]
  have hsq : 0 ≤ 2 * (a + L) ^ 2 := by positivity
  nlinarith

/- Exact `s`-derivative and `s`-integral representation of `K s t` -/

private lemma hasDerivAt_K_s (s t : ℝ) :
    HasDerivAt (fun v => K v t)
      (-(1 / (Real.pi * (1 + s ^ 2))) * Real.exp (-(1 + s ^ 2) * t ^ 2 / 2)) s := by
  let F : ℝ → ℝ → ℝ := fun v w => (2 * phi w) * normalTail (v * w)
  let F' : ℝ → ℝ → ℝ := fun v w => (2 * phi w) * (-phi (v * w) * w)
  let bound : ℝ → ℝ := fun w => (1 / Real.pi) * (|w| * Real.exp (-(w ^ 2) / 2))
  have hconst : 2 / Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi) = 1 / Real.pi := by
    have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := sqrt_two_pi_pos.ne'
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp; nlinarith
  have hF'_eq : ∀ v w, F' v w = -(1 / Real.pi) * (w * Real.exp (-(1 + v ^ 2) * w ^ 2 / 2)) := by
    intro v w
    dsimp [F', phi]
    calc 2 * (Real.exp (-(w ^ 2) / 2) / Real.sqrt (2 * Real.pi)) *
            (-(Real.exp (-((v * w) ^ 2) / 2) / Real.sqrt (2 * Real.pi)) * w)
        = -(2 / Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) *
            (w * (Real.exp (-(w ^ 2) / 2) * Real.exp (-((v * w) ^ 2) / 2))) := by ring
      _ = -(1 / Real.pi) * (w * Real.exp (-(1 + v ^ 2) * w ^ 2 / 2)) := by
          rw [hconst, ← Real.exp_add]; congr 2; congr 1; ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi t))
    (F := F) (F' := F') (bound := bound) (s := Set.univ) (x₀ := s)
    Filter.univ_mem
    (Eventually.of_forall fun v =>
      ((continuous_const.mul continuous_phi).mul
        (continuous_normalTail.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (integrable_K_integrand s).integrableOn
    (by
      have hc : Continuous (F' s) := by
        have : F' s = fun w => -(1 / Real.pi) * (w * Real.exp (-(1 + s ^ 2) * w ^ 2 / 2)) := by
          ext w; exact hF'_eq s w
        rw [this]; fun_prop
      exact hc.aestronglyMeasurable)
    (ae_of_all _ fun w v _ => by
      rw [hF'_eq v w, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi),
          abs_mul, abs_of_pos (Real.exp_pos _)]
      dsimp [bound]
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg w))
        (by positivity)
      have hvsq : 0 ≤ v ^ 2 * w ^ 2 := by positivity
      nlinarith)
    (integrable_abs_mul_exp.const_mul (1 / Real.pi)).integrableOn
    (ae_of_all _ fun w v _ => by
      dsimp [F, F']
      have h1 : HasDerivAt (fun x => x * w) w v := by
        simpa using (hasDerivAt_id' v).mul_const w
      exact ((hasDerivAt_normalTail (v * w)).comp v h1).const_mul (2 * phi w))
  have hderiv := hmain.2
  have hint_eval : (∫ w in Set.Ioi t, F' s w) =
      -(1 / (Real.pi * (1 + s ^ 2))) * Real.exp (-(1 + s ^ 2) * t ^ 2 / 2) := by
    let H : ℝ → ℝ := fun w => (1 / (Real.pi * (1 + s ^ 2))) * Real.exp (-(1 + s ^ 2) * w ^ 2 / 2)
    have hH_deriv : ∀ w ∈ Set.Ioi t, HasDerivAt H (F' s w) w := by
      intro w _
      rw [hF'_eq s w]
      have h1 : HasDerivAt (fun x => -(1 + s ^ 2) * x ^ 2 / 2) (-(1 + s ^ 2) * w) w := by
        have := ((hasDerivAt_pow 2 w).const_mul (-(1 + s ^ 2))).div_const 2
        refine this.congr_deriv ?_; ring
      have h2 := ((Real.hasDerivAt_exp _).comp w h1).const_mul (1 / (Real.pi * (1 + s ^ 2)))
      refine h2.congr_deriv ?_
      have h1s : 1 + s ^ 2 ≠ 0 := by positivity
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    have hH_cont : ContinuousWithinAt H (Set.Ici t) t := by
      have : Continuous H := by dsimp [H]; fun_prop
      exact this.continuousAt.continuousWithinAt
    have hH_tend : Tendsto H atTop (𝓝 0) := by
      have ha : 0 < (1 + s ^ 2) / 2 := by positivity
      have hlin : Tendsto (fun w : ℝ => -((1 + s ^ 2) / 2) * w ^ 2) atTop atBot := by
        have hsq : Tendsto (fun w : ℝ => w ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
        exact Tendsto.const_mul_atTop_of_neg (by linarith) hsq
      have hexp : Tendsto (fun w : ℝ => Real.exp (-(1 + s ^ 2) * w ^ 2 / 2)) atTop (𝓝 0) := by
        refine (Real.tendsto_exp_atBot.comp hlin).congr fun w => ?_
        dsimp only [Function.comp_def]
        congr 1; ring
      have hmul := hexp.const_mul (1 / (Real.pi * (1 + s ^ 2)))
      rw [mul_zero] at hmul
      exact hmul
    have heval := integral_Ioi_of_hasDerivAt_of_tendsto hH_cont hH_deriv hmain.1 hH_tend
    dsimp [H] at heval
    linarith
  rw [hint_eval] at hderiv
  exact hderiv

private lemma K_antitone_s (t : ℝ) : Antitone (fun s => K s t) := by
  refine antitone_of_deriv_nonpos (fun s => (hasDerivAt_K_s s t).differentiableAt) (fun s => ?_)
  rw [(hasDerivAt_K_s s t).deriv]
  have h1 : 0 < 1 / (Real.pi * (1 + s ^ 2)) := by positivity
  have h2 : 0 < Real.exp (-(1 + s ^ 2) * t ^ 2 / 2) := Real.exp_pos _
  nlinarith

private lemma K_le_normalTail {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : K s t ≤ normalTail t := by
  rw [← K_zero t]
  exact K_antitone_s t hs

private lemma gaussianPair_le_normalTail {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (a : ℝ) :
    gaussianPair β a ≤ normalTail (Real.sqrt 2 * (1 / 100 + a)) := by
  rw [gaussianPair_eq_K hβ0 hβ1]
  exact K_le_normalTail (Real.sqrt_nonneg _) _

private lemma gaussianPair_le_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (a : ℝ) :
    gaussianPair β a ≤ 1 :=
  (gaussianPair_le_normalTail hβ0 hβ1 a).trans (normalTail_le_one _)

private lemma gaussianPair_mono_beta {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) (h2 : β₂ < 1) (a : ℝ) :
    gaussianPair β₁ a ≤ gaussianPair β₂ a := by
  rw [gaussianPair_eq_K h1 (lt_of_le_of_lt h12 h2), gaussianPair_eq_K (lt_of_lt_of_le h1 h12) h2]
  refine K_antitone_s _ (Real.sqrt_le_sqrt ?_)
  rw [div_le_div_iff₀ (lt_of_lt_of_le h1 h12) h1]
  nlinarith

private lemma K_eq_sub_integral (s t : ℝ) :
    K s t = (normalTail t) ^ 2 -
      (1 / Real.pi) * ∫ v in (1 : ℝ)..s, Real.exp (-(1 + v ^ 2) * t ^ 2 / 2) / (1 + v ^ 2) := by
  have hcont : Continuous (fun v : ℝ =>
      -(1 / (Real.pi * (1 + v ^ 2))) * Real.exp (-(1 + v ^ 2) * t ^ 2 / 2)) := by
    refine Continuous.mul ?_ (by fun_prop)
    refine Continuous.neg (continuous_const.div (continuous_const.mul (by fun_prop)) fun v => ?_)
    positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hasDerivAt_K_s v t) (hcont.intervalIntegrable 1 s)
  rw [K_one] at hftc
  have heq : (∫ v in (1 : ℝ)..s, -(1 / (Real.pi * (1 + v ^ 2))) * Real.exp (-(1 + v ^ 2) * t ^ 2 / 2)) =
      -(1 / Real.pi) * ∫ v in (1 : ℝ)..s, Real.exp (-(1 + v ^ 2) * t ^ 2 / 2) / (1 + v ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h1v : 1 + v ^ 2 ≠ 0 := by positivity
    field_simp
  rw [heq] at hftc
  linarith

private lemma hasDerivAt_gaussianPair_beta {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (a : ℝ) :
    HasDerivAt (fun u => gaussianPair u a)
      (Real.exp (-((1 / 100 + a) ^ 2) / β) / (2 * Real.pi * Real.sqrt (β * (1 - β)))) β := by
  set t := Real.sqrt 2 * (1 / 100 + a)
  have hs_deriv : HasDerivAt (fun u => Real.sqrt ((1 - u) / u))
      (-1 / (2 * β * Real.sqrt (β * (1 - β)))) β := by
    have hq : HasDerivAt (fun u => (1 - u) / u) (-1 / β ^ 2) β := by
      have h1 := ((hasDerivAt_const β (1 : ℝ)).fun_sub (hasDerivAt_id' β)).fun_div
        (hasDerivAt_id' β) hβ0.ne'
      refine h1.congr_deriv ?_; field_simp; ring
    have hpos : (1 - β) / β ≠ 0 := (div_pos (by linarith) hβ0).ne'
    have h2 : HasDerivAt (fun u => Real.sqrt ((1 - u) / u))
        ((1 / (2 * Real.sqrt ((1 - β) / β))) * (-1 / β ^ 2)) β :=
      HasDerivAt.comp (h₂ := Real.sqrt) (h := fun u => (1 - u) / u) β (Real.hasDerivAt_sqrt hpos) hq
    refine h2.congr_deriv ?_
    have hsq : Real.sqrt ((1 - β) / β) = Real.sqrt (1 - β) / Real.sqrt β :=
      Real.sqrt_div (by linarith) β
    have hprod : Real.sqrt (β * (1 - β)) = Real.sqrt β * Real.sqrt (1 - β) :=
      Real.sqrt_mul hβ0.le (1 - β)
    have hb : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ0).ne'
    have h1b : Real.sqrt (1 - β) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hsqb : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ0.le
    rw [hsq, hprod]
    field_simp
    nlinarith
  have hcomp := (hasDerivAt_K_s (Real.sqrt ((1 - β) / β)) t).comp β hs_deriv
  have heq : (fun u => gaussianPair u a) =ᶠ[𝓝 β] (fun u => K (Real.sqrt ((1 - u) / u)) t) := by
    filter_upwards [Ioo_mem_nhds hβ0 hβ1] with u hu
    exact gaussianPair_eq_K hu.1 hu.2 a
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  have hs2 : 1 + Real.sqrt ((1 - β) / β) ^ 2 = 1 / β := by
    rw [Real.sq_sqrt (div_nonneg (by linarith) hβ0.le)]
    field_simp; ring
  have htsq : t ^ 2 = 2 * (1 / 100 + a) ^ 2 := by
    dsimp [t]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp_arg : -(1 + Real.sqrt ((1 - β) / β) ^ 2) * t ^ 2 / 2 = -((1 / 100 + a) ^ 2) / β := by
    rw [hs2, htsq]; field_simp
  rw [hexp_arg, hs2]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsq : Real.sqrt (β * (1 - β)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hβ0 (by linarith))).ne'
  field_simp

private lemma hasDerivAt_rate_beta {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (a₀ b₀ : ℝ) :
    HasDerivAt (fun u => rate u a₀ b₀)
      (2 * Real.log ((1 - β) / β)
        + 2 * Real.log (gaussianPair β a₀) - 2 * Real.log (gaussianPair (1 - β) b₀)
        + (1 / Real.pi) * Real.sqrt (β / (1 - β)) *
            Real.exp (-((1 / 100 + a₀) ^ 2) / β) / gaussianPair β a₀
        - (1 / Real.pi) * Real.sqrt ((1 - β) / β) *
            Real.exp (-((1 / 100 + b₀) ^ 2) / (1 - β)) / gaussianPair (1 - β) b₀) β := by
  have h1mb0 : 0 < 1 - β := by linarith
  have h1mb1 : 1 - β < 1 := by linarith
  have hu : HasDerivAt (fun u : ℝ => 1 - u) (-1) β := by
    have h := (hasDerivAt_const β (1 : ℝ)).fun_sub (hasDerivAt_id' β)
    refine h.congr_deriv ?_; ring
  have hd_b : HasDerivAt (fun u => -2 * u * Real.log u) (-2 * Real.log β - 2) β := by
    have h1 := ((hasDerivAt_id' β).const_mul (-2 : ℝ)).fun_mul (Real.hasDerivAt_log hβ0.ne')
    refine h1.congr_deriv ?_; field_simp; ring
  have hd_1mb : HasDerivAt (fun u => -2 * (1 - u) * Real.log (1 - u))
      (2 * Real.log (1 - β) + 2) β := by
    have hlog : HasDerivAt (fun u => Real.log (1 - u)) ((1 - β)⁻¹ * (-1)) β :=
      (Real.hasDerivAt_log h1mb0.ne').comp β hu
    have h1 := (hu.const_mul (-2 : ℝ)).fun_mul hlog
    refine h1.congr_deriv ?_; field_simp
  have hd_ga : HasDerivAt (fun u => 2 * u * Real.log (gaussianPair u a₀))
      (2 * Real.log (gaussianPair β a₀) +
        2 * β * (Real.exp (-((1 / 100 + a₀) ^ 2) / β) /
          (2 * Real.pi * Real.sqrt (β * (1 - β))) / gaussianPair β a₀)) β := by
    have hG := hasDerivAt_gaussianPair_beta hβ0 hβ1 a₀
    have hlog := hG.log (gaussianPair_pos hβ0 hβ1 a₀).ne'
    have h1 := ((hasDerivAt_id' β).const_mul (2 : ℝ)).fun_mul hlog
    refine h1.congr_deriv ?_; ring
  have hd_gb : HasDerivAt (fun u => 2 * (1 - u) * Real.log (gaussianPair (1 - u) b₀))
      (-2 * Real.log (gaussianPair (1 - β) b₀) -
        2 * (1 - β) * (Real.exp (-((1 / 100 + b₀) ^ 2) / (1 - β)) /
          (2 * Real.pi * Real.sqrt ((1 - β) * β)) / gaussianPair (1 - β) b₀)) β := by
    have hG : HasDerivAt (fun u => gaussianPair (1 - u) b₀)
        (Real.exp (-((1 / 100 + b₀) ^ 2) / (1 - β)) /
          (2 * Real.pi * Real.sqrt ((1 - β) * (1 - (1 - β)))) * (-1)) β :=
      (hasDerivAt_gaussianPair_beta h1mb0 h1mb1 b₀).comp β hu
    have hlog := hG.log (gaussianPair_pos h1mb0 h1mb1 b₀).ne'
    have h1 := (hu.const_mul (2 : ℝ)).fun_mul hlog
    refine h1.congr_deriv ?_
    have hsub : 1 - (1 - β) = β := by ring
    rw [hsub]; ring
  have hsum := (((((hasDerivAt_const β (-2 * Real.log 2)).fun_add hd_b).fun_add hd_1mb).sub_const
    (2 * a₀ ^ 2)).sub_const (2 * b₀ ^ 2)).fun_add hd_ga |>.fun_add hd_gb
  have hrate_eq : ∀ u, rate u a₀ b₀ =
      -2 * Real.log 2 + (-2 * u * Real.log u) + (-2 * (1 - u) * Real.log (1 - u))
        - 2 * a₀ ^ 2 - 2 * b₀ ^ 2 + 2 * u * Real.log (gaussianPair u a₀)
        + 2 * (1 - u) * Real.log (gaussianPair (1 - u) b₀) := by
    intro u; unfold rate; ring
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall hrate_eq)).congr_deriv ?_
  rw [Real.log_div h1mb0.ne' hβ0.ne']
  have hsq1 : β / Real.sqrt (β * (1 - β)) = Real.sqrt (β / (1 - β)) := by
    rw [Real.sqrt_mul hβ0.le, Real.sqrt_div hβ0.le]
    have hb : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ0).ne'
    have h1b : Real.sqrt (1 - β) ≠ 0 := (Real.sqrt_pos.mpr h1mb0).ne'
    have hsqb : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ0.le
    field_simp; nlinarith
  have hsq2 : (1 - β) / Real.sqrt ((1 - β) * β) = Real.sqrt ((1 - β) / β) := by
    rw [Real.sqrt_mul h1mb0.le, Real.sqrt_div h1mb0.le]
    have hb : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ0).ne'
    have h1b : Real.sqrt (1 - β) ≠ 0 := (Real.sqrt_pos.mpr h1mb0).ne'
    have hsq1b : Real.sqrt (1 - β) ^ 2 = 1 - β := Real.sq_sqrt h1mb0.le
    field_simp; nlinarith
  have h4 : 2 * β * (Real.exp (-((1 / 100 + a₀) ^ 2) / β) /
      (2 * Real.pi * Real.sqrt (β * (1 - β))) / gaussianPair β a₀) =
      (1 / Real.pi) * Real.sqrt (β / (1 - β)) *
        Real.exp (-((1 / 100 + a₀) ^ 2) / β) / gaussianPair β a₀ := by
    rw [← hsq1]; ring
  have h5 : 2 * (1 - β) * (Real.exp (-((1 / 100 + b₀) ^ 2) / (1 - β)) /
      (2 * Real.pi * Real.sqrt ((1 - β) * β)) / gaussianPair (1 - β) b₀) =
      (1 / Real.pi) * Real.sqrt ((1 - β) / β) *
        Real.exp (-((1 / 100 + b₀) ^ 2) / (1 - β)) / gaussianPair (1 - β) b₀ := by
    rw [← hsq2]; ring
  linarith

/- Section 3: Elementary Polynomial Evaluation Toolbox -/

private def expNegPoly (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * y ^ k / (Nat.factorial k : ℝ)

private lemma expNegPoly_zero (y : ℝ) : expNegPoly 0 y = 1 := by
  simp [expNegPoly]

private lemma expNegPoly_at_zero (n : ℕ) : expNegPoly n 0 = 1 := by
  unfold expNegPoly
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · simp

private lemma hasDerivAt_expNegPoly_succ (n : ℕ) (y : ℝ) :
    HasDerivAt (expNegPoly (n + 1)) (-expNegPoly n y) y := by
  unfold expNegPoly
  have hsum : HasDerivAt
      (fun x => ∑ k ∈ Finset.range (n + 2), (-1 : ℝ) ^ k * x ^ k / (Nat.factorial k : ℝ))
      (∑ k ∈ Finset.range (n + 2), (-1 : ℝ) ^ k * ((k : ℝ) * y ^ (k - 1)) / (Nat.factorial k : ℝ)) y := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have h1 := ((hasDerivAt_pow k y).const_mul ((-1 : ℝ) ^ k)).div_const (Nat.factorial k : ℝ)
    refine h1.congr_deriv ?_; ring
  refine hsum.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero, Nat.add_sub_cancel]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hkf : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma expNegPoly_alt_bound :
    ∀ n : ℕ, ∀ y : ℝ, 0 ≤ y → 0 ≤ (-1 : ℝ) ^ n * (expNegPoly n y - Real.exp (-y)) := by
  intro n
  induction n with
  | zero =>
    intro y hy
    rw [pow_zero, one_mul, expNegPoly_zero]
    have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  | succ n ih =>
    intro y hy
    let g : ℝ → ℝ := fun x => (-1 : ℝ) ^ (n + 1) * (expNegPoly (n + 1) x - Real.exp (-x))
    have hg0 : g 0 = 0 := by
      dsimp [g]; rw [expNegPoly_at_zero, neg_zero, Real.exp_zero, sub_self, mul_zero]
    have hg_deriv : ∀ x, HasDerivAt g ((-1 : ℝ) ^ n * (expNegPoly n x - Real.exp (-x))) x := by
      intro x
      have hexp : HasDerivAt (fun z => Real.exp (-z)) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).fun_neg
      have h1 := (hasDerivAt_expNegPoly_succ n x).fun_sub hexp
      have h2 := h1.const_mul ((-1 : ℝ) ^ (n + 1))
      refine h2.congr_deriv ?_
      rw [pow_succ]; ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [(hg_deriv x).deriv]; exact ih x (le_of_lt (by simpa using hx)))
    have := hmono (Set.mem_Ici.mpr le_rfl) hy hy
    linarith

private def expP6 (y : ℝ) : ℝ :=
  1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 + y ^ 6 / 720

private def expP7 (y : ℝ) : ℝ :=
  1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 + y ^ 6 / 720 - y ^ 7 / 5040

private lemma exp_neg_le_expP6 {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ expP6 y := by
  have h := expNegPoly_alt_bound 6 y hy
  have hEq : expNegPoly 6 y = expP6 y := by
    simp [expNegPoly, expP6, Finset.sum_range_succ, Nat.factorial]
    ring
  norm_num at h
  linarith

private lemma expP7_le_exp_neg {y : ℝ} (hy : 0 ≤ y) : expP7 y ≤ Real.exp (-y) := by
  have h := expNegPoly_alt_bound 7 y hy
  have hEq : expNegPoly 7 y = expP7 y := by
    simp [expNegPoly, expP7, Finset.sum_range_succ, Nat.factorial]
    ring
  norm_num at h
  linarith

private lemma exp_neg_le_pow4 {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ (expP6 (y / 4)) ^ 4 := by
  have h1 : Real.exp (-(y / 4)) ≤ expP6 (y / 4) := exp_neg_le_expP6 (by linarith)
  have h2 := pow_le_pow_left₀ (Real.exp_pos _).le h1 4
  have h3 : (Real.exp (-(y / 4))) ^ 4 = Real.exp (-y) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  linarith

private lemma pow4_le_exp_neg {y : ℝ} (hy : 0 ≤ y) (hnn : 0 ≤ expP7 (y / 4)) :
    (expP7 (y / 4)) ^ 4 ≤ Real.exp (-y) := by
  have h1 : expP7 (y / 4) ≤ Real.exp (-(y / 4)) := expP7_le_exp_neg (by linarith)
  have h2 := pow_le_pow_left₀ hnn h1 4
  have h3 : (Real.exp (-(y / 4))) ^ 4 = Real.exp (-y) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  linarith

private lemma log_le_of_nonpos {x c : ℝ} (hx : 0 < x) (hc : c ≤ 0)
    (hnn : 0 ≤ expP7 ((-c) / 4)) (h : x ≤ (expP7 ((-c) / 4)) ^ 4) :
    Real.log x ≤ c := by
  rw [Real.log_le_iff_le_exp hx]
  have h1 := pow4_le_exp_neg (by linarith : 0 ≤ -c) hnn
  rw [neg_neg] at h1
  linarith

private lemma le_log_of_nonpos {x c : ℝ} (hx : 0 < x) (hc : c ≤ 0)
    (h : (expP6 ((-c) / 4)) ^ 4 ≤ x) :
    c ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le hx]
  have h1 := exp_neg_le_pow4 (by linarith : 0 ≤ -c)
  rw [neg_neg] at h1
  linarith

private lemma le_log_of_nonneg {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c)
    (hnn : 0 ≤ expP7 (c / 4)) (h : 1 ≤ x * (expP7 (c / 4)) ^ 4) :
    c ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le hx]
  have h1 := pow4_le_exp_neg hc hnn
  have h2 : 1 ≤ x * Real.exp (-c) :=
    h.trans (mul_le_mul_of_nonneg_left h1 hx.le)
  have h3 : Real.exp c * (x * Real.exp (-c)) = x := by
    rw [mul_comm x, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos c).le
  linarith

/- Polynomial bounds for `∫_0^c exp(-u^2/2)` and `normalTail(-c)` -/

private def erfP6 (c : ℝ) : ℝ :=
  c - c ^ 3 / 6 + c ^ 5 / 40 - c ^ 7 / 336 + c ^ 9 / 3456 - c ^ 11 / 42240 + c ^ 13 / 599040

private def erfP7 (c : ℝ) : ℝ :=
  erfP6 c - c ^ 15 / 9676800

private lemma integral_exp_le_erfP6 {c : ℝ} (hc : 0 ≤ c) :
    (∫ u in (0 : ℝ)..c, Real.exp (-(u ^ 2) / 2)) ≤ erfP6 c := by
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) c, Real.exp (-(u ^ 2) / 2) ≤ expP6 (u ^ 2 / 2) := fun u _ => by
    have := exp_neg_le_expP6 (by positivity : 0 ≤ u ^ 2 / 2)
    rwa [show -(u ^ 2 / 2) = -(u ^ 2) / 2 by ring] at this
  have hcont1 : Continuous (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) := by fun_prop
  have hcont2 : Continuous (fun u : ℝ => expP6 (u ^ 2 / 2)) := by unfold expP6; fun_prop
  have hmono := intervalIntegral.integral_mono_on hc
    (hcont1.intervalIntegrable (μ := volume) 0 c)
    (hcont2.intervalIntegrable (μ := volume) 0 c) hpt
  have hderiv : ∀ u, HasDerivAt erfP6 (expP6 (u ^ 2 / 2)) u := by
    intro u
    unfold erfP6 expP6
    have h1 := ((((((hasDerivAt_id' u).fun_sub ((hasDerivAt_pow 3 u).div_const 6)).fun_add
      ((hasDerivAt_pow 5 u).div_const 40)).fun_sub ((hasDerivAt_pow 7 u).div_const 336)).fun_add
      ((hasDerivAt_pow 9 u).div_const 3456)).fun_sub ((hasDerivAt_pow 11 u).div_const 42240)).fun_add
      ((hasDerivAt_pow 13 u).div_const 599040)
    refine h1.congr_deriv ?_; ring
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont2.intervalIntegrable (μ := volume) 0 c)
  have h0 : erfP6 0 = 0 := by simp [erfP6]
  linarith

private lemma erfP7_le_integral_exp {c : ℝ} (hc : 0 ≤ c) :
    erfP7 c ≤ ∫ u in (0 : ℝ)..c, Real.exp (-(u ^ 2) / 2) := by
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) c, expP7 (u ^ 2 / 2) ≤ Real.exp (-(u ^ 2) / 2) := fun u _ => by
    have := expP7_le_exp_neg (by positivity : 0 ≤ u ^ 2 / 2)
    rwa [show -(u ^ 2 / 2) = -(u ^ 2) / 2 by ring] at this
  have hcont1 : Continuous (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) := by fun_prop
  have hcont2 : Continuous (fun u : ℝ => expP7 (u ^ 2 / 2)) := by unfold expP7; fun_prop
  have hmono := intervalIntegral.integral_mono_on hc
    (hcont2.intervalIntegrable (μ := volume) 0 c)
    (hcont1.intervalIntegrable (μ := volume) 0 c) hpt
  have hderiv : ∀ u, HasDerivAt erfP7 (expP7 (u ^ 2 / 2)) u := by
    intro u
    unfold erfP7 erfP6 expP7
    have h1 := (((((((hasDerivAt_id' u).fun_sub ((hasDerivAt_pow 3 u).div_const 6)).fun_add
      ((hasDerivAt_pow 5 u).div_const 40)).fun_sub ((hasDerivAt_pow 7 u).div_const 336)).fun_add
      ((hasDerivAt_pow 9 u).div_const 3456)).fun_sub ((hasDerivAt_pow 11 u).div_const 42240)).fun_add
      ((hasDerivAt_pow 13 u).div_const 599040)).fun_sub ((hasDerivAt_pow 15 u).div_const 9676800)
    refine h1.congr_deriv ?_; ring
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont2.intervalIntegrable (μ := volume) 0 c)
  have h0 : erfP7 0 = 0 := by simp [erfP7, erfP6]
  linarith

/- Polynomial bounds for `arctan r` and `∫_a^b exp(-α(1+v^2)) / (1+v^2)` -/

private def atanP6 (r : ℝ) : ℝ :=
  r - r ^ 3 / 3 + r ^ 5 / 5 - r ^ 7 / 7 + r ^ 9 / 9 - r ^ 11 / 11 + r ^ 13 / 13

private def atanP7 (r : ℝ) : ℝ :=
  atanP6 r - r ^ 15 / 15

private lemma arctan_le_atanP6 {r : ℝ} (hr : 0 ≤ r) : Real.arctan r ≤ atanP6 r := by
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) r,
      1 / (1 + u ^ 2) ≤ 1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10 + u ^ 12 := by
    intro u _
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2)]
    have h1 : (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10 + u ^ 12) * (1 + u ^ 2) = 1 + u ^ 14 := by ring
    rw [h1]
    have : 0 ≤ u ^ 14 := by positivity
    linarith
  have hcont1 : Continuous (fun u : ℝ => 1 / (1 + u ^ 2)) :=
    continuous_const.div (by fun_prop) fun u => by positivity
  have hcont2 : Continuous (fun u : ℝ => 1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10 + u ^ 12) := by
    fun_prop
  have hint1 : (∫ u in (0 : ℝ)..r, 1 / (1 + u ^ 2)) = Real.arctan r := by
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => Real.hasDerivAt_arctan u) (hcont1.intervalIntegrable (μ := volume) 0 r)
    rw [Real.arctan_zero, sub_zero] at heval
    exact heval
  have hderiv : ∀ u, HasDerivAt atanP6
      (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10 + u ^ 12) u := by
    intro u
    unfold atanP6
    have h1 := ((((((hasDerivAt_id' u).fun_sub ((hasDerivAt_pow 3 u).div_const 3)).fun_add
      ((hasDerivAt_pow 5 u).div_const 5)).fun_sub ((hasDerivAt_pow 7 u).div_const 7)).fun_add
      ((hasDerivAt_pow 9 u).div_const 9)).fun_sub ((hasDerivAt_pow 11 u).div_const 11)).fun_add
      ((hasDerivAt_pow 13 u).div_const 13)
    refine h1.congr_deriv ?_; ring
  have hint2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont2.intervalIntegrable (μ := volume) 0 r)
  have h0 : atanP6 0 = 0 := by simp [atanP6]
  have hmono := intervalIntegral.integral_mono_on hr
    (hcont1.intervalIntegrable (μ := volume) 0 r)
    (hcont2.intervalIntegrable (μ := volume) 0 r) hpt
  linarith

private lemma atanP7_le_arctan {r : ℝ} (hr : 0 ≤ r) : atanP7 r ≤ Real.arctan r := by
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) r,
      1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10 + u ^ 12 - u ^ 14 ≤ 1 / (1 + u ^ 2) := by
    intro u _
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2)]
    have h1 : (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10 + u ^ 12 - u ^ 14) * (1 + u ^ 2) = 1 - u ^ 16 := by ring
    rw [h1]
    have : 0 ≤ u ^ 16 := by positivity
    linarith
  have hcont1 : Continuous (fun u : ℝ => 1 / (1 + u ^ 2)) :=
    continuous_const.div (by fun_prop) fun u => by positivity
  have hcont2 : Continuous (fun u : ℝ =>
      1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10 + u ^ 12 - u ^ 14) := by
    fun_prop
  have hint1 : (∫ u in (0 : ℝ)..r, 1 / (1 + u ^ 2)) = Real.arctan r := by
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => Real.hasDerivAt_arctan u) (hcont1.intervalIntegrable (μ := volume) 0 r)
    rw [Real.arctan_zero, sub_zero] at heval
    exact heval
  have hderiv : ∀ u, HasDerivAt atanP7
      (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10 + u ^ 12 - u ^ 14) u := by
    intro u
    unfold atanP7 atanP6
    have h1 := (((((((hasDerivAt_id' u).fun_sub ((hasDerivAt_pow 3 u).div_const 3)).fun_add
      ((hasDerivAt_pow 5 u).div_const 5)).fun_sub ((hasDerivAt_pow 7 u).div_const 7)).fun_add
      ((hasDerivAt_pow 9 u).div_const 9)).fun_sub ((hasDerivAt_pow 11 u).div_const 11)).fun_add
      ((hasDerivAt_pow 13 u).div_const 13)).fun_sub ((hasDerivAt_pow 15 u).div_const 15)
    refine h1.congr_deriv ?_; ring
  have hint2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont2.intervalIntegrable (μ := volume) 0 r)
  have h0 : atanP7 0 = 0 := by simp [atanP7, atanP6]
  have hmono := intervalIntegral.integral_mono_on hr
    (hcont2.intervalIntegrable (μ := volume) 0 r)
    (hcont1.intervalIntegrable (μ := volume) 0 r) hpt
  linarith

private lemma arctan_sub_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.arctan b - Real.arctan a = Real.arctan ((b - a) / (1 + a * b)) := by
  have hmul : b * (-a) < 1 := by nlinarith
  have h := Real.arctan_add hmul
  rw [Real.arctan_neg] at h
  have heq : (b + -a) / (1 - b * -a) = (b - a) / (1 + a * b) := by ring
  rw [heq] at h
  linarith

private def J0 (v : ℝ) : ℝ := v
private def J1 (v : ℝ) : ℝ := v + v ^ 3 / 3
private def J2 (v : ℝ) : ℝ := v + 2 * v ^ 3 / 3 + v ^ 5 / 5
private def J3 (v : ℝ) : ℝ := v + v ^ 3 + 3 * v ^ 5 / 5 + v ^ 7 / 7
private def J4 (v : ℝ) : ℝ := v + 4 * v ^ 3 / 3 + 6 * v ^ 5 / 5 + 4 * v ^ 7 / 7 + v ^ 9 / 9
private def J5 (v : ℝ) : ℝ :=
  v + 5 * v ^ 3 / 3 + 2 * v ^ 5 + 10 * v ^ 7 / 7 + 5 * v ^ 9 / 9 + v ^ 11 / 11
private def J6 (v : ℝ) : ℝ :=
  v + 2 * v ^ 3 + 3 * v ^ 5 + 20 * v ^ 7 / 7 + 5 * v ^ 9 / 3 + 6 * v ^ 11 / 11 + v ^ 13 / 13

private def Q6 (α v : ℝ) : ℝ :=
  -α * J0 v + α ^ 2 / 2 * J1 v - α ^ 3 / 6 * J2 v + α ^ 4 / 24 * J3 v
    - α ^ 5 / 120 * J4 v + α ^ 6 / 720 * J5 v

private def Q7 (α v : ℝ) : ℝ :=
  Q6 α v - α ^ 7 / 5040 * J6 v

private lemma hasDerivAt_J0 (v : ℝ) : HasDerivAt J0 1 v :=
  hasDerivAt_id' v

private lemma hasDerivAt_J1 (v : ℝ) : HasDerivAt J1 (1 + v ^ 2) v := by
  unfold J1
  exact ((hasDerivAt_id' v).fun_add ((hasDerivAt_pow 3 v).div_const 3)).congr_deriv (by ring)

private lemma hasDerivAt_J2 (v : ℝ) : HasDerivAt J2 ((1 + v ^ 2) ^ 2) v := by
  unfold J2
  exact (((hasDerivAt_id' v).fun_add (((hasDerivAt_pow 3 v).const_mul 2).div_const 3)).fun_add
    ((hasDerivAt_pow 5 v).div_const 5)).congr_deriv (by ring)

private lemma hasDerivAt_J3 (v : ℝ) : HasDerivAt J3 ((1 + v ^ 2) ^ 3) v := by
  unfold J3
  exact ((((hasDerivAt_id' v).fun_add (hasDerivAt_pow 3 v)).fun_add
    (((hasDerivAt_pow 5 v).const_mul 3).div_const 5)).fun_add
    ((hasDerivAt_pow 7 v).div_const 7)).congr_deriv (by ring)

private lemma hasDerivAt_J4 (v : ℝ) : HasDerivAt J4 ((1 + v ^ 2) ^ 4) v := by
  unfold J4
  exact (((((hasDerivAt_id' v).fun_add (((hasDerivAt_pow 3 v).const_mul 4).div_const 3)).fun_add
    (((hasDerivAt_pow 5 v).const_mul 6).div_const 5)).fun_add
    (((hasDerivAt_pow 7 v).const_mul 4).div_const 7)).fun_add
    ((hasDerivAt_pow 9 v).div_const 9)).congr_deriv (by ring)

private lemma hasDerivAt_J5 (v : ℝ) : HasDerivAt J5 ((1 + v ^ 2) ^ 5) v := by
  unfold J5
  exact ((((((hasDerivAt_id' v).fun_add (((hasDerivAt_pow 3 v).const_mul 5).div_const 3)).fun_add
    ((hasDerivAt_pow 5 v).const_mul 2)).fun_add
    (((hasDerivAt_pow 7 v).const_mul 10).div_const 7)).fun_add
    (((hasDerivAt_pow 9 v).const_mul 5).div_const 9)).fun_add
    ((hasDerivAt_pow 11 v).div_const 11)).congr_deriv (by ring)

private lemma hasDerivAt_J6 (v : ℝ) : HasDerivAt J6 ((1 + v ^ 2) ^ 6) v := by
  unfold J6
  exact (((((((hasDerivAt_id' v).fun_add ((hasDerivAt_pow 3 v).const_mul 2)).fun_add
    ((hasDerivAt_pow 5 v).const_mul 3)).fun_add
    (((hasDerivAt_pow 7 v).const_mul 20).div_const 7)).fun_add
    (((hasDerivAt_pow 9 v).const_mul 5).div_const 3)).fun_add
    (((hasDerivAt_pow 11 v).const_mul 6).div_const 11)).fun_add
    ((hasDerivAt_pow 13 v).div_const 13)).congr_deriv (by ring)

private lemma hasDerivAt_arctan_add_Q6 (α v : ℝ) :
    HasDerivAt (fun x => Real.arctan x + Q6 α x) (expP6 (α * (1 + v ^ 2)) / (1 + v ^ 2)) v := by
  unfold Q6
  have hq := ((((((hasDerivAt_J0 v).const_mul (-α)).fun_add
    ((hasDerivAt_J1 v).const_mul (α ^ 2 / 2))).fun_sub
    ((hasDerivAt_J2 v).const_mul (α ^ 3 / 6))).fun_add
    ((hasDerivAt_J3 v).const_mul (α ^ 4 / 24))).fun_sub
    ((hasDerivAt_J4 v).const_mul (α ^ 5 / 120))).fun_add
    ((hasDerivAt_J5 v).const_mul (α ^ 6 / 720))
  refine ((Real.hasDerivAt_arctan v).fun_add hq).congr_deriv ?_
  unfold expP6
  have h1v : 1 + v ^ 2 ≠ 0 := by positivity
  field_simp; ring

private lemma hasDerivAt_arctan_add_Q7 (α v : ℝ) :
    HasDerivAt (fun x => Real.arctan x + Q7 α x) (expP7 (α * (1 + v ^ 2)) / (1 + v ^ 2)) v := by
  have h1 := (hasDerivAt_arctan_add_Q6 α v).fun_sub ((hasDerivAt_J6 v).const_mul (α ^ 7 / 5040))
  have hEq : (fun x => Real.arctan x + Q7 α x) =
      (fun x => (Real.arctan x + Q6 α x) - α ^ 7 / 5040 * J6 x) := by
    ext x; unfold Q7; ring
  rw [hEq]
  refine h1.congr_deriv ?_
  unfold expP7 expP6
  have h1v : 1 + v ^ 2 ≠ 0 := by positivity
  field_simp

private lemma integral_I_le_poly {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : 0 ≤ α) :
    (∫ v in a..b, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) ≤
      atanP6 ((b - a) / (1 + a * b)) + (Q6 α b - Q6 α a) := by
  have hpt : ∀ v ∈ Set.Icc a b,
      Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2) ≤ expP6 (α * (1 + v ^ 2)) / (1 + v ^ 2) := by
    intro v _
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := exp_neg_le_expP6 (by positivity : 0 ≤ α * (1 + v ^ 2))
    rwa [show -(α * (1 + v ^ 2)) = -α * (1 + v ^ 2) by ring] at this
  have hcont1 : Continuous (fun v : ℝ => Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) :=
    (by fun_prop : Continuous fun v : ℝ => Real.exp (-α * (1 + v ^ 2))).div
      (by fun_prop) fun v => by positivity
  have hcont2 : Continuous (fun v : ℝ => expP6 (α * (1 + v ^ 2)) / (1 + v ^ 2)) := by
    have hnum : Continuous (fun v : ℝ => expP6 (α * (1 + v ^ 2))) := by unfold expP6; fun_prop
    exact hnum.div (by fun_prop) fun v => by positivity
  have hmono := intervalIntegral.integral_mono_on hab
    (hcont1.intervalIntegrable (μ := volume) a b)
    (hcont2.intervalIntegrable (μ := volume) a b) hpt
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hasDerivAt_arctan_add_Q6 α v) (hcont2.intervalIntegrable (μ := volume) a b)
  have hat : Real.arctan b - Real.arctan a ≤ atanP6 ((b - a) / (1 + a * b)) := by
    have hb : 0 < b := lt_of_lt_of_le ha hab
    rw [arctan_sub_eq ha hb]
    exact arctan_le_atanP6 (div_nonneg (by linarith) (by positivity))
  linarith

private lemma poly_le_integral_I {a b α : ℝ} (ha : 0 < a) (hab : a ≤ b) (hα : 0 ≤ α) :
    atanP7 ((b - a) / (1 + a * b)) + (Q7 α b - Q7 α a) ≤
      ∫ v in a..b, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2) := by
  have hpt : ∀ v ∈ Set.Icc a b,
      expP7 (α * (1 + v ^ 2)) / (1 + v ^ 2) ≤ Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2) := by
    intro v _
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := expP7_le_exp_neg (by positivity : 0 ≤ α * (1 + v ^ 2))
    rwa [show -(α * (1 + v ^ 2)) = -α * (1 + v ^ 2) by ring] at this
  have hcont1 : Continuous (fun v : ℝ => Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) :=
    (by fun_prop : Continuous fun v : ℝ => Real.exp (-α * (1 + v ^ 2))).div
      (by fun_prop) fun v => by positivity
  have hcont2 : Continuous (fun v : ℝ => expP7 (α * (1 + v ^ 2)) / (1 + v ^ 2)) := by
    have hnum : Continuous (fun v : ℝ => expP7 (α * (1 + v ^ 2))) := by unfold expP7; fun_prop
    exact hnum.div (by fun_prop) fun v => by positivity
  have hmono := intervalIntegral.integral_mono_on hab
    (hcont2.intervalIntegrable (μ := volume) a b)
    (hcont1.intervalIntegrable (μ := volume) a b) hpt
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hasDerivAt_arctan_add_Q7 α v) (hcont2.intervalIntegrable (μ := volume) a b)
  have hat : atanP7 ((b - a) / (1 + a * b)) ≤ Real.arctan b - Real.arctan a := by
    have hb : 0 < b := lt_of_lt_of_le ha hab
    rw [arctan_sub_eq ha hb]
    exact atanP7_le_arctan (div_nonneg (by linarith) (by positivity))
  linarith

private lemma integral_I_mono_right {a b₁ b₂ α : ℝ} (hb : b₁ ≤ b₂) :
    (∫ v in a..b₁, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) ≤
      ∫ v in a..b₂, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2) := by
  have hcont : Continuous (fun v : ℝ => Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) :=
    (by fun_prop : Continuous fun v : ℝ => Real.exp (-α * (1 + v ^ 2))).div
      (by fun_prop) fun v => by positivity
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) a b₁) (hcont.intervalIntegrable (μ := volume) b₁ b₂)
  have hnn : 0 ≤ ∫ v in b₁..b₂, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2) :=
    intervalIntegral.integral_nonneg hb fun v _ => div_nonneg (Real.exp_pos _).le (by positivity)
  linarith

private lemma integral_I_anti_left {a₁ a₂ b α : ℝ} (ha : a₁ ≤ a₂) :
    (∫ v in a₂..b, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) ≤
      ∫ v in a₁..b, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2) := by
  have hcont : Continuous (fun v : ℝ => Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) :=
    (by fun_prop : Continuous fun v : ℝ => Real.exp (-α * (1 + v ^ 2))).div
      (by fun_prop) fun v => by positivity
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) a₁ a₂) (hcont.intervalIntegrable (μ := volume) a₂ b)
  have hnn : 0 ≤ ∫ v in a₁..a₂, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2) :=
    intervalIntegral.integral_nonneg ha fun v _ => div_nonneg (Real.exp_pos _).le (by positivity)
  linarith

/- Section 4: Master Lemmas for Small `β` and General Interval `[b₁, b₂]` -/

private lemma pi_lo : (31415926 / 10000000 : ℝ) ≤ Real.pi := by
  linarith [Real.pi_gt_d20]

private lemma pi_hi : Real.pi ≤ (31415927 / 10000000 : ℝ) := by
  linarith [Real.pi_lt_d20]

private lemma sqrt_two_lo : (14142135 / 10000000 : ℝ) ≤ Real.sqrt 2 :=
  Real.le_sqrt_of_sq_le (by norm_num)

private lemma sqrt_two_hi : Real.sqrt 2 ≤ (14142136 / 10000000 : ℝ) :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma sqrt_pi_lo : (17724538 / 10000000 : ℝ) ≤ Real.sqrt Real.pi :=
  Real.le_sqrt_of_sq_le (by linarith [pi_lo])

private lemma sqrt_pi_hi : Real.sqrt Real.pi ≤ (17724539 / 10000000 : ℝ) :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_hi]⟩

private lemma sqrt_two_pi_lo : (25066282 / 10000000 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
  Real.le_sqrt_of_sq_le (by linarith [pi_lo])

private lemma sqrt_two_pi_hi : Real.sqrt (2 * Real.pi) ≤ (25066283 / 10000000 : ℝ) :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_hi]⟩

private lemma normalTail_neg_bounds {x c_lo c_hi lo hi : ℝ}
    (hc0 : 0 ≤ c_lo) (h1 : c_lo ≤ -x) (h2 : -x ≤ c_hi)
    (hlo : lo ≤ 1 / 2 + erfP7 c_lo / (25066283 / 10000000 : ℝ))
    (hhi : 1 / 2 + erfP6 c_hi / (25066282 / 10000000 : ℝ) ≤ hi) :
    lo ≤ normalTail x ∧ normalTail x ≤ hi := by
  have hx : normalTail x = normalTail (-(-x)) := by rw [neg_neg]
  rw [hx, normalTail_neg_eq]
  have hcont : Continuous (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) := by fun_prop
  have hI_lo : erfP7 c_lo ≤ ∫ u in (0 : ℝ)..(-x), Real.exp (-(u ^ 2) / 2) := by
    have hstep1 := erfP7_le_integral_exp hc0
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 c_lo)
      (hcont.intervalIntegrable (μ := volume) c_lo (-x))
    have hnn : 0 ≤ ∫ u in c_lo..(-x), Real.exp (-(u ^ 2) / 2) :=
      intervalIntegral.integral_nonneg h1 fun u _ => (Real.exp_pos _).le
    linarith
  have hI_hi : (∫ u in (0 : ℝ)..(-x), Real.exp (-(u ^ 2) / 2)) ≤ erfP6 c_hi := by
    have hstep1 := integral_exp_le_erfP6 (le_trans hc0 (le_trans h1 h2))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (-x))
      (hcont.intervalIntegrable (μ := volume) (-x) c_hi)
    have hnn : 0 ≤ ∫ u in (-x)..c_hi, Real.exp (-(u ^ 2) / 2) :=
      intervalIntegral.integral_nonneg h2 fun u _ => (Real.exp_pos _).le
    linarith
  have hI_nn : 0 ≤ ∫ u in (0 : ℝ)..(-x), Real.exp (-(u ^ 2) / 2) :=
    intervalIntegral.integral_nonneg (le_trans hc0 h1) fun u _ => (Real.exp_pos _).le
  constructor
  · have hdiv : erfP7 c_lo / (25066283 / 10000000 : ℝ) ≤
        (∫ u in (0 : ℝ)..(-x), Real.exp (-(u ^ 2) / 2)) / Real.sqrt (2 * Real.pi) := by
      calc erfP7 c_lo / (25066283 / 10000000 : ℝ)
          ≤ (∫ u in (0 : ℝ)..(-x), Real.exp (-(u ^ 2) / 2)) / (25066283 / 10000000 : ℝ) :=
            div_le_div_of_nonneg_right hI_lo (by norm_num)
        _ ≤ (∫ u in (0 : ℝ)..(-x), Real.exp (-(u ^ 2) / 2)) / Real.sqrt (2 * Real.pi) :=
            div_le_div_of_nonneg_left hI_nn sqrt_two_pi_pos sqrt_two_pi_hi
    linarith
  · have hdiv : (∫ u in (0 : ℝ)..(-x), Real.exp (-(u ^ 2) / 2)) / Real.sqrt (2 * Real.pi) ≤
        erfP6 c_hi / (25066282 / 10000000 : ℝ) := by
      calc (∫ u in (0 : ℝ)..(-x), Real.exp (-(u ^ 2) / 2)) / Real.sqrt (2 * Real.pi)
          ≤ (∫ u in (0 : ℝ)..(-x), Real.exp (-(u ^ 2) / 2)) / (25066282 / 10000000 : ℝ) :=
            div_le_div_of_nonneg_left hI_nn (by norm_num) sqrt_two_pi_lo
        _ ≤ erfP6 c_hi / (25066282 / 10000000 : ℝ) :=
            div_le_div_of_nonneg_right hI_hi (by norm_num)
    linarith

private lemma gaussianPair_bounds_lt_half {β a₀ s_lo s_hi nt_lo nt_hi G_lo G_hi : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hs1 : 1 < s_lo) (hs_lo : s_lo ≤ Real.sqrt ((1 - β) / β)) (hs_hi : Real.sqrt ((1 - β) / β) ≤ s_hi)
    (hnt0 : 0 ≤ nt_lo) (hnt_lo : nt_lo ≤ normalTail (Real.sqrt 2 * (1 / 100 + a₀)))
    (hnt_hi : normalTail (Real.sqrt 2 * (1 / 100 + a₀)) ≤ nt_hi)
    (hI_nn : 0 ≤ atanP7 ((s_lo - 1) / (1 + s_lo)) +
      (Q7 ((1 / 100 + a₀) ^ 2) s_lo - Q7 ((1 / 100 + a₀) ^ 2) 1))
    (hG_lo : G_lo ≤ nt_lo ^ 2 - (atanP6 ((s_hi - 1) / (1 + s_hi)) +
      (Q6 ((1 / 100 + a₀) ^ 2) s_hi - Q6 ((1 / 100 + a₀) ^ 2) 1)) / (31415926 / 10000000 : ℝ))
    (hG_hi : nt_hi ^ 2 - (atanP7 ((s_lo - 1) / (1 + s_lo)) +
      (Q7 ((1 / 100 + a₀) ^ 2) s_lo - Q7 ((1 / 100 + a₀) ^ 2) 1)) / (31415927 / 10000000 : ℝ) ≤ G_hi) :
    G_lo ≤ gaussianPair β a₀ ∧ gaussianPair β a₀ ≤ G_hi := by
  set t := Real.sqrt 2 * (1 / 100 + a₀)
  set s := Real.sqrt ((1 - β) / β)
  set α := (1 / 100 + a₀) ^ 2
  rw [gaussianPair_eq_K hβ0 (by linarith), K_eq_sub_integral]
  have hint_eq : (∫ v in (1 : ℝ)..s, Real.exp (-(1 + v ^ 2) * t ^ 2 / 2) / (1 + v ^ 2)) =
      ∫ v in (1 : ℝ)..s, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2) := by
    refine intervalIntegral.integral_congr fun v _ => ?_
    congr 2; dsimp [t, α]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hint_eq]
  have hI_lo_step : atanP7 ((s_lo - 1) / (1 + s_lo)) + (Q7 α s_lo - Q7 α 1) ≤
      ∫ v in (1 : ℝ)..s, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2) := by
    have h1 := poly_le_integral_I (a := 1) (b := s_lo) (α := α) (by norm_num) hs1.le (sq_nonneg _)
    rw [one_mul] at h1
    exact h1.trans (integral_I_mono_right hs_lo)
  have hI_hi_step : (∫ v in (1 : ℝ)..s, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) ≤
      atanP6 ((s_hi - 1) / (1 + s_hi)) + (Q6 α s_hi - Q6 α 1) := by
    have h1 := integral_I_le_poly (a := 1) (b := s_hi) (α := α) (by norm_num)
      (le_trans hs1.le (le_trans hs_lo hs_hi)) (sq_nonneg _)
    rw [one_mul] at h1
    exact (integral_I_mono_right hs_hi).trans h1
  have hI_pos : 0 ≤ ∫ v in (1 : ℝ)..s, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2) :=
    hI_nn.trans hI_lo_step
  have hnt2_lo : nt_lo ^ 2 ≤ (normalTail t) ^ 2 := pow_le_pow_left₀ hnt0 hnt_lo 2
  have hnt2_hi : (normalTail t) ^ 2 ≤ nt_hi ^ 2 :=
    pow_le_pow_left₀ (normalTail_pos _).le hnt_hi 2
  constructor
  · have hdiv : (1 / Real.pi) * (∫ v in (1 : ℝ)..s, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) ≤
        (atanP6 ((s_hi - 1) / (1 + s_hi)) + (Q6 α s_hi - Q6 α 1)) / (31415926 / 10000000 : ℝ) := by
      rw [one_div_mul_eq_div]
      calc (∫ v in (1 : ℝ)..s, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) / Real.pi
          ≤ (∫ v in (1 : ℝ)..s, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) / (31415926 / 10000000 : ℝ) :=
            div_le_div_of_nonneg_left hI_pos (by norm_num) pi_lo
        _ ≤ (atanP6 ((s_hi - 1) / (1 + s_hi)) + (Q6 α s_hi - Q6 α 1)) / (31415926 / 10000000 : ℝ) :=
            div_le_div_of_nonneg_right hI_hi_step (by norm_num)
    linarith only [hG_lo, hnt2_lo, hdiv]
  · have hdiv : (atanP7 ((s_lo - 1) / (1 + s_lo)) + (Q7 α s_lo - Q7 α 1)) / (31415927 / 10000000 : ℝ) ≤
        (1 / Real.pi) * (∫ v in (1 : ℝ)..s, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) := by
      rw [one_div_mul_eq_div]
      calc (atanP7 ((s_lo - 1) / (1 + s_lo)) + (Q7 α s_lo - Q7 α 1)) / (31415927 / 10000000 : ℝ)
          ≤ (∫ v in (1 : ℝ)..s, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) / (31415927 / 10000000 : ℝ) :=
            div_le_div_of_nonneg_right hI_lo_step (by norm_num)
        _ ≤ (∫ v in (1 : ℝ)..s, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) / Real.pi :=
            div_le_div_of_nonneg_left hI_pos Real.pi_pos pi_hi
    linarith only [hG_hi, hnt2_hi, hdiv]

private lemma gaussianPair_bounds_gt_half {β b₀ s_lo s_hi nt_lo nt_hi G_lo G_hi : ℝ}
    (hβ0 : 1 / 2 < β) (hβ1 : β < 1)
    (hs0 : 0 < s_lo) (hs_lo : s_lo ≤ Real.sqrt ((1 - β) / β))
    (hs_hi : Real.sqrt ((1 - β) / β) ≤ s_hi) (hs1 : s_hi < 1)
    (hnt0 : 0 ≤ nt_lo) (hnt_lo : nt_lo ≤ normalTail (Real.sqrt 2 * (1 / 100 + b₀)))
    (hnt_hi : normalTail (Real.sqrt 2 * (1 / 100 + b₀)) ≤ nt_hi)
    (hI_nn : 0 ≤ atanP7 ((1 - s_hi) / (1 + s_hi)) +
      (Q7 ((1 / 100 + b₀) ^ 2) 1 - Q7 ((1 / 100 + b₀) ^ 2) s_hi))
    (hG_lo : G_lo ≤ nt_lo ^ 2 + (atanP7 ((1 - s_hi) / (1 + s_hi)) +
      (Q7 ((1 / 100 + b₀) ^ 2) 1 - Q7 ((1 / 100 + b₀) ^ 2) s_hi)) / (31415927 / 10000000 : ℝ))
    (hG_hi : nt_hi ^ 2 + (atanP6 ((1 - s_lo) / (1 + s_lo)) +
      (Q6 ((1 / 100 + b₀) ^ 2) 1 - Q6 ((1 / 100 + b₀) ^ 2) s_lo)) / (31415926 / 10000000 : ℝ) ≤ G_hi) :
    G_lo ≤ gaussianPair β b₀ ∧ gaussianPair β b₀ ≤ G_hi := by
  set t := Real.sqrt 2 * (1 / 100 + b₀)
  set s := Real.sqrt ((1 - β) / β)
  set α := (1 / 100 + b₀) ^ 2
  rw [gaussianPair_eq_K (by linarith) hβ1, K_eq_sub_integral]
  have hint_eq : (∫ v in (1 : ℝ)..s, Real.exp (-(1 + v ^ 2) * t ^ 2 / 2) / (1 + v ^ 2)) =
      ∫ v in (1 : ℝ)..s, Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2) := by
    refine intervalIntegral.integral_congr fun v _ => ?_
    congr 2; dsimp [t, α]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  rw [hint_eq, intervalIntegral.integral_symm (a := s) (b := 1), mul_neg, sub_neg_eq_add]
  have hI_lo_step : atanP7 ((1 - s_hi) / (1 + s_hi)) + (Q7 α 1 - Q7 α s_hi) ≤
      ∫ v in s..(1 : ℝ), Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2) := by
    have h1 := poly_le_integral_I (a := s_hi) (b := 1) (α := α)
      (lt_of_lt_of_le hs0 (le_trans hs_lo hs_hi)) hs1.le (sq_nonneg _)
    rw [mul_one] at h1
    exact h1.trans (integral_I_anti_left hs_hi)
  have hI_hi_step : (∫ v in s..(1 : ℝ), Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) ≤
      atanP6 ((1 - s_lo) / (1 + s_lo)) + (Q6 α 1 - Q6 α s_lo) := by
    have h1 := integral_I_le_poly (a := s_lo) (b := 1) (α := α) hs0
      (le_trans hs_lo (le_trans hs_hi hs1.le)) (sq_nonneg _)
    rw [mul_one] at h1
    exact (integral_I_anti_left hs_lo).trans h1
  have hI_pos : 0 ≤ ∫ v in s..(1 : ℝ), Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2) :=
    hI_nn.trans hI_lo_step
  have hnt2_lo : nt_lo ^ 2 ≤ (normalTail t) ^ 2 := pow_le_pow_left₀ hnt0 hnt_lo 2
  have hnt2_hi : (normalTail t) ^ 2 ≤ nt_hi ^ 2 :=
    pow_le_pow_left₀ (normalTail_pos _).le hnt_hi 2
  constructor
  · have hdiv : (atanP7 ((1 - s_hi) / (1 + s_hi)) + (Q7 α 1 - Q7 α s_hi)) / (31415927 / 10000000 : ℝ) ≤
        (1 / Real.pi) * (∫ v in s..(1 : ℝ), Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) := by
      rw [one_div_mul_eq_div]
      calc (atanP7 ((1 - s_hi) / (1 + s_hi)) + (Q7 α 1 - Q7 α s_hi)) / (31415927 / 10000000 : ℝ)
          ≤ (∫ v in s..(1 : ℝ), Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) / (31415927 / 10000000 : ℝ) :=
            div_le_div_of_nonneg_right hI_lo_step (by norm_num)
        _ ≤ (∫ v in s..(1 : ℝ), Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) / Real.pi :=
            div_le_div_of_nonneg_left hI_pos Real.pi_pos pi_hi
    linarith only [hG_lo, hnt2_lo, hdiv]
  · have hdiv : (1 / Real.pi) * (∫ v in s..(1 : ℝ), Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) ≤
        (atanP6 ((1 - s_lo) / (1 + s_lo)) + (Q6 α 1 - Q6 α s_lo)) / (31415926 / 10000000 : ℝ) := by
      rw [one_div_mul_eq_div]
      calc (∫ v in s..(1 : ℝ), Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) / Real.pi
          ≤ (∫ v in s..(1 : ℝ), Real.exp (-α * (1 + v ^ 2)) / (1 + v ^ 2)) / (31415926 / 10000000 : ℝ) :=
            div_le_div_of_nonneg_left hI_pos (by norm_num) pi_lo
        _ ≤ (atanP6 ((1 - s_lo) / (1 + s_lo)) + (Q6 α 1 - Q6 α s_lo)) / (31415926 / 10000000 : ℝ) :=
            div_le_div_of_nonneg_right hI_hi_step (by norm_num)
    linarith only [hG_hi, hnt2_hi, hdiv]

/- Small-`β` Master Lemma and General Interval Master Lemma -/

private lemma sq_le_max_of_mem_Icc {x lo hi M : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi)
    (hlo : lo ^ 2 ≤ M) (hhi : hi ^ 2 ≤ M) : x ^ 2 ≤ M := by
  rcases le_total 0 x with hx | hx
  · have : x ^ 2 ≤ hi ^ 2 := by nlinarith only [hx, h2]
    linarith only [this, hhi]
  · have : x ^ 2 ≤ lo ^ 2 := by nlinarith only [hx, h1]
    linarith only [this, hlo]

private lemma H_bin_mono_on_half :
    MonotoneOn (fun β : ℝ => -2 * Real.log 2 - 2 * β * Real.log β - 2 * (1 - β) * Real.log (1 - β))
      (Set.Ioo 0 (1 / 2)) := by
  have hd : ∀ β ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt (fun u => -2 * Real.log 2 - 2 * u * Real.log u - 2 * (1 - u) * Real.log (1 - u))
        (2 * Real.log ((1 - β) / β)) β := by
    intro β hβ
    have hβ0 : 0 < β := hβ.1
    have h1mb0 : 0 < 1 - β := by linarith [hβ.2]
    have hu : HasDerivAt (fun u : ℝ => 1 - u) (-1) β := by
      have h := (hasDerivAt_const β (1 : ℝ)).fun_sub (hasDerivAt_id' β)
      refine h.congr_deriv ?_; ring
    have hd_b : HasDerivAt (fun u => 2 * u * Real.log u) (2 * Real.log β + 2) β := by
      have h1 := ((hasDerivAt_id' β).const_mul (2 : ℝ)).fun_mul (Real.hasDerivAt_log hβ0.ne')
      refine h1.congr_deriv ?_; field_simp
    have hd_1mb : HasDerivAt (fun u => 2 * (1 - u) * Real.log (1 - u))
        (-2 * Real.log (1 - β) - 2) β := by
      have hlog : HasDerivAt (fun u => Real.log (1 - u)) ((1 - β)⁻¹ * (-1)) β :=
        (Real.hasDerivAt_log h1mb0.ne').comp β hu
      have h1 := (hu.const_mul (2 : ℝ)).fun_mul hlog
      refine h1.congr_deriv ?_; field_simp; ring
    have htot := ((hasDerivAt_const β (-2 * Real.log 2)).fun_sub hd_b).fun_sub hd_1mb
    refine htot.congr_deriv ?_
    rw [Real.log_div h1mb0.ne' hβ0.ne']
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 (1 / 2))
    (fun β hβ => (hd β hβ).continuousAt.continuousWithinAt)
    (fun β hβ => (hd β (interior_subset hβ)).differentiableAt.differentiableWithinAt)
    (fun β hβ => ?_)
  have hβ' : β ∈ Set.Ioo (0 : ℝ) (1 / 2) := interior_subset hβ
  rw [(hd β hβ').deriv]
  have h1 : 1 ≤ (1 - β) / β := by
    rw [one_le_div hβ'.1]; linarith [hβ'.2]
  have hlog : 0 ≤ Real.log ((1 - β) / β) := Real.log_nonneg h1
  linarith only [hlog]

private lemma rate_le_small_beta
    {b2 b0 nt_lo nt_hi l2_lo lb2_lo l1mb2_lo lnt_hi eb0_lo eb0_hi err_max : ℝ}
    (hb2_pos : 0 < b2) (hb2_half : b2 < 1 / 2)
    (hnt0 : 0 < nt_lo)
    (hnt : nt_lo ≤ normalTail (Real.sqrt 2 * (1 / 100 + b0)) ∧
      normalTail (Real.sqrt 2 * (1 / 100 + b0)) ≤ nt_hi)
    (hl2 : l2_lo ≤ Real.log 2) (hlb2 : lb2_lo ≤ Real.log b2) (hl1mb2 : l1mb2_lo ≤ Real.log (1 - b2))
    (hlnt : Real.log nt_hi ≤ lnt_hi)
    (heb0_lo : eb0_lo ≤ Real.exp (-((1 / 100 + b0) ^ 2)))
    (heb0_hi : Real.exp (-((1 / 100 + b0) ^ 2)) ≤ eb0_hi)
    (herr_lo : (b0 + (eb0_lo / (17724539 / 10000000 : ℝ)) * (1 - b2) / (2 * nt_hi)) ^ 2 ≤ err_max)
    (herr_hi : (b0 + (eb0_hi / (17724538 / 10000000 : ℝ)) * (1 - b2) / (2 * nt_lo)) ^ 2 ≤ err_max)
    (hfinal : -2 * l2_lo - 2 * b2 * lb2_lo - 2 * (1 - b2) * l1mb2_lo
      - 2 * b0 ^ 2 + 2 * (1 - b2) * lnt_hi + 2 * err_max ≤ -(2008 / 1000 : ℝ)) :
    ∀ β ∈ Set.Ioo (0 : ℝ) b2, ∀ a b : ℝ, rate β a b ≤ -(2008 / 1000 : ℝ) := by
  intro β hβ a b
  have hβ0 : 0 < β := hβ.1
  have hβ1 : β < 1 := by linarith only [hβ.2, hb2_half]
  have h1mb0 : 0 < 1 - β := by linarith only [hβ1]
  have h1mb1 : 1 - β < 1 := by linarith only [hβ0]
  have hH_le : -2 * Real.log 2 - 2 * β * Real.log β - 2 * (1 - β) * Real.log (1 - β) ≤
      -2 * Real.log 2 - 2 * b2 * Real.log b2 - 2 * (1 - b2) * Real.log (1 - b2) :=
    H_bin_mono_on_half ⟨hβ0, by linarith only [hβ.2, hb2_half]⟩ ⟨hb2_pos, hb2_half⟩ hβ.2.le
  have hH_ub : -2 * Real.log 2 - 2 * b2 * Real.log b2 - 2 * (1 - b2) * Real.log (1 - b2) ≤
      -2 * l2_lo - 2 * b2 * lb2_lo - 2 * (1 - b2) * l1mb2_lo := by
    have h1mb2 : 0 < 1 - b2 := by linarith only [hb2_half]
    nlinarith only [hl2, hlb2, hl1mb2, hb2_pos, h1mb2]
  have hFa : -2 * a ^ 2 + 2 * β * Real.log (gaussianPair β a) ≤ 0 := by
    have hlog : Real.log (gaussianPair β a) ≤ 0 :=
      Real.log_nonpos (gaussianPair_pos hβ0 hβ1 a).le (gaussianPair_le_one hβ0 hβ1 a)
    nlinarith only [sq_nonneg a, hβ0, hlog]
  set u0 := Real.sqrt 2 * (1 / 100 + b0)
  set u := Real.sqrt 2 * (1 / 100 + b)
  have hFb1 : 2 * (1 - β) * Real.log (gaussianPair (1 - β) b) ≤
      2 * (1 - b2) * Real.log (normalTail u) := by
    have hG_le : gaussianPair (1 - β) b ≤ normalTail u := gaussianPair_le_normalTail h1mb0 h1mb1 b
    have hlog1 : Real.log (gaussianPair (1 - β) b) ≤ Real.log (normalTail u) :=
      Real.log_le_log (gaussianPair_pos h1mb0 h1mb1 b) hG_le
    have hlog_np : Real.log (normalTail u) ≤ 0 :=
      Real.log_nonpos (normalTail_pos u).le (normalTail_le_one u)
    have h1 : 2 * (1 - β) * Real.log (gaussianPair (1 - β) b) ≤
        2 * (1 - β) * Real.log (normalTail u) :=
      mul_le_mul_of_nonneg_left hlog1 (by linarith only [h1mb0])
    have h2 : 2 * (1 - β) * Real.log (normalTail u) ≤ 2 * (1 - b2) * Real.log (normalTail u) := by
      nlinarith only [hβ.2, hlog_np]
    linarith only [h1, h2]
  have htan := normalTail_log_tangent u0 u
  set L := (Real.exp (-((1 / 100 + b0) ^ 2)) / Real.sqrt Real.pi) * (1 - b2) / (2 * normalTail u0)
  have hphi_simp : Real.sqrt 2 * phi u0 = Real.exp (-((1 / 100 + b0) ^ 2)) / Real.sqrt Real.pi := by
    unfold phi
    have husq : u0 ^ 2 = 2 * (1 / 100 + b0) ^ 2 := by
      dsimp [u0]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [husq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have harg : -(2 * (1 / 100 + b0) ^ 2) / 2 = -((1 / 100 + b0) ^ 2) := by ring
    rw [harg]
    field_simp
  have hFb2 : -2 * b ^ 2 + 2 * (1 - b2) * Real.log (normalTail u) ≤
      -2 * b0 ^ 2 + 2 * (1 - b2) * Real.log (normalTail u0) + 2 * (b0 + L) ^ 2 := by
    have hdiff : u - u0 = Real.sqrt 2 * (b - b0) := by dsimp [u, u0]; ring
    have hslope : 2 * (1 - b2) * ((phi u0 / normalTail u0) * (u - u0)) = 4 * L * (b - b0) := by
      rw [hdiff]; dsimp [L]; rw [← hphi_simp]; ring
    have h1mb2 : 0 ≤ 2 * (1 - b2) := by linarith only [hb2_half]
    have hmul := mul_le_mul_of_nonneg_left htan h1mb2
    have hsq : 0 ≤ 2 * (b + L) ^ 2 := by positivity
    nlinarith only [hmul, hslope, hsq]
  have hnt_hi_pos : 0 < nt_hi := lt_of_lt_of_le (normalTail_pos u0) hnt.2
  have h1mb2_pos : 0 < 1 - b2 := by linarith only [hb2_half]
  have hL_lo : (eb0_lo / (17724539 / 10000000 : ℝ)) * (1 - b2) / (2 * nt_hi) ≤ L := by
    dsimp [L]
    have h1 : eb0_lo / (17724539 / 10000000 : ℝ) ≤ Real.exp (-((1 / 100 + b0) ^ 2)) / Real.sqrt Real.pi := by
      calc eb0_lo / (17724539 / 10000000 : ℝ)
          ≤ Real.exp (-((1 / 100 + b0) ^ 2)) / (17724539 / 10000000 : ℝ) :=
            div_le_div_of_nonneg_right heb0_lo (by norm_num)
        _ ≤ Real.exp (-((1 / 100 + b0) ^ 2)) / Real.sqrt Real.pi :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr Real.pi_pos) sqrt_pi_hi
    calc (eb0_lo / (17724539 / 10000000 : ℝ)) * (1 - b2) / (2 * nt_hi)
        ≤ (Real.exp (-((1 / 100 + b0) ^ 2)) / Real.sqrt Real.pi) * (1 - b2) / (2 * nt_hi) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h1mb2_pos.le) (by positivity)
      _ ≤ (Real.exp (-((1 / 100 + b0) ^ 2)) / Real.sqrt Real.pi) * (1 - b2) / (2 * normalTail u0) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) h1mb2_pos.le)
            (mul_pos (by norm_num) (normalTail_pos u0)) (by linarith only [hnt.2])
  have hL_hi : L ≤ (eb0_hi / (17724538 / 10000000 : ℝ)) * (1 - b2) / (2 * nt_lo) := by
    dsimp [L]
    have h1 : Real.exp (-((1 / 100 + b0) ^ 2)) / Real.sqrt Real.pi ≤ eb0_hi / (17724538 / 10000000 : ℝ) := by
      calc Real.exp (-((1 / 100 + b0) ^ 2)) / Real.sqrt Real.pi
          ≤ Real.exp (-((1 / 100 + b0) ^ 2)) / (17724538 / 10000000 : ℝ) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) sqrt_pi_lo
        _ ≤ eb0_hi / (17724538 / 10000000 : ℝ) :=
            div_le_div_of_nonneg_right heb0_hi (by norm_num)
    calc (Real.exp (-((1 / 100 + b0) ^ 2)) / Real.sqrt Real.pi) * (1 - b2) / (2 * normalTail u0)
        ≤ (Real.exp (-((1 / 100 + b0) ^ 2)) / Real.sqrt Real.pi) * (1 - b2) / (2 * nt_lo) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hnt.1])
      _ ≤ (eb0_hi / (17724538 / 10000000 : ℝ)) * (1 - b2) / (2 * nt_lo) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h1mb2_pos.le) (by positivity)
  have herr_bd : (b0 + L) ^ 2 ≤ err_max :=
    sq_le_max_of_mem_Icc (by linarith only [hL_lo]) (by linarith only [hL_hi]) herr_lo herr_hi
  have hlnt_bd : Real.log (normalTail u0) ≤ lnt_hi :=
    (Real.log_le_log (normalTail_pos u0) hnt.2).trans hlnt
  have hrate_eq : rate β a b =
      (-2 * Real.log 2 - 2 * β * Real.log β - 2 * (1 - β) * Real.log (1 - β)) +
      (-2 * a ^ 2 + 2 * β * Real.log (gaussianPair β a)) +
      (-2 * b ^ 2 + 2 * (1 - β) * Real.log (gaussianPair (1 - β) b)) := by
    unfold rate; ring
  rw [hrate_eq]
  have hlast : 2 * (1 - b2) * Real.log (normalTail u0) ≤ 2 * (1 - b2) * lnt_hi :=
    mul_le_mul_of_nonneg_left hlnt_bd (by linarith only [h1mb2_pos])
  linarith only [hH_le, hH_ub, hFa, hFb1, hFb2, herr_bd, hlast, hfinal]

private lemma rate_monotone_on_Icc
    {b1 b2 a0 b0 : ℝ}
    (hb1 : 0 < b1) (hb12 : b1 ≤ b2) (hb2 : b2 < 1 / 2)
    {Gb1_lo Gb2_hi G1mb1_hi G1mb2_lo : ℝ}
    (hGb1_pos : 0 < Gb1_lo) (hGb1_lo : Gb1_lo ≤ gaussianPair b1 a0)
    (hGb2_hi : gaussianPair b2 a0 ≤ Gb2_hi)
    (hG1mb1_hi : gaussianPair (1 - b1) b0 ≤ G1mb1_hi)
    (hG1mb2_pos : 0 < G1mb2_lo) (hG1mb2_lo : G1mb2_lo ≤ gaussianPair (1 - b2) b0)
    {s1_hi : ℝ} (hs1_pos : 0 < s1_hi) (hs1_hi : Real.sqrt ((1 - b1) / b1) ≤ s1_hi)
    {l_ratio_lo l_Gb1_lo l_G1mb1_hi : ℝ}
    (hl_ratio : l_ratio_lo ≤ Real.log ((1 - b2) / b2))
    (hl_Gb1 : l_Gb1_lo ≤ Real.log Gb1_lo)
    (hl_G1mb1 : Real.log G1mb1_hi ≤ l_G1mb1_hi)
    {ea_b1_lo eb_1mb1_hi : ℝ}
    (hea_b1_nn : 0 ≤ ea_b1_lo) (hea_b1 : ea_b1_lo ≤ Real.exp (-((1 / 100 + a0) ^ 2) / b1))
    (heb_1mb1 : Real.exp (-((1 / 100 + b0) ^ 2) / (1 - b1)) ≤ eb_1mb1_hi)
    (hdr_pos : 0 ≤ 2 * l_ratio_lo + 2 * l_Gb1_lo - 2 * l_G1mb1_hi
      + (1 / s1_hi) * ea_b1_lo / ((31415927 / 10000000 : ℝ) * Gb2_hi)
      - s1_hi * eb_1mb1_hi / ((31415926 / 10000000 : ℝ) * G1mb2_lo)) :
    MonotoneOn (fun u => rate u a0 b0) (Set.Icc b1 b2) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc b1 b2)
    (fun u hu => (hasDerivAt_rate_beta (lt_of_lt_of_le hb1 hu.1)
      (by linarith only [hu.2, hb2]) a0 b0).continuousAt.continuousWithinAt)
    (fun u hu => (hasDerivAt_rate_beta (lt_of_lt_of_le hb1 (interior_subset hu).1)
      (by linarith only [(interior_subset hu).2, hb2]) a0 b0).differentiableAt.differentiableWithinAt)
    (fun u hu => ?_)
  rw [interior_Icc] at hu
  have hu0 : 0 < u := lt_of_lt_of_le hb1 hu.1.le
  have hu1 : u < 1 := by linarith only [hu.2, hb2]
  rw [(hasDerivAt_rate_beta hu0 hu1 a0 b0).deriv]
  have hGb_lo : Gb1_lo ≤ gaussianPair u a0 :=
    hGb1_lo.trans (gaussianPair_mono_beta hb1 hu.1.le hu1 a0)
  have hGb_hi : gaussianPair u a0 ≤ Gb2_hi :=
    (gaussianPair_mono_beta hu0 hu.2.le (by linarith only [hb2]) a0).trans hGb2_hi
  have hG1mb_lo : G1mb2_lo ≤ gaussianPair (1 - u) b0 :=
    hG1mb2_lo.trans (gaussianPair_mono_beta (by linarith only [hb2]) (by linarith only [hu.2])
      (by linarith only [hu0]) b0)
  have hG1mb_hi : gaussianPair (1 - u) b0 ≤ G1mb1_hi :=
    (gaussianPair_mono_beta (by linarith only [hu1]) (by linarith only [hu.1])
      (by linarith only [hb1]) b0).trans hG1mb1_hi
  have hb2_pos : 0 < b2 := lt_of_lt_of_le hb1 hb12
  have ht1 : l_ratio_lo ≤ Real.log ((1 - u) / u) := by
    refine hl_ratio.trans (Real.log_le_log (div_pos (by linarith only [hb2]) hb2_pos) ?_)
    rw [div_le_div_iff₀ hb2_pos hu0]
    nlinarith only [hu.2]
  have ht2 : l_Gb1_lo ≤ Real.log (gaussianPair u a0) :=
    hl_Gb1.trans (Real.log_le_log hGb1_pos hGb_lo)
  have ht3 : Real.log (gaussianPair (1 - u) b0) ≤ l_G1mb1_hi :=
    (Real.log_le_log (gaussianPair_pos (by linarith only [hu1]) (by linarith only [hu0]) b0)
      hG1mb_hi).trans hl_G1mb1
  have hsq_lo : 1 / s1_hi ≤ Real.sqrt (u / (1 - u)) := by
    have hsq1 : 1 / Real.sqrt ((1 - b1) / b1) = Real.sqrt (b1 / (1 - b1)) := by
      rw [Real.sqrt_div (by linarith only [hb12, hb2] : 0 ≤ 1 - b1), Real.sqrt_div hb1.le, one_div_div]
    calc 1 / s1_hi
        ≤ 1 / Real.sqrt ((1 - b1) / b1) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (div_pos (by linarith only [hb12, hb2]) hb1)) hs1_hi
      _ = Real.sqrt (b1 / (1 - b1)) := hsq1
      _ ≤ Real.sqrt (u / (1 - u)) := Real.sqrt_le_sqrt (by
          rw [div_le_div_iff₀ (by linarith only [hb12, hb2]) (by linarith only [hu1])]
          nlinarith only [hu.1])
  have hsq_hi : Real.sqrt ((1 - u) / u) ≤ s1_hi := by
    refine (Real.sqrt_le_sqrt ?_).trans hs1_hi
    rw [div_le_div_iff₀ hu0 hb1]; nlinarith only [hu.1]
  have hea_le : ea_b1_lo ≤ Real.exp (-((1 / 100 + a0) ^ 2) / u) := by
    refine hea_b1.trans (Real.exp_le_exp.mpr ?_)
    have hdiv : (1 / 100 + a0) ^ 2 / u ≤ (1 / 100 + a0) ^ 2 / b1 :=
      div_le_div_of_nonneg_left (sq_nonneg _) hb1 hu.1.le
    rw [neg_div, neg_div]
    linarith only [hdiv]
  have heb_le : Real.exp (-((1 / 100 + b0) ^ 2) / (1 - u)) ≤ eb_1mb1_hi := by
    refine (Real.exp_le_exp.mpr ?_).trans heb_1mb1
    have hdiv : (1 / 100 + b0) ^ 2 / (1 - b1) ≤ (1 / 100 + b0) ^ 2 / (1 - u) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by linarith only [hu1]) (by linarith only [hu.1])
    rw [neg_div, neg_div]
    linarith only [hdiv]
  have hGb2_hi_pos : 0 < Gb2_hi := lt_of_lt_of_le (gaussianPair_pos hu0 hu1 a0) hGb_hi
  have ht4 : (1 / s1_hi) * ea_b1_lo / ((31415927 / 10000000 : ℝ) * Gb2_hi) ≤
      (1 / Real.pi) * Real.sqrt (u / (1 - u)) * Real.exp (-((1 / 100 + a0) ^ 2) / u) /
        gaussianPair u a0 := by
    have hnum : (1 / s1_hi) * ea_b1_lo ≤
        Real.sqrt (u / (1 - u)) * Real.exp (-((1 / 100 + a0) ^ 2) / u) :=
      mul_le_mul hsq_lo hea_le hea_b1_nn (Real.sqrt_nonneg _)
    have hden : Real.pi * gaussianPair u a0 ≤ (31415927 / 10000000 : ℝ) * Gb2_hi :=
      mul_le_mul pi_hi hGb_hi (gaussianPair_pos hu0 hu1 a0).le (by norm_num)
    have hrew : (1 / Real.pi) * Real.sqrt (u / (1 - u)) *
        Real.exp (-((1 / 100 + a0) ^ 2) / u) / gaussianPair u a0 =
        (Real.sqrt (u / (1 - u)) * Real.exp (-((1 / 100 + a0) ^ 2) / u)) /
          (Real.pi * gaussianPair u a0) := by ring
    rw [hrew]
    calc (1 / s1_hi) * ea_b1_lo / ((31415927 / 10000000 : ℝ) * Gb2_hi)
        ≤ (Real.sqrt (u / (1 - u)) * Real.exp (-((1 / 100 + a0) ^ 2) / u)) /
            ((31415927 / 10000000 : ℝ) * Gb2_hi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (Real.sqrt (u / (1 - u)) * Real.exp (-((1 / 100 + a0) ^ 2) / u)) /
            (Real.pi * gaussianPair u a0) :=
          div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
            (mul_pos Real.pi_pos (gaussianPair_pos hu0 hu1 a0)) hden
  have ht5 : (1 / Real.pi) * Real.sqrt ((1 - u) / u) *
        Real.exp (-((1 / 100 + b0) ^ 2) / (1 - u)) / gaussianPair (1 - u) b0 ≤
      s1_hi * eb_1mb1_hi / ((31415926 / 10000000 : ℝ) * G1mb2_lo) := by
    have hnum : Real.sqrt ((1 - u) / u) * Real.exp (-((1 / 100 + b0) ^ 2) / (1 - u)) ≤
        s1_hi * eb_1mb1_hi :=
      mul_le_mul hsq_hi heb_le (Real.exp_pos _).le hs1_pos.le
    have hden : (31415926 / 10000000 : ℝ) * G1mb2_lo ≤ Real.pi * gaussianPair (1 - u) b0 :=
      mul_le_mul pi_lo hG1mb_lo hG1mb2_pos.le Real.pi_pos.le
    have hrew : (1 / Real.pi) * Real.sqrt ((1 - u) / u) *
        Real.exp (-((1 / 100 + b0) ^ 2) / (1 - u)) / gaussianPair (1 - u) b0 =
        (Real.sqrt ((1 - u) / u) * Real.exp (-((1 / 100 + b0) ^ 2) / (1 - u))) /
          (Real.pi * gaussianPair (1 - u) b0) := by ring
    rw [hrew]
    calc (Real.sqrt ((1 - u) / u) * Real.exp (-((1 / 100 + b0) ^ 2) / (1 - u))) /
            (Real.pi * gaussianPair (1 - u) b0)
        ≤ (Real.sqrt ((1 - u) / u) * Real.exp (-((1 / 100 + b0) ^ 2) / (1 - u))) /
            ((31415926 / 10000000 : ℝ) * G1mb2_lo) :=
          div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
            (by positivity) hden
      _ ≤ s1_hi * eb_1mb1_hi / ((31415926 / 10000000 : ℝ) * G1mb2_lo) :=
          div_le_div_of_nonneg_right hnum (by positivity)
  linarith only [hdr_pos, ht1, ht2, ht3, ht4, ht5]

private lemma err_L_bound_on_Icc
    {b1 b2 a0 Gb1_lo Gb2_hi nt_lo nt_hi e0_lo e0_hi err_max : ℝ}
    (hb1 : 0 < b1) (hb12 : b1 ≤ b2) (hb2 : b2 < 1) (ha0 : 1 / 100 + a0 < 0)
    (hGb1_pos : 0 < Gb1_lo) (hGb1_lo : Gb1_lo ≤ gaussianPair b1 a0)
    (hGb2_hi : gaussianPair b2 a0 ≤ Gb2_hi)
    (hnt_nn : 0 ≤ nt_lo)
    (hnt_lo : nt_lo ≤ normalTail (Real.sqrt ((1 - b2) / b2) * (Real.sqrt 2 * (1 / 100 + a0))))
    (hnt_hi : normalTail (Real.sqrt ((1 - b1) / b1) * (Real.sqrt 2 * (1 / 100 + a0))) ≤ nt_hi)
    (he0_lo : e0_lo ≤ Real.exp (-((1 / 100 + a0) ^ 2)))
    (he0_hi : Real.exp (-((1 / 100 + a0) ^ 2)) ≤ e0_hi)
    (hsq_lo : (a0 + (e0_lo / (17724539 / 10000000 : ℝ)) * b1 * nt_lo / Gb2_hi) ^ 2 ≤ err_max)
    (hsq_hi : (a0 + (e0_hi / (17724538 / 10000000 : ℝ)) * b2 * nt_hi / Gb1_lo) ^ 2 ≤ err_max)
    {β : ℝ} (hβ : β ∈ Set.Icc b1 b2) :
    (a0 + (Real.exp (-((1 / 100 + a0) ^ 2)) / Real.sqrt Real.pi) * β *
      normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + a0))) /
        gaussianPair β a0) ^ 2 ≤ err_max := by
  have hβ0 : 0 < β := lt_of_lt_of_le hb1 hβ.1
  have hβ1 : β < 1 := lt_of_le_of_lt hβ.2 hb2
  have hb2_pos : 0 < b2 := lt_of_lt_of_le hb1 hb12
  have hGb_lo : Gb1_lo ≤ gaussianPair β a0 :=
    hGb1_lo.trans (gaussianPair_mono_beta hb1 hβ.1 hβ1 a0)
  have hGb_hi : gaussianPair β a0 ≤ Gb2_hi :=
    (gaussianPair_mono_beta hβ0 hβ.2 hb2 a0).trans hGb2_hi
  have hGb2_hi_pos : 0 < Gb2_hi := lt_of_lt_of_le (gaussianPair_pos hβ0 hβ1 a0) hGb_hi
  have ht0_neg : Real.sqrt 2 * (1 / 100 + a0) < 0 :=
    mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num)) ha0
  have hnt_a_lo : nt_lo ≤ normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + a0))) := by
    refine hnt_lo.trans (normalTail_antitone ?_)
    have hs_le : Real.sqrt ((1 - b2) / b2) ≤ Real.sqrt ((1 - β) / β) :=
      Real.sqrt_le_sqrt (by rw [div_le_div_iff₀ hb2_pos hβ0]; nlinarith only [hβ.2])
    exact mul_le_mul_of_nonpos_right hs_le ht0_neg.le
  have hnt_a_hi : normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + a0))) ≤ nt_hi := by
    refine (normalTail_antitone ?_).trans hnt_hi
    have hs_le : Real.sqrt ((1 - β) / β) ≤ Real.sqrt ((1 - b1) / b1) :=
      Real.sqrt_le_sqrt (by rw [div_le_div_iff₀ hβ0 hb1]; nlinarith only [hβ.1])
    exact mul_le_mul_of_nonpos_right hs_le ht0_neg.le
  have hL_lo : (e0_lo / (17724539 / 10000000 : ℝ)) * b1 * nt_lo / Gb2_hi ≤
      (Real.exp (-((1 / 100 + a0) ^ 2)) / Real.sqrt Real.pi) * β *
        normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + a0))) / gaussianPair β a0 := by
    have h1 : e0_lo / (17724539 / 10000000 : ℝ) ≤ Real.exp (-((1 / 100 + a0) ^ 2)) / Real.sqrt Real.pi := by
      calc e0_lo / (17724539 / 10000000 : ℝ)
          ≤ Real.exp (-((1 / 100 + a0) ^ 2)) / (17724539 / 10000000 : ℝ) :=
            div_le_div_of_nonneg_right he0_lo (by norm_num)
        _ ≤ Real.exp (-((1 / 100 + a0) ^ 2)) / Real.sqrt Real.pi :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr Real.pi_pos) sqrt_pi_hi
    have hnum : (e0_lo / (17724539 / 10000000 : ℝ)) * b1 * nt_lo ≤
        (Real.exp (-((1 / 100 + a0) ^ 2)) / Real.sqrt Real.pi) * β *
          normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + a0))) :=
      mul_le_mul (mul_le_mul h1 hβ.1 hb1.le (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)))
        hnt_a_lo hnt_nn (mul_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hβ0.le)
    calc (e0_lo / (17724539 / 10000000 : ℝ)) * b1 * nt_lo / Gb2_hi
        ≤ (Real.exp (-((1 / 100 + a0) ^ 2)) / Real.sqrt Real.pi) * β *
            normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + a0))) / Gb2_hi :=
          div_le_div_of_nonneg_right hnum hGb2_hi_pos.le
      _ ≤ _ := div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hβ0.le)
            (normalTail_pos _).le)
          (gaussianPair_pos hβ0 hβ1 a0) hGb_hi
  have hL_hi : (Real.exp (-((1 / 100 + a0) ^ 2)) / Real.sqrt Real.pi) * β *
        normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + a0))) / gaussianPair β a0 ≤
      (e0_hi / (17724538 / 10000000 : ℝ)) * b2 * nt_hi / Gb1_lo := by
    have h1 : Real.exp (-((1 / 100 + a0) ^ 2)) / Real.sqrt Real.pi ≤ e0_hi / (17724538 / 10000000 : ℝ) := by
      calc Real.exp (-((1 / 100 + a0) ^ 2)) / Real.sqrt Real.pi
          ≤ Real.exp (-((1 / 100 + a0) ^ 2)) / (17724538 / 10000000 : ℝ) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) sqrt_pi_lo
        _ ≤ e0_hi / (17724538 / 10000000 : ℝ) :=
            div_le_div_of_nonneg_right he0_hi (by norm_num)
    have he0_hi_nn : 0 ≤ e0_hi := le_trans (Real.exp_pos _).le he0_hi
    have hnum : (Real.exp (-((1 / 100 + a0) ^ 2)) / Real.sqrt Real.pi) * β *
          normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + a0))) ≤
        (e0_hi / (17724538 / 10000000 : ℝ)) * b2 * nt_hi :=
      mul_le_mul (mul_le_mul h1 hβ.2 hβ0.le (by positivity))
        hnt_a_hi (normalTail_pos _).le (by positivity)
    calc (Real.exp (-((1 / 100 + a0) ^ 2)) / Real.sqrt Real.pi) * β *
            normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + a0))) / gaussianPair β a0
        ≤ (Real.exp (-((1 / 100 + a0) ^ 2)) / Real.sqrt Real.pi) * β *
            normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + a0))) / Gb1_lo :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hβ0.le)
              (normalTail_pos _).le)
            hGb1_pos hGb_lo
      _ ≤ _ := div_le_div_of_nonneg_right hnum hGb1_pos.le
  exact sq_le_max_of_mem_Icc (by linarith only [hL_lo]) (by linarith only [hL_hi]) hsq_lo hsq_hi

private lemma rate_le_on_Icc
    {b1 b2 a0 b0 : ℝ}
    (hb1 : 0 < b1) (hb12 : b1 ≤ b2) (hb2 : b2 < 1 / 2)
    {Gb2_hi G1mb2_hi : ℝ}
    (hGb2_hi : gaussianPair b2 a0 ≤ Gb2_hi)
    (hG1mb2_hi : gaussianPair (1 - b2) b0 ≤ G1mb2_hi)
    (hmono : MonotoneOn (fun u => rate u a0 b0) (Set.Icc b1 b2))
    {ea_max eb_max : ℝ}
    (hea : ∀ β ∈ Set.Icc b1 b2,
      (a0 + (Real.exp (-((1 / 100 + a0) ^ 2)) / Real.sqrt Real.pi) * β *
        normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + a0))) /
          gaussianPair β a0) ^ 2 ≤ ea_max)
    (heb : ∀ β ∈ Set.Icc b1 b2,
      (b0 + (Real.exp (-((1 / 100 + b0) ^ 2)) / Real.sqrt Real.pi) * (1 - β) *
        normalTail (Real.sqrt ((1 - (1 - β)) / (1 - β)) * (Real.sqrt 2 * (1 / 100 + b0))) /
          gaussianPair (1 - β) b0) ^ 2 ≤ eb_max)
    {l2_lo lb2_lo l1mb2_lo l_Gb2_hi l_G1mb2_hi : ℝ}
    (hl2 : l2_lo ≤ Real.log 2)
    (hlb2 : lb2_lo ≤ Real.log b2)
    (hl1mb2 : l1mb2_lo ≤ Real.log (1 - b2))
    (hl_Gb2 : Real.log Gb2_hi ≤ l_Gb2_hi)
    (hl_G1mb2 : Real.log G1mb2_hi ≤ l_G1mb2_hi)
    (hfinal : -2 * l2_lo - 2 * b2 * lb2_lo - 2 * (1 - b2) * l1mb2_lo
      - 2 * a0 ^ 2 - 2 * b0 ^ 2 + 2 * b2 * l_Gb2_hi + 2 * (1 - b2) * l_G1mb2_hi
      + 2 * ea_max + 2 * eb_max ≤ -(2008 / 1000 : ℝ)) :
    ∀ β ∈ Set.Icc b1 b2, ∀ a b : ℝ, rate β a b ≤ -(2008 / 1000 : ℝ) := by
  intro β hβ a b
  have hβ0 : 0 < β := lt_of_lt_of_le hb1 hβ.1
  have hβ1 : β < 1 := by linarith only [hβ.2, hb2]
  have h1mb0 : 0 < 1 - β := by linarith only [hβ1]
  have h1mb1 : 1 - β < 1 := by linarith only [hβ0]
  have hFa := F_le_tangent_bound hβ0 hβ1 a0 a
  have hFb := F_le_tangent_bound h1mb0 h1mb1 b0 b
  have hrate_split : rate β a b ≤ rate β a0 b0 + 2 * ea_max + 2 * eb_max := by
    have h1 := hea β hβ
    have h2 := heb β hβ
    unfold rate at *
    linarith only [hFa, hFb, h1, h2]
  have hrate_b2 : rate β a0 b0 ≤ rate b2 a0 b0 := hmono hβ ⟨hb12, le_rfl⟩ hβ.2
  have hb2_pos : 0 < b2 := lt_of_lt_of_le hb1 hb12
  have h1mb2_pos : 0 < 1 - b2 := by linarith only [hb2]
  have hrate_b2_ub : rate b2 a0 b0 ≤
      -2 * l2_lo - 2 * b2 * lb2_lo - 2 * (1 - b2) * l1mb2_lo
      - 2 * a0 ^ 2 - 2 * b0 ^ 2 + 2 * b2 * l_Gb2_hi + 2 * (1 - b2) * l_G1mb2_hi := by
    unfold rate
    have hlogG1 : Real.log (gaussianPair b2 a0) ≤ l_Gb2_hi :=
      (Real.log_le_log (gaussianPair_pos hb2_pos (by linarith only [hb2]) a0) hGb2_hi).trans hl_Gb2
    have hlogG2 : Real.log (gaussianPair (1 - b2) b0) ≤ l_G1mb2_hi :=
      (Real.log_le_log (gaussianPair_pos h1mb2_pos (by linarith only [hb2_pos]) b0) hG1mb2_hi).trans hl_G1mb2
    nlinarith only [hl2, hlb2, hl1mb2, hlogG1, hlogG2, hb2_pos, h1mb2_pos]
  linarith only [hrate_split, hrate_b2, hrate_b2_ub, hfinal]


/- Section 5: Verified Rational Certificates and Main Theorem -/

private lemma log_two_lo : (693147 / 1000000 : ℝ) ≤ Real.log 2 :=
  le_log_of_nonneg (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num)

private lemma nt_a1 : (59499 / 100000 : ℝ) ≤ normalTail (Real.sqrt 2 * (1 / 100 + (-9 / 50 : ℝ))) ∧
    normalTail (Real.sqrt 2 * (1 / 100 + (-9 / 50 : ℝ))) ≤ (119 / 200 : ℝ) :=
  normalTail_neg_bounds (c_lo := (48083259 / 200000000 : ℝ)) (c_hi := (30052039 / 125000000 : ℝ))
    (by norm_num) (by linarith only [sqrt_two_lo]) (by linarith only [sqrt_two_hi])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma exp_a1_lo : (97151 / 100000 : ℝ) ≤ Real.exp (-((1 / 100 + (-9 / 50 : ℝ)) ^ 2)) := by
  have h := expP7_le_exp_neg (y := (289 / 10000 : ℝ)) (by norm_num)
  have hEq : -((1 / 100 + (-9 / 50 : ℝ)) ^ 2) = -(289 / 10000 : ℝ) := by norm_num
  rw [hEq]; exact le_trans (by unfold expP7; norm_num) h

private lemma exp_a1_hi : Real.exp (-((1 / 100 + (-9 / 50 : ℝ)) ^ 2)) ≤ (3036 / 3125 : ℝ) := by
  have h := exp_neg_le_expP6 (y := (289 / 10000 : ℝ)) (by norm_num)
  have hEq : -((1 / 100 + (-9 / 50 : ℝ)) ^ 2) = -(289 / 10000 : ℝ) := by norm_num
  rw [hEq]; exact le_trans h (by unfold expP6; norm_num)

private lemma nt_a2 : (684179 / 1000000 : ℝ) ≤ normalTail (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ))) ∧
    normalTail (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ))) ≤ (34209 / 50000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (958836753 / 2000000000 : ℝ)) (c_hi := (599273013 / 1250000000 : ℝ))
    (by norm_num) (by linarith only [sqrt_two_lo]) (by linarith only [sqrt_two_hi])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma exp_a2_lo : (222859 / 250000 : ℝ) ≤ Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2)) := by
  have h := expP7_le_exp_neg (y := (114921 / 1000000 : ℝ)) (by norm_num)
  have hEq : -((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) = -(114921 / 1000000 : ℝ) := by norm_num
  rw [hEq]; exact le_trans (by unfold expP7; norm_num) h

private lemma exp_a2_hi : Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2)) ≤ (891437 / 1000000 : ℝ) := by
  have h := exp_neg_le_expP6 (y := (114921 / 1000000 : ℝ)) (by norm_num)
  have hEq : -((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) = -(114921 / 1000000 : ℝ) := by norm_num
  rw [hEq]; exact le_trans h (by unfold expP6; norm_num)

private lemma nt_b0 : (139131 / 200000 : ℝ) ≤ normalTail (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ))) ∧
    normalTail (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ))) ≤ (86957 / 125000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (511945287 / 1000000000 : ℝ)) (c_hi := (319965827 / 625000000 : ℝ))
    (by norm_num) (by linarith only [sqrt_two_lo]) (by linarith only [sqrt_two_hi])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma exp_b0_lo : (877179 / 1000000 : ℝ) ≤ Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2)) := by
  have h := expP7_le_exp_neg (y := (32761 / 250000 : ℝ)) (by norm_num)
  have hEq : -((1 / 100 + (-93 / 250 : ℝ)) ^ 2) = -(32761 / 250000 : ℝ) := by norm_num
  rw [hEq]; exact le_trans (by unfold expP7; norm_num) h

private lemma exp_b0_hi : Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2)) ≤ (43859 / 50000 : ℝ) := by
  have h := exp_neg_le_expP6 (y := (32761 / 250000 : ℝ)) (by norm_num)
  have hEq : -((1 / 100 + (-93 / 250 : ℝ)) ^ 2) = -(32761 / 250000 : ℝ) := by norm_num
  rw [hEq]; exact le_trans h (by unfold expP6; norm_num)

private lemma case_small_beta : ∀ β ∈ Set.Ioo (0 : ℝ) (1 / 25 : ℝ), ∀ a b : ℝ, rate β a b ≤ -(2008 / 1000 : ℝ) := by
  refine rate_le_small_beta (b2 := (1 / 25 : ℝ)) (b0 := (-93 / 250 : ℝ))
    (nt_lo := (139131 / 200000 : ℝ)) (nt_hi := (86957 / 125000 : ℝ))
    (l2_lo := (693147 / 1000000 : ℝ)) (lb2_lo := (-321923 / 100000 : ℝ)) (l1mb2_lo := (-4083 / 100000 : ℝ))
    (lnt_hi := (-36289 / 100000 : ℝ)) (eb0_lo := (877179 / 1000000 : ℝ)) (eb0_hi := (43859 / 50000 : ℝ))
    (err_max := (47 / 50000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) nt_b0 log_two_lo
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    exp_b0_lo exp_b0_hi (by norm_num) (by norm_num) (by norm_num)

private lemma s_p0 : (489897 / 100000 : ℝ) ≤ Real.sqrt ((1 - (1 / 25 : ℝ)) / (1 / 25 : ℝ)) ∧
    Real.sqrt ((1 - (1 / 25 : ℝ)) / (1 / 25 : ℝ)) ≤ (244949 / 50000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma sp_p0 : (5103 / 25000 : ℝ) ≤ Real.sqrt ((1 - (1 - (1 / 25 : ℝ))) / (1 - (1 / 25 : ℝ))) ∧
    Real.sqrt ((1 - (1 - (1 / 25 : ℝ))) / (1 - (1 / 25 : ℝ))) ≤ (20413 / 100000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma G1mb_p0 : (3997 / 6250 : ℝ) ≤ gaussianPair (1 - (1 / 25 : ℝ)) (-93 / 250 : ℝ) ∧
    gaussianPair (1 - (1 / 25 : ℝ)) (-93 / 250 : ℝ) ≤ (63957 / 100000 : ℝ) :=
  gaussianPair_bounds_gt_half (s_lo := (5103 / 25000 : ℝ)) (s_hi := (20413 / 100000 : ℝ))
    (nt_lo := (139131 / 200000 : ℝ)) (nt_hi := (86957 / 125000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) sp_p0.1 sp_p0.2 (by norm_num)
    (by norm_num) nt_b0.1 nt_b0.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)

private lemma nt_us_p0 : (54161 / 100000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (1 - (1 / 25 : ℝ))) / (1 - (1 / 25 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (1 - (1 / 25 : ℝ))) / (1 - (1 / 25 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ≤ (27081 / 50000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (2612456799561 / 25000000000000 : ℝ)) (c_hi := (6531462426551 / 62500000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [sp_p0.1, sqrt_two_lo])
    (by have h := mul_le_mul sp_p0.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma s_p1 : (84779 / 25000 : ℝ) ≤ Real.sqrt ((1 - (2 / 25 : ℝ)) / (2 / 25 : ℝ)) ∧
    Real.sqrt ((1 - (2 / 25 : ℝ)) / (2 / 25 : ℝ)) ≤ (339117 / 100000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma sp_p1 : (1843 / 6250 : ℝ) ≤ Real.sqrt ((1 - (1 - (2 / 25 : ℝ))) / (1 - (2 / 25 : ℝ))) ∧
    Real.sqrt ((1 - (1 - (2 / 25 : ℝ))) / (1 - (2 / 25 : ℝ))) ≤ (29489 / 100000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma G1mb_p1 : (15397 / 25000 : ℝ) ≤ gaussianPair (1 - (2 / 25 : ℝ)) (-93 / 250 : ℝ) ∧
    gaussianPair (1 - (2 / 25 : ℝ)) (-93 / 250 : ℝ) ≤ (61589 / 100000 : ℝ) :=
  gaussianPair_bounds_gt_half (s_lo := (1843 / 6250 : ℝ)) (s_hi := (29489 / 100000 : ℝ))
    (nt_lo := (139131 / 200000 : ℝ)) (nt_hi := (86957 / 125000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) sp_p1.1 sp_p1.2 (by norm_num)
    (by norm_num) nt_b0.1 nt_b0.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)

private lemma nt_us_p1 : (55999 / 100000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (1 - (2 / 25 : ℝ))) / (1 - (2 / 25 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (1 - (2 / 25 : ℝ))) / (1 - (2 / 25 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ≤ (14 / 25 : ℝ) :=
  normalTail_neg_bounds (c_lo := (943515163941 / 6250000000000 : ℝ)) (c_hi := (9435472272403 / 62500000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [sp_p1.1, sqrt_two_lo])
    (by have h := mul_le_mul sp_p1.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma s_p2 : (129347 / 50000 : ℝ) ≤ Real.sqrt ((1 - (13 / 100 : ℝ)) / (13 / 100 : ℝ)) ∧
    Real.sqrt ((1 - (13 / 100 : ℝ)) / (13 / 100 : ℝ)) ≤ (51739 / 20000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma sp_p2 : (7731 / 20000 : ℝ) ≤ Real.sqrt ((1 - (1 - (13 / 100 : ℝ))) / (1 - (13 / 100 : ℝ))) ∧
    Real.sqrt ((1 - (1 - (13 / 100 : ℝ))) / (1 - (13 / 100 : ℝ))) ≤ (1208 / 3125 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma G1mb_p2 : (5933 / 10000 : ℝ) ≤ gaussianPair (1 - (13 / 100 : ℝ)) (-93 / 250 : ℝ) ∧
    gaussianPair (1 - (13 / 100 : ℝ)) (-93 / 250 : ℝ) ≤ (59331 / 100000 : ℝ) :=
  gaussianPair_bounds_gt_half (s_lo := (7731 / 20000 : ℝ)) (s_hi := (1208 / 3125 : ℝ))
    (nt_lo := (139131 / 200000 : ℝ)) (nt_hi := (86957 / 125000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) sp_p2.1 sp_p2.2 (by norm_num)
    (by norm_num) nt_b0.1 nt_b0.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)

private lemma nt_us_p2 : (57843 / 100000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (1 - (13 / 100 : ℝ))) / (1 - (13 / 100 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (1 - (13 / 100 : ℝ))) / (1 - (13 / 100 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ≤ (14461 / 25000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (3957849013797 / 20000000000000 : ℝ)) (c_hi := (48314839877 / 244140625000 : ℝ))
    (by norm_num)
    (by nlinarith only [sp_p2.1, sqrt_two_lo])
    (by have h := mul_le_mul sp_p2.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma s_p3 : (48489 / 25000 : ℝ) ≤ Real.sqrt ((1 - (21 / 100 : ℝ)) / (21 / 100 : ℝ)) ∧
    Real.sqrt ((1 - (21 / 100 : ℝ)) / (21 / 100 : ℝ)) ≤ (193957 / 100000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma sp_p3 : (25779 / 50000 : ℝ) ≤ Real.sqrt ((1 - (1 - (21 / 100 : ℝ))) / (1 - (21 / 100 : ℝ))) ∧
    Real.sqrt ((1 - (1 - (21 / 100 : ℝ))) / (1 - (21 / 100 : ℝ))) ≤ (51559 / 100000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma G1mb_p3 : (1763 / 3125 : ℝ) ≤ gaussianPair (1 - (21 / 100 : ℝ)) (-93 / 250 : ℝ) ∧
    gaussianPair (1 - (21 / 100 : ℝ)) (-93 / 250 : ℝ) ≤ (28209 / 50000 : ℝ) :=
  gaussianPair_bounds_gt_half (s_lo := (25779 / 50000 : ℝ)) (s_hi := (51559 / 100000 : ℝ))
    (nt_lo := (139131 / 200000 : ℝ)) (nt_hi := (86957 / 125000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) sp_p3.1 sp_p3.2 (by norm_num)
    (by norm_num) nt_b0.1 nt_b0.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)

private lemma nt_us_p3 : (60409 / 100000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (1 - (21 / 100 : ℝ))) / (1 - (21 / 100 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (1 - (21 / 100 : ℝ))) / (1 - (21 / 100 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ≤ (6041 / 10000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (13197437553573 / 50000000000000 : ℝ)) (c_hi := (16497118074293 / 62500000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [sp_p3.1, sqrt_two_lo])
    (by have h := mul_le_mul sp_p3.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma s_p4 : (156469 / 100000 : ℝ) ≤ Real.sqrt ((1 - (29 / 100 : ℝ)) / (29 / 100 : ℝ)) ∧
    Real.sqrt ((1 - (29 / 100 : ℝ)) / (29 / 100 : ℝ)) ≤ (15647 / 10000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma sp_p4 : (6391 / 10000 : ℝ) ≤ Real.sqrt ((1 - (1 - (29 / 100 : ℝ))) / (1 - (29 / 100 : ℝ))) ∧
    Real.sqrt ((1 - (1 - (29 / 100 : ℝ))) / (1 - (29 / 100 : ℝ))) ≤ (63911 / 100000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma G1mb_p4 : (2697 / 5000 : ℝ) ≤ gaussianPair (1 - (29 / 100 : ℝ)) (-93 / 250 : ℝ) ∧
    gaussianPair (1 - (29 / 100 : ℝ)) (-93 / 250 : ℝ) ≤ (26971 / 50000 : ℝ) :=
  gaussianPair_bounds_gt_half (s_lo := (6391 / 10000 : ℝ)) (s_hi := (63911 / 100000 : ℝ))
    (nt_lo := (139131 / 200000 : ℝ)) (nt_hi := (86957 / 125000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) sp_p4.1 sp_p4.2 (by norm_num)
    (by norm_num) nt_b0.1 nt_b0.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)

private lemma nt_us_p4 : (62823 / 100000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (1 - (29 / 100 : ℝ))) / (1 - (29 / 100 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (1 - (29 / 100 : ℝ))) / (1 - (29 / 100 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ≤ (7853 / 12500 : ℝ) :=
  normalTail_neg_bounds (c_lo := (3271842329217 / 10000000000000 : ℝ)) (c_hi := (20449335969397 / 62500000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [sp_p4.1, sqrt_two_lo])
    (by have h := mul_le_mul sp_p4.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma s_p5 : (136277 / 100000 : ℝ) ≤ Real.sqrt ((1 - (7 / 20 : ℝ)) / (7 / 20 : ℝ)) ∧
    Real.sqrt ((1 - (7 / 20 : ℝ)) / (7 / 20 : ℝ)) ≤ (68139 / 50000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma sp_p5 : (73379 / 100000 : ℝ) ≤ Real.sqrt ((1 - (1 - (7 / 20 : ℝ))) / (1 - (7 / 20 : ℝ))) ∧
    Real.sqrt ((1 - (1 - (7 / 20 : ℝ))) / (1 - (7 / 20 : ℝ))) ≤ (3669 / 5000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma G1mb_p5 : (52251 / 100000 : ℝ) ≤ gaussianPair (1 - (7 / 20 : ℝ)) (-93 / 250 : ℝ) ∧
    gaussianPair (1 - (7 / 20 : ℝ)) (-93 / 250 : ℝ) ≤ (13063 / 25000 : ℝ) :=
  gaussianPair_bounds_gt_half (s_lo := (73379 / 100000 : ℝ)) (s_hi := (3669 / 5000 : ℝ))
    (nt_lo := (139131 / 200000 : ℝ)) (nt_hi := (86957 / 125000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) sp_p5.1 sp_p5.2 (by norm_num)
    (by norm_num) nt_b0.1 nt_b0.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)

private lemma nt_us_p5 : (64641 / 100000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (1 - (7 / 20 : ℝ))) / (1 - (7 / 20 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (1 - (7 / 20 : ℝ))) / (1 - (7 / 20 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ≤ (32321 / 50000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (37566033214773 / 100000000000000 : ℝ)) (c_hi := (1173954619263 / 3125000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [sp_p5.1, sqrt_two_lo])
    (by have h := mul_le_mul sp_p5.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma s_p6 : (123759 / 100000 : ℝ) ≤ Real.sqrt ((1 - (79 / 200 : ℝ)) / (79 / 200 : ℝ)) ∧
    Real.sqrt ((1 - (79 / 200 : ℝ)) / (79 / 200 : ℝ)) ≤ (1547 / 1250 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma sp_p6 : (80801 / 100000 : ℝ) ≤ Real.sqrt ((1 - (1 - (79 / 200 : ℝ))) / (1 - (79 / 200 : ℝ))) ∧
    Real.sqrt ((1 - (1 - (79 / 200 : ℝ))) / (1 - (79 / 200 : ℝ))) ≤ (40401 / 50000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma G1mb_p6 : (6381 / 12500 : ℝ) ≤ gaussianPair (1 - (79 / 200 : ℝ)) (-93 / 250 : ℝ) ∧
    gaussianPair (1 - (79 / 200 : ℝ)) (-93 / 250 : ℝ) ≤ (51049 / 100000 : ℝ) :=
  gaussianPair_bounds_gt_half (s_lo := (80801 / 100000 : ℝ)) (s_hi := (40401 / 50000 : ℝ))
    (nt_lo := (139131 / 200000 : ℝ)) (nt_hi := (86957 / 125000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) sp_p6.1 sp_p6.2 (by norm_num)
    (by norm_num) nt_b0.1 nt_b0.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)

private lemma nt_us_p6 : (66043 / 100000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (1 - (79 / 200 : ℝ))) / (1 - (79 / 200 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (1 - (79 / 200 : ℝ))) / (1 - (79 / 200 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ≤ (16511 / 25000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (41365691134887 / 100000000000000 : ℝ)) (c_hi := (12926939376627 / 31250000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [sp_p6.1, sqrt_two_lo])
    (by have h := mul_le_mul sp_p6.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma s_p7 : (23263 / 20000 : ℝ) ≤ Real.sqrt ((1 - (17 / 40 : ℝ)) / (17 / 40 : ℝ)) ∧
    Real.sqrt ((1 - (17 / 40 : ℝ)) / (17 / 40 : ℝ)) ≤ (29079 / 25000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma sp_p7 : (21493 / 25000 : ℝ) ≤ Real.sqrt ((1 - (1 - (17 / 40 : ℝ))) / (1 - (17 / 40 : ℝ))) ∧
    Real.sqrt ((1 - (1 - (17 / 40 : ℝ))) / (1 - (17 / 40 : ℝ))) ≤ (85973 / 100000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma G1mb_p7 : (5027 / 10000 : ℝ) ≤ gaussianPair (1 - (17 / 40 : ℝ)) (-93 / 250 : ℝ) ∧
    gaussianPair (1 - (17 / 40 : ℝ)) (-93 / 250 : ℝ) ≤ (1571 / 3125 : ℝ) :=
  gaussianPair_bounds_gt_half (s_lo := (21493 / 25000 : ℝ)) (s_hi := (85973 / 100000 : ℝ))
    (nt_lo := (139131 / 200000 : ℝ)) (nt_hi := (86957 / 125000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) sp_p7.1 sp_p7.2 (by norm_num)
    (by norm_num) nt_b0.1 nt_b0.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)

private lemma nt_us_p7 : (67007 / 100000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (1 - (17 / 40 : ℝ))) / (1 - (17 / 40 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (1 - (17 / 40 : ℝ))) / (1 - (17 / 40 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ≤ (67009 / 100000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (11003240053491 / 25000000000000 : ℝ)) (c_hi := (27508422044671 / 62500000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [sp_p7.1, sqrt_two_lo])
    (by have h := mul_le_mul sp_p7.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma s_p8 : (224717 / 200000 : ℝ) ≤ Real.sqrt ((1 - (221 / 500 : ℝ)) / (221 / 500 : ℝ)) ∧
    Real.sqrt ((1 - (221 / 500 : ℝ)) / (221 / 500 : ℝ)) ≤ (561793 / 500000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma sp_p8 : (111251 / 125000 : ℝ) ≤ Real.sqrt ((1 - (1 - (221 / 500 : ℝ))) / (1 - (221 / 500 : ℝ))) ∧
    Real.sqrt ((1 - (1 - (221 / 500 : ℝ))) / (1 - (221 / 500 : ℝ))) ≤ (890009 / 1000000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma G1mb_p8 : (62297 / 125000 : ℝ) ≤ gaussianPair (1 - (221 / 500 : ℝ)) (-93 / 250 : ℝ) ∧
    gaussianPair (1 - (221 / 500 : ℝ)) (-93 / 250 : ℝ) ≤ (249189 / 500000 : ℝ) :=
  gaussianPair_bounds_gt_half (s_lo := (111251 / 125000 : ℝ)) (s_hi := (890009 / 1000000 : ℝ))
    (nt_lo := (139131 / 200000 : ℝ)) (nt_hi := (86957 / 125000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) sp_p8.1 sp_p8.2 (by norm_num)
    (by norm_num) nt_b0.1 nt_b0.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)

private lemma nt_us_p8 : (675673 / 1000000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (1 - (221 / 500 : ℝ))) / (1 - (221 / 500 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (1 - (221 / 500 : ℝ))) / (1 - (221 / 500 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ≤ (27027 / 40000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (56954425124037 / 125000000000000 : ℝ)) (c_hi := (284772465722443 / 625000000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [sp_p8.1, sqrt_two_lo])
    (by have h := mul_le_mul sp_p8.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma s_p9 : (1105541 / 1000000 : ℝ) ≤ Real.sqrt ((1 - (9 / 20 : ℝ)) / (9 / 20 : ℝ)) ∧
    Real.sqrt ((1 - (9 / 20 : ℝ)) / (9 / 20 : ℝ)) ≤ (552771 / 500000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma sp_p9 : (452267 / 500000 : ℝ) ≤ Real.sqrt ((1 - (1 - (9 / 20 : ℝ))) / (1 - (9 / 20 : ℝ))) ∧
    Real.sqrt ((1 - (1 - (9 / 20 : ℝ))) / (1 - (9 / 20 : ℝ))) ≤ (180907 / 200000 : ℝ) :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩⟩

private lemma G1mb_p9 : (248177 / 500000 : ℝ) ≤ gaussianPair (1 - (9 / 20 : ℝ)) (-93 / 250 : ℝ) ∧
    gaussianPair (1 - (9 / 20 : ℝ)) (-93 / 250 : ℝ) ≤ (124089 / 250000 : ℝ) :=
  gaussianPair_bounds_gt_half (s_lo := (452267 / 500000 : ℝ)) (s_hi := (180907 / 200000 : ℝ))
    (nt_lo := (139131 / 200000 : ℝ)) (nt_hi := (86957 / 125000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) sp_p9.1 sp_p9.2 (by norm_num)
    (by norm_num) nt_b0.1 nt_b0.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)

private lemma nt_us_p9 : (678343 / 1000000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (1 - (9 / 20 : ℝ))) / (1 - (9 / 20 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (1 - (9 / 20 : ℝ))) / (1 - (9 / 20 : ℝ))) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) ≤ (84793 / 125000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (231535959115629 / 500000000000000 : ℝ)) (c_hi := (57884057865089 / 125000000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [sp_p9.1, sqrt_two_lo])
    (by have h := mul_le_mul sp_p9.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma Gb_p0_a1 : (19899 / 100000 : ℝ) ≤ gaussianPair (1 / 25 : ℝ) (-9 / 50 : ℝ) ∧
    gaussianPair (1 / 25 : ℝ) (-9 / 50 : ℝ) ≤ (3981 / 20000 : ℝ) :=
  gaussianPair_bounds_lt_half (s_lo := (489897 / 100000 : ℝ)) (s_hi := (244949 / 50000 : ℝ))
    (nt_lo := (59499 / 100000 : ℝ)) (nt_hi := (119 / 200 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) s_p0.1 s_p0.2
    (by norm_num) nt_a1.1 nt_a1.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)

private lemma nt_st_p0_a1 : (11007 / 12500 : ℝ) ≤ normalTail (Real.sqrt ((1 - (1 / 25 : ℝ)) / (1 / 25 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-9 / 50 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (1 / 25 : ℝ)) / (1 / 25 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-9 / 50 : ℝ)))) ≤ (88057 / 100000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (23555844334323 / 20000000000000 : ℝ)) (c_hi := (7361216901011 / 6250000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [s_p0.1, sqrt_two_lo])
    (by have h := mul_le_mul s_p0.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma Gb_p1_a1 : (10771 / 50000 : ℝ) ≤ gaussianPair (2 / 25 : ℝ) (-9 / 50 : ℝ) ∧
    gaussianPair (2 / 25 : ℝ) (-9 / 50 : ℝ) ≤ (2693 / 12500 : ℝ) :=
  gaussianPair_bounds_lt_half (s_lo := (84779 / 25000 : ℝ)) (s_hi := (339117 / 100000 : ℝ))
    (nt_lo := (59499 / 100000 : ℝ)) (nt_hi := (119 / 200 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) s_p1.1 s_p1.2
    (by norm_num) nt_a1.1 nt_a1.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)

private lemma nt_st_p1_a1 : (39627 / 50000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (2 / 25 : ℝ)) / (2 / 25 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-9 / 50 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (2 / 25 : ℝ)) / (2 / 25 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-9 / 50 : ℝ)))) ≤ (15851 / 20000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (4076450614761 / 5000000000000 : ℝ)) (c_hi := (10191157309563 / 12500000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [s_p1.1, sqrt_two_lo])
    (by have h := mul_le_mul s_p1.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma Gb_p2_a1 : (23513 / 100000 : ℝ) ≤ gaussianPair (13 / 100 : ℝ) (-9 / 50 : ℝ) ∧
    gaussianPair (13 / 100 : ℝ) (-9 / 50 : ℝ) ≤ (4703 / 20000 : ℝ) :=
  gaussianPair_bounds_lt_half (s_lo := (129347 / 50000 : ℝ)) (s_hi := (51739 / 20000 : ℝ))
    (nt_lo := (59499 / 100000 : ℝ)) (nt_hi := (119 / 200 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) s_p2.1 s_p2.2
    (by norm_num) nt_a1.1 nt_a1.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)

private lemma nt_st_p2_a1 : (73301 / 100000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (13 / 100 : ℝ)) / (13 / 100 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-9 / 50 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (13 / 100 : ℝ)) / (13 / 100 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-9 / 50 : ℝ)))) ≤ (36651 / 50000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (6219425301873 / 10000000000000 : ℝ)) (c_hi := (1554862445821 / 2500000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [s_p2.1, sqrt_two_lo])
    (by have h := mul_le_mul s_p2.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma Gb_p2_a2 : (61 / 160 : ℝ) ≤ gaussianPair (13 / 100 : ℝ) (-349 / 1000 : ℝ) ∧
    gaussianPair (13 / 100 : ℝ) (-349 / 1000 : ℝ) ≤ (19063 / 50000 : ℝ) :=
  gaussianPair_bounds_lt_half (s_lo := (129347 / 50000 : ℝ)) (s_hi := (51739 / 20000 : ℝ))
    (nt_lo := (684179 / 1000000 : ℝ)) (nt_hi := (34209 / 50000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) s_p2.1 s_p2.2
    (by norm_num) nt_a2.1 nt_a2.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)

private lemma nt_st_p2_a2 : (17851 / 20000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (13 / 100 : ℝ)) / (13 / 100 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (13 / 100 : ℝ)) / (13 / 100 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ≤ (11157 / 12500 : ℝ) :=
  normalTail_neg_bounds (c_lo := (124022657490291 / 100000000000000 : ℝ)) (c_hi := (31005786419607 / 25000000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [s_p2.1, sqrt_two_lo])
    (by have h := mul_le_mul s_p2.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma Gb_p3_a2 : (9959 / 25000 : ℝ) ≤ gaussianPair (21 / 100 : ℝ) (-349 / 1000 : ℝ) ∧
    gaussianPair (21 / 100 : ℝ) (-349 / 1000 : ℝ) ≤ (19919 / 50000 : ℝ) :=
  gaussianPair_bounds_lt_half (s_lo := (48489 / 25000 : ℝ)) (s_hi := (193957 / 100000 : ℝ))
    (nt_lo := (684179 / 1000000 : ℝ)) (nt_hi := (34209 / 50000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) s_p3.1 s_p3.2
    (by norm_num) nt_a2.1 nt_a2.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)

private lemma nt_st_p3_a2 : (82377 / 100000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (21 / 100 : ℝ)) / (21 / 100 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (21 / 100 : ℝ)) / (21 / 100 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ≤ (41189 / 50000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (46493035316217 / 50000000000000 : ℝ)) (c_hi := (116233195782441 / 125000000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [s_p3.1, sqrt_two_lo])
    (by have h := mul_le_mul s_p3.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma Gb_p4_a2 : (4169 / 10000 : ℝ) ≤ gaussianPair (29 / 100 : ℝ) (-349 / 1000 : ℝ) ∧
    gaussianPair (29 / 100 : ℝ) (-349 / 1000 : ℝ) ≤ (10423 / 25000 : ℝ) :=
  gaussianPair_bounds_lt_half (s_lo := (156469 / 100000 : ℝ)) (s_hi := (15647 / 10000 : ℝ))
    (nt_lo := (684179 / 1000000 : ℝ)) (nt_hi := (34209 / 50000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) s_p4.1 s_p4.2
    (by norm_num) nt_a2.1 nt_a2.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)

private lemma nt_st_p4_a2 : (77341 / 100000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (29 / 100 : ℝ)) / (29 / 100 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (29 / 100 : ℝ)) / (29 / 100 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ≤ (38671 / 50000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (150028227905157 / 200000000000000 : ℝ)) (c_hi := (9376824834411 / 12500000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [s_p4.1, sqrt_two_lo])
    (by have h := mul_le_mul s_p4.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma Gb_p5_a2 : (539 / 1250 : ℝ) ≤ gaussianPair (7 / 20 : ℝ) (-349 / 1000 : ℝ) ∧
    gaussianPair (7 / 20 : ℝ) (-349 / 1000 : ℝ) ≤ (43121 / 100000 : ℝ) :=
  gaussianPair_bounds_lt_half (s_lo := (136277 / 100000 : ℝ)) (s_hi := (68139 / 50000 : ℝ))
    (nt_lo := (684179 / 1000000 : ℝ)) (nt_hi := (34209 / 50000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) s_p5.1 s_p5.2
    (by norm_num) nt_a2.1 nt_a2.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)

private lemma nt_st_p5_a2 : (74323 / 100000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (7 / 20 : ℝ)) / (7 / 20 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (7 / 20 : ℝ)) / (7 / 20 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ≤ (18581 / 25000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (130667396188581 / 200000000000000 : ℝ)) (c_hi := (40833863832807 / 62500000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [s_p5.1, sqrt_two_lo])
    (by have h := mul_le_mul s_p5.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma Gb_p6_a2 : (2763 / 6250 : ℝ) ≤ gaussianPair (79 / 200 : ℝ) (-349 / 1000 : ℝ) ∧
    gaussianPair (79 / 200 : ℝ) (-349 / 1000 : ℝ) ≤ (44209 / 100000 : ℝ) :=
  gaussianPair_bounds_lt_half (s_lo := (123759 / 100000 : ℝ)) (s_hi := (1547 / 1250 : ℝ))
    (nt_lo := (684179 / 1000000 : ℝ)) (nt_hi := (34209 / 50000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) s_p6.1 s_p6.2
    (by norm_num) nt_a2.1 nt_a2.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)

private lemma nt_st_p6_a2 : (72351 / 100000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (79 / 200 : ℝ)) / (79 / 200 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (79 / 200 : ℝ)) / (79 / 200 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ≤ (2261 / 3125 : ℝ) :=
  normalTail_neg_bounds (c_lo := (118664677714527 / 200000000000000 : ℝ)) (c_hi := (927075351111 / 1562500000000 : ℝ))
    (by norm_num)
    (by nlinarith only [s_p6.1, sqrt_two_lo])
    (by have h := mul_le_mul s_p6.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma Gb_p7_a2 : (44941 / 100000 : ℝ) ≤ gaussianPair (17 / 40 : ℝ) (-349 / 1000 : ℝ) ∧
    gaussianPair (17 / 40 : ℝ) (-349 / 1000 : ℝ) ≤ (44943 / 100000 : ℝ) :=
  gaussianPair_bounds_lt_half (s_lo := (23263 / 20000 : ℝ)) (s_hi := (29079 / 25000 : ℝ))
    (nt_lo := (684179 / 1000000 : ℝ)) (nt_hi := (34209 / 50000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) s_p7.1 s_p7.2
    (by norm_num) nt_a2.1 nt_a2.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)

private lemma nt_st_p7_a2 : (14229 / 20000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (17 / 40 : ℝ)) / (17 / 40 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (17 / 40 : ℝ)) / (17 / 40 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ≤ (35573 / 50000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (22305419385039 / 40000000000000 : ℝ)) (c_hi := (17426259945027 / 31250000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [s_p7.1, sqrt_two_lo])
    (by have h := mul_le_mul s_p7.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma Gb_p8_a2 : (453607 / 1000000 : ℝ) ≤ gaussianPair (221 / 500 : ℝ) (-349 / 1000 : ℝ) ∧
    gaussianPair (221 / 500 : ℝ) (-349 / 1000 : ℝ) ≤ (45361 / 100000 : ℝ) :=
  gaussianPair_bounds_lt_half (s_lo := (224717 / 200000 : ℝ)) (s_hi := (561793 / 500000 : ℝ))
    (nt_lo := (684179 / 1000000 : ℝ)) (nt_hi := (34209 / 50000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) s_p8.1 s_p8.2
    (by norm_num) nt_a2.1 nt_a2.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)

private lemma nt_st_p8_a2 : (704941 / 1000000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (221 / 500 : ℝ)) / (221 / 500 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (221 / 500 : ℝ)) / (221 / 500 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ≤ (352471 / 500000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (215466918623901 / 400000000000000 : ℝ)) (c_hi := (336667383792309 / 625000000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [s_p8.1, sqrt_two_lo])
    (by have h := mul_le_mul s_p8.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma Gb_p9_a2 : (455587 / 1000000 : ℝ) ≤ gaussianPair (9 / 20 : ℝ) (-349 / 1000 : ℝ) ∧
    gaussianPair (9 / 20 : ℝ) (-349 / 1000 : ℝ) ≤ (455589 / 1000000 : ℝ) :=
  gaussianPair_bounds_lt_half (s_lo := (1105541 / 1000000 : ℝ)) (s_hi := (552771 / 500000 : ℝ))
    (nt_lo := (684179 / 1000000 : ℝ)) (nt_hi := (34209 / 50000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) s_p9.1 s_p9.2
    (by norm_num) nt_a2.1 nt_a2.2
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)
    (by unfold atanP6 Q6 J0 J1 J2 J3 J4 J5; norm_num)
    (by unfold atanP7 atanP6 Q7 Q6 J0 J1 J2 J3 J4 J5 J6; norm_num)

private lemma nt_st_p9_a2 : (701949 / 1000000 : ℝ) ≤ normalTail (Real.sqrt ((1 - (9 / 20 : ℝ)) / (9 / 20 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ∧
    normalTail (Real.sqrt ((1 - (9 / 20 : ℝ)) / (9 / 20 : ℝ)) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) ≤ (14039 / 20000 : ℝ) :=
  normalTail_neg_bounds (c_lo := (1060033342748373 / 2000000000000000 : ℝ)) (c_hi := (331260742669023 / 625000000000000 : ℝ))
    (by norm_num)
    (by nlinarith only [s_p9.1, sqrt_two_lo])
    (by have h := mul_le_mul s_p9.2 sqrt_two_hi (Real.sqrt_nonneg 2) (by norm_num); linarith only [h])
    (by unfold erfP7 erfP6; norm_num) (by unfold erfP6; norm_num)

private lemma case_i1 : ∀ β ∈ Set.Icc (1 / 25 : ℝ) (2 / 25 : ℝ), ∀ a b : ℝ, rate β a b ≤ -(2008 / 1000 : ℝ) := by
  have hmono : MonotoneOn (fun u => rate u (-9 / 50 : ℝ) (-93 / 250 : ℝ)) (Set.Icc (1 / 25 : ℝ) (2 / 25 : ℝ)) := by
    have hea_b1 : (48553 / 100000 : ℝ) ≤ Real.exp (-((1 / 100 + (-9 / 50 : ℝ)) ^ 2) / (1 / 25 : ℝ)) := by
      have h := pow4_le_exp_neg (y := (289 / 400 : ℝ)) (by norm_num) (by unfold expP7; norm_num)
      have hEq : -((1 / 100 + (-9 / 50 : ℝ)) ^ 2) / (1 / 25 : ℝ) = -(289 / 400 : ℝ) := by norm_num
      rw [hEq]; exact le_trans (by unfold expP7; norm_num) h
    have heb_1mb1 : Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (1 / 25 : ℝ))) ≤ (87241 / 100000 : ℝ) := by
      have h := exp_neg_le_expP6 (y := (32761 / 240000 : ℝ)) (by norm_num)
      have hEq : -((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (1 / 25 : ℝ)) = -(32761 / 240000 : ℝ) := by norm_num
      rw [hEq]; exact le_trans h (by unfold expP6; norm_num)
    refine rate_monotone_on_Icc (Gb1_lo := (19899 / 100000 : ℝ)) (Gb2_hi := (2693 / 12500 : ℝ))
      (G1mb1_hi := (63957 / 100000 : ℝ)) (G1mb2_lo := (15397 / 25000 : ℝ)) (s1_hi := (244949 / 50000 : ℝ))
      (l_ratio_lo := (122117 / 50000 : ℝ)) (l_Gb1_lo := (-161451 / 100000 : ℝ)) (l_G1mb1_hi := (-8939 / 20000 : ℝ))
      (ea_b1_lo := (48553 / 100000 : ℝ)) (eb_1mb1_hi := (87241 / 100000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p0_a1.1 Gb_p1_a1.2 G1mb_p0.2 (by norm_num) G1mb_p1.1
      (by norm_num) s_p0.2
      (le_log_of_nonneg (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
      (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (by norm_num) hea_b1 heb_1mb1 (by norm_num)
  have hea : ∀ β ∈ Set.Icc (1 / 25 : ℝ) (2 / 25 : ℝ),
      ((-9 / 50 : ℝ) + (Real.exp (-((1 / 100 + (-9 / 50 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * β *
        normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + (-9 / 50 : ℝ)))) /
          gaussianPair β (-9 / 50 : ℝ)) ^ 2 ≤ (987 / 100000 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (Gb1_lo := (19899 / 100000 : ℝ)) (Gb2_hi := (2693 / 12500 : ℝ))
      (nt_lo := (39627 / 50000 : ℝ)) (nt_hi := (88057 / 100000 : ℝ))
      (e0_lo := (97151 / 100000 : ℝ)) (e0_hi := (3036 / 3125 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p0_a1.1 Gb_p1_a1.2
      (by norm_num) nt_st_p1_a1.1 nt_st_p0_a1.2
      exp_a1_lo exp_a1_hi (by norm_num) (by norm_num) hβ
  have heb : ∀ β ∈ Set.Icc (1 / 25 : ℝ) (2 / 25 : ℝ),
      ((-93 / 250 : ℝ) + (Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * (1 - β) *
        normalTail (Real.sqrt ((1 - (1 - β)) / (1 - β)) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) /
          gaussianPair (1 - β) (-93 / 250 : ℝ)) ^ 2 ≤ (9 / 2500 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (b1 := 1 - (2 / 25 : ℝ)) (b2 := 1 - (1 / 25 : ℝ))
      (Gb1_lo := (15397 / 25000 : ℝ)) (Gb2_hi := (63957 / 100000 : ℝ))
      (nt_lo := (54161 / 100000 : ℝ)) (nt_hi := (14 / 25 : ℝ))
      (e0_lo := (877179 / 1000000 : ℝ)) (e0_hi := (43859 / 50000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) G1mb_p1.1 G1mb_p0.2
      (by norm_num) nt_us_p0.1 nt_us_p1.2
      exp_b0_lo exp_b0_hi (by norm_num) (by norm_num) ⟨by linarith only [hβ.2], by linarith only [hβ.1]⟩
  exact rate_le_on_Icc (Gb2_hi := (2693 / 12500 : ℝ)) (G1mb2_hi := (61589 / 100000 : ℝ))
    (l2_lo := (693147 / 1000000 : ℝ)) (lb2_lo := (-252579 / 100000 : ℝ)) (l1mb2_lo := (-8339 / 100000 : ℝ))
    (l_Gb2_hi := (-153507 / 100000 : ℝ)) (l_G1mb2_hi := (-12117 / 25000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) Gb_p1_a1.2 G1mb_p1.2 hmono hea heb log_two_lo
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (by norm_num)

private lemma case_i2 : ∀ β ∈ Set.Icc (2 / 25 : ℝ) (13 / 100 : ℝ), ∀ a b : ℝ, rate β a b ≤ -(2008 / 1000 : ℝ) := by
  have hmono : MonotoneOn (fun u => rate u (-9 / 50 : ℝ) (-93 / 250 : ℝ)) (Set.Icc (2 / 25 : ℝ) (13 / 100 : ℝ)) := by
    have hea_b1 : (871 / 1250 : ℝ) ≤ Real.exp (-((1 / 100 + (-9 / 50 : ℝ)) ^ 2) / (2 / 25 : ℝ)) := by
      have h := pow4_le_exp_neg (y := (289 / 800 : ℝ)) (by norm_num) (by unfold expP7; norm_num)
      have hEq : -((1 / 100 + (-9 / 50 : ℝ)) ^ 2) / (2 / 25 : ℝ) = -(289 / 800 : ℝ) := by norm_num
      rw [hEq]; exact le_trans (by unfold expP7; norm_num) h
    have heb_1mb1 : Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (2 / 25 : ℝ))) ≤ (3469 / 4000 : ℝ) := by
      have h := exp_neg_le_expP6 (y := (32761 / 230000 : ℝ)) (by norm_num)
      have hEq : -((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (2 / 25 : ℝ)) = -(32761 / 230000 : ℝ) := by norm_num
      rw [hEq]; exact le_trans h (by unfold expP6; norm_num)
    refine rate_monotone_on_Icc (Gb1_lo := (10771 / 50000 : ℝ)) (Gb2_hi := (4703 / 20000 : ℝ))
      (G1mb1_hi := (61589 / 100000 : ℝ)) (G1mb2_lo := (5933 / 10000 : ℝ)) (s1_hi := (339117 / 100000 : ℝ))
      (l_ratio_lo := (38019 / 20000 : ℝ)) (l_Gb1_lo := (-153517 / 100000 : ℝ)) (l_G1mb1_hi := (-12117 / 25000 : ℝ))
      (ea_b1_lo := (871 / 1250 : ℝ)) (eb_1mb1_hi := (3469 / 4000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p1_a1.1 Gb_p2_a1.2 G1mb_p1.2 (by norm_num) G1mb_p2.1
      (by norm_num) s_p1.2
      (le_log_of_nonneg (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
      (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (by norm_num) hea_b1 heb_1mb1 (by norm_num)
  have hea : ∀ β ∈ Set.Icc (2 / 25 : ℝ) (13 / 100 : ℝ),
      ((-9 / 50 : ℝ) + (Real.exp (-((1 / 100 + (-9 / 50 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * β *
        normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + (-9 / 50 : ℝ)))) /
          gaussianPair β (-9 / 50 : ℝ)) ^ 2 ≤ (27 / 4000 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (Gb1_lo := (10771 / 50000 : ℝ)) (Gb2_hi := (4703 / 20000 : ℝ))
      (nt_lo := (73301 / 100000 : ℝ)) (nt_hi := (15851 / 20000 : ℝ))
      (e0_lo := (97151 / 100000 : ℝ)) (e0_hi := (3036 / 3125 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p1_a1.1 Gb_p2_a1.2
      (by norm_num) nt_st_p2_a1.1 nt_st_p1_a1.2
      exp_a1_lo exp_a1_hi (by norm_num) (by norm_num) hβ
  have heb : ∀ β ∈ Set.Icc (2 / 25 : ℝ) (13 / 100 : ℝ),
      ((-93 / 250 : ℝ) + (Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * (1 - β) *
        normalTail (Real.sqrt ((1 - (1 - β)) / (1 - β)) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) /
          gaussianPair (1 - β) (-93 / 250 : ℝ)) ^ 2 ≤ (517 / 100000 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (b1 := 1 - (13 / 100 : ℝ)) (b2 := 1 - (2 / 25 : ℝ))
      (Gb1_lo := (5933 / 10000 : ℝ)) (Gb2_hi := (61589 / 100000 : ℝ))
      (nt_lo := (55999 / 100000 : ℝ)) (nt_hi := (14461 / 25000 : ℝ))
      (e0_lo := (877179 / 1000000 : ℝ)) (e0_hi := (43859 / 50000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) G1mb_p2.1 G1mb_p1.2
      (by norm_num) nt_us_p1.1 nt_us_p2.2
      exp_b0_lo exp_b0_hi (by norm_num) (by norm_num) ⟨by linarith only [hβ.2], by linarith only [hβ.1]⟩
  exact rate_le_on_Icc (Gb2_hi := (4703 / 20000 : ℝ)) (G1mb2_hi := (59331 / 100000 : ℝ))
    (l2_lo := (693147 / 1000000 : ℝ)) (lb2_lo := (-25503 / 12500 : ℝ)) (l1mb2_lo := (-13927 / 100000 : ℝ))
    (l_Gb2_hi := (-144753 / 100000 : ℝ)) (l_G1mb2_hi := (-52203 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) Gb_p2_a1.2 G1mb_p2.2 hmono hea heb log_two_lo
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (by norm_num)

private lemma case_i3 : ∀ β ∈ Set.Icc (13 / 100 : ℝ) (21 / 100 : ℝ), ∀ a b : ℝ, rate β a b ≤ -(2008 / 1000 : ℝ) := by
  have hmono : MonotoneOn (fun u => rate u (-349 / 1000 : ℝ) (-93 / 250 : ℝ)) (Set.Icc (13 / 100 : ℝ) (21 / 100 : ℝ)) := by
    have hea_b1 : (1291 / 3125 : ℝ) ≤ Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) / (13 / 100 : ℝ)) := by
      have h := pow4_le_exp_neg (y := (114921 / 130000 : ℝ)) (by norm_num) (by unfold expP7; norm_num)
      have hEq : -((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) / (13 / 100 : ℝ) = -(114921 / 130000 : ℝ) := by norm_num
      rw [hEq]; exact le_trans (by unfold expP7; norm_num) h
    have heb_1mb1 : Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (13 / 100 : ℝ))) ≤ (86017 / 100000 : ℝ) := by
      have h := exp_neg_le_expP6 (y := (32761 / 217500 : ℝ)) (by norm_num)
      have hEq : -((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (13 / 100 : ℝ)) = -(32761 / 217500 : ℝ) := by norm_num
      rw [hEq]; exact le_trans h (by unfold expP6; norm_num)
    refine rate_monotone_on_Icc (Gb1_lo := (61 / 160 : ℝ)) (Gb2_hi := (19919 / 50000 : ℝ))
      (G1mb1_hi := (59331 / 100000 : ℝ)) (G1mb2_lo := (1763 / 3125 : ℝ)) (s1_hi := (51739 / 20000 : ℝ))
      (l_ratio_lo := (33123 / 25000 : ℝ)) (l_Gb1_lo := (-9643 / 10000 : ℝ)) (l_G1mb1_hi := (-52203 / 100000 : ℝ))
      (ea_b1_lo := (1291 / 3125 : ℝ)) (eb_1mb1_hi := (86017 / 100000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p2_a2.1 Gb_p3_a2.2 G1mb_p2.2 (by norm_num) G1mb_p3.1
      (by norm_num) s_p2.2
      (le_log_of_nonneg (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
      (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (by norm_num) hea_b1 heb_1mb1 (by norm_num)
  have hea : ∀ β ∈ Set.Icc (13 / 100 : ℝ) (21 / 100 : ℝ),
      ((-349 / 1000 : ℝ) + (Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * β *
        normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) /
          gaussianPair β (-349 / 1000 : ℝ)) ^ 2 ≤ (1143 / 25000 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (Gb1_lo := (61 / 160 : ℝ)) (Gb2_hi := (19919 / 50000 : ℝ))
      (nt_lo := (82377 / 100000 : ℝ)) (nt_hi := (11157 / 12500 : ℝ))
      (e0_lo := (222859 / 250000 : ℝ)) (e0_hi := (891437 / 1000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p2_a2.1 Gb_p3_a2.2
      (by norm_num) nt_st_p3_a2.1 nt_st_p2_a2.2
      exp_a2_lo exp_a2_hi (by norm_num) (by norm_num) hβ
  have heb : ∀ β ∈ Set.Icc (13 / 100 : ℝ) (21 / 100 : ℝ),
      ((-93 / 250 : ℝ) + (Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * (1 - β) *
        normalTail (Real.sqrt ((1 - (1 - β)) / (1 - β)) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) /
          gaussianPair (1 - β) (-93 / 250 : ℝ)) ^ 2 ≤ (793 / 100000 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (b1 := 1 - (21 / 100 : ℝ)) (b2 := 1 - (13 / 100 : ℝ))
      (Gb1_lo := (1763 / 3125 : ℝ)) (Gb2_hi := (59331 / 100000 : ℝ))
      (nt_lo := (57843 / 100000 : ℝ)) (nt_hi := (6041 / 10000 : ℝ))
      (e0_lo := (877179 / 1000000 : ℝ)) (e0_hi := (43859 / 50000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) G1mb_p3.1 G1mb_p2.2
      (by norm_num) nt_us_p2.1 nt_us_p3.2
      exp_b0_lo exp_b0_hi (by norm_num) (by norm_num) ⟨by linarith only [hβ.2], by linarith only [hβ.1]⟩
  exact rate_le_on_Icc (Gb2_hi := (19919 / 50000 : ℝ)) (G1mb2_hi := (28209 / 50000 : ℝ))
    (l2_lo := (693147 / 1000000 : ℝ)) (lb2_lo := (-31213 / 20000 : ℝ)) (l1mb2_lo := (-23573 / 100000 : ℝ))
    (l_Gb2_hi := (-46017 / 50000 : ℝ)) (l_G1mb2_hi := (-28619 / 50000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) Gb_p3_a2.2 G1mb_p3.2 hmono hea heb log_two_lo
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (by norm_num)

private lemma case_i4 : ∀ β ∈ Set.Icc (21 / 100 : ℝ) (29 / 100 : ℝ), ∀ a b : ℝ, rate β a b ≤ -(2008 / 1000 : ℝ) := by
  have hmono : MonotoneOn (fun u => rate u (-349 / 1000 : ℝ) (-93 / 250 : ℝ)) (Set.Icc (21 / 100 : ℝ) (29 / 100 : ℝ)) := by
    have hea_b1 : (28927 / 50000 : ℝ) ≤ Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) / (21 / 100 : ℝ)) := by
      have h := pow4_le_exp_neg (y := (38307 / 70000 : ℝ)) (by norm_num) (by unfold expP7; norm_num)
      have hEq : -((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) / (21 / 100 : ℝ) = -(38307 / 70000 : ℝ) := by norm_num
      rw [hEq]; exact le_trans (by unfold expP7; norm_num) h
    have heb_1mb1 : Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (21 / 100 : ℝ))) ≤ (16943 / 20000 : ℝ) := by
      have h := exp_neg_le_expP6 (y := (32761 / 197500 : ℝ)) (by norm_num)
      have hEq : -((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (21 / 100 : ℝ)) = -(32761 / 197500 : ℝ) := by norm_num
      rw [hEq]; exact le_trans h (by unfold expP6; norm_num)
    refine rate_monotone_on_Icc (Gb1_lo := (9959 / 25000 : ℝ)) (Gb2_hi := (10423 / 25000 : ℝ))
      (G1mb1_hi := (28209 / 50000 : ℝ)) (G1mb2_lo := (2697 / 5000 : ℝ)) (s1_hi := (193957 / 100000 : ℝ))
      (l_ratio_lo := (44769 / 50000 : ℝ)) (l_Gb1_lo := (-2301 / 2500 : ℝ)) (l_G1mb1_hi := (-28619 / 50000 : ℝ))
      (ea_b1_lo := (28927 / 50000 : ℝ)) (eb_1mb1_hi := (16943 / 20000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p3_a2.1 Gb_p4_a2.2 G1mb_p3.2 (by norm_num) G1mb_p4.1
      (by norm_num) s_p3.2
      (le_log_of_nonneg (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
      (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (by norm_num) hea_b1 heb_1mb1 (by norm_num)
  have hea : ∀ β ∈ Set.Icc (21 / 100 : ℝ) (29 / 100 : ℝ),
      ((-349 / 1000 : ℝ) + (Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * β *
        normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) /
          gaussianPair β (-349 / 1000 : ℝ)) ^ 2 ≤ (293 / 12500 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (Gb1_lo := (9959 / 25000 : ℝ)) (Gb2_hi := (10423 / 25000 : ℝ))
      (nt_lo := (77341 / 100000 : ℝ)) (nt_hi := (41189 / 50000 : ℝ))
      (e0_lo := (222859 / 250000 : ℝ)) (e0_hi := (891437 / 1000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p3_a2.1 Gb_p4_a2.2
      (by norm_num) nt_st_p4_a2.1 nt_st_p3_a2.2
      exp_a2_lo exp_a2_hi (by norm_num) (by norm_num) hβ
  have heb : ∀ β ∈ Set.Icc (21 / 100 : ℝ) (29 / 100 : ℝ),
      ((-93 / 250 : ℝ) + (Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * (1 - β) *
        normalTail (Real.sqrt ((1 - (1 - β)) / (1 - β)) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) /
          gaussianPair (1 - β) (-93 / 250 : ℝ)) ^ 2 ≤ (139 / 20000 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (b1 := 1 - (29 / 100 : ℝ)) (b2 := 1 - (21 / 100 : ℝ))
      (Gb1_lo := (2697 / 5000 : ℝ)) (Gb2_hi := (28209 / 50000 : ℝ))
      (nt_lo := (60409 / 100000 : ℝ)) (nt_hi := (7853 / 12500 : ℝ))
      (e0_lo := (877179 / 1000000 : ℝ)) (e0_hi := (43859 / 50000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) G1mb_p4.1 G1mb_p3.2
      (by norm_num) nt_us_p3.1 nt_us_p4.2
      exp_b0_lo exp_b0_hi (by norm_num) (by norm_num) ⟨by linarith only [hβ.2], by linarith only [hβ.1]⟩
  exact rate_le_on_Icc (Gb2_hi := (10423 / 25000 : ℝ)) (G1mb2_hi := (26971 / 50000 : ℝ))
    (l2_lo := (693147 / 1000000 : ℝ)) (lb2_lo := (-30947 / 25000 : ℝ)) (l1mb2_lo := (-137 / 400 : ℝ))
    (l_Gb2_hi := (-43743 / 50000 : ℝ)) (l_G1mb2_hi := (-30863 / 50000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) Gb_p4_a2.2 G1mb_p4.2 hmono hea heb log_two_lo
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (by norm_num)

private lemma case_i5 : ∀ β ∈ Set.Icc (29 / 100 : ℝ) (7 / 20 : ℝ), ∀ a b : ℝ, rate β a b ≤ -(2008 / 1000 : ℝ) := by
  have hmono : MonotoneOn (fun u => rate u (-349 / 1000 : ℝ) (-93 / 250 : ℝ)) (Set.Icc (29 / 100 : ℝ) (7 / 20 : ℝ)) := by
    have hea_b1 : (67281 / 100000 : ℝ) ≤ Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) / (29 / 100 : ℝ)) := by
      have h := pow4_le_exp_neg (y := (114921 / 290000 : ℝ)) (by norm_num) (by unfold expP7; norm_num)
      have hEq : -((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) / (29 / 100 : ℝ) = -(114921 / 290000 : ℝ) := by norm_num
      rw [hEq]; exact le_trans (by unfold expP7; norm_num) h
    have heb_1mb1 : Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (29 / 100 : ℝ))) ≤ (83147 / 100000 : ℝ) := by
      have h := exp_neg_le_expP6 (y := (32761 / 177500 : ℝ)) (by norm_num)
      have hEq : -((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (29 / 100 : ℝ)) = -(32761 / 177500 : ℝ) := by norm_num
      rw [hEq]; exact le_trans h (by unfold expP6; norm_num)
    refine rate_monotone_on_Icc (Gb1_lo := (4169 / 10000 : ℝ)) (Gb2_hi := (43121 / 100000 : ℝ))
      (G1mb1_hi := (26971 / 50000 : ℝ)) (G1mb2_lo := (52251 / 100000 : ℝ)) (s1_hi := (15647 / 10000 : ℝ))
      (l_ratio_lo := (61903 / 100000 : ℝ)) (l_Gb1_lo := (-87491 / 100000 : ℝ)) (l_G1mb1_hi := (-30863 / 50000 : ℝ))
      (ea_b1_lo := (67281 / 100000 : ℝ)) (eb_1mb1_hi := (83147 / 100000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p4_a2.1 Gb_p5_a2.2 G1mb_p4.2 (by norm_num) G1mb_p5.1
      (by norm_num) s_p4.2
      (le_log_of_nonneg (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
      (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (by norm_num) hea_b1 heb_1mb1 (by norm_num)
  have hea : ∀ β ∈ Set.Icc (29 / 100 : ℝ) (7 / 20 : ℝ),
      ((-349 / 1000 : ℝ) + (Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * β *
        normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) /
          gaussianPair β (-349 / 1000 : ℝ)) ^ 2 ≤ (953 / 100000 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (Gb1_lo := (4169 / 10000 : ℝ)) (Gb2_hi := (43121 / 100000 : ℝ))
      (nt_lo := (74323 / 100000 : ℝ)) (nt_hi := (38671 / 50000 : ℝ))
      (e0_lo := (222859 / 250000 : ℝ)) (e0_hi := (891437 / 1000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p4_a2.1 Gb_p5_a2.2
      (by norm_num) nt_st_p5_a2.1 nt_st_p4_a2.2
      exp_a2_lo exp_a2_hi (by norm_num) (by norm_num) hβ
  have heb : ∀ β ∈ Set.Icc (29 / 100 : ℝ) (7 / 20 : ℝ),
      ((-93 / 250 : ℝ) + (Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * (1 - β) *
        normalTail (Real.sqrt ((1 - (1 - β)) / (1 - β)) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) /
          gaussianPair (1 - β) (-93 / 250 : ℝ)) ^ 2 ≤ (197 / 50000 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (b1 := 1 - (7 / 20 : ℝ)) (b2 := 1 - (29 / 100 : ℝ))
      (Gb1_lo := (52251 / 100000 : ℝ)) (Gb2_hi := (26971 / 50000 : ℝ))
      (nt_lo := (62823 / 100000 : ℝ)) (nt_hi := (32321 / 50000 : ℝ))
      (e0_lo := (877179 / 1000000 : ℝ)) (e0_hi := (43859 / 50000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) G1mb_p5.1 G1mb_p4.2
      (by norm_num) nt_us_p4.1 nt_us_p5.2
      exp_b0_lo exp_b0_hi (by norm_num) (by norm_num) ⟨by linarith only [hβ.2], by linarith only [hβ.1]⟩
  exact rate_le_on_Icc (Gb2_hi := (43121 / 100000 : ℝ)) (G1mb2_hi := (13063 / 25000 : ℝ))
    (l2_lo := (693147 / 1000000 : ℝ)) (lb2_lo := (-104983 / 100000 : ℝ)) (l1mb2_lo := (-43079 / 100000 : ℝ))
    (l_Gb2_hi := (-21029 / 25000 : ℝ)) (l_G1mb2_hi := (-64909 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) Gb_p5_a2.2 G1mb_p5.2 hmono hea heb log_two_lo
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (by norm_num)

private lemma case_i6 : ∀ β ∈ Set.Icc (7 / 20 : ℝ) (79 / 200 : ℝ), ∀ a b : ℝ, rate β a b ≤ -(2008 / 1000 : ℝ) := by
  have hmono : MonotoneOn (fun u => rate u (-349 / 1000 : ℝ) (-93 / 250 : ℝ)) (Set.Icc (7 / 20 : ℝ) (79 / 200 : ℝ)) := by
    have hea_b1 : (72011 / 100000 : ℝ) ≤ Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) / (7 / 20 : ℝ)) := by
      have h := pow4_le_exp_neg (y := (114921 / 350000 : ℝ)) (by norm_num) (by unfold expP7; norm_num)
      have hEq : -((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) / (7 / 20 : ℝ) = -(114921 / 350000 : ℝ) := by norm_num
      rw [hEq]; exact le_trans (by unfold expP7; norm_num) h
    have heb_1mb1 : Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (7 / 20 : ℝ))) ≤ (40871 / 50000 : ℝ) := by
      have h := exp_neg_le_expP6 (y := (32761 / 162500 : ℝ)) (by norm_num)
      have hEq : -((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (7 / 20 : ℝ)) = -(32761 / 162500 : ℝ) := by norm_num
      rw [hEq]; exact le_trans h (by unfold expP6; norm_num)
    refine rate_monotone_on_Icc (Gb1_lo := (539 / 1250 : ℝ)) (Gb2_hi := (44209 / 100000 : ℝ))
      (G1mb1_hi := (13063 / 25000 : ℝ)) (G1mb2_lo := (6381 / 12500 : ℝ)) (s1_hi := (68139 / 50000 : ℝ))
      (l_ratio_lo := (21317 / 50000 : ℝ)) (l_Gb1_lo := (-84119 / 100000 : ℝ)) (l_G1mb1_hi := (-64909 / 100000 : ℝ))
      (ea_b1_lo := (72011 / 100000 : ℝ)) (eb_1mb1_hi := (40871 / 50000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p5_a2.1 Gb_p6_a2.2 G1mb_p5.2 (by norm_num) G1mb_p6.1
      (by norm_num) s_p5.2
      (le_log_of_nonneg (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
      (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (by norm_num) hea_b1 heb_1mb1 (by norm_num)
  have hea : ∀ β ∈ Set.Icc (7 / 20 : ℝ) (79 / 200 : ℝ),
      ((-349 / 1000 : ℝ) + (Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * β *
        normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) /
          gaussianPair β (-349 / 1000 : ℝ)) ^ 2 ≤ (93 / 25000 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (Gb1_lo := (539 / 1250 : ℝ)) (Gb2_hi := (44209 / 100000 : ℝ))
      (nt_lo := (72351 / 100000 : ℝ)) (nt_hi := (18581 / 25000 : ℝ))
      (e0_lo := (222859 / 250000 : ℝ)) (e0_hi := (891437 / 1000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p5_a2.1 Gb_p6_a2.2
      (by norm_num) nt_st_p6_a2.1 nt_st_p5_a2.2
      exp_a2_lo exp_a2_hi (by norm_num) (by norm_num) hβ
  have heb : ∀ β ∈ Set.Icc (7 / 20 : ℝ) (79 / 200 : ℝ),
      ((-93 / 250 : ℝ) + (Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * (1 - β) *
        normalTail (Real.sqrt ((1 - (1 - β)) / (1 - β)) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) /
          gaussianPair (1 - β) (-93 / 250 : ℝ)) ^ 2 ≤ (49 / 25000 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (b1 := 1 - (79 / 200 : ℝ)) (b2 := 1 - (7 / 20 : ℝ))
      (Gb1_lo := (6381 / 12500 : ℝ)) (Gb2_hi := (13063 / 25000 : ℝ))
      (nt_lo := (64641 / 100000 : ℝ)) (nt_hi := (16511 / 25000 : ℝ))
      (e0_lo := (877179 / 1000000 : ℝ)) (e0_hi := (43859 / 50000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) G1mb_p6.1 G1mb_p5.2
      (by norm_num) nt_us_p5.1 nt_us_p6.2
      exp_b0_lo exp_b0_hi (by norm_num) (by norm_num) ⟨by linarith only [hβ.2], by linarith only [hβ.1]⟩
  exact rate_le_on_Icc (Gb2_hi := (44209 / 100000 : ℝ)) (G1mb2_hi := (51049 / 100000 : ℝ))
    (l2_lo := (693147 / 1000000 : ℝ)) (lb2_lo := (-92887 / 100000 : ℝ)) (l1mb2_lo := (-50253 / 100000 : ℝ))
    (l_Gb2_hi := (-10203 / 12500 : ℝ)) (l_G1mb2_hi := (-33619 / 50000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) Gb_p6_a2.2 G1mb_p6.2 hmono hea heb log_two_lo
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (by norm_num)

private lemma case_i7 : ∀ β ∈ Set.Icc (79 / 200 : ℝ) (17 / 40 : ℝ), ∀ a b : ℝ, rate β a b ≤ -(2008 / 1000 : ℝ) := by
  have hmono : MonotoneOn (fun u => rate u (-349 / 1000 : ℝ) (-93 / 250 : ℝ)) (Set.Icc (79 / 200 : ℝ) (17 / 40 : ℝ)) := by
    have hea_b1 : (18689 / 25000 : ℝ) ≤ Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) / (79 / 200 : ℝ)) := by
      have h := pow4_le_exp_neg (y := (114921 / 395000 : ℝ)) (by norm_num) (by unfold expP7; norm_num)
      have hEq : -((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) / (79 / 200 : ℝ) = -(114921 / 395000 : ℝ) := by norm_num
      rw [hEq]; exact le_trans (by unfold expP7; norm_num) h
    have heb_1mb1 : Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (79 / 200 : ℝ))) ≤ (40263 / 50000 : ℝ) := by
      have h := exp_neg_le_expP6 (y := (32761 / 151250 : ℝ)) (by norm_num)
      have hEq : -((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (79 / 200 : ℝ)) = -(32761 / 151250 : ℝ) := by norm_num
      rw [hEq]; exact le_trans h (by unfold expP6; norm_num)
    refine rate_monotone_on_Icc (Gb1_lo := (2763 / 6250 : ℝ)) (Gb2_hi := (44943 / 100000 : ℝ))
      (G1mb1_hi := (51049 / 100000 : ℝ)) (G1mb2_lo := (5027 / 10000 : ℝ)) (s1_hi := (1547 / 1250 : ℝ))
      (l_ratio_lo := (7557 / 25000 : ℝ)) (l_Gb1_lo := (-81627 / 100000 : ℝ)) (l_G1mb1_hi := (-33619 / 50000 : ℝ))
      (ea_b1_lo := (18689 / 25000 : ℝ)) (eb_1mb1_hi := (40263 / 50000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p6_a2.1 Gb_p7_a2.2 G1mb_p6.2 (by norm_num) G1mb_p7.1
      (by norm_num) s_p6.2
      (le_log_of_nonneg (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
      (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (by norm_num) hea_b1 heb_1mb1 (by norm_num)
  have hea : ∀ β ∈ Set.Icc (79 / 200 : ℝ) (17 / 40 : ℝ),
      ((-349 / 1000 : ℝ) + (Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * β *
        normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) /
          gaussianPair β (-349 / 1000 : ℝ)) ^ 2 ≤ (3 / 2500 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (Gb1_lo := (2763 / 6250 : ℝ)) (Gb2_hi := (44943 / 100000 : ℝ))
      (nt_lo := (14229 / 20000 : ℝ)) (nt_hi := (2261 / 3125 : ℝ))
      (e0_lo := (222859 / 250000 : ℝ)) (e0_hi := (891437 / 1000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p6_a2.1 Gb_p7_a2.2
      (by norm_num) nt_st_p7_a2.1 nt_st_p6_a2.2
      exp_a2_lo exp_a2_hi (by norm_num) (by norm_num) hβ
  have heb : ∀ β ∈ Set.Icc (79 / 200 : ℝ) (17 / 40 : ℝ),
      ((-93 / 250 : ℝ) + (Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * (1 - β) *
        normalTail (Real.sqrt ((1 - (1 - β)) / (1 - β)) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) /
          gaussianPair (1 - β) (-93 / 250 : ℝ)) ^ 2 ≤ (37 / 50000 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (b1 := 1 - (17 / 40 : ℝ)) (b2 := 1 - (79 / 200 : ℝ))
      (Gb1_lo := (5027 / 10000 : ℝ)) (Gb2_hi := (51049 / 100000 : ℝ))
      (nt_lo := (66043 / 100000 : ℝ)) (nt_hi := (67009 / 100000 : ℝ))
      (e0_lo := (877179 / 1000000 : ℝ)) (e0_hi := (43859 / 50000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) G1mb_p7.1 G1mb_p6.2
      (by norm_num) nt_us_p6.1 nt_us_p7.2
      exp_b0_lo exp_b0_hi (by norm_num) (by norm_num) ⟨by linarith only [hβ.2], by linarith only [hβ.1]⟩
  exact rate_le_on_Icc (Gb2_hi := (44943 / 100000 : ℝ)) (G1mb2_hi := (1571 / 3125 : ℝ))
    (l2_lo := (693147 / 1000000 : ℝ)) (lb2_lo := (-85567 / 100000 : ℝ)) (l1mb2_lo := (-55339 / 100000 : ℝ))
    (l_Gb2_hi := (-79977 / 100000 : ℝ)) (l_G1mb2_hi := (-17193 / 25000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) Gb_p7_a2.2 G1mb_p7.2 hmono hea heb log_two_lo
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (by norm_num)

private lemma case_i8 : ∀ β ∈ Set.Icc (17 / 40 : ℝ) (221 / 500 : ℝ), ∀ a b : ℝ, rate β a b ≤ -(2008 / 1000 : ℝ) := by
  have hmono : MonotoneOn (fun u => rate u (-349 / 1000 : ℝ) (-93 / 250 : ℝ)) (Set.Icc (17 / 40 : ℝ) (221 / 500 : ℝ)) := by
    have hea_b1 : (11923 / 15625 : ℝ) ≤ Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) / (17 / 40 : ℝ)) := by
      have h := pow4_le_exp_neg (y := (114921 / 425000 : ℝ)) (by norm_num) (by unfold expP7; norm_num)
      have hEq : -((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) / (17 / 40 : ℝ) = -(114921 / 425000 : ℝ) := by norm_num
      rw [hEq]; exact le_trans (by unfold expP7; norm_num) h
    have heb_1mb1 : Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (17 / 40 : ℝ))) ≤ (398101 / 500000 : ℝ) := by
      have h := exp_neg_le_expP6 (y := (32761 / 143750 : ℝ)) (by norm_num)
      have hEq : -((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (17 / 40 : ℝ)) = -(32761 / 143750 : ℝ) := by norm_num
      rw [hEq]; exact le_trans h (by unfold expP6; norm_num)
    refine rate_monotone_on_Icc (Gb1_lo := (44941 / 100000 : ℝ)) (Gb2_hi := (45361 / 100000 : ℝ))
      (G1mb1_hi := (1571 / 3125 : ℝ)) (G1mb2_lo := (62297 / 125000 : ℝ)) (s1_hi := (29079 / 25000 : ℝ))
      (l_ratio_lo := (233049 / 1000000 : ℝ)) (l_Gb1_lo := (-39991 / 50000 : ℝ)) (l_G1mb1_hi := (-687721 / 1000000 : ℝ))
      (ea_b1_lo := (11923 / 15625 : ℝ)) (eb_1mb1_hi := (398101 / 500000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p7_a2.1 Gb_p8_a2.2 G1mb_p7.2 (by norm_num) G1mb_p8.1
      (by norm_num) s_p7.2
      (le_log_of_nonneg (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
      (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (by norm_num) hea_b1 heb_1mb1 (by norm_num)
  have hea : ∀ β ∈ Set.Icc (17 / 40 : ℝ) (221 / 500 : ℝ),
      ((-349 / 1000 : ℝ) + (Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * β *
        normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) /
          gaussianPair β (-349 / 1000 : ℝ)) ^ 2 ≤ (283 / 1000000 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (Gb1_lo := (44941 / 100000 : ℝ)) (Gb2_hi := (45361 / 100000 : ℝ))
      (nt_lo := (704941 / 1000000 : ℝ)) (nt_hi := (35573 / 50000 : ℝ))
      (e0_lo := (222859 / 250000 : ℝ)) (e0_hi := (891437 / 1000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p7_a2.1 Gb_p8_a2.2
      (by norm_num) nt_st_p8_a2.1 nt_st_p7_a2.2
      exp_a2_lo exp_a2_hi (by norm_num) (by norm_num) hβ
  have heb : ∀ β ∈ Set.Icc (17 / 40 : ℝ) (221 / 500 : ℝ),
      ((-93 / 250 : ℝ) + (Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * (1 - β) *
        normalTail (Real.sqrt ((1 - (1 - β)) / (1 - β)) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) /
          gaussianPair (1 - β) (-93 / 250 : ℝ)) ^ 2 ≤ (191 / 1000000 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (b1 := 1 - (221 / 500 : ℝ)) (b2 := 1 - (17 / 40 : ℝ))
      (Gb1_lo := (62297 / 125000 : ℝ)) (Gb2_hi := (1571 / 3125 : ℝ))
      (nt_lo := (67007 / 100000 : ℝ)) (nt_hi := (27027 / 40000 : ℝ))
      (e0_lo := (877179 / 1000000 : ℝ)) (e0_hi := (43859 / 50000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) G1mb_p8.1 G1mb_p7.2
      (by norm_num) nt_us_p7.1 nt_us_p8.2
      exp_b0_lo exp_b0_hi (by norm_num) (by norm_num) ⟨by linarith only [hβ.2], by linarith only [hβ.1]⟩
  exact rate_le_on_Icc (Gb2_hi := (45361 / 100000 : ℝ)) (G1mb2_hi := (249189 / 500000 : ℝ))
    (l2_lo := (693147 / 1000000 : ℝ)) (lb2_lo := (-408223 / 500000 : ℝ)) (l1mb2_lo := (-583397 / 1000000 : ℝ))
    (l_Gb2_hi := (-790517 / 1000000 : ℝ)) (l_G1mb2_hi := (-174099 / 250000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) Gb_p8_a2.2 G1mb_p8.2 hmono hea heb log_two_lo
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (by norm_num)

private lemma case_i9 : ∀ β ∈ Set.Icc (221 / 500 : ℝ) (9 / 20 : ℝ), ∀ a b : ℝ, rate β a b ≤ -(2008 / 1000 : ℝ) := by
  have hmono : MonotoneOn (fun u => rate u (-349 / 1000 : ℝ) (-93 / 250 : ℝ)) (Set.Icc (221 / 500 : ℝ) (9 / 20 : ℝ)) := by
    have hea_b1 : (771049 / 1000000 : ℝ) ≤ Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) / (221 / 500 : ℝ)) := by
      have h := pow4_le_exp_neg (y := (114921 / 442000 : ℝ)) (by norm_num) (by unfold expP7; norm_num)
      have hEq : -((1 / 100 + (-349 / 1000 : ℝ)) ^ 2) / (221 / 500 : ℝ) = -(114921 / 442000 : ℝ) := by norm_num
      rw [hEq]; exact le_trans (by unfold expP7; norm_num) h
    have heb_1mb1 : Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (221 / 500 : ℝ))) ≤ (790693 / 1000000 : ℝ) := by
      have h := exp_neg_le_expP6 (y := (32761 / 139500 : ℝ)) (by norm_num)
      have hEq : -((1 / 100 + (-93 / 250 : ℝ)) ^ 2) / (1 - (221 / 500 : ℝ)) = -(32761 / 139500 : ℝ) := by norm_num
      rw [hEq]; exact le_trans h (by unfold expP6; norm_num)
    refine rate_monotone_on_Icc (Gb1_lo := (453607 / 1000000 : ℝ)) (Gb2_hi := (455589 / 1000000 : ℝ))
      (G1mb1_hi := (249189 / 500000 : ℝ)) (G1mb2_lo := (248177 / 500000 : ℝ)) (s1_hi := (561793 / 500000 : ℝ))
      (l_ratio_lo := (20067 / 100000 : ℝ)) (l_Gb1_lo := (-31621 / 40000 : ℝ)) (l_G1mb1_hi := (-174099 / 250000 : ℝ))
      (ea_b1_lo := (771049 / 1000000 : ℝ)) (eb_1mb1_hi := (790693 / 1000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p8_a2.1 Gb_p9_a2.2 G1mb_p8.2 (by norm_num) G1mb_p9.1
      (by norm_num) s_p8.2
      (le_log_of_nonneg (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
      (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
      (by norm_num) hea_b1 heb_1mb1 (by norm_num)
  have hea : ∀ β ∈ Set.Icc (221 / 500 : ℝ) (9 / 20 : ℝ),
      ((-349 / 1000 : ℝ) + (Real.exp (-((1 / 100 + (-349 / 1000 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * β *
        normalTail (Real.sqrt ((1 - β) / β) * (Real.sqrt 2 * (1 / 100 + (-349 / 1000 : ℝ)))) /
          gaussianPair β (-349 / 1000 : ℝ)) ^ 2 ≤ (43 / 1000000 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (Gb1_lo := (453607 / 1000000 : ℝ)) (Gb2_hi := (455589 / 1000000 : ℝ))
      (nt_lo := (701949 / 1000000 : ℝ)) (nt_hi := (352471 / 500000 : ℝ))
      (e0_lo := (222859 / 250000 : ℝ)) (e0_hi := (891437 / 1000000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) Gb_p8_a2.1 Gb_p9_a2.2
      (by norm_num) nt_st_p9_a2.1 nt_st_p8_a2.2
      exp_a2_lo exp_a2_hi (by norm_num) (by norm_num) hβ
  have heb : ∀ β ∈ Set.Icc (221 / 500 : ℝ) (9 / 20 : ℝ),
      ((-93 / 250 : ℝ) + (Real.exp (-((1 / 100 + (-93 / 250 : ℝ)) ^ 2)) / Real.sqrt Real.pi) * (1 - β) *
        normalTail (Real.sqrt ((1 - (1 - β)) / (1 - β)) * (Real.sqrt 2 * (1 / 100 + (-93 / 250 : ℝ)))) /
          gaussianPair (1 - β) (-93 / 250 : ℝ)) ^ 2 ≤ (3 / 100000 : ℝ) := fun β hβ =>
    err_L_bound_on_Icc (b1 := 1 - (9 / 20 : ℝ)) (b2 := 1 - (221 / 500 : ℝ))
      (Gb1_lo := (248177 / 500000 : ℝ)) (Gb2_hi := (249189 / 500000 : ℝ))
      (nt_lo := (675673 / 1000000 : ℝ)) (nt_hi := (84793 / 125000 : ℝ))
      (e0_lo := (877179 / 1000000 : ℝ)) (e0_hi := (43859 / 50000 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) G1mb_p9.1 G1mb_p8.2
      (by norm_num) nt_us_p8.1 nt_us_p9.2
      exp_b0_lo exp_b0_hi (by norm_num) (by norm_num) ⟨by linarith only [hβ.2], by linarith only [hβ.1]⟩
  exact rate_le_on_Icc (Gb2_hi := (455589 / 1000000 : ℝ)) (G1mb2_hi := (124089 / 250000 : ℝ))
    (l2_lo := (693147 / 1000000 : ℝ)) (lb2_lo := (-199627 / 250000 : ℝ)) (l1mb2_lo := (-298919 / 500000 : ℝ))
    (l_Gb2_hi := (-196541 / 250000 : ℝ)) (l_G1mb2_hi := (-700461 / 1000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) Gb_p9_a2.2 G1mb_p9.2 hmono hea heb log_two_lo
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (le_log_of_nonpos (by norm_num) (by norm_num) (by unfold expP6; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (log_le_of_nonpos (by norm_num) (by norm_num) (by unfold expP7; norm_num) (by unfold expP7; norm_num))
    (by norm_num)

private lemma rate_le_left {β : ℝ} (hlo : 9 / 1000 ≤ β) (hhi : β ≤ 45 / 100) (a b : ℝ) :
    rate β a b ≤ -(2008 / 1000 : ℝ) := by
  by_cases h0 : β < 4 / 100
  · exact case_small_beta β ⟨by linarith only [hlo], by linarith only [h0]⟩ a b
  push Not at h0
  by_cases h1 : β ≤ 8 / 100
  · exact case_i1 β ⟨by linarith only [h0], by linarith only [h1]⟩ a b
  push Not at h1
  by_cases h2 : β ≤ 13 / 100
  · exact case_i2 β ⟨by linarith only [h1], by linarith only [h2]⟩ a b
  push Not at h2
  by_cases h3 : β ≤ 21 / 100
  · exact case_i3 β ⟨by linarith only [h2], by linarith only [h3]⟩ a b
  push Not at h3
  by_cases h4 : β ≤ 29 / 100
  · exact case_i4 β ⟨by linarith only [h3], by linarith only [h4]⟩ a b
  push Not at h4
  by_cases h5 : β ≤ 35 / 100
  · exact case_i5 β ⟨by linarith only [h4], by linarith only [h5]⟩ a b
  push Not at h5
  by_cases h6 : β ≤ 395 / 1000
  · exact case_i6 β ⟨by linarith only [h5], by linarith only [h6]⟩ a b
  push Not at h6
  by_cases h7 : β ≤ 425 / 1000
  · exact case_i7 β ⟨by linarith only [h6], by linarith only [h7]⟩ a b
  push Not at h7
  by_cases h8 : β ≤ 442 / 1000
  · exact case_i8 β ⟨by linarith only [h7], by linarith only [h8]⟩ a b
  push Not at h8
  exact case_i9 β ⟨by linarith only [h8], by linarith only [hhi]⟩ a b

private lemma rate_symm (β a b : ℝ) : rate (1 - β) b a = rate β a b := by
  unfold rate
  have h : 1 - (1 - β) = β := by ring
  rw [h]
  ring

private theorem main_H2 :
    ∀ β : ℝ, 9 / 1000 ≤ β → β ≤ 991 / 1000 → 1 / 10 ≤ |2 * β - 1| →
      ∀ a b : ℝ, rate β a b ≤ -(2008 / 1000 : ℝ) := by
  intro β hlo hhi hsep a b
  rcases le_or_gt (2 * β - 1) 0 with hle | hgt
  · rw [abs_of_nonpos hle] at hsep
    exact rate_le_left hlo (by linarith only [hsep]) a b
  · rw [abs_of_pos hgt] at hsep
    rw [← rate_symm β a b]
    exact rate_le_left (by linarith only [hhi]) (by linarith only [hsep]) b a

end

end Green91H2

theorem OMA.solution :
    OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R2_H2_R1_H2_R1.H2 :=
  Green91H2.main_H2
