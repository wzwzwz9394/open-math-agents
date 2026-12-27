import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! The upper rectangle for the pole-free completed zeta function. -/

-- Credit: @bigdegenenergy
-- Rectangle integral lemmas adapted from riemannZeta.distinct_prop_lt.R2.H1.
-- Those lemmas come from Zeta23, Copyright 2026 Anthropic, PBC, Apache 2.0.

namespace FiroozbakhtContour

open _root_.Complex _root_.Set Filter MeasureTheory
open scoped Interval Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im

noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * (Real.pi : ℂ) * I)) • RectangleIntegral f z w

def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_xi : Differentiable ℂ xi :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add
    (differentiable_const 1)

private lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

private lemma xi_mul_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s := by
  rw [xi, completedRiemannZeta_eq]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp
  ring

private lemma completed_mul_zeta {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [riemannZeta_def_of_ne_zero hs0]
  field_simp [Gammaℝ_ne_zero_of_re_pos hs]

private lemma xi_mul_zeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xi s = (s * (s - 1) * Gammaℝ s) * riemannZeta s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [xi_mul_completed hs0 hs1, completed_mul_zeta hs]
  ring

private lemma xi_ne_zero_right {s : ℂ} (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst s; simp [xi]
  · have hp : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := fun h => by simp [h] at hp
    rw [xi_mul_zeta hp hs1]
    exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (Gammaℝ_ne_zero_of_re_pos hp))
      (riemannZeta_ne_zero_of_one_le_re hs)

private lemma xi_zero_iff {s : ℂ} : xi s = 0 ↔ riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 := by
  have hleft : s.re ≤ 0 → xi s ≠ 0 := by
    intro hs
    rw [← xi_one_sub]
    apply xi_ne_zero_right
    simp
    linarith
  constructor
  · intro hz
    have hs0 : 0 < s.re := lt_of_not_ge (fun h => hleft h hz)
    have hs1 : s.re < 1 := lt_of_not_ge (fun h => xi_ne_zero_right h hz)
    have hn0 : s ≠ 0 := fun h => by simp [h] at hs0
    have hn1 : s ≠ 1 := fun h => by simp [h] at hs1
    rw [xi_mul_zeta hs0 hn1, mul_eq_zero] at hz
    exact ⟨hz.resolve_left
      (mul_ne_zero (mul_ne_zero hn0 (sub_ne_zero.mpr hn1)) (Gammaℝ_ne_zero_of_re_pos hs0)),
      hs0, hs1⟩
  · rintro ⟨hz, hs0, hs1⟩
    rw [xi_mul_zeta hs0 (fun h => by simp [h] at hs1), hz, mul_zero]

open intervalIntegral

private lemma cpow_ofReal_conj {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ (starRingEnd ℂ w) = starRingEnd ℂ ((x : ℂ) ^ w) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [cpow_def_of_ne_zero hx0, cpow_def_of_ne_zero hx0, ← Complex.exp_conj, map_mul,
    ← Complex.ofReal_log hx.le, Complex.conj_ofReal]

private lemma Gammaℝ_conj (s : ℂ) :
    Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Gammaℝ s) := by
  have h1 : -(starRingEnd ℂ s) / 2 = starRingEnd ℂ (-s / 2) := by
    simp [map_div₀, map_neg, map_ofNat]
  have h2 : starRingEnd ℂ s / 2 = starRingEnd ℂ (s / 2) := by
    simp [map_div₀, map_ofNat]
  rw [Gammaℝ_def, Gammaℝ_def, h1, h2, cpow_ofReal_conj Real.pi_pos, Gamma_conj, map_mul]

private lemma xi_conj (s : ℂ) : xi (starRingEnd ℂ s) = starRingEnd ℂ (xi s) := by
  have han1 : AnalyticOnNhd ℂ (fun w => starRingEnd ℂ (xi (starRingEnd ℂ w))) Set.univ :=
    (show Differentiable ℂ (fun w => starRingEnd ℂ (xi (starRingEnd ℂ w))) from
      fun w => by simpa [Function.comp_def] using
        (differentiable_xi (starRingEnd ℂ w)).conj_conj).differentiableOn.analyticOnNhd isOpen_univ
  have han2 : AnalyticOnNhd ℂ xi Set.univ :=
    differentiable_xi.differentiableOn.analyticOnNhd isOpen_univ
  have hev : (fun w => starRingEnd ℂ (xi (starRingEnd ℂ w))) =ᶠ[𝓝 (2 : ℂ)] xi := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {w : ℂ | 1 < w.re} by norm_num)] with w hw
    have hw' : 1 < w.re := hw
    have hc : 0 < (starRingEnd ℂ w).re := by simp; linarith
    have h1 : w ≠ 1 := fun h => by simp [h] at hw'
    have h1c : starRingEnd ℂ w ≠ 1 := fun h => h1 (by
      simpa using congrArg (starRingEnd ℂ) h)
    rw [xi_mul_zeta hc h1c, xi_mul_zeta (by linarith : 0 < w.re) h1, riemannZeta_conj,
      Gammaℝ_conj]
    simp
  have he := han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_univ
    (Set.mem_univ 2) hev (Set.mem_univ s)
  simpa using congrArg (starRingEnd ℂ) he

private lemma xi_deriv_conj (s : ℂ) :
    deriv xi (starRingEnd ℂ s) = starRingEnd ℂ (deriv xi s) := by
  have h : (⇑(starRingEnd ℂ) ∘ xi ∘ ⇑(starRingEnd ℂ)) = xi := by
    funext z
    simp [Function.comp_def, xi_conj]
  have hd := (differentiable_xi s).hasDerivAt.conj_conj
  rw [h] at hd
  exact hd.deriv

private lemma xi_logDeriv_conj (s : ℂ) :
    logDeriv xi (starRingEnd ℂ s) = starRingEnd ℂ (logDeriv xi s) := by
  rw [logDeriv_apply, logDeriv_apply, xi_deriv_conj, xi_conj, ← map_div₀]

private lemma xi_logDeriv_one_sub (s : ℂ) : logDeriv xi (1 - s) = -logDeriv xi s := by
  have hD : HasDerivAt (fun w : ℂ => 1 - w) (-1) s :=
    (hasDerivAt_id s).const_sub 1
  have he : xi ∘ (fun w : ℂ => 1 - w) = xi := funext xi_one_sub
  have key := logDeriv_comp (differentiable_xi (1 - s)) hD.differentiableAt
  rw [he, hD.deriv] at key
  simpa using (congrArg Neg.neg key).symm

private lemma xi_logDeriv_reflect (x y : ℝ) :
    logDeriv xi (1 - (x : ℂ) + y * I) =
      -starRingEnd ℂ (logDeriv xi (x + y * I)) := by
  have he : (1 : ℂ) - starRingEnd ℂ (x + (y : ℂ) * I) = 1 - (x : ℂ) + y * I := by
    simp [Complex.ext_iff]
  rw [← he, xi_logDeriv_one_sub, xi_logDeriv_conj]

private lemma xi_horizontal_fold {t : ℝ} (hgood : ∀ x : ℝ, xi (x + t * I) ≠ 0) :
    (∫ x in (-1 : ℝ)..2, logDeriv xi (x + t * I)) =
      2 * I * ((∫ x in (1 / 2 : ℝ)..2, logDeriv xi (x + t * I)).im : ℂ) := by
  let F := logDeriv xi
  have hcont : Continuous fun x : ℝ => F (x + t * I) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ha := differentiable_xi.analyticAt ((x : ℂ) + (t : ℂ) * I)
    exact ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + (t : ℂ) * I)
      (ha.deriv.continuousAt.div ha.continuousAt (hgood x)) (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1) (1 / 2))
    (hcont.intervalIntegrable (μ := volume) (1 / 2) 2)]
  have hleft : (∫ x in (-1 : ℝ)..(1 / 2), F (x + t * I)) =
      -starRingEnd ℂ (∫ x in (1 / 2 : ℝ)..2, F (x + t * I)) := by
    have hsub := intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => F (x + t * I))
      (a := (1 / 2 : ℝ)) (b := 2) (1 : ℝ)
    norm_num at hsub
    rw [← hsub, ← intervalIntegral_conj, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    push_cast
    exact xi_logDeriv_reflect x t
  rw [hleft, neg_add_eq_sub, Complex.sub_conj]
  push_cast
  ring

private lemma xi_vertical_fold (t : ℝ) :
    (∫ y in (0 : ℝ)..t, logDeriv xi (-1 + y * I)) =
      -starRingEnd ℂ (∫ y in (0 : ℝ)..t, logDeriv xi (2 + y * I)) := by
  rw [← intervalIntegral_conj, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro y hy
  have h := xi_logDeriv_reflect 2 y
  norm_num at h
  exact h

private lemma xi_real_integral :
    (∫ x in (-1 : ℝ)..2, logDeriv xi (x : ℂ)) = 0 := by
  let f (x : ℝ) := logDeriv xi (x : ℂ)
  have hsym : (∫ x in (-1 : ℝ)..2, f (1 - x)) = ∫ x in (-1 : ℝ)..2, f x := by
    rw [integral_comp_sub_left] <;> norm_num
  have hneg : (∫ x in (-1 : ℝ)..2, f (1 - x)) = -(∫ x in (-1 : ℝ)..2, f x) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [f]
    push_cast
    exact xi_logDeriv_one_sub _
  change (∫ x in (-1 : ℝ)..2, f x) = 0
  have hh := hsym.symm.trans hneg
  linear_combination hh / 2

theorem upper_rectangle_fold {t : ℝ}
    (hgood : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t) :
    RectangleIntegral' (logDeriv xi) (-1) (2 + t * I) =
      (((∫ y in (0 : ℝ)..t, logDeriv xi (2 + y * I)).re -
        (∫ x in (1 / 2 : ℝ)..2, logDeriv xi (x + t * I)).im) / Real.pi : ℝ) := by
  have hh (x : ℝ) : xi (x + t * I) ≠ 0 := fun h =>
    hgood _ (xi_zero_iff.mp h).1 (by simp)
  simp only [RectangleIntegral, HIntegral, VIntegral, neg_re, one_re, neg_im, one_im,
    neg_zero, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
    zero_mul, zero_add, add_zero, sub_zero, mul_one, re_ofNat, im_ofNat, ofReal_neg,
    ofReal_one, ofReal_ofNat, smul_eq_mul]
  simp only [ofReal_zero, zero_mul, add_zero]
  rw [xi_real_integral, xi_horizontal_fold hh, xi_vertical_fold]
  let A := ∫ x in (1 / 2 : ℝ)..2, logDeriv xi (x + t * I)
  let B := ∫ y in (0 : ℝ)..t, logDeriv xi (2 + y * I)
  change 1 / (2 * (Real.pi : ℂ) * I) *
    (0 - 2 * I * (A.im : ℂ) + I * B - I * -starRingEnd ℂ B) =
      (((B.re - A.im) / Real.pi : ℝ) : ℂ)
  have he : 0 - 2 * I * (A.im : ℂ) + I * B - I * -starRingEnd ℂ B =
      I * (B + starRingEnd ℂ B) - 2 * I * (A.im : ℂ) := by ring
  rw [he, Complex.add_conj]
  push_cast
  field_simp [Complex.I_ne_zero, Real.pi_ne_zero]

end

end FiroozbakhtContour

/-! A continuous logarithm of gamma on the right half-plane. -/

-- Credit: @bigdegenenergy
-- Gudermann sums and Stirling limits adapted from DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.

namespace FiroozbakhtGammaGlobal

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval

noncomputable section

private def B3 (u : ℝ) : ℝ := u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u

private lemma abs_B3_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |B3 u| ≤ 1 / 16 := by
  unfold B3
  have h01 := mul_nonneg h0 (sub_nonneg.2 h1)
  rw [abs_le]
  constructor <;>
    nlinarith [mul_nonneg h01 (sq_nonneg (u - 1 / 2)), sq_nonneg (u - 1 / 2), mul_nonneg h0 h01,
      mul_nonneg (sub_nonneg.2 h1) h01]

private def gT (w : ℂ) : ℂ := (w + 1 / 2) * (log (w + 1) - log w) - 1
private def hT (w : ℂ) : ℂ := gT w - (1 / (12 * w) - 1 / (12 * (w + 1)))

private lemma slit {w : ℂ} (hw : 0 < w.re) {u : ℝ} (hu : 0 ≤ u) : w + (u : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  simpa using add_pos_of_pos_of_nonneg hw hu

private lemma ne0 {w : ℂ} (hw : 0 < w.re) {u : ℝ} (hu : 0 ≤ u) : w + (u : ℂ) ≠ 0 :=
  slitPlane_ne_zero (slit hw hu)

private def prim (w t : ℂ) : ℂ :=
  t + (-3 * (w + 1 / 2)) * log (w + t) - (3 * w ^ 2 + 3 * w + 1 / 2) * (w + t)⁻¹
    + (w * (w + 1) * (w + 1 / 2) / 2) * ((w + t) ^ 2)⁻¹

private lemma hasDerivAt_prim {w : ℂ} (hw : 0 < w.re) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun u : ℝ => prim w u) ((B3 u : ℂ) / (w + u) ^ 3) u := by
  have h0 := ne0 hw hu
  have hl : HasDerivAt (fun t : ℂ => w + t) 1 (u : ℂ) := (hasDerivAt_id _).const_add w
  have h2 := (hl.clog (slit hw hu)).const_mul (-3 * (w + 1 / 2))
  have h3 := (hl.inv h0).const_mul (3 * w ^ 2 + 3 * w + 1 / 2)
  have h4 := ((hl.pow 2).inv (pow_ne_zero 2 h0)).const_mul (w * (w + 1) * (w + 1 / 2) / 2)
  have H := (((hasDerivAt_id (u : ℂ)).add h2).sub h3).add h4
  have H' := H.comp_ofReal
  convert H' using 1
  · funext y; simp only [prim, Pi.add_apply, Pi.sub_apply, Pi.inv_apply, Pi.pow_apply, id]
  · simp only [B3, Pi.pow_apply]; push_cast; field_simp; ring

private lemma hT_eq_integral {w : ℂ} (hw : 0 < w.re) :
    hT w = -(1 / 3) * ∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3 := by
  have hc : ContinuousOn (fun u : ℝ => (B3 u : ℂ) / (w + u) ^ 3) (uIcc 0 1) := by
    refine ContinuousOn.div (by unfold B3; push_cast; fun_prop) (by fun_prop) ?_
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    exact pow_ne_zero 3 (ne0 hw hu.1)
  rw [integral_eq_sub_of_hasDerivAt (fun u hu => hasDerivAt_prim hw
    ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hu).1)) (ContinuousOn.intervalIntegrable hc)]
  have hw0 : w ≠ 0 := by simpa using ne0 hw (le_refl (0 : ℝ))
  have hw1 : w + 1 ≠ 0 := by simpa using ne0 hw (zero_le_one : (0 : ℝ) ≤ 1)
  simp only [hT, gT, prim, ofReal_one, ofReal_zero, add_zero]
  field_simp
  ring

private lemma hT_bound {w : ℂ} (hw : 0 < w.re) :
    ‖hT w‖ ≤ 1 / w.re ^ 3 := by
  rw [hT_eq_integral hw, norm_mul]
  have hI : ‖∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3‖ ≤ 1 / w.re ^ 3 := by
    have hh : ∀ u ∈ uIcc (0 : ℝ) 1, ‖(B3 u : ℂ) / (w + u) ^ 3‖ ≤ 1 / w.re ^ 3 := by
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hB := abs_B3_le hu.1 hu.2
      have hx : w.re ≤ ‖w + (u : ℂ)‖ := by
        have hR := Complex.re_le_norm (w + (u : ℂ))
        simp only [add_re, ofReal_re] at hR
        linarith [hu.1]
      gcongr
      linarith
    have h := norm_integral_le_of_norm_le_const (fun u hu => hh u (uIoc_subset_uIcc hu))
    simpa using h
  have hscale : ‖(-(1/3) : ℂ)‖ ≤ 1 := by
    norm_num [norm_div]
  exact (mul_le_mul hscale hI (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma hT_continuousAt {z : ℂ} (hz : 0 < z.re) : ContinuousAt hT z := by
  have hz0 : z ≠ 0 := by simpa using ne0 hz (le_refl (0 : ℝ))
  have hz1 : z + 1 ≠ 0 := by simpa using ne0 hz (zero_le_one : (0 : ℝ) ≤ 1)
  have c0 := (Complex.hasDerivAt_log
    (show z ∈ slitPlane by simpa using slit hz (le_refl (0 : ℝ)))).continuousAt
  have c1 := (Complex.hasDerivAt_log
    (show z + 1 ∈ slitPlane by simpa using slit hz (zero_le_one : (0 : ℝ) ≤ 1))).continuousAt.comp
    (f := fun w : ℂ => w + 1) (by fun_prop)
  have ht0 : ContinuousAt (fun w : ℂ => 1 / (12 * w)) z :=
    continuousAt_const.div (by fun_prop) (mul_ne_zero (by norm_num) hz0)
  have ht1 : ContinuousAt (fun w : ℂ => 1 / (12 * (w + 1))) z :=
    continuousAt_const.div (by fun_prop) (mul_ne_zero (by norm_num) hz1)
  unfold hT gT
  exact (((continuousAt_id.add continuousAt_const).mul (c1.sub c0)).sub
    continuousAt_const).sub (ht0.sub ht1)

private lemma hT_dom {a : ℝ} (ha : 0 < a) :
    ∃ bound : ℕ → ℝ, Summable bound ∧
      ∀ (n : ℕ) (z : ℂ), a ≤ z.re → ‖hT (z + n)‖ ≤ bound n := by
  let d := min a 1
  have hd : 0 < d := lt_min ha zero_lt_one
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) := by
    have hh := (Real.summable_nat_rpow_inv.mpr (show (1 : ℝ) < 3 by norm_num))
    simpa [Real.rpow_natCast, one_div, Nat.cast_succ, Function.comp_def] using
      (hh.comp_injective Nat.succ_injective)
  refine ⟨fun n => (1 / d ^ 3) * (1 / ((n : ℝ) + 1) ^ 3), hsum.mul_left _, ?_⟩
  intro n z hz
  have hk : d * ((n : ℝ) + 1) ≤ (z + n).re := by
    simp only [add_re, natCast_re]
    nlinarith [min_le_left a (1 : ℝ), min_le_right a (1 : ℝ),
      mul_nonneg (sub_nonneg.mpr (min_le_right a (1 : ℝ))) (Nat.cast_nonneg (α := ℝ) n)]
  have hp : 0 < (z + n).re := (by positivity : 0 < d * ((n : ℝ) + 1)).trans_le hk
  refine (hT_bound hp).trans ?_
  calc
    _ ≤ 1 / (d * ((n : ℝ) + 1)) ^ 3 := by gcongr
    _ = _ := by dsimp; rw [mul_pow, one_div_mul_one_div]

private lemma summable_hT {z : ℂ} (hz : 0 < z.re) :
    Summable fun n : ℕ => hT (z + n) := by
  obtain ⟨b, hb, hdom⟩ := hT_dom hz
  exact (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hdom n z le_rfl) hb).of_norm

private def theta (z : ℂ) : ℂ := 1 / (12 * z) + ∑' k : ℕ, hT (z + k)

private lemma continuousAt_theta {z : ℂ} (hz : 0 < z.re) : ContinuousAt theta z := by
  let a : ℝ := z.re / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let S : Set ℂ := {w | a ≤ w.re}
  obtain ⟨b, hb, hdom⟩ := hT_dom ha
  have hc : ContinuousOn (fun w : ℂ => ∑' n : ℕ, hT (w + n)) S := by
    apply continuousOn_tsum _ hb hdom
    intro n w hw
    have hw' : a ≤ w.re := hw
    exact ((hT_continuousAt (show 0 < (w + (n : ℂ)).re by
      simp only [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n])).comp
        (f := fun w : ℂ => w + n) (by fun_prop)).continuousWithinAt
  have hS : S ∈ 𝓝 z :=
    mem_of_superset ((isOpen_lt continuous_const continuous_re).mem_nhds
      (show z ∈ {w : ℂ | a < w.re} from by dsimp [a]; linarith)) (fun w hw => (show a < w.re from hw).le)
  have hz0 : z ≠ 0 := by simpa using ne0 hz (le_refl (0 : ℝ))
  unfold theta
  exact (continuousAt_const.div (by fun_prop) (mul_ne_zero (by norm_num) hz0)).add
    ((hc z (mem_of_mem_nhds hS)).continuousAt hS)

lemma sum_log_eq (z : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), log (z + j) =
      (z + n + 1 / 2) * log (z + n) - (z - 1 / 2) * log z - n - ∑ k ∈ Finset.range n, gT (z + k) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, gT]
    push_cast
    rw [add_assoc z (n : ℂ) 1]
    ring

lemma GammaSeq_eq_exp {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    GammaSeq z n = cexp (z * (Real.log n : ℂ) + (Real.log (Nat.factorial n) : ℂ)
      - ∑ j ∈ Finset.range (n + 1), log (z + j)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz (Nat.cast_nonneg (α := ℝ) j)
  rw [GammaSeq, exp_sub, exp_add, exp_sum, cpow_def_of_ne_zero hn', natCast_log, natCast_log,
    exp_log (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]
  congr 1
  · rw [mul_comm z]
  · exact Finset.prod_congr rfl fun j _ => (exp_log (hj j)).symm

lemma tendsto_log_factorial :
    Tendsto (fun n : ℕ => Real.log (Nat.factorial n) - (n + 1 / 2) * Real.log n + n) atTop
      (𝓝 (Real.log (2 * Real.pi) / 2)) := by
  have h := ((Real.continuousAt_log (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi).add_const (1 / 2 * Real.log 2)
  have hlim : Real.log √Real.pi + 1 / 2 * Real.log 2 = Real.log (2 * Real.pi) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by positivity)]; ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, Stirling.log_stirlingSeq_formula]
  rw [Real.log_mul (by norm_num) hn0.ne', Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

lemma tendsto_log_shift {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop (𝓝 z) := by
  have hz0 : z ≠ 0 := by simpa using ne0 hz (le_refl (0 : ℝ))
  have hu : Tendsto (fun n : ℕ => z / n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat z, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero hz0 (Nat.cast_ne_zero.2 (by omega))
  have hd : HasDerivAt log 1 1 := by
    simpa using hasDerivAt_log (by simp : (1 : ℂ) ∈ slitPlane)
  have hs := hd.tendsto_slope_zero.comp hu
  have hc : Tendsto (fun n : ℕ => z + z * (z + 1 / 2) * (1 / (n : ℂ))) atTop (𝓝 z) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)).const_mul
      (z * (z + 1 / 2)) |>.const_add z
  have := hc.mul hs
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (1 : ℂ) + z / n ≠ 0 := by
    have := ne0 hz (Nat.cast_nonneg (α := ℝ) n)
    contrapose! this
    have : z + n = n * (1 + z / n) := by field_simp; ring
    simp_all
  have hsplit : log (z + n) = (Real.log n : ℂ) + log (1 + z / n) := by
    rw [← log_ofReal_mul hn0 h1]; congr 1; push_cast; field_simp; ring
  simp only [Function.comp, log_one, sub_zero, smul_eq_mul, hsplit, add_sub_cancel_left]
  field_simp
  ring

lemma tendsto_sum_gT {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, gT (z + k)) atTop (𝓝 (theta z)) := by
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz (Nat.cast_nonneg (α := ℝ) j)
  have hf : Tendsto (fun n : ℕ => 1 / (12 * (z + n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (z / n + 1)⁻¹ * (1 / (n : ℂ)) / 12) atTop
        (𝓝 ((0 + 1)⁻¹ * 0 / 12)) :=
      ((((tendsto_const_div_atTop_nhds_zero_nat z).add_const 1).inv₀ (by norm_num)).mul
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ))).div_const 12
    simp only [zero_add, inv_one, mul_zero, zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : z / n + 1 ≠ 0 := by
      intro h; apply hj n; field_simp at h; linear_combination h
    field_simp
  have hS := (summable_hT hz).hasSum.tendsto_sum_nat
  have := (hf.const_sub (1 / (12 * z))).add hS
  simp only [sub_zero] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  have hg : ∀ k : ℕ, gT (z + (k : ℂ)) = (1 / (12 * (z + (k : ℂ)))
      - 1 / (12 * (z + ((k + 1 : ℕ) : ℂ)))) + hT (z + (k : ℂ)) := by
    intro k; simp only [hT]; push_cast; rw [add_assoc]; ring
  have hsum : ∑ k ∈ Finset.range n, gT (z + (k : ℂ)) = (1 / (12 * z) - 1 / (12 * (z + (n : ℂ))))
      + ∑ k ∈ Finset.range n, hT (z + (k : ℂ)) := by
    rw [Finset.sum_congr rfl (fun k _ => hg k), Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun k : ℕ => 1 / (12 * (z + (k : ℂ))))]
    simp
  exact hsum.symm

/-- Stirling's formula with Gudermann remainder, valid for every `z` off the real axis. -/
theorem Gamma_eq_exp {z : ℂ} (hz : 0 < z.re) :
    Gamma z = cexp ((z - 1 / 2) * log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + theta z) := by
  have hE : Tendsto (fun n : ℕ => (z - 1 / 2) * log z + ∑ k ∈ Finset.range n, gT (z + k)
      + ((Real.log (Nat.factorial n) - (n + 1 / 2) * Real.log n + n : ℝ) : ℂ)
      - (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop
      (𝓝 ((z - 1 / 2) * log z + theta z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) - z)) :=
    ((((tendsto_sum_gT hz).const_add _).add
      ((continuous_ofReal.tendsto _).comp tendsto_log_factorial)).sub (tendsto_log_shift hz))
  have hG : Tendsto (GammaSeq z) atTop
      (𝓝 (cexp ((z - 1 / 2) * log z + theta z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) - z))) := by
    refine ((continuous_exp.tendsto _).comp hE).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [GammaSeq_eq_exp hz (by omega), Function.comp, sum_log_eq]
    congr 1
    push_cast
    ring
  rw [tendsto_nhds_unique (GammaSeq_tendsto_Gamma z) hG]
  congr 1
  ring


def gammaLog (z : ℂ) : ℂ :=
  (z - 1 / 2) * log z - z + (Real.log (2 * Real.pi) / 2 : ℝ) + theta z

theorem gammaLog_exp {z : ℂ} (hz : 0 < z.re) :
    exp (gammaLog z) = Gamma z := (Gamma_eq_exp hz).symm

theorem continuousAt_gammaLog {z : ℂ} (hz : 0 < z.re) : ContinuousAt gammaLog z := by
  have hlog := (Complex.hasDerivAt_log
    (show z ∈ slitPlane by simpa using slit hz (le_refl (0 : ℝ)))).continuousAt
  unfold gammaLog
  exact (((((continuousAt_id.sub continuousAt_const).mul hlog).sub continuousAt_id).add
    continuousAt_const).add (continuousAt_theta hz))

theorem eulerLog_im_limit {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ =>
      (z * (Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), log (z + j)).im)
      atTop (𝓝 (gammaLog z).im) := by
  have hE : Tendsto (fun n : ℕ => (z - 1 / 2) * log z + ∑ k ∈ Finset.range n, gT (z + k)
      + ((Real.log (Nat.factorial n) - (n + 1 / 2) * Real.log n + n : ℝ) : ℂ)
      - (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop
      (𝓝 ((z - 1 / 2) * log z + theta z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) - z)) :=
    ((((tendsto_sum_gT hz).const_add _).add
      ((continuous_ofReal.tendsto _).comp tendsto_log_factorial)).sub (tendsto_log_shift hz))
  have he :
      (z - 1 / 2) * log z + theta z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) - z =
        gammaLog z := by unfold gammaLog; ring
  rw [he] at hE
  refine ((continuous_im.tendsto _).comp hE).congr (fun n => ?_)
  simp only [Function.comp_def, sum_log_eq, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
    Complex.natCast_im, Complex.im_sum, Complex.mul_im]
  simp [Complex.log_re, Complex.norm_natCast] <;> ring

theorem gammaLog_one_im : (gammaLog 1).im = 0 := by
  have hsum := summable_hT (z := 1) (by norm_num)
  unfold gammaLog theta
  simp only [Complex.add_im]
  rw [Complex.im_tsum hsum]
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.log_one, mul_zero,
    Complex.zero_im, Complex.one_im, Complex.div_ofNat_im, zero_div, sub_zero, zero_add]
  have hh (n : ℕ) : (hT (1 + (n : ℂ))).im = 0 := by
    have hcast : 1 + (n : ℂ) = ((1 + (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
    unfold hT gT
    rw [hcast, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log (by positivity),
      ← Complex.ofReal_log (by positivity)]
    simp [Complex.div_im]
  simp [hh]

end

end FiroozbakhtGammaGlobal

/-! The phase of Euler's finite gamma products and of their limit. -/

-- Credit: @bigdegenenergy

namespace FiroozbakhtGamma

open Complex Set Filter
open scoped Topology

noncomputable section

theorem hasDerivAt_log_lift {g L : ℂ → ℂ} {s g' : ℂ}
    (hL : ContinuousAt L s) (hg : HasDerivAt g g' s)
    (h : (Complex.exp ∘ L) =ᶠ[𝓝 s] g) :
    HasDerivAt L (g' / g s) s := by
  have hs : Complex.exp (L s) = g s := h.self_of_nhds
  have hg0 : g s ≠ 0 := hs ▸ exp_ne_zero _
  let F (w : ℂ) := g w / g s
  have hF : F s = 1 := div_self hg0
  have hslit : F s ∈ slitPlane := by rw [hF]; simp
  have hd := ((hg.div_const (g s)).clog hslit).const_add (L s)
  have he : (fun w => L s + Complex.log (F w)) =ᶠ[𝓝 s] L := by
    have hcl : ContinuousAt (fun w => (L w - L s).im) s :=
      Complex.continuous_im.continuousAt.comp (hL.sub continuousAt_const)
    have hsmall : ∀ᶠ w in 𝓝 s, (L w - L s).im ∈ Ioo (-Real.pi) Real.pi := by
      apply hcl.eventually
      apply isOpen_Ioo.mem_nhds
      simp [Real.pi_pos]
    filter_upwards [h, hsmall] with w hw hs'
    dsimp [Function.comp_def] at hw
    have hEq : F w = Complex.exp (L w - L s) := by
      unfold F
      rw [Complex.exp_sub, hs, hw]
    rw [hEq, Complex.log_exp hs'.1 hs'.2.le]
    ring
  have hd' : HasDerivAt (fun w => L s + Complex.log (F w))
      (g' / g s / F s) s := hd
  rw [hF, div_one] at hd'
  exact hd'.congr_of_eventuallyEq he.symm

end

end FiroozbakhtGamma

/-! The logarithmic derivative on the right side of the zeta contour. -/

-- Credit: @bigdegenenergy
-- Bounds adapted from the two sibling proofs for joint integrability and the log-zeta tail.

namespace FiroozbakhtZetaRight

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology Interval ArithmeticFunction

noncomputable section

def zetaLog : ℂ → ℂ := LSeries (fun (n : ℕ) => (Λ n / Real.log n : ℂ))

private lemma norm_logDeriv_zeta_tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 2 ≤ s.re →
      ‖logDeriv riemannZeta s‖ ≤ C * Real.exp ((2 - s.re) * Real.log 2) := by
  let g (n : ℕ) := Λ (n + 2) * ((n : ℝ) + 2) ^ (-(2 : ℝ))
  let C := ∑' n, g n
  have hg : Summable g := by
    have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)
    have hsn := hs.norm.comp_injective (show Function.Injective (fun n : ℕ => n + 2) from
      fun _ _ h => Nat.add_right_cancel h)
    apply hsn.congr
    intro n
    simp only [Function.comp_apply, LSeries.term_of_ne_zero (by omega : n + 2 ≠ 0)]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Complex.cpow_two, norm_pow, Complex.norm_natCast]
    simp [g, Nat.cast_add, div_eq_mul_inv]
  refine ⟨C, tsum_nonneg (fun _ => by dsimp [g]; positivity), ?_⟩
  intro s hs
  let c := Real.exp ((2 - s.re) * Real.log 2)
  let f (n : ℕ) : ℂ := (Λ (n + 2) : ℂ) / ((n : ℂ) + 2) ^ s
  have h1 : 1 < s.re := by linarith
  have hsg := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h1
  rw [neg_div, ← logDeriv_apply] at hsg
  rw [← norm_neg, ← hsg, LSeries_def₀ (by simp)]
  have hS : Summable (fun n : ℕ => (Λ n : ℂ) / (n : ℂ) ^ s) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt h1
    exact h.congr (by intro n; by_cases h0 : n = 0 <;> simp [h0, LSeries.term_of_ne_zero])
  have hF : Summable f := by
    simpa [f, Nat.cast_add] using (summable_nat_add_iff 2).mpr hS
  rw [hS.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hS).tsum_eq_zero_add]
  have hz : (Λ 0 : ℝ) = 0 := by simp
  simp only [hz, ArithmeticFunction.vonMangoldt_apply_one, Complex.ofReal_zero, zero_div,
    zero_add, show ∀ n : ℕ, n + 1 + 1 = n + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
  change ‖∑' n, f n‖ ≤ C * c
  have hle (n : ℕ) : ‖f n‖ ≤ c * g n := by
    let x : ℝ := n + 2
    have hx : 2 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hx0 : 0 < x := by linarith
    have hb : x ^ (2 - s.re) ≤ c := by
      dsimp [c]
      rw [Real.rpow_def_of_pos hx0, Real.exp_le_exp]
      simpa only [mul_comm (Real.log 2)] using
        mul_le_mul_of_nonpos_right (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx) (by linarith : 2 - s.re ≤ 0)
    have hz : ((n : ℂ) + 2) = (x : ℂ) := by simp [x]
    dsimp [f]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), hz,
      norm_cpow_eq_rpow_re_of_nonneg hx0.le (by linarith)]
    calc
      _ = x ^ (2 - s.re) * g n := by
        change Λ (n + 2) / x ^ s.re = x ^ (2 - s.re) * (Λ (n + 2) * x ^ (-(2 : ℝ)))
        rw [mul_left_comm, ← Real.rpow_add hx0, show 2 - s.re + -(2 : ℝ) = -s.re by ring,
          Real.rpow_neg hx0.le, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by dsimp [g]; positivity)
  have hcg := hg.mul_left c
  have hfnorm : Summable (fun n => ‖f n‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) hle hcg
  calc
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hfnorm
    _ ≤ ∑' n, c * g n := hfnorm.tsum_le_tsum hle hcg
    _ = _ := by rw [tsum_mul_left, mul_comm c C]

private lemma sum_inverse_square :
    (∑' n : ℕ, ((n : ℝ) + 2) ^ (-(2 : ℝ))) ≤ 2 / 3 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 : ℕ)) := by
    have h' := (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective
      (f := fun n : ℕ => 1 / (n : ℂ) ^ (2 : ℂ)) Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ, Complex.cpow_two] using h'
  have h : (Real.pi : ℂ) ^ (2 : ℕ) / 6 =
      ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (2 : ℕ) := by
    simpa only [riemannZeta_two, Complex.cpow_two] using zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hshift := (summable_nat_add_iff 1).mpr hsum
  rw [hsum.tsum_eq_zero_add] at h
  have hreal := congrArg Complex.re h
  rw [Complex.add_re, Complex.re_tsum hshift] at hreal
  have hn (n : ℕ) :
      (1 / (↑(n + 1) + 1 : ℂ) ^ (2 : ℕ)).re = ((n : ℝ) + 2) ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    push_cast
    rw [add_assoc]
    have hc : (n : ℂ) + (1 + 1) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re,
      one_div]
  simp_rw [hn] at hreal
  norm_num [← Complex.ofReal_pow, ← Complex.ofReal_div] at hreal
  have heq : (∑' n : ℕ, ((n : ℝ) + 2) ^ (-(2 : ℝ))) = Real.pi ^ 2 / 6 - 1 := by
    have hterm (n : ℕ) : ((n : ℝ) + 2) ^ (-(2 : ℝ)) = (((n : ℝ) + 2)^2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
    simp_rw [hterm]
    linarith only [hreal]
  rw [heq]
  nlinarith [Real.pi_pos, Real.pi_lt_d2,
    mul_nonneg Real.pi_pos.le (sub_nonneg.mpr Real.pi_lt_d2.le)]

private lemma norm_zetaLog {s : ℂ} (hs : 2 ≤ s.re) :
    ‖zetaLog s‖ ≤ (2 / 3) * Real.exp ((2 - s.re) * Real.log 2) := by
  have h1 : 1 < s.re := by linarith
  rw [zetaLog, LSeries_def₀ (by simp)]
  let f (n : ℕ) : ℂ := (Λ (n + 2) / Real.log (n + 2) : ℂ) / ((n : ℂ) + 2) ^ s
  let g (n : ℕ) : ℝ := ((n : ℝ) + 2) ^ (-(2 : ℝ))
  let c : ℝ := Real.exp ((2 - s.re) * Real.log 2)
  have hg : Summable g := by
    have hh := (Real.summable_nat_rpow.mpr (by norm_num : -(2 : ℝ) < -1)).comp_injective
      (f := fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) (show Function.Injective (fun n : ℕ => n + 2) from fun _ _ h => Nat.add_right_cancel h)
    simpa [g, Function.comp_def, Nat.cast_add] using hh
  have hb (n : ℕ) : ‖f n‖ ≤ c * g n := by
    let x : ℝ := (n : ℝ) + 2
    have hx : 2 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hxp : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hvm : Λ (n + 2) ≤ Real.log x := by
      simpa [x, Nat.cast_add] using (ArithmeticFunction.vonMangoldt_le_log (n := n + 2))
    have hg0 : 0 ≤ g n := by dsimp [g]; positivity
    have hpow : x ^ (2 - s.re) ≤ c := by
      dsimp [c]
      rw [Real.rpow_def_of_pos hxp, Real.exp_le_exp]
      simpa only [mul_comm (Real.log 2)] using
        mul_le_mul_of_nonpos_right (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx) (by linarith : 2 - s.re ≤ 0)
    have hm : ‖(Λ (n + 2) / Real.log (n + 2) : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      exact (div_le_one hlog).mpr hvm
    have hden : ‖((n : ℂ) + 2) ^ s‖ = x ^ s.re := by
      rw [show (n : ℂ) + 2 = (x : ℂ) by simp [x],
        Complex.norm_cpow_eq_rpow_re_of_nonneg hxp.le (by linarith)]
    calc
      ‖f n‖ ≤ 1 / x ^ s.re := by
        dsimp [f]
        rw [norm_div, hden]
        exact div_le_div_of_nonneg_right hm (by positivity)
      _ = x ^ (2 - s.re) * g n := by
        change 1 / x ^ s.re = x ^ (2 - s.re) * x ^ (-(2 : ℝ))
        rw [← Real.rpow_add hxp, show 2 - s.re + -(2 : ℝ) = -s.re by ring,
          Real.rpow_neg hxp.le, one_div]
      _ ≤ c * g n := mul_le_mul_of_nonneg_right hpow hg0
  have hcg : Summable (fun n => c * g n) := hg.mul_left c
  have hfnorm : Summable (fun n => ‖f n‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) hb hcg
  have hf := hfnorm.of_norm
  have hfull : Summable (fun n : ℕ => (Λ n / Real.log n : ℂ) / (n : ℂ) ^ s) := by
    apply (summable_nat_add_iff 2).mp
    simpa [f, Nat.cast_add] using hf
  rw [hfull.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hfull).tsum_eq_zero_add]
  have hz : (Λ 0 : ℝ) = 0 := by simp
  have ho : (Λ 1 : ℝ) = 0 := by simp
  simp only [hz, ho, Complex.ofReal_zero, zero_div, zero_add]
  simp only [show ∀ n : ℕ, n + 1 + 1 = n + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
  change ‖∑' n, f n‖ ≤ (2 / 3) * c
  calc
    ‖∑' n, f n‖ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hfnorm
    _ ≤ ∑' n, c * g n := hfnorm.tsum_le_tsum hb hcg
    _ = c * ∑' n, g n := tsum_mul_left
    _ ≤ (2 / 3) * c := by
      rw [mul_comm (2 / 3 : ℝ) c]
      exact mul_le_mul_of_nonneg_left sum_inverse_square (Real.exp_pos _).le


private lemma abscissa_zetaLog :
    LSeries.abscissaOfAbsConv (fun (n : ℕ) => (Λ n / Real.log n : ℂ)) ≤ 1 := by
  apply LSeries.abscissaOfAbsConv_le_of_le_const
  refine ⟨1, fun n hn => ?_⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  have hn2 : 1 < n := by omega
  rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact (div_le_one (Real.log_pos (by exact_mod_cast hn2))).mpr
    ArithmeticFunction.vonMangoldt_le_log

private lemma hasDerivAt_zetaLog {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt zetaLog (logDeriv riemannZeta s) s := by
  have hlt : LSeries.abscissaOfAbsConv (fun (n : ℕ) => (Λ n / Real.log n : ℂ)) < s.re :=
    abscissa_zetaLog.trans_lt (by exact_mod_cast hs)
  have hd : DifferentiableAt ℂ zetaLog s := (LSeries_hasDerivAt hlt).differentiableAt
  have he : (fun w => exp (zetaLog w)) =ᶠ[𝓝 s] riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show s ∈ {w : ℂ | 1 < w.re} from hs)] with w hw
    exact riemannZeta_eq_exp_LSeries hw
  have hdζ := hd.hasDerivAt.cexp.congr_of_eventuallyEq he.symm
  have hz0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have ht : deriv riemannZeta s = riemannZeta s * deriv zetaLog s := by
    rw [hdζ.deriv, show exp (zetaLog s) = riemannZeta s from riemannZeta_eq_exp_LSeries hs]
  rw [logDeriv_apply, ht, mul_comm (riemannZeta s), mul_div_cancel_right₀ _ hz0]
  exact hd.hasDerivAt

private lemma zetaLog_two_im : (zetaLog 2).im = 0 := by
  have h := norm_zetaLog (s := 2) (by norm_num)
  norm_num at h
  have him := Complex.abs_im_le_norm (zetaLog 2)
  obtain ⟨hl, hu⟩ := abs_le.mp (him.trans h)
  have hl' : -Real.pi < (zetaLog 2).im := by linarith [Real.pi_gt_three]
  have hu' : (zetaLog 2).im ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hexp : exp (zetaLog 2) = riemannZeta 2 :=
    riemannZeta_eq_exp_LSeries (by norm_num : 1 < (2 : ℂ).re)
  rw [← Complex.log_exp hl' hu', hexp,
    riemannZeta_two, Complex.log_im, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, Complex.arg_ofReal_of_nonneg (by positivity)]

private lemma zetaLog_vertical (t : ℝ) :
    (∫ y in (0 : ℝ)..t, (logDeriv riemannZeta (2 + (y : ℂ) * I)).re) =
      (zetaLog (2 + (t : ℂ) * I)).im := by
  have hd (y : ℝ) :
      HasDerivAt (fun v : ℝ => (zetaLog (2 + (v : ℂ) * I)).im)
        (logDeriv riemannZeta (2 + (y : ℂ) * I)).re y := by
    have hp : HasDerivAt (fun u : ℂ => 2 + u * I) I (y : ℂ) := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (2 : ℂ)
    have h := (hasDerivAt_zetaLog (s := 2 + (y : ℂ) * I) (by norm_num)).comp (h := fun u : ℂ => 2 + u * I) (y : ℂ) hp
    simpa only [Complex.imCLM_apply, Complex.mul_I_im, Function.comp_def] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y h.comp_ofReal
  have hc : Continuous (fun y : ℝ => (logDeriv riemannZeta (2 + (y : ℂ) * I)).re) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    let s : ℂ := 2 + (y : ℂ) * I
    have han := analyticOn_riemannZeta s (by
      intro he
      have he' := congrArg Complex.re he
      norm_num [s] at he')
    have hne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num [s])
    exact continuous_re.continuousAt.comp (ContinuousAt.comp
      (f := fun y : ℝ => 2 + (y : ℂ) * I)
      (han.deriv.continuousAt.div han.continuousAt hne) (by fun_prop))
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (hc.intervalIntegrable 0 t)]
  simp [zetaLog_two_im]

private lemma exp_major_integrable (C : ℝ) :
    IntegrableOn (fun x : ℝ => C * Real.exp ((2-x) * Real.log 2)) (Ioi 2) := by
  have hi := (integrableOn_exp_mul_Ioi (a := -Real.log 2)
    (neg_lt_zero.mpr (Real.log_pos (by norm_num))) 2).const_mul
    (C * Real.exp (2 * Real.log 2))
  have he : (fun x : ℝ => C * Real.exp ((2-x) * Real.log 2)) =
      fun x => (C * Real.exp (2 * Real.log 2)) * Real.exp (-Real.log 2 * x) := by
    funext x
    rw [show (2-x) * Real.log 2 = 2 * Real.log 2 + -Real.log 2 * x by ring,
      Real.exp_add]
    ring
  rw [he]
  exact hi

private lemma exp_major_tendsto (C : ℝ) :
    Tendsto (fun x : ℝ => C * Real.exp ((2-x) * Real.log 2)) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x - 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hm := ht.const_mul_atTop_of_neg (show -Real.log (2 : ℝ) < 0 from neg_lt_zero.mpr (Real.log_pos (by norm_num)))
  have hh := (Real.tendsto_exp_atBot.comp hm).const_mul C
  simpa only [mul_zero, Function.comp_def,
    show ∀ x : ℝ, -Real.log 2 * (x - 2) = (2-x) * Real.log 2 by intro x; ring] using hh

private lemma zetaLog_horizontal (t : ℝ) :
    (∫ x in Ioi (2 : ℝ), -(logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).im) =
      (zetaLog (2 + (t : ℂ) * I)).im := by
  let F (x : ℝ) := (zetaLog ((x : ℂ) + (t : ℂ) * I)).im
  let g (x : ℝ) := (logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).im
  have hd (x : ℝ) (hx : x ∈ Ici 2) : HasDerivAt F (g x) x := by
    have hxp : 1 < x := by have := hx.out; linarith
    have hp : HasDerivAt (fun u : ℂ => u + (t : ℂ) * I) 1 (x : ℂ) :=
      (hasDerivAt_id _).add_const _
    have h := (hasDerivAt_zetaLog (s := (x : ℂ) + t * I) (by simpa using hxp)).comp (h := fun u : ℂ => u + (t : ℂ) * I) (x : ℂ) hp
    simpa only [F, g, Complex.imCLM_apply, mul_one, Function.comp_def] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h.comp_ofReal
  have hζ : Measurable riemannZeta := by
    apply measurable_of_measurable_on_compl_singleton (a := 1)
    exact (continuousOn_iff_continuous_domRestrict.mp
      differentiableOn_riemannZeta.continuousOn).measurable
  have hlog : Measurable (logDeriv riemannZeta) :=
    (measurable_deriv riemannZeta).div hζ
  have hm : Measurable g := Complex.continuous_im.measurable.comp (hlog.comp
    (by fun_prop : Measurable fun x : ℝ => (x : ℂ) + (t : ℂ) * I))
  obtain ⟨C, hC, hbound⟩ := norm_logDeriv_zeta_tail
  have hi : IntegrableOn g (Ioi (2 : ℝ)) := by
    apply (exp_major_integrable C).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (2 : ℝ)))] with x hx
    have h := hbound ((x : ℂ) + (t : ℂ) * I) (by simpa using hx.le)
    exact (Complex.abs_im_le_norm _).trans (by simpa using h)
  have hlim : Tendsto F atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (exp_major_tendsto (2 / 3))
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have h := norm_zetaLog (s := (x : ℂ) + (t : ℂ) * I) (by simpa using hx)
    exact (Complex.abs_im_le_norm _).trans (by simpa using h)
  change (∫ x in Ioi (2 : ℝ), -g x) = F 2
  rw [MeasureTheory.integral_neg, integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hlim, zero_sub, neg_neg]

theorem zeta_right (t : ℝ) :
    (∫ y in (0 : ℝ)..t, (logDeriv riemannZeta (2 + (y : ℂ) * I)).re) =
      ∫ x in Ioi (2 : ℝ), -(logDeriv riemannZeta ((x : ℂ) + (t : ℂ) * I)).im :=
  (zetaLog_vertical t).trans (zetaLog_horizontal t).symm

end

end FiroozbakhtZetaRight

namespace FiroozbakhtContour

open _root_.Complex _root_.Set Filter MeasureTheory intervalIntegral
open scoped Interval Topology

noncomputable section

private def polyGamma (s : ℂ) : ℂ := s * (s - 1) * Gammaℝ s

private def polyGammaLog (s : ℂ) : ℂ :=
  log s + log (s - 1) + FiroozbakhtGammaGlobal.gammaLog (s / 2) -
    (s / 2) * (Real.log Real.pi : ℂ)

private lemma polyGamma_ne_zero {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    polyGamma s ≠ 0 := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  exact mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) (Gammaℝ_ne_zero_of_re_pos hs)

private lemma polyGamma_analyticAt {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ polyGamma s := by
  have hG : AnalyticAt ℂ Gammaℝ s := by
    have hpow : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s := by
      have hh : AnalyticAt ℂ (fun z : ℂ => -(z / 2)) s := by fun_prop
      have he : (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) =
          fun z : ℂ => exp (log (Real.pi : ℂ) * -(z / 2)) := by
        funext z
        rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)]
        congr 1
        ring
      rw [he]
      exact (analyticAt_const.mul hh).cexp
    have hγ : AnalyticAt ℂ Gamma (s / 2) := by
      apply DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re})
      · intro w hw
        exact (Complex.differentiableAt_Gamma w (fun n hn => by
          have he := congrArg Complex.re hn
          simp at he
          have h : 0 < w.re := hw
          linarith [Nat.cast_nonneg (α := ℝ) n])).differentiableWithinAt
      · apply (isOpen_lt continuous_const continuous_re).mem_nhds
        simpa using (show 0 < s.re / 2 by positivity)
    exact hpow.mul (hγ.comp (f := fun w : ℂ => w / 2) (by fun_prop))
  exact (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hG

private lemma polyGammaLog_exp {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    exp (polyGammaLog s) = polyGamma s := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hr : 0 < (s / 2).re := by simp; positivity
  have hp : (Real.pi : ℂ) ^ (-s / 2) = (exp (s / 2 * (Real.log Real.pi : ℂ)))⁻¹ := by
    rw [← exp_neg, cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero),
      ← Complex.ofReal_log Real.pi_pos.le]
    congr 1
    ring
  rw [polyGammaLog, exp_sub, exp_add, exp_add, exp_log h0, exp_log (sub_ne_zero.mpr hs1),
    FiroozbakhtGammaGlobal.gammaLog_exp hr, polyGamma, Gammaℝ_def, hp, div_eq_mul_inv]
  ring

private lemma polyGammaLog_deriv {s : ℂ} (hs : 0 < s.re) (hslit : s - 1 ∈ slitPlane) :
    HasDerivAt polyGammaLog (logDeriv polyGamma s) s := by
  have hs1 : s ≠ 1 := fun h => slitPlane_ne_zero hslit (sub_eq_zero.mpr h)
  have h0 : s ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hs)
  have hr : 0 < (s / 2).re := by simp; positivity
  have hc : ContinuousAt polyGammaLog s := by
    unfold polyGammaLog
    exact (((Complex.hasDerivAt_log h0).continuousAt.add ((Complex.hasDerivAt_log hslit).continuousAt.comp
      (f := fun s : ℂ => s - 1) (by fun_prop))).add
        ((FiroozbakhtGammaGlobal.continuousAt_gammaLog hr).comp
          (f := fun w : ℂ => w / 2) (by fun_prop))).sub (by fun_prop)
  have hev : (exp ∘ polyGammaLog) =ᶠ[𝓝 s] polyGamma := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show s ∈ {w : ℂ | 0 < w.re} from hs), eventually_ne_nhds hs1] with w hw h1
    exact polyGammaLog_exp hw h1
  exact FiroozbakhtGamma.hasDerivAt_log_lift hc
    (polyGamma_analyticAt hs).differentiableAt.hasDerivAt hev

private lemma polyGammaLog_two : (polyGammaLog 2).im = 0 := by
  have hlog : (log (2 : ℂ)).im = 0 := by
    rw [log_im, ← Complex.ofReal_ofNat, Complex.arg_ofReal_of_nonneg (by norm_num)]
  norm_num [polyGammaLog, hlog, FiroozbakhtGammaGlobal.gammaLog_one_im]

private lemma polyGammaLog_top {t : ℝ} (ht : 0 < t) :
    (polyGammaLog (1 / 2 + (t : ℂ) * I)).im =
      Real.pi + (FiroozbakhtGammaGlobal.gammaLog (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).im -
        t / 2 * Real.log Real.pi := by
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  have him : s.im = t := by simp [s]
  have hsc : s - 1 = -starRingEnd ℂ s := by
    apply Complex.ext <;> norm_num [s]
  have hnot : s.arg ≠ Real.pi := by
    intro he
    have h := Complex.sin_arg s
    rw [he, Real.sin_pi, him] at h
    have hne : s ≠ 0 := fun h => by simp [h] at him; linarith
    exact (div_ne_zero ht.ne' (norm_ne_zero_iff.mpr hne)) h.symm
  have hh : (s - 1).arg = -s.arg + Real.pi := by
    rw [hsc, Complex.arg_neg_eq_arg_add_pi_of_im_neg
      (by rw [Complex.conj_im, him]; linarith), Complex.arg_conj, if_neg hnot]
  change (polyGammaLog s).im = _
  have he : s / 2 = 1 / 4 + ((t / 2 : ℝ) : ℂ) * I := by
    dsimp [s]
    push_cast
    ring
  have hpi : (s / 2 * (Real.log Real.pi : ℂ)).im = t / 2 * Real.log Real.pi := by
    simp [Complex.mul_im, him]
  simp only [polyGammaLog, Complex.sub_im, Complex.add_im, Complex.log_im, hh, hpi]
  rw [he]
  ring

private lemma logDeriv_xi_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1)
    (hζ : riemannZeta s ≠ 0) :
    logDeriv xi s = logDeriv polyGamma s + logDeriv riemannZeta s := by
  have he : xi =ᶠ[𝓝 s] polyGamma * riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show s ∈ {w : ℂ | 0 < w.re} from hs), eventually_ne_nhds hs1] with w hw h1
    exact xi_mul_zeta hw h1
  rw [(logDeriv_congr_nhds he).self_of_nhds]
  change logDeriv (fun w => polyGamma w * riemannZeta w) s = _
  exact logDeriv_mul _ (polyGamma_ne_zero hs hs1) hζ
    (polyGamma_analyticAt hs).differentiableAt (differentiableAt_riemannZeta hs1)

private lemma zeta_tail_integrable (t : ℝ) :
    IntegrableOn (fun x : ℝ => -(logDeriv riemannZeta ((x : ℂ) + t * I)).im) (Ioi 2) := by
  have hζ : Measurable riemannZeta := by
    apply measurable_of_measurable_on_compl_singleton (a := 1)
    exact (continuousOn_iff_continuous_domRestrict.mp
      differentiableOn_riemannZeta.continuousOn).measurable
  have hlog : Measurable (logDeriv riemannZeta) := (measurable_deriv riemannZeta).div hζ
  have hm : Measurable (fun x : ℝ => -(logDeriv riemannZeta ((x : ℂ) + t * I)).im) :=
    (Complex.continuous_im.measurable.comp (hlog.comp
      (by fun_prop : Measurable fun x : ℝ => (x : ℂ) + (t : ℂ) * I))).neg
  obtain ⟨C, _, hbound⟩ := FiroozbakhtZetaRight.norm_logDeriv_zeta_tail
  apply (FiroozbakhtZetaRight.exp_major_integrable C).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (2 : ℝ)))] with x hx
  have h := hbound ((x : ℂ) + (t : ℂ) * I) (by simpa using hx.le)
  simpa [Real.norm_eq_abs] using (Complex.abs_im_le_norm _).trans h

private lemma integral_contour_zeta {t : ℝ} (ht : 0 < t)
    (hgood : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ t) :
    RectangleIntegral' (logDeriv xi) (-1) (2 + t * I) =
      ((1 + ((∫ x in Ioi (1 / 2 : ℝ), -(logDeriv riemannZeta ((x : ℂ) + t * I)).im) +
        (FiroozbakhtGammaGlobal.gammaLog (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).im -
        t / 2 * Real.log Real.pi) / Real.pi : ℝ) : ℂ) := by
  let X (x : ℝ) : ℂ := (x : ℂ) + (t : ℂ) * I
  let Y (y : ℝ) : ℂ := 2 + (y : ℂ) * I
  let A := uIcc (1 / 2 : ℝ) 2
  let B := uIcc (0 : ℝ) t
  have hA (x : ℝ) (hx : x ∈ A) : 0 < (X x).re ∧ X x - 1 ∈ slitPlane ∧
      riemannZeta (X x) ≠ 0 := by
    have hx' : x ∈ uIcc (1 / 2 : ℝ) 2 := hx
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hx'
    have hx1 := hx'.1
    exact ⟨by simp [X]; linarith, mem_slitPlane_iff.mpr (Or.inr (by simpa [X] using ht.ne')),
      fun hz => hgood (X x) hz (by simp [X])⟩
  have hB (y : ℝ) : 0 < (Y y).re ∧ Y y - 1 ∈ slitPlane ∧ riemannZeta (Y y) ≠ 0 := by
    exact ⟨by simp [Y], mem_slitPlane_iff.mpr (Or.inl (by simp [Y])),
      riemannZeta_ne_zero_of_one_le_re (by simp [Y])⟩
  have hXA : ∀ x ∈ A, X x ≠ 1 := fun x hx h => slitPlane_ne_zero (hA x hx).2.1 (sub_eq_zero.mpr h)
  have hYB : ∀ y : ℝ, Y y ≠ 1 := fun y h => slitPlane_ne_zero (hB y).2.1 (sub_eq_zero.mpr h)
  have hpolyA : ContinuousOn (fun x : ℝ => (logDeriv polyGamma (X x)).im) A := by
    intro x hx
    have ha := polyGamma_analyticAt (hA x hx).1
    exact (Complex.continuous_im.continuousAt.comp (ContinuousAt.comp (f := X)
      (ha.deriv.continuousAt.div ha.continuousAt (polyGamma_ne_zero (hA x hx).1 (hXA x hx)))
      (by unfold X; fun_prop))).continuousWithinAt
  have hpolyB : Continuous (fun y : ℝ => (logDeriv polyGamma (Y y)).re) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have ha := polyGamma_analyticAt (hB y).1
    exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := Y)
      (ha.deriv.continuousAt.div ha.continuousAt (polyGamma_ne_zero (hB y).1 (hYB y)))
      (by unfold Y; fun_prop))
  have hzetaA : ContinuousOn (fun x : ℝ => (logDeriv riemannZeta (X x)).im) A := by
    intro x hx
    have ha := analyticOn_riemannZeta (X x) (by simpa using hXA x hx)
    exact (Complex.continuous_im.continuousAt.comp (ContinuousAt.comp (f := X)
      (ha.deriv.continuousAt.div ha.continuousAt (hA x hx).2.2)
      (by unfold X; fun_prop))).continuousWithinAt
  have hzetaB : Continuous (fun y : ℝ => (logDeriv riemannZeta (Y y)).re) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have ha := analyticOn_riemannZeta (Y y) (by simpa using hYB y)
    exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (f := Y)
      (ha.deriv.continuousAt.div ha.continuousAt (hB y).2.2)
      (by unfold Y; fun_prop))
  have hAtop :
      (∫ x in (1 / 2 : ℝ)..2, (logDeriv xi (X x)).im) =
        (∫ x in (1 / 2 : ℝ)..2, (logDeriv polyGamma (X x)).im) +
        ∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (X x)).im := by
    rw [← intervalIntegral.integral_add hpolyA.intervalIntegrable hzetaA.intervalIntegrable]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    rw [logDeriv_xi_eq (hA x hx).1 (hXA x hx) (hA x hx).2.2, Complex.add_im]
  have hBr :
      (∫ y in (0 : ℝ)..t, (logDeriv xi (Y y)).re) =
        (∫ y in (0 : ℝ)..t, (logDeriv polyGamma (Y y)).re) +
        ∫ y in (0 : ℝ)..t, (logDeriv riemannZeta (Y y)).re := by
    rw [← intervalIntegral.integral_add (hpolyB.intervalIntegrable 0 t) (hzetaB.intervalIntegrable 0 t)]
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [logDeriv_xi_eq (hB y).1 (hYB y) (hB y).2.2, Complex.add_re]
  have hAtopPoly :
      (∫ x in (1 / 2 : ℝ)..2, (logDeriv polyGamma (X x)).im) =
        (polyGammaLog (X 2)).im - (polyGammaLog (X (1 / 2))).im := by
    refine integral_eq_sub_of_hasDerivAt (f := fun x => (polyGammaLog (X x)).im)
      (fun x hx => ?_) hpolyA.intervalIntegrable
    have hh : HasDerivAt (fun u : ℂ => u + (t : ℂ) * I) 1 (x : ℂ) :=
      (hasDerivAt_id _).add_const _
    have h := (polyGammaLog_deriv (hA x hx).1 (hA x hx).2.1).comp
      (h := fun u : ℂ => u + (t : ℂ) * I) (x : ℂ) hh
    simpa [X, Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h.comp_ofReal
  have hBrPoly :
      (∫ y in (0 : ℝ)..t, (logDeriv polyGamma (Y y)).re) =
        (polyGammaLog (Y t)).im - (polyGammaLog (Y 0)).im := by
    refine integral_eq_sub_of_hasDerivAt (f := fun y => (polyGammaLog (Y y)).im)
      (fun y _ => ?_) (hpolyB.intervalIntegrable 0 t)
    have hh : HasDerivAt (fun u : ℂ => 2 + u * I) I (y : ℂ) := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (2 : ℂ)
    have h := (polyGammaLog_deriv (hB y).1 (hB y).2.1).comp
      (h := fun u : ℂ => 2 + u * I) (y : ℂ) hh
    simpa only [Y, Complex.imCLM_apply, Complex.mul_I_im, Function.comp_def] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y h.comp_ofReal
  have hzetatail :
      (∫ y in (0 : ℝ)..t, (logDeriv riemannZeta (Y y)).re) -
        (∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (X x)).im) =
        ∫ x in Ioi (1 / 2 : ℝ), -(logDeriv riemannZeta (X x)).im := by
    have he : Ioc (1 / 2 : ℝ) 2 ∪ Ioi 2 = Ioi (1 / 2 : ℝ) := by
      ext x
      simp only [mem_union, mem_Ioc, mem_Ioi]
      constructor
      · rintro (h | h)
        · exact h.1
        · linarith
      · intro hx
        exact (le_or_gt x 2).imp (fun h => ⟨hx, h⟩) id
    have hd : Disjoint (Ioc (1 / 2 : ℝ) 2) (Ioi 2) :=
      disjoint_left.mpr (fun _ h₁ h₂ => not_lt_of_ge h₁.2 h₂)
    have hi : IntegrableOn (fun x => -(logDeriv riemannZeta (X x)).im) (Ioc (1 / 2 : ℝ) 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hzetaA.intervalIntegrable.neg
    have ht' : IntegrableOn (fun x => -(logDeriv riemannZeta (X x)).im) (Ioi 2) :=
      zeta_tail_integrable t
    rw [← he, setIntegral_union hd measurableSet_Ioi hi ht', MeasureTheory.integral_neg,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
    rw [FiroozbakhtZetaRight.zeta_right t]
    ring
  rw [upper_rectangle_fold hgood]
  have hAint : IntervalIntegrable (fun x => logDeriv xi (X x)) volume (1 / 2) 2 := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have ha := differentiable_xi.analyticAt (X x)
    have hne : xi (X x) ≠ 0 := fun h => (hA x hx).2.2 (xi_zero_iff.mp h).1
    exact (ContinuousAt.comp (f := X) (ha.deriv.continuousAt.div ha.continuousAt hne)
      (by unfold X; fun_prop)).continuousWithinAt
  have hBint : IntervalIntegrable (fun y => logDeriv xi (Y y)) volume 0 t := by
    apply Continuous.intervalIntegrable
    apply continuous_iff_continuousAt.mpr
    intro y
    have ha := differentiable_xi.analyticAt (Y y)
    have hne : xi (Y y) ≠ 0 := fun h => (hB y).2.2 (xi_zero_iff.mp h).1
    exact ContinuousAt.comp (f := Y) (ha.deriv.continuousAt.div ha.continuousAt hne)
      (by unfold Y; fun_prop)
  have hre : (∫ y in (0 : ℝ)..t, logDeriv xi (Y y)).re =
      ∫ y in (0 : ℝ)..t, (logDeriv xi (Y y)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hBint).symm
  have him : (∫ x in (1 / 2 : ℝ)..2, logDeriv xi (X x)).im =
      ∫ x in (1 / 2 : ℝ)..2, (logDeriv xi (X x)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hAint).symm
  change ((((∫ y in (0 : ℝ)..t, logDeriv xi (Y y)).re -
        (∫ x in (1 / 2 : ℝ)..2, logDeriv xi (X x)).im) / Real.pi : ℝ) : ℂ) = _
  rw [hre, him, hBr, hAtop, hBrPoly, hAtopPoly]
  have he : Y t = X 2 := rfl
  have hzero : Y 0 = (2 : ℂ) := by simp [Y]
  rw [he, hzero, polyGammaLog_two]
  have htop : (polyGammaLog (X (1 / 2))).im =
      Real.pi + (FiroozbakhtGammaGlobal.gammaLog (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).im -
        t / 2 * Real.log Real.pi := by
    have he' : X (1 / 2) = 1 / 2 + (t : ℂ) * I := by unfold X; push_cast <;> rfl
    rw [he', polyGammaLog_top ht]
  rw [htop]
  change _ = ((1 + ((∫ x in Ioi (1 / 2 : ℝ), -(logDeriv riemannZeta (X x)).im) +
    (FiroozbakhtGammaGlobal.gammaLog (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).im -
    t / 2 * Real.log Real.pi) / Real.pi : ℝ) : ℂ)
  apply congrArg Complex.ofReal
  field_simp [Real.pi_ne_zero]
  linarith only [hzetatail]

end

end FiroozbakhtContour

open Filter

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro t ht hgood phase hphase
  have ht0 : 0 < t := by linarith
  let z : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I
  have hz : 0 < z.re := by norm_num [z]
  change Filter.Tendsto (fun n : ℕ =>
    (z * (Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), Complex.log (z + j)).im)
      Filter.atTop (nhds phase) at hphase
  have hp := tendsto_nhds_unique hphase (FiroozbakhtGammaGlobal.eulerLog_im_limit hz)
  subst phase
  exact FiroozbakhtContour.integral_contour_zeta ht0 hgood

