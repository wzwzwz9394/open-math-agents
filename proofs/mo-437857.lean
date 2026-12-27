import OMAStatements.S_mo_437857
import Mathlib

/-!
# Counting and locating the root shells of the prime series

The prime asymptotic calibrates the factorial scaling. Rouché compares
a truncation on a circle to one dominant term or to the limiting analytic
function. The two-term estimate controls the binomial residual, and the
Mahler estimate controls the total absolute logarithmic radial error.
Credits for the two adapted developments appear at the start of each.
-/

-- Credit: @MBimrose, adapted from A097144 R1.H2, including the PNT sources credited below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8aa9847cd2b227e01b3bb51b51386bf8c594d983/proofs/oeis-a097144.R1.H2.lean
namespace OnionPNT
--
-- Proof ported from `proofs/Erdos5.erdos_5.variants.goldston_pintz_yildirim.R1.H3.R1.H1.lean`
-- (lefttosolve main, commit f75819ba), where it sits under `section PNTBundle`; that file records
-- the bundle's own upstream provenance in its header by commit: the PNT kit comes from an accepted
-- Erdos687 maier_pomerance proof (commit 8daa5611) and a finite initial-range patch (commit
-- 7a174830, Apache-2.0).  The original bundle proved a different
-- statement. We use the theta limit and the bridge to nth primes.
-- The bundle is pure Mathlib complex analysis (no project-specific identifiers) and provides
-- `OMAPNT.tendsto_psi_div`, `OMAPNT.tendsto_theta_div` (the Prime Number Theorem in theta and psi
-- form). The unused dyadic corollary is omitted here.
-- ==========================================================================
section PNTBundle
section kitPNT

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace OMAPNT

noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_sub {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z - g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 - RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_sub hf.1 hg.1, intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1, intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [RI_split (m := a) (ii_inv_horiz (by simp; linarith) _ _) (ii_inv_horiz (by simp; linarith) _ _)
    (ii_inv_horiz hb.ne' _ _) (ii_inv_horiz hb.ne' _ _), RI_inv_sym ha hb, RI_eq_zero, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]

theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have hcongr : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply RI_congr _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, RI_add (RIable_of_contOn hgc hx0 hx1 hy0 hy1) (RIable_of_contOn hic hx0 hx1 hy0 hy1),
    RI_const_mul, RI_inv ha hb hac, RI_eq_zero (hg.mono hR)]
  ring

noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

noncomputable def Gint (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)

section analytic

variable {a : ℝ → ℝ} {B : ℝ}

theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)

theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)

theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (aesm_integrand hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact norm_integrand_le hbd z (le_trans hc (le_of_lt hx))

theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_integrand hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (integrableOn_integrand hmeas hbd hz hX)]
  ring

theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [tail_eq hmeas hbd hz hX]
  have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact norm_integrand_le hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]

theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => norm_integrand_le hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring

theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ → ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [hsub]
  have hfeq : GX a X = fun z => mellin f (-z) := funext hfe
  rw [hfeq]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp

  exact hm.comp z differentiableAt_id.neg

end analytic

noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]

theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop

theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz

theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]

theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring

theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith

theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this

theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith

section core

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK0U : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU hK0U
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact hK0U (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ → ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ → ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := RI_pole (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (KN_differentiable L R).differentiableOn)
    rw [KN_zero, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := RI_pole (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((GX_differentiable hmeas hbd hX1).mul (KN_differentiable L R)).differentiableOn
    rw [KN_zero, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((GX_differentiable hmeas hbd hX1).continuous.continuousOn.mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have hmR0 : (-R) ≠ 0 := by linarith
  have hmRm : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have hRmD : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith

  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hfc (fun y hy => memv hRmD hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hgc (fun y hy => memv hRm hy hR0)

  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring

  have hRpos2 : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re → z.re ≤ R → |z.im| = R → ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1 hX1) (q_top hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R → |z.im| ≤ R → ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1' hX1) (q_box hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
        (head_bound_exp hbd h2 hX1) (q_top hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (q_top hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R → |z.im| ≤ R → ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
      (head_bound_exp hbd h1' hX1) (q_box hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring

  have habsR : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using habsR))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have hnorm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith

end core

section newmanthm

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]

theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

section tauberian

theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ → ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ → ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p → 0 < q → IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (hmono.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have hdiff : ∀ p q : ℝ, 1 ≤ p → 1 ≤ q → I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ → Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this

  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have hdpos : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have hxle : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on hxle
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (hmono ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := hdiff x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith

  have lo : ∀ ε > 0, ε < c → ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have hdpos : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have hxle : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on hxle (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (hmono ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        simp only [hF]
        linarith
    have := hdiff x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith

end tauberian

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k

theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k

theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k

theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le

theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := psiAP_div_bound b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith

theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((psiAP_measurable b).div measurable_id).sub measurable_const

variable [NeZero q]

def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}

theorem Uq_open : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const

theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

noncomputable def Gq (b : ZMod q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)

theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _

theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((aux_differentiableAt b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1

theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    integrableOn_integrand ((psiAP_measurable b).div measurable_id)
      (fun x hx => psiAP_div_bound b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiAP_nonneg b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact psiAP_le b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring

theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

section pnt

theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, Icc_one_eq_Ioc_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := tendsto_psiAP (q := 1) (1 : ZMod 1) isUnit_one
  simpa [psiAP_one] using this

theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := tendsto_psi_div.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring


end pnt
end OMAPNT
end kitPNT

end PNTBundle

open Filter Topology MeasureTheory Set Asymptotics
open scoped Interval

/-- L2 = PNT: `θ x = ∑_{p ≤ x} log p` satisfies `θ x ~ x`.
Not in Mathlib (only explicit Chebyshev bounds are); this supplies the PNT input used below. -/
private lemma theta_asymptotic :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1) :=
  OMAPNT.tendsto_theta_div

/-! ### L3: from `θ x ~ x` to `π x ~ x / log x` -/

/-- L3: Abel summation with `f = log`, `c = 1_Primes`, plus `θ x ~ x`, gives
`π x * log x / x → 1`. -/
private lemma pi_asymptotic_of_theta
    (hθ : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1)) :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (nhds 1) := by
  -- Abel summation (Mathlib's `theta_eq_primeCounting_mul_log_sub_integral`) is available in the
  -- sharp form `π ⌊x⌋ - θ x / log x = O(x / log x ^ 2)`.
  have hO : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x)
      =O[atTop] (fun x : ℝ => x / Real.log x ^ 2) :=
    Chebyshev.primeCounting_sub_theta_div_log_isBigO
  -- Multiply by `log x / x`: the error term is `O(1 / log x)`, hence tends to `0`.
  have hbig : (fun x : ℝ => ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x)
        * (Real.log x / x)) =O[atTop] (fun x : ℝ => (Real.log x)⁻¹) := by
    refine (hO.mul (Asymptotics.isBigO_refl (fun x : ℝ => Real.log x / x) atTop)).congr'
      (Filter.EventuallyEq.refl _ _) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlog : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    field_simp
  have hE : Tendsto (fun x : ℝ => ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x)
        * (Real.log x / x)) atTop (nhds 0) := by
    have h1 : (fun x : ℝ => (Real.log x)⁻¹) =o[atTop] (fun _ : ℝ => (1 : ℝ)) :=
      (Asymptotics.isLittleO_one_iff ℝ).mpr Real.tendsto_log_atTop.inv_tendsto_atTop
    exact (Asymptotics.isLittleO_one_iff ℝ).mp (hbig.trans_isLittleO h1)
  -- Add `θ x / x`, which tends to `1` by hypothesis.
  have hsum : Tendsto (fun x : ℝ => ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x)
        * (Real.log x / x) + Chebyshev.theta x / x) atTop (nhds 1) := by
    have := hE.add hθ
    simpa using this
  -- The sum is exactly `π ⌊x⌋ * log x / x` for `x > 1`.
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hlog : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
  field_simp
  ring


/-! ### L4: Abel summation, `∑_{p ≤ x} p = x π x - ∫_0^x π` -/


/-! ### L6: the `n`-th prime is `n log n (1 + o(1))` -/

/-- The `n`-th prime, as a real number. -/
private noncomputable def p (n : ℕ) : ℝ := (Nat.nth Nat.Prime n : ℝ)

private lemma one_lt_p (n : ℕ) : (1 : ℝ) < p n := by
  have h' : 1 < Nat.nth Nat.Prime n := by
    have := Nat.add_two_le_nth_prime n
    omega
  have : (1 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast h'
  simpa [p] using this

/-- The `n`-th prime is at least `4` for `n ≥ 2`, so `log (p n) ≥ 1`. -/
private lemma four_le_p {n : ℕ} (hn : 2 ≤ n) : (4 : ℝ) ≤ p n := by
  have h' : 4 ≤ Nat.nth Nat.Prime n := by
    have := Nat.add_two_le_nth_prime n
    omega
  have : (4 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast h'
  simpa [p] using this

/-- The exact index identity: `π (p_n) = n + 1` for `Nat.primeCounting` (counting primes `≤ x`). -/
private lemma primeCounting_nth_prime (n : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
  have hstep : Nat.primeCounting' (Nat.nth Nat.Prime n + 1)
      = Nat.primeCounting' (Nat.nth Nat.Prime n)
        + if Nat.Prime (Nat.nth Nat.Prime n) then 1 else 0 :=
    Nat.count_succ (p := Nat.Prime) (Nat.nth Nat.Prime n)
  have hsucc : Nat.primeCounting (Nat.nth Nat.Prime n)
      = Nat.primeCounting' (Nat.nth Nat.Prime n + 1) := rfl
  rw [hsucc, hstep, Nat.primeCounting'_nth_eq, if_pos (Nat.prime_nth_prime n)]

/-- `log x ≤ x / 2` for `x > 0`; the useful substitute for the missing "`log` is much smaller
than any power" estimate in the elementary range. -/
private lemma log_le_half {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h3 : 2 * (Real.sqrt x - 1) ≤ x / 2 := by
    nlinarith [Real.sq_sqrt hx.le, sq_nonneg (Real.sqrt x - 2)]
  linarith

/-- Explicit form of step 2: if `p n ≤ 2 n log (p n)` and `n ≥ 4`, then `log (p n) ≤ 3 log n`. -/
private lemma log_p_le_three_log {n : ℕ} (hn : 4 ≤ n) (h : p n ≤ 2 * ((n : ℝ) * Real.log (p n))) :
    Real.log (p n) ≤ 3 * Real.log (n : ℝ) := by
  set l := Real.log (p n) with hl
  have hp0 : 0 < p n := by linarith [one_lt_p n]
  have hl0 : 0 < l := Real.log_pos (one_lt_p n)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hlne : l ≠ 0 := ne_of_gt hl0
  -- `l = log (p n) ≤ log (2 * n * l) = log 2 + log n + log l`
  have key : l ≤ Real.log 2 + Real.log (n : ℝ) + l / 2 := by
    have hmono : Real.log (p n) ≤ Real.log (2 * ((n : ℝ) * l)) := Real.log_le_log hp0 h
    rw [Real.log_mul (by norm_num) (mul_ne_zero hn0 hlne),
      Real.log_mul hn0 hlne] at hmono
    linarith [log_le_half hl0]
  have hm : 2 * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h4 : Real.log 4 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  linarith

/-- L6: from `π x log x / x → 1` conclude `p_n / (n log n) → 1`. -/
theorem nth_prime_asymptotic_of_pi
    (hπ : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (nhds 1)) :
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) / ((n : ℝ) * Real.log n)) atTop (nhds 1) := by
  -- `p n → ∞`
  have hp_tendsto : Tendsto p atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have h' : n ≤ Nat.nth Nat.Prime n := by
      have := Nat.add_two_le_nth_prime n
      omega
    simpa [p] using (by exact_mod_cast h' : (n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ))
  -- step 1: `(n + 1) * log (p n) / p n → 1`
  have hA : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.log (p n) / p n) atTop (nhds 1) := by
    refine Tendsto.congr' ?_ (hπ.comp hp_tendsto)
    filter_upwards with n
    simp only [p, Function.comp, Nat.floor_natCast, primeCounting_nth_prime n]
    push_cast
    ring
  -- `p n / ((n + 1) * log (p n)) → 1`
  have hB : Tendsto (fun n : ℕ => p n / (((n : ℝ) + 1) * Real.log (p n))) atTop (nhds 1) := by
    have h := hA.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa [inv_div] using h
  -- `(n + 1) / n → 1`
  have hE : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
    have h : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (nhds (1 + 0)) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add (1 : ℝ)
    refine Tendsto.congr' ?_ (by simpa using h)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : n ≠ 0 := by omega
      positivity
    field_simp
  -- step 1 (cont.): `p n / (n * log (p n)) → 1`
  have hD : Tendsto (fun n : ℕ => p n / ((n : ℝ) * Real.log (p n))) atTop (nhds 1) := by
    have h := hB.mul hE
    refine Tendsto.congr' ?_ (by simpa using h)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : n ≠ 0 := by omega
      positivity
    have hL : Real.log (p n) ≠ 0 := ne_of_gt (Real.log_pos (one_lt_p n))
    field_simp
  -- step 2: `p n ≤ 2 n log (p n)` and `log (p n) ≤ 3 log n` eventually
  have hp_upper : ∀ᶠ n : ℕ in atTop, p n ≤ 2 * ((n : ℝ) * Real.log (p n)) := by
    have hlt : ∀ᶠ n : ℕ in atTop, p n / ((n : ℝ) * Real.log (p n)) < 2 :=
      hD.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
    filter_upwards [hlt, eventually_ge_atTop 1] with n h1 hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have : n ≠ 0 := by omega
      positivity
    have hpos : 0 < (n : ℝ) * Real.log (p n) := mul_pos hn0 (Real.log_pos (one_lt_p n))
    rw [div_lt_iff₀ hpos] at h1
    linarith
  have hL_le : ∀ᶠ n : ℕ in atTop, Real.log (p n) ≤ 3 * Real.log (n : ℝ) := by
    filter_upwards [hp_upper, eventually_ge_atTop 4] with n h1 h2
    exact log_p_le_three_log h2 h1
  -- `M n = log n → ∞`
  have hM : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hMpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  -- step 3a: `log (log (p n)) / log n → 0`
  have hTerm1 : Tendsto (fun n : ℕ => Real.log 3 / Real.log (n : ℝ)) atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop hM (Real.log 3)
  have hTerm2 : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hM).tendsto_div_nhds_zero
  have hUp : Tendsto (fun n : ℕ => (Real.log 3 + Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ))
      atTop (nhds 0) := by
    refine Tendsto.congr' ?_ (by simpa using hTerm1.add hTerm2)
    filter_upwards with n
    rw [add_div]
  have hRatio : Tendsto (fun n : ℕ => Real.log (Real.log (p n)) / Real.log (n : ℝ))
      atTop (nhds 0) := by
    have hnonneg : ∀ᶠ n : ℕ in atTop,
        0 ≤ Real.log (Real.log (p n)) / Real.log (n : ℝ) := by
      filter_upwards [hMpos, eventually_ge_atTop 2] with n hn hn2
      have h1 : (1 : ℝ) ≤ Real.log (p n) := by
        have h3 : (3 : ℝ) ≤ p n := by linarith [four_le_p hn2]
        have hexp : Real.exp 1 ≤ p n := le_trans Real.exp_one_lt_three.le h3
        have h := Real.log_le_log (Real.exp_pos 1) hexp
        rwa [Real.log_exp] at h
      exact div_nonneg (Real.log_nonneg h1) hn.le
    have hle : ∀ᶠ n : ℕ in atTop, Real.log (Real.log (p n)) / Real.log (n : ℝ)
        ≤ (Real.log 3 + Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ) := by
      filter_upwards [hL_le, hMpos] with n h1 h2
      refine div_le_div_of_nonneg_right ?_ h2.le
      have h3 : Real.log (Real.log (p n)) ≤ Real.log (3 * Real.log (n : ℝ)) :=
        Real.log_le_log (Real.log_pos (one_lt_p n)) h1
      rwa [Real.log_mul (by norm_num) (ne_of_gt h2)] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp hnonneg hle
  -- step 3b: `log (p n) / log n → 1`, squeezed between `1` and
  -- `1 + (log 2 + log (log (p n))) / log n`
  have hLogRatio : Tendsto (fun n : ℕ => Real.log (p n) / Real.log (n : ℝ)) atTop (nhds 1) := by
    have hTermA : Tendsto (fun n : ℕ => Real.log 2 / Real.log (n : ℝ)) atTop (nhds 0) :=
      Filter.Tendsto.const_div_atTop hM (Real.log 2)
    have hUp1 : Tendsto (fun n : ℕ =>
        1 + (Real.log 2 + Real.log (Real.log (p n))) / Real.log (n : ℝ)) atTop (nhds 1) := by
      have hzero : Tendsto (fun n : ℕ => Real.log 2 / Real.log (n : ℝ)
          + Real.log (Real.log (p n)) / Real.log (n : ℝ)) atTop (nhds 0) := by
        simpa using hTermA.add hRatio
      refine Tendsto.congr' ?_ (by simpa using hzero.const_add (1 : ℝ))
      filter_upwards with n
      rw [add_div]
    -- `log n ≤ log (p n)`, hence `1 ≤ log (p n) / log n`
    have hlow : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (p n) / Real.log (n : ℝ) := by
      filter_upwards [hMpos, eventually_ge_atTop 2] with n hn _hn2
      have hpge : (n : ℝ) ≤ p n := by
        have h' : n ≤ Nat.nth Nat.Prime n := by
          have := Nat.add_two_le_nth_prime n
          omega
        simpa [p] using (by exact_mod_cast h' : (n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ))
      have hlog : Real.log (n : ℝ) ≤ Real.log (p n) := Real.log_le_log (by positivity) hpge
      rw [le_div_iff₀ hn]
      linarith
    -- `log (p n) ≤ log 2 + log n + log (log (p n))`, hence the upper bound
    have hhigh : ∀ᶠ n : ℕ in atTop, Real.log (p n) / Real.log (n : ℝ)
        ≤ 1 + (Real.log 2 + Real.log (Real.log (p n))) / Real.log (n : ℝ) := by
      filter_upwards [hp_upper, hMpos, eventually_ge_atTop 2] with n h1 h2 _hn
      have hp0 : 0 < p n := by linarith [one_lt_p n]
      have hLpos : 0 < Real.log (p n) := Real.log_pos (one_lt_p n)
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hmono : Real.log (p n)
          ≤ Real.log 2 + Real.log (n : ℝ) + Real.log (Real.log (p n)) := by
        have h := Real.log_le_log hp0 h1
        rw [Real.log_mul (by norm_num) (mul_ne_zero hn0 (ne_of_gt hLpos)),
          Real.log_mul hn0 (ne_of_gt hLpos)] at h
        linarith only [h]
      have step : Real.log (p n) / Real.log (n : ℝ)
          ≤ (Real.log 2 + Real.log (n : ℝ) + Real.log (Real.log (p n)))
            / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right hmono h2.le
      have heq : (Real.log 2 + Real.log (n : ℝ) + Real.log (Real.log (p n)))
            / Real.log (n : ℝ)
          = 1 + (Real.log 2 + Real.log (Real.log (p n))) / Real.log (n : ℝ) := by
        field_simp
        ring
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp1 hlow hhigh
  -- step 4: combine
  have hfinal : Tendsto (fun n : ℕ =>
      p n / ((n : ℝ) * Real.log (p n)) * (Real.log (p n) / Real.log (n : ℝ)))
      atTop (nhds 1) := by
    simpa using hD.mul hLogRatio
  have hgoal : Tendsto (fun n : ℕ => p n / ((n : ℝ) * Real.log n)) atTop (nhds 1) := by
    refine Tendsto.congr' ?_ hfinal
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hM0 : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hn1)
    have hL0 : Real.log (p n) ≠ 0 := ne_of_gt (Real.log_pos (one_lt_p n))
    field_simp
  simpa [p] using hgoal

theorem nth_limit : Filter.Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) /
      ((n : ℝ) * Real.log n)) Filter.atTop (nhds 1) :=
  nth_prime_asymptotic_of_pi (pi_asymptotic_of_theta theta_asymptotic)
end OnionPNT

-- Credit: @jakebruce, adapted from the argument principle and Rouché in PR #188248.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8aa9847cd2b227e01b3bb51b51386bf8c594d983/proofs/arxiv-1909.13736.lean
namespace OnionRouche

open Filter MeasureTheory Metric Set Topology Complex
open scoped BigOperators ContDiff Real Matrix

/-! Argument principle and Rouché on a closed disk strictly inside the analytic domain. -/

private lemma hasDerivAt_finset_prod_sub_pow_mul {S : Finset ℂ} (d : ℂ → ℕ) {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) :
    HasDerivAt (fun w => (∏ u ∈ S, (w - u) ^ d u) * g w)
      ((∑ u ∈ S, (d u : ℂ) * (z - u) ^ (d u - 1) *
          ∏ v ∈ S.erase u, (z - v) ^ d v) * g z +
        (∏ u ∈ S, (z - u) ^ d u) * deriv g z) z := by
  classical
  have hprod : HasDerivAt (fun w => ∏ u ∈ S, (w - u) ^ d u)
      (∑ u ∈ S, ((d u : ℂ) * (z - u) ^ (d u - 1)) * ∏ v ∈ S.erase u, (z - v) ^ d v) z := by
    have h1 := HasDerivAt.finsetProd (u := S) (f := fun u w => (w - u) ^ d u)
      (f' := fun u => (d u : ℂ) * (z - u) ^ (d u - 1)) (x := z) (fun u _ => by
        simpa [Function.comp_def] using
          (hasDerivAt_pow (d u) (z - u)).comp z ((hasDerivAt_id z).sub_const u))
    have hfun : (∏ i ∈ S, fun w => (w - i) ^ d i) = fun w => ∏ u ∈ S, (w - u) ^ d u := by
      ext w; simp [Finset.prod_apply]
    rw [hfun] at h1
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1
  exact hprod.mul hg.hasDerivAt

private lemma logDeriv_prod_mul {S : Finset ℂ} (d : ℂ → ℕ) {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) (hgz : g z ≠ 0) (hzS : ∀ u ∈ S, z ≠ u) :
    deriv (fun w => (∏ u ∈ S, (w - u) ^ d u) * g w) z /
      ((∏ u ∈ S, (z - u) ^ d u) * g z) =
      (∑ u ∈ S, (d u : ℂ) * (z - u)⁻¹) + deriv g z / g z := by
  classical
  rw [(hasDerivAt_finset_prod_sub_pow_mul d hg).deriv]
  have hprod_ne : (∏ u ∈ S, (z - u) ^ d u) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u hu => pow_ne_zero _ (sub_ne_zero.mpr (hzS u hu))
  have hsum : (∑ u ∈ S, (d u : ℂ) * (z - u) ^ (d u - 1) *
      ∏ v ∈ S.erase u, (z - v) ^ d v) / (∏ u ∈ S, (z - u) ^ d u) =
      ∑ u ∈ S, (d u : ℂ) * (z - u)⁻¹ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hzu : z - u ≠ 0 := sub_ne_zero.mpr (hzS u hu)
    have hfac : (∏ v ∈ S, (z - v) ^ d v) = (z - u) ^ d u * ∏ v ∈ S.erase u, (z - v) ^ d v :=
      (Finset.mul_prod_erase S (fun v => (z - v) ^ d v) hu).symm
    have herase_ne : (∏ v ∈ S.erase u, (z - v) ^ d v) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v hv =>
        pow_ne_zero _ (sub_ne_zero.mpr (hzS v (Finset.mem_of_mem_erase hv)))
    rw [hfac]
    cases hd : d u with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hzu, herase_ne]
  rw [add_div, mul_div_mul_right _ _ hgz, mul_div_mul_left _ _ hprod_ne, hsum]

/-- Zero counting function in an open ball for an entire function. -/
noncomputable def zeroCountBall (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : ℕ := by
  classical
  exact ∑ᶠ u, if u ∈ ball c R then (analyticOrderAt f u).toNat else 0

private lemma circleIntegral_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : ∀ i ∈ S, CircleIntegrable (f i) c R) :
    (∮ z in C(c, R), ∑ i ∈ S, f i z) = ∑ i ∈ S, ∮ z in C(c, R), f i z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [circleIntegral]
  | insert a s ha ih =>
    have h1 : CircleIntegrable (f a) c R := hf a (Finset.mem_insert_self a s)
    have h2 : CircleIntegrable (fun z => ∑ i ∈ s, f i z) c R := by
      have : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by ext z; simp
      rw [this]
      exact CircleIntegrable.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [heq, circleIntegral.integral_add h1 h2, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Count roots by the integral of the logarithmic derivative. -/
theorem principle {c : ℂ} {R B : ℝ} {f : ℂ → ℂ} (hb : R < B) (hf : AnalyticOnNhd ℂ f (closedBall c B))
    (hR : 0 < R) (h_nz : ∀ z ∈ sphere c R, f z ≠ 0) :
    (∮ z in C(c, R), deriv f z / f z) = (2 * Real.pi * I) * (zeroCountBall f c R : ℂ) := by
  classical
  let U : Set ℂ := closedBall c B
  have hU_sub : closedBall c R ⊆ U := closedBall_subset_closedBall (by linarith)
  have hU_open_sub : closedBall c R ⊆ ball c B := closedBall_subset_ball (by linarith)
  have hf_U_ana : AnalyticOnNhd ℂ f U := hf
  have hf_U : MeromorphicOn f U := hf_U_ana.meromorphicOn
  have h_not_top_all : ∀ z ∈ U, analyticOrderAt f z ≠ ⊤ := by
    intro z hz htop
    have hc_sphere : c + R ∈ sphere c R := by simp [hR.le]
    have h0 : EqOn f 0 U :=
      hf_U_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall c B).isPreconnected hz
        (analyticOrderAt_eq_top.mp htop)
    exact h_nz _ hc_sphere (h0 (hU_sub (sphere_subset_closedBall hc_sphere)))
  have h_not_top : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    intro ⟨u, hu⟩
    rw [(hf u hu).meromorphicOrderAt_eq]
    simpa using h_not_top_all u hu
  have hfin : (MeromorphicOn.divisor f U).support.Finite :=
    (MeromorphicOn.divisor f U).finiteSupport (isCompact_closedBall c B)
  obtain ⟨g, hg_ana, hg_nz, hfg_codisc⟩ := hf_U.extract_zeros_poles h_not_top hfin
  let S : Finset ℂ := hfin.toFinset
  let d : ℂ → ℕ := fun u => (MeromorphicOn.divisor f U u).toNat
  have hD_nonneg : ∀ u, 0 ≤ MeromorphicOn.divisor f U u :=
    fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf_U_ana u
  have hd_cast : ∀ u, (d u : ℤ) = MeromorphicOn.divisor f U u := fun u =>
    Int.toNat_of_nonneg (hD_nonneg u)
  have hd_eq_order : ∀ u ∈ U, d u = (analyticOrderAt f u).toNat := by
    intro u hu
    have h1 := MeromorphicOn.AnalyticOnNhd.divisor_apply hf_U_ana hu
    have h2 := h_not_top_all u hu
    lift analyticOrderAt f u to ℕ using h2 with k hk
    simp [d, h1]
  let rhs : ℂ → ℂ := fun w => (∏ u ∈ S, (w - u) ^ d u) * g w
  have hrhs_cont : ContinuousOn rhs (ball c B) := by
    refine ContinuousOn.mul ?_ (hg_ana.continuousOn.mono ball_subset_closedBall)
    exact continuousOn_finsetProd S fun u _ =>
      ((continuousOn_id.sub continuousOn_const).pow _)
  have h_eq_on_ball : Set.EqOn f rhs (ball c B) := by
    have h_ev : f =ᶠ[codiscreteWithin (ball c B)] rhs := by
      filter_upwards [Filter.codiscreteWithin_mono ball_subset_closedBall hfg_codisc] with w hw
      simp only [Pi.smul_apply', smul_eq_mul] at hw
      rw [hw]
      congr 1
      have hsupp : Function.mulSupport (fun u => (fun x : ℂ => x - u) ^ MeromorphicOn.divisor f U u) ⊆ S := by
        intro u hu
        rw [Function.mem_mulSupport] at hu
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        intro hzero
        exact hu (by simp [hzero])
      rw [finprod_eq_prod_of_mulSupport_subset _ hsupp, Finset.prod_apply]
      refine Finset.prod_congr rfl fun u _ => ?_
      simp only [Pi.pow_apply, ← hd_cast u, zpow_natCast]
    intro w hw
    have h_nhds : f =ᶠ[𝓝[≠] w] rhs := by
      have hmem : {z | f z = rhs z} ∈ codiscreteWithin (ball c B) := h_ev
      rw [mem_codiscreteWithin] at hmem
      have h1 : (ball c B \ {z | f z = rhs z})ᶜ ∈ 𝓝[≠] w :=
        Filter.disjoint_principal_right.mp (hmem w hw)
      have h2 : ball c B ∈ 𝓝[≠] w := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw)
      filter_upwards [h1, h2] with z hz1 hz2
      by_contra hne
      exact hz1 ⟨hz2, hne⟩
    have hf_t : Tendsto f (𝓝[≠] w) (𝓝 (f w)) :=
      (hf w (ball_subset_closedBall hw)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hr_t : Tendsto rhs (𝓝[≠] w) (𝓝 (rhs w)) :=
      (hrhs_cont.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hf_t (hr_t.congr' h_nhds.symm)
  have h_sphere_not_S : ∀ z ∈ sphere c R, ∀ u ∈ S, z ≠ u := by
    intro z hz u hu hzu
    subst hzu
    have h_ne0 : MeromorphicOn.divisor f U z ≠ 0 := by simpa [S] using hu
    have hzU : z ∈ U := hU_sub (sphere_subset_closedBall hz)
    have hord := hd_eq_order z hzU
    have hzero : analyticOrderAt f z = 0 :=
      (hf z hzU).analyticOrderAt_eq_zero.mpr (h_nz z hz)
    have : d z = 0 := by rw [hord, hzero]; rfl
    have : MeromorphicOn.divisor f U z = 0 := by rw [← hd_cast z, this]; rfl
    exact h_ne0 this
  have h_logderiv_eq : EqOn (fun z => deriv f z / f z)
      (fun z => (∑ u ∈ S, (d u : ℂ) * (z - u)⁻¹) + deriv g z / g z) (sphere c R) := by
    intro z hz
    dsimp only
    have hz_ball : z ∈ ball c B := hU_open_sub (sphere_subset_closedBall hz)
    have h_ev : f =ᶠ[𝓝 z] rhs := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball c B, isOpen_ball.mem_nhds hz_ball, h_eq_on_ball⟩
    rw [h_ev.deriv_eq, h_eq_on_ball hz_ball]
    exact logDeriv_prod_mul d (hg_ana z (hU_sub (sphere_subset_closedBall hz))).differentiableAt
      (hg_nz ⟨z, hU_sub (sphere_subset_closedBall hz)⟩) (h_sphere_not_S z hz)
  rw [circleIntegral.integral_congr hR.le h_logderiv_eq]
  have hint_g : CircleIntegrable (fun z => deriv g z / g z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ContinuousOn.div ?_ (hg_ana.continuousOn.mono (sphere_subset_closedBall.trans hU_sub)) ?_
    · exact (hg_ana.deriv.continuousOn.mono (sphere_subset_closedBall.trans hU_sub))
    · intro z hz; exact hg_nz ⟨z, hU_sub (sphere_subset_closedBall hz)⟩
  have hint_u : ∀ u ∈ S, CircleIntegrable (fun z => (d u : ℂ) * (z - u)⁻¹) c R := by
    intro u hu
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) ?_)
    intro z hz
    exact sub_ne_zero.mpr (h_sphere_not_S z hz u hu)
  have hint_sum : CircleIntegrable (fun z => ∑ u ∈ S, (d u : ℂ) * (z - u)⁻¹) c R := by
    have : (fun z => ∑ u ∈ S, (d u : ℂ) * (z - u)⁻¹) =
        ∑ u ∈ S, fun z => (d u : ℂ) * (z - u)⁻¹ := by ext z; simp
    rw [this]
    exact CircleIntegrable.sum S hint_u
  rw [circleIntegral.integral_add hint_sum hint_g]
  have hg_zero : (∮ z in C(c, R), deriv g z / g z) = 0 := by
    refine DiffContOnCl.circleIntegral_eq_zero hR.le ?_
    have hana : AnalyticOnNhd ℂ (fun z => deriv g z / g z) (closedBall c R) := fun z hz =>
      (hg_ana.deriv z (hU_sub hz)).div (hg_ana z (hU_sub hz)) (hg_nz ⟨z, hU_sub hz⟩)
    exact ⟨hana.differentiableOn.mono ball_subset_closedBall,
      hana.continuousOn.mono (by rw [closure_ball c hR.ne'])⟩
  rw [hg_zero, add_zero, circleIntegral_finset_sum S hint_u]
  have hterm : ∀ u ∈ S, (∮ z in C(c, R), (d u : ℂ) * (z - u)⁻¹) =
      (2 * Real.pi * I) * (if u ∈ ball c R then (d u : ℂ) else 0) := by
    intro u hu
    rw [circleIntegral.integral_const_mul]
    by_cases hub : u ∈ ball c R
    · rw [if_pos hub, circleIntegral.integral_sub_inv_of_mem_ball hub]
      ring
    · rw [if_neg hub, mul_zero]
      have hu_not_cl : u ∉ closedBall c R := by
        intro hcl
        have hsp : u ∈ sphere c R := by
          rw [mem_sphere, ← le_antisymm (mem_closedBall.mp hcl) (not_lt.mp (by simpa [mem_ball] using hub))]
        exact h_sphere_not_S u hsp u hu rfl
      have hzero_inv : (∮ z in C(c, R), (z - u)⁻¹) = 0 := by
        refine DiffContOnCl.circleIntegral_eq_zero hR.le ?_
        have hana : AnalyticOnNhd ℂ (fun z => (z - u)⁻¹) (closedBall c R) := fun z hz =>
          (analyticAt_id.sub analyticAt_const).inv
            (sub_ne_zero.mpr (fun h => hu_not_cl ((by simpa using h : z = u) ▸ hz)))
        exact ⟨hana.differentiableOn.mono ball_subset_closedBall,
          hana.continuousOn.mono (by rw [closure_ball c hR.ne'])⟩
      rw [hzero_inv, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  unfold zeroCountBall
  have hsupp_ball : Function.support (fun u => if u ∈ ball c R then (analyticOrderAt f u).toNat else 0) ⊆ S := by
    intro u hu
    rw [Function.mem_support] at hu
    by_cases hub : u ∈ ball c R
    · simp only [if_pos hub] at hu
      have huU : u ∈ U := hU_sub (ball_subset_closedBall hub)
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro hdiv0
      have hd0 : d u = 0 := by simp [d, hdiv0]
      rw [hd_eq_order u huU] at hd0
      exact hu hd0
    · simp [hub] at hu
  rw [finsum_eq_sum_of_support_subset _ hsupp_ball, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hub : u ∈ ball c R
  · rw [if_pos hub, if_pos hub, hd_eq_order u (hU_sub (ball_subset_closedBall hub))]
  · rw [if_neg hub, if_neg hub, Nat.cast_zero]

/-- Rouché for disks, counting multiplicities. -/
theorem rouche {c : ℂ} {R B : ℝ} {f g : ℂ → ℂ} (hb : R < B) (hf : AnalyticOnNhd ℂ f (closedBall c B))
    (hg : AnalyticOnNhd ℂ g (closedBall c B)) (hR : 0 < R)
    (h_dom : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖g z‖) :
    zeroCountBall f c R = zeroCountBall g c R := by
  have sub : sphere c R ⊆ closedBall c B := sphere_subset_closedBall.trans (closedBall_subset_closedBall hb.le)
  have hg_nz : ∀ z ∈ sphere c R, g z ≠ 0 := by
    intro z hz hgz
    have h1 := h_dom z hz
    rw [hgz, norm_zero] at h1
    exact absurd h1 (not_lt_of_ge (norm_nonneg _))
  have hf_nz : ∀ z ∈ sphere c R, f z ≠ 0 := by
    intro z hz hfz
    have h1 := h_dom z hz
    rw [hfz, zero_sub, norm_neg] at h1
    exact lt_irrefl _ h1
  have h1 := principle hb hf hR hf_nz
  have h2 := principle hb hg hR hg_nz
  have h_slit : ∀ z ∈ sphere c R, f z / g z ∈ Complex.slitPlane := by
    intro z hz
    rw [Complex.mem_slitPlane_iff]
    left
    have hlt : ‖f z / g z - 1‖ < 1 := by
      rw [div_sub_one (hg_nz z hz), norm_div]
      exact (div_lt_one (norm_pos_iff.mpr (hg_nz z hz))).mpr (h_dom z hz)
    have hre : |(f z / g z - 1).re| ≤ ‖f z / g z - 1‖ := Complex.abs_re_le_norm _
    have hre1 : (f z / g z - 1).re = (f z / g z).re - 1 := by simp
    linarith [neg_abs_le (f z / g z - 1).re]
  have h_diff_zero : (∮ z in C(c, R), (deriv f z / f z - deriv g z / g z)) = 0 := by
    let F : ℝ → ℂ := fun θ => Complex.log (f (circleMap c R θ) / g (circleMap c R θ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (deriv (circleMap c R) θ *
          (deriv f (circleMap c R θ) / f (circleMap c R θ) -
           deriv g (circleMap c R θ) / g (circleMap c R θ))) θ := by
      intro θ _
      have hz : circleMap c R θ ∈ sphere c R := circleMap_mem_sphere c hR.le θ
      have hfz : f (circleMap c R θ) ≠ 0 := hf_nz _ hz
      have hgz : g (circleMap c R θ) ≠ 0 := hg_nz _ hz
      have hcm : HasDerivAt (circleMap c R) (deriv (circleMap c R) θ) θ := by
        rw [deriv_circleMap]
        exact hasDerivAt_circleMap c R θ
      have hfθ : HasDerivAt (fun t => f (circleMap c R t))
          (deriv f (circleMap c R θ) * deriv (circleMap c R) θ) θ :=
        (hf _ (sub hz)).differentiableAt.hasDerivAt.comp θ hcm
      have hgθ : HasDerivAt (fun t => g (circleMap c R t))
          (deriv g (circleMap c R θ) * deriv (circleMap c R) θ) θ :=
        (hg _ (sub hz)).differentiableAt.hasDerivAt.comp θ hcm
      have hqθ := hfθ.div hgθ hgz
      have hcomp := (Complex.hasDerivAt_log (h_slit _ hz)).comp θ hqθ
      have heq_d :
          (f (circleMap c R θ) / g (circleMap c R θ))⁻¹ *
            ((deriv f (circleMap c R θ) * deriv (circleMap c R) θ * g (circleMap c R θ) -
              f (circleMap c R θ) * (deriv g (circleMap c R θ) * deriv (circleMap c R) θ)) /
              g (circleMap c R θ) ^ 2) =
          deriv (circleMap c R) θ *
            (deriv f (circleMap c R θ) / f (circleMap c R θ) -
             deriv g (circleMap c R θ) / g (circleMap c R θ)) := by
        field_simp [hfz, hgz]
      rw [← heq_d]
      exact hcomp
    have hcont : Continuous (fun θ => deriv (circleMap c R) θ *
        (deriv f (circleMap c R θ) / f (circleMap c R θ) -
         deriv g (circleMap c R θ) / g (circleMap c R θ))) := by
      have hcm_cont : Continuous (circleMap c R) := continuous_circleMap c R
      have hd_cont : Continuous (deriv (circleMap c R)) := by
        have : deriv (circleMap c R) = fun θ => circleMap 0 R θ * I := by
          ext θ; exact deriv_circleMap c R θ
        rw [this]
        exact (continuous_circleMap 0 R).mul continuous_const
      refine hd_cont.mul (Continuous.sub ?_ ?_)
      · exact (hf.deriv.continuousOn.comp_continuous hcm_cont (fun θ => sub (circleMap_mem_sphere c hR.le θ))).div
          (hf.continuousOn.comp_continuous hcm_cont (fun θ => sub (circleMap_mem_sphere c hR.le θ)))
          (fun θ => hf_nz _ (circleMap_mem_sphere c hR.le θ))
      · exact (hg.deriv.continuousOn.comp_continuous hcm_cont (fun θ => sub (circleMap_mem_sphere c hR.le θ))).div
          (hg.continuousOn.comp_continuous hcm_cont (fun θ => sub (circleMap_mem_sphere c hR.le θ)))
          (fun θ => hg_nz _ (circleMap_mem_sphere c hR.le θ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 (2 * Real.pi))
    have hcm2pi : circleMap c R (2 * Real.pi) = circleMap c R 0 := by
      simp [circleMap, Complex.exp_two_pi_mul_I]
    have hper : F (2 * Real.pi) = F 0 := by simp [F, hcm2pi]
    rw [hper, sub_self] at hftc
    simpa [circleIntegral, smul_eq_mul] using hftc
  have hint_f : CircleIntegrable (fun z => deriv f z / f z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact (hf.deriv.continuousOn.mono sub).div
      (hf.continuousOn.mono sub) hf_nz
  have hint_g : CircleIntegrable (fun z => deriv g z / g z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact (hg.deriv.continuousOn.mono sub).div
      (hg.continuousOn.mono sub) hg_nz
  rw [circleIntegral.integral_sub hint_f hint_g, h1, h2] at h_diff_zero
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have h_eq_c : (zeroCountBall f c R : ℂ) = (zeroCountBall g c R : ℂ) := by
    have : (2 * (Real.pi : ℂ) * I) * ((zeroCountBall f c R : ℂ) - (zeroCountBall g c R : ℂ)) = 0 := by
      linear_combination h_diff_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2piI)
  exact Nat.cast_injective h_eq_c
end OnionRouche

namespace PrimeShells
open OMA.S_mo_437857 OnionRouche Finset Filter Topology Metric
noncomputable section

lemma facne (i : ℕ) : ((i+1).factorial:ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

lemma posPow (n : ℕ) : 1 ≤ power n := by
  unfold power
  have := Nat.add_two_le_nth_prime n
  omega

lemma powerMono : Monotone power := by
  apply monotone_nat_of_le_succ
  intro i
  have aux : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  unfold power
  omega

lemma analytic_term (i : ℕ) (B : Set ℂ) : AnalyticOnNhd ℂ (term i) B := by
  intro z _
  unfold term
  exact (analyticAt_id.pow _).div_const

lemma analytic_trunc (N : ℕ) (B : Set ℂ) : AnalyticOnNhd ℂ (trunc N) B := by
  intro z hz
  unfold trunc
  exact Finset.analyticAt_fun_sum _ fun i _ => analytic_term i B z hz

lemma norm_term (i : ℕ) (z : ℂ) : ‖term i z‖ = weight i ‖z‖ := by
  simp [term,weight,norm_pow]

lemma count_eq (f : ℂ → ℂ) (r : ℝ) :
    zeros f r = zeroCountBall f 0 r := by
  simp [zeros,zeroCountBall,Metric.mem_ball,dist_zero_right]

lemma monoCount (i : ℕ) {r : ℝ} (hr : 0 < r) : zeros (term i) r = power i := by
  have h0 : analyticOrderAt (term i) 0 = power i := by
    let g := fun _ : ℂ => (((i+1).factorial : ℂ))⁻¹
    have hg : AnalyticAt ℂ g 0 := analyticAt_const
    have he : term i = (id : ℂ → ℂ) ^ power i * g := by ext z; simp [term,g,div_eq_mul_inv]
    have hn : g 0 ≠ 0 := inv_ne_zero (facne i)
    rw [he,analyticOrderAt_mul (analyticAt_id.pow _) hg,
      hg.analyticOrderAt_eq_zero.mpr hn,analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]
    simp
  unfold zeros
  rw [finsum_eq_single _ 0]
  · simp [hr,h0]
  · intro z hz
    have ht : term i z ≠ 0 := div_ne_zero (pow_ne_zero _ hz) (facne i)
    have u := (analytic_term i Set.univ z (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr ht
    simp [u]

lemma dominance (N i : ℕ) (hi : i < N) (r : ℝ) (hr : 0 < r)
    (hd : (∑ j ∈ (range N).erase i, weight j r) < weight i r) :
    (∀ z : ℂ, ‖z‖ = r → trunc N z ≠ 0) ∧ zeros (trunc N) r = power i := by
  have dom (z : ℂ) (hz : ‖z‖ = r) : ‖trunc N z - term i z‖ < ‖term i z‖ := by
    rw [trunc,← sum_erase_eq_sub (mem_range.mpr hi)]
    refine (norm_sum_le _ _).trans_lt ?_
    simpa only [norm_term,hz] using hd
  constructor
  · intro z hz h
    have e := dom z hz
    rw [h,zero_sub,norm_neg] at e
    exact lt_irrefl _ e
  · rw [←monoCount i hr,count_eq,count_eq]
    apply rouche (show r < r+1 by linarith) (analytic_trunc N _) (analytic_term i _) hr
    intro z hz
    exact dom z (by simpa [mem_sphere] using hz)

lemma location (N i j : ℕ) (ij : i < j) (hj : j < N) (z : ℂ) (hz : z ≠ 0)
    (root : trunc N z = 0) :
    ‖z ^ (power j - power i) + ((j+1).factorial : ℂ) / ((i+1).factorial : ℂ)‖ ≤
      ((j+1).factorial : ℝ) *
        (∑ k ∈ ((range N).erase i).erase j, weight k ‖z‖) / ‖z‖ ^ power i := by
  let s := ((range N).erase i).erase j
  have hi := mem_range.mpr (ij.trans hj)
  have hj' : j ∈ (range N).erase i := mem_erase.mpr ⟨ij.ne',mem_range.mpr hj⟩
  have e : ∑ k ∈ s, term k z = -(term i z + term j z) := by
    unfold trunc at root
    unfold s
    rw [sum_erase_eq_sub hj',sum_erase_eq_sub hi,root]
    ring
  have bound : ‖term i z + term j z‖ ≤ ∑ k ∈ s, weight k ‖z‖ := by
    rw [←norm_neg,←e]
    simpa only [norm_term] using norm_sum_le s (fun k => term k z)
  have eq : z ^ (power j - power i) + ((j+1).factorial : ℂ) / ((i+1).factorial : ℂ) =
      ((j+1).factorial : ℂ) * (term i z + term j z) / z ^ power i := by
    have a : ((i+1).factorial:ℂ) ≠ 0 := facne i
    have b : ((j+1).factorial:ℂ) ≠ 0 := facne j
    rw [pow_sub₀ _ hz (powerMono ij.le)]
    unfold term
    field_simp
    ring
  rw [eq,norm_div,norm_mul,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bound (by positivity)) (by positivity)

end
end PrimeShells

namespace PrimeShells
open OMA.S_mo_437857 Finset
noncomputable section

private def table : List ℕ := [
  2,3,5,7,11,13,17,19,23,29,
  31,37,41,43,47,53,59,61,67,71,
  73,79,83,89,97,101,103,107,109,113,
  127,131,137,139,149,151,157,163,167,173,
  179,181,191,193,197,199,211,223,227,229,
  233,239,241,251,257,263,269,271,277,281,
  283,293,307,311,313,317,331,337,347,349,
  353,359,367,373,379,383,389,397,401,409,
  419,421,431,433,439,443,449,457,461,463,
  467,479,487,491,499,503,509,521,523,541,
  547,557,563,569,571,577,587,593,599,601,
  607,613,617,619,631,641,643,647,653,659,
  661,673,677,683,691,701,709,719,727,733,
  739,743,751,757,761,769,773,787,797,809,
  811,821,823,827,829,839,853,857,859,863,
  877,881,883,887,907,911,919,929,937,941,
  947,953,967,971,977,983,991,997,1009,1013,
  1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,
  1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,
  1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,
  1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,
  1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,
  1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,
  1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,
  1523,1531,1543,1549,1553,1559,1567,1571,1579,1583]

private def smallPrime (n : ℕ) : Bool :=
  if n ≤ 40 then decide (Nat.Prime n) else n.gcd (Nat.factorial 40) == 1

private lemma smallPrime_ok {n : ℕ} (hn : n < 1584) : smallPrime n = decide (Nat.Prime n) := by
  unfold smallPrime
  split
  · rfl
  rename_i big
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    by_contra np
    have b := Nat.minFac_sq_le_self (by omega : 0 < n) np
    have d : n.minFac ≤ 40 := by nlinarith
    have l := Nat.minFac_prime (by omega : n ≠ 1)
    have k := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial l.pos d)
    rw [h] at k
    exact l.ne_one (Nat.eq_one_of_dvd_one k)
  · intro p
    exact (p.coprime_iff_not_dvd.mpr (by rw [p.dvd_factorial];omega)).gcd_eq_one

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem prime_check :
    ((List.range 1584).filter smallPrime == table) = true := by
  decide +kernel

private theorem table_ok :
    (List.range 1584).filter (fun n => decide (Nat.Prime n)) = table := by
  refine Eq.trans ?_ (beq_iff_eq.mp prime_check)
  apply List.filter_congr
  intro n hn
  exact (smallPrime_ok (List.mem_range.mp hn)).symm

set_option maxRecDepth 4096 in
private lemma table_eq : (List.range 250).map (Nat.nth Nat.Prime) = table := by
  have ct : Nat.count Nat.Prime 1584 = 250 := by
    rw [Nat.count,List.countP_eq_length_filter,table_ok]
    exact (by decide +kernel : table.length = 250)
  refine Eq.trans ?_ table_ok
  refine List.Pairwise.eq_of_mem_iff (r := fun x y : ℕ => x < y) ?_ ?_ ?_
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h =>
      Nat.nth_strictMono Nat.infinite_setOfPred_prime h
  · exact List.pairwise_lt_range.filter _
  · intro n
    simp only [List.mem_filter, List.mem_map,List.mem_range,decide_eq_true_eq]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨Nat.nth_lt_of_lt_count (ct.symm ▸ hi),Nat.prime_nth_prime _⟩
    · rintro ⟨lt,pr⟩
      refine ⟨Nat.count Nat.Prime n,?_,Nat.nth_count pr⟩
      have hs : Nat.count Nat.Prime (n+1) ≤ Nat.count Nat.Prime 1584 := Nat.count_monotone Nat.Prime lt
      rw [Nat.count_succ,if_pos pr,ct] at hs
      exact hs

private def deg (i : ℕ) := table.getD i 0 - (i+1)

private lemma power_eq {i : ℕ} (h : i < 250) : power i = deg i := by
  simp [deg,←table_eq,List.getD_eq_getElem?_getD,h,power]

private def scaledInteger (a b i : ℕ) : ℕ :=
  a ^ deg i * b ^ (1333 - deg i) * (Nat.factorial 250 / Nat.factorial (i+1))

private def test (a b i : ℕ) : Prop :=
  ((List.range 250).map (scaledInteger a b)).sum < 2 * scaledInteger a b i
private instance (a b i : ℕ) : Decidable (test a b i) := by unfold test; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma counts_test : test 1 1 0 ∧ test 233 100 223 ∧ test 4 1 248 ∧ test 7 1 249 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma toReal {a b : ℕ} (hb : 0 < b) {j : ℕ} (hj : j < 250) :
    (scaledInteger a b j:ℝ) =
      ((b:ℝ)^1333 * (Nat.factorial 250:ℝ)) * weight j ((a:ℝ)/b) := by
  have he : power 249 = 1333 := by rw [power_eq (by decide)]; decide +kernel
  have d : deg j ≤ 1333 := by
    rw [←power_eq hj,←he]
    exact powerMono (by omega)
  have divides : (j+1).factorial ∣ Nat.factorial 250 := Nat.factorial_dvd_factorial (by omega)
  have nz := Nat.factorial_ne_zero (j+1)
  have x : ((j+1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr nz
  have y : (b:ℝ) ≠ 0 := by positivity
  rw [scaledInteger,weight,power_eq hj,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_div divides x,pow_sub₀ _ y d,div_pow]
  field_simp

private lemma numeric {a b i : ℕ} (ha : 0 < a) (hb : 0 < b) (hi : i < 250)
    (h : test a b i) : zeros (trunc 250) ((a:ℝ)/b) = deg i := by
  rw [←power_eq hi]
  apply (dominance 250 i hi _ (by positivity) ?_).2
  let R := (a:ℝ) / b
  let D := (b:ℝ)^1333 * (Nat.factorial 250:ℝ)
  have pd : 0 < D := mul_pos (pow_pos (by positivity) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have co : ∑ j ∈ range 250, scaledInteger a b j < 2 * scaledInteger a b i := by
    rw [←List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    exact h
  have eq : ∑ j ∈ range 250, (scaledInteger a b j:ℝ) < 2 * (scaledInteger a b i:ℝ) := by
    exact_mod_cast co
  have same : ∑ j ∈ range 250, (scaledInteger a b j:ℝ) =
      D * ∑ j ∈ range 250, weight j R := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => toReal hb (mem_range.mp hj)
  rw [same,toReal hb hi] at eq
  have sm : (∑ j ∈ range 250, weight j R) < 2 * weight i R := by
    apply lt_of_mul_lt_mul_left _ pd.le
    rw [mul_left_comm]
    exact eq
  rw [sum_erase_eq_sub (mem_range.mpr hi)]
  change (∑ j ∈ range 250, weight j R) - weight i R < weight i R
  linarith

theorem counts : zeros (trunc 250) 1 = 1 ∧ zeros (trunc 250) (233/100) = 1199 ∧
    zeros (trunc 250) 4 = 1330 ∧ zeros (trunc 250) 7 = 1333 := by
  obtain ⟨a,b,c,d⟩ := counts_test
  have ca := numeric (by decide) (by decide) (by decide) a
  have cb := numeric (by decide) (by decide) (by decide) b
  have cc := numeric (by decide) (by decide) (by decide) c
  have cd := numeric (by decide) (by decide) (by decide) d
  norm_num only [Nat.cast_one,Nat.cast_ofNat,div_one] at ca cb cc cd
  rw [ca,cb,cc,cd]
  decide +kernel

end
end PrimeShells

namespace PrimeShells
open OMA.S_mo_437857 Filter Topology Metric
noncomputable section

def size (n : ℕ) : ℝ := n * Real.log n
def degree (n : ℕ) : ℕ := power n - 1
def error (n : ℕ) := (degree n : ℝ) - Real.log ((n+1).factorial : ℝ)

lemma degreeMono : Monotone degree := fun _ _ h => Nat.sub_le_sub_right (powerMono h) 1

lemma degree_eq (n : ℕ) : (degree n : ℝ) = (Nat.nth Nat.Prime n : ℝ) - (n+2:ℝ) := by
  have h : degree n = Nat.nth Nat.Prime n - (n+2) := by unfold degree power; omega
  rw [h,Nat.cast_sub (Nat.add_two_le_nth_prime n)]; push_cast; rfl

lemma size_pos {n : ℕ} (hn : 2 ≤ n) : 0 < size n :=
  mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (show 1<n from hn)))

lemma size_grows : Tendsto size atTop atTop := by
  have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop 1)] with n hn
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) hn

lemma little (a : ℝ) : Tendsto (fun n : ℕ => a * n / size n) atTop (𝓝 0) := by
  have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine Tendsto.congr' ?_ (tendsto_const_nhds.div_atTop h (a := a))
  filter_upwards [eventually_ge_atTop 2] with n hn
  change a / Real.log n = a*n/size n
  have t : (0:ℝ)<n := by positivity
  have ln := Real.log_pos (by exact_mod_cast (show 1 < n from hn) : 1 < (n:ℝ))
  unfold size
  field_simp

lemma degree_limit : Tendsto (fun n => (degree n : ℝ)/size n) atTop (𝓝 1) := by
  have t : Tendsto (fun n : ℕ => ((n:ℝ)+2)/size n) atTop (𝓝 0) := by
    have l := (little 1).add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop size_grows)
    simpa only [one_mul,add_div,zero_add] using l
  have p := OnionPNT.nth_limit
  change Tendsto (fun n => (Nat.nth Nat.Prime n : ℝ)/size n) atTop (𝓝 1) at p
  simpa only [degree_eq,sub_div,sub_zero] using p.sub t

lemma fac_limits (n : ℕ) (hn : 2 ≤ n) :
    size n - n ≤ Real.log ((n+1).factorial:ℝ) ∧
    Real.log ((n+1).factorial:ℝ) ≤ size n + 2*n := by
  have nn : n ≠ 0 := by omega
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h2 : (1:ℝ) ≤ n+1 := by linarith
  have h3 : (1:ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have h4 : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have u : Real.log (n.factorial:ℝ) ≤ n * Real.log n := by
    rw [←Real.log_pow]
    exact Real.log_le_log h4 (by exact_mod_cast Nat.factorial_le_pow n)
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      Real.log_mul (by positivity) h4.ne']
  unfold size
  constructor
  · linarith [Stirling.le_log_factorial_stirling nn,Real.log_nonneg h1,
      Real.log_nonneg h2,Real.log_nonneg h3]
  · linarith [Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)]

lemma err_limit : Tendsto (fun n => error n / size n) atTop (𝓝 0) := by
  have l : Tendsto (fun n : ℕ => (size n - n) / size n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (little 1)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [sub_div,div_self (size_pos hn).ne',one_mul]
  have u : Tendsto (fun n : ℕ => (size n + 2*n)/size n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add (little 2)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [add_div,div_self (size_pos hn).ne']
  have f : Tendsto (fun n : ℕ => Real.log ((n+1).factorial:ℝ)/size n) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact div_le_div_of_nonneg_right (fac_limits n hn).1 (size_pos hn).le
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact div_le_div_of_nonneg_right (fac_limits n hn).2 (size_pos hn).le
  simpa only [error,sub_div,sub_self] using degree_limit.sub f

lemma degree_large : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ degree n := by
  have h := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,h.eventually (eventually_ge_atTop 2),
    degree_limit.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1))] with n hn hl hd
  have t : (1:ℝ)/2 * size n < degree n := (lt_div_iff₀ (size_pos hn)).mp hd
  change 2 ≤ Real.log n at hl
  unfold size at t
  nlinarith [(Nat.cast_nonneg (α := ℝ) n)]

lemma degree_grows : Tendsto (fun n => (degree n:ℝ)) atTop atTop :=
  tendsto_atTop_mono' atTop degree_large tendsto_natCast_atTop_atTop

lemma err_small : Tendsto (fun n => error n / (degree n : ℝ)) atTop (𝓝 0) := by
  have h := err_limit.div degree_limit one_ne_zero
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (size_pos hn).ne']

end
end PrimeShells

namespace PrimeShells
open OMA.S_mo_437857 Filter Topology Metric
noncomputable section

lemma degree_power (n : ℕ) : power n = degree n + 1 := (Nat.sub_add_cancel (posPow n)).symm

lemma facPositive (n : ℕ) : (0:ℝ) < (n+1).factorial :=
  Nat.cast_pos.mpr (Nat.factorial_pos _)

lemma weightLog (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Real.log (weight n r) = (degree n:ℝ) * (Real.log r - 1) + error n + Real.log r := by
  rw [weight,Real.log_div (pow_ne_zero _ hr.ne') (facPositive _).ne',
    Real.log_pow,degree_power,Nat.cast_add,Nat.cast_one,error]
  ring

lemma uniform (r : ℝ) (hr : 0 < r) (hr' : r < Real.exp 1) :
    TendstoUniformlyOn trunc series atTop (closedBall 0 r) := by
  let c := (1-Real.log r)/2
  have h : Real.log r < 1 := (Real.log_lt_iff_lt_exp hr).mpr hr'
  have hc : 0 < c := by unfold c; linarith
  have hs := (summable_geometric_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).mul_left r
  apply tendstoUniformlyOn_tsum_nat_eventually (f := term) hs
  filter_upwards [degree_large,err_small.eventually (gt_mem_nhds hc),
    degree_grows.eventually (eventually_gt_atTop 0)] with n nd ne np z hz
  rw [norm_term]
  have zb : ‖z‖ ≤ r := by simpa using hz
  have ll : error n < c * (degree n : ℝ) := (div_lt_iff₀ np).mp ne
  have a : (0:ℝ) < weight n r := div_pos (pow_pos hr _) (facPositive _)
  apply le_trans (show weight n ‖z‖ ≤ weight n r from
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) zb _) (facPositive _).le)
  apply (Real.log_le_log_iff a (mul_pos hr (pow_pos (Real.exp_pos _) n))).mp
  rw [weightLog n hr,Real.log_mul hr.ne' (pow_ne_zero _ (Real.exp_pos _).ne'),
    Real.log_pow,Real.log_exp]
  have b := mul_le_mul_of_nonneg_left nd hc.le
  dsimp only [c] at *
  linarith

lemma analytic_series : AnalyticOnNhd ℂ series (ball 0 (Real.exp 1)) := by
  intro z hz
  have zz : ‖z‖ < Real.exp 1 := by simpa using hz
  obtain ⟨r,hr,hr'⟩ := exists_between zz
  have hu := (uniform r ((norm_nonneg z).trans_lt hr) hr').mono ball_subset_closedBall
  have da : DifferentiableOn ℂ series (ball 0 r) :=
    hu.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (analytic_trunc n _).differentiableOn) isOpen_ball
  exact da.analyticOnNhd isOpen_ball z (by simpa using hr)

lemma stable (r : ℝ) (hr : 0 < r) (he : r < Real.exp 1)
    (hz : ∀ z : ℂ, ‖z‖ = r → series z ≠ 0) :
    ∀ᶠ N : ℕ in atTop, zeros (trunc N) r = zeros series r := by
  obtain ⟨R,hR,hR'⟩ := exists_between he
  have s : sphere (0:ℂ) r ⊆ ball 0 (Real.exp 1) := sphere_subset_closedBall.trans
    (closedBall_subset_ball he)
  have ne : (sphere (0:ℂ) r).Nonempty := ⟨(r:ℂ),by simp [hr.le]⟩
  obtain ⟨w,hw,minimum⟩ := (isCompact_sphere (0:ℂ) r).exists_isMinOn ne
    (analytic_series.continuousOn.mono s).norm
  have hp := norm_pos_iff.mpr (hz w (by simpa using hw))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform r hr he) _ hp] with N hn
  rw [count_eq,count_eq]
  apply OnionRouche.rouche hR (analytic_trunc N _)
    (analytic_series.mono (closedBall_subset_ball hR')) hr
  intro z hz'
  have lt := hn z (sphere_subset_closedBall hz')
  rw [dist_eq_norm,norm_sub_rev] at lt
  exact lt.trans_le (minimum hz')

end
end PrimeShells

namespace PrimeShells
open OMA.S_mo_437857 Filter Topology Metric Finset
noncomputable section

/-- Write the scaled polynomial with positive real coefficients. -/
def amp (i : ℕ) : ℝ := Real.exp (error i)
lemma amp_pos (i : ℕ) : 0 < amp i := Real.exp_pos _

lemma amp_eq (i : ℕ) : amp i = Real.exp (degree i) / ((i+1).factorial : ℝ) := by
  rw [amp,error,Real.exp_sub,Real.exp_log (facPositive _)]

lemma scaled_eq (N : ℕ) : scaled N =
    ∑ i ∈ range N, Polynomial.monomial (degree i) (amp i : ℂ) := by
  unfold scaled
  apply sum_congr rfl
  intro i _
  rw [amp_eq,Complex.ofReal_div,Complex.ofReal_natCast]
  rfl

lemma evalScaled (N : ℕ) (z : ℂ) :
    trunc N z = z * (scaled N).eval (z / (Real.exp 1 : ℂ)) := by
  rw [trunc,scaled_eq,Polynomial.eval_finsetSum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_monomial,term,degree_power,amp_eq,Complex.ofReal_div,
    Complex.ofReal_natCast,pow_succ,div_pow,←Complex.ofReal_pow,Real.exp_one_pow]
  have h : (Real.exp (degree i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  field_simp [facne i]

def coef (N j : ℕ) : ℝ := ∑ i ∈ range N, if degree i = j then amp i else 0
lemma coef_eq (N j : ℕ) : (scaled N).coeff j = (coef N j : ℂ) := by
  simp only [scaled_eq,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,
    coef,Complex.ofReal_sum,apply_ite,Complex.ofReal_zero]

lemma coef_nn (N j : ℕ) : 0 ≤ coef N j := by
  refine sum_nonneg fun i _ => ?_
  split
  · exact (amp_pos _).le
  · exact le_rfl

lemma coeff_lb {i N : ℕ} (hi : i < N) : amp i ≤ ‖(scaled N).coeff (degree i)‖ := by
  rw [coef_eq,Complex.norm_real,Real.norm_of_nonneg (coef_nn _ _)]
  have all (k : ℕ) (_ : k ∈ range N) : (0:ℝ) ≤ if degree k = degree i then amp k else 0 :=
    by split; exact (amp_pos _).le; exact le_rfl
  simpa [coef] using single_le_sum all (mem_range.mpr hi)

lemma constant_lb (n : ℕ) : (1:ℝ) ≤ ‖(scaled (n+1)).eval 0‖ := by
  have h := coeff_lb (i := 0) (N := n+1) (by omega)
  have e : degree 0 = 0 := by simp [degree,power,Nat.nth_prime_zero_eq_two]
  simpa [amp,error,e,Polynomial.coeff_zero_eq_eval_zero] using h

lemma deg_exact (n : ℕ) : (scaled (n+1)).natDegree = degree n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [scaled_eq]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (Polynomial.natDegree_monomial_le _).trans
      (degreeMono (Nat.le_of_lt_succ (mem_range.mp hi)))
  · exact norm_pos_iff.mp ((amp_pos n).trans_le (coeff_lb (Nat.lt_succ_self n)))

lemma leading_lb (n : ℕ) : amp n ≤ ‖(scaled (n+1)).leadingCoeff‖ := by
  rw [Polynomial.leadingCoeff,deg_exact]
  exact coeff_lb (Nat.lt_succ_self _)

lemma mahler_ub (N : ℕ) : (scaled N).mahlerMeasure ≤ ∑ i ∈ range N, amp i := by
  apply (Polynomial.mahlerMeasure_le_sum_norm_coeff _).trans
  apply le_of_eq
  have t : Complex.ofReal ((scaled N).sum (fun _ a => ‖a‖)) = (scaled N).eval 1 := by
    rw [Polynomial.eval_eq_sum,Polynomial.sum_def,Polynomial.sum_def,Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [coef_eq,Complex.norm_real,Real.norm_of_nonneg (coef_nn _ _),one_pow,mul_one]
  apply Complex.ofReal_injective
  rw [t,scaled_eq,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial,one_pow,mul_one,Complex.ofReal_sum]

private lemma massFormula (s : Multiset ℂ) (hs : 0 ∉ s) :
    (s.map (fun z => |Real.log ‖z‖|)).sum =
    2 * (s.map (fun z => Real.posLog ‖z‖)).sum -
      Real.log ‖(s.map (fun z => (0:ℂ)-z)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.mem_cons,not_or] at hs
    have p : (s.map (fun z => (0:ℂ)-z)).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      simpa using hs.2
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons,norm_mul,ih hs.2]
    rw [Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs.1))
        (norm_ne_zero_iff.mpr p),zero_sub,norm_neg]
    have lt : Real.log ‖z‖ ≤ 0 ∨ 0 ≤ Real.log ‖z‖ := le_total _ _
    rcases lt with l|l
    · rw [abs_of_nonpos l,Real.posLog,max_eq_left l];ring
    · rw [abs_of_nonneg l,Real.posLog,max_eq_right l];ring

lemma radial (p : Polynomial ℂ) (hp : p.eval 0 ≠ 0) :
    (p.roots.map (fun z => |Real.log ‖z‖|)).sum =
    2 * Real.log p.mahlerMeasure - Real.log ‖p.leadingCoeff‖ - Real.log ‖p.eval 0‖ := by
  have nz : p ≠ 0 := fun h => hp (by rw [h];simp)
  have hs : 0 ∉ p.roots := fun h => hp ((Polynomial.mem_roots nz).mp h)
  have lc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr nz
  have pr : (p.roots.map (fun z => (0:ℂ)-z)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    simpa using hs
  rw [massFormula _ hs,← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
    Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots,
    (IsAlgClosed.splits p).eval_eq_prod_roots,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr lc) (norm_ne_zero_iff.mpr pr)]
  ring
end
end PrimeShells

namespace PrimeShells
open OMA.S_mo_437857 Filter Topology Finset
noncomputable section

lemma early (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, error i ≤ B + ε * degree i := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((err_small.eventually (gt_mem_nhds hε)).and
    (degree_grows.eventually (eventually_gt_atTop 0)))
  let B := ∑ i ∈ range k, |error i|
  have b : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B,b,fun i => ?_⟩
  rcases le_or_gt k i with h|h
  · obtain ⟨u,p⟩ := hk i h
    exact ((div_lt_iff₀ p).mp u).le.trans (le_add_of_nonneg_left b)
  · have e : |error i| ≤ B :=
      single_le_sum (f := fun j => |error j|) (fun _ _ => abs_nonneg _) (mem_range.mpr h)
    exact (le_abs_self _).trans (e.trans (le_add_of_nonneg_right (by positivity)))

lemma sumControl (ε B : ℝ) (hε : 0 < ε) (he : ∀ i, error i ≤ B + ε * degree i) (n : ℕ) :
    Real.log (scaled (n+1)).mahlerMeasure ≤ (n:ℝ) + B + ε * degree n := by
  have t : (scaled (n+1)).mahlerMeasure ≤ ((n:ℝ)+1) * Real.exp (B + ε * degree n) := by
    apply (mahler_ub _).trans
    calc
      _ ≤ ∑ _i ∈ range (n+1), Real.exp (B + ε * degree n) := by
        apply sum_le_sum
        intro i hi
        exact Real.exp_le_exp.mpr ((he i).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (degreeMono (Nat.le_of_lt_succ (mem_range.mp hi)))) hε.le)))
      _ = _ := by simp
  have non : scaled (n+1) ≠ 0 := by
    intro e
    have h := constant_lb n
    norm_num [e] at h
  have b := Real.log_le_log (Polynomial.mahlerMeasure_pos_of_ne_zero non) t
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at b
  linarith [Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)]

lemma estimate (ε B : ℝ) (hε : 0 < ε) (he : ∀ i, error i ≤ B + ε * degree i)
    (n : ℕ) (pos : 0 < (degree n:ℝ)) :
    deviation (n+1) ≤ 2 * ((n:ℝ)/degree n + B/degree n) - error n / degree n + 2*ε := by
  have hm := sumControl ε B hε he n
  have h0 := constant_lb n
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le h0)
  have l := Real.log_le_log (amp_pos n) (leading_lb n)
  rw [amp,Real.log_exp] at l
  rw [deviation,deg_exact,radial _ hn]
  calc
    _ ≤ (2*((n:ℝ)+B+ε*degree n) - error n) / degree n := by
      apply div_le_div_of_nonneg_right _ pos.le
      linarith [Real.log_nonneg h0]
    _ = _ := by field_simp;ring

lemma vanish : Tendsto deviation atTop (𝓝 0) := by
  have rat : Tendsto (fun n : ℕ => (n:ℝ)/(degree n:ℝ)) atTop (𝓝 0) := by
    have h := (little 1).div degree_limit one_ne_zero
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [Pi.div_apply,one_mul,div_div_div_cancel_right₀ (size_pos hn).ne']
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro e he
    refine Eventually.of_forall fun n => he.trans_le ?_
    unfold deviation
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Multiset.sum_nonneg
    intro x hx
    obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp hx
    exact abs_nonneg _
  · intro e he
    obtain ⟨B,_,hb⟩ := early (e/4) (by positivity)
    have top : Tendsto (fun n : ℕ =>
        2*((n:ℝ)/degree n + B/degree n) - error n / degree n) atTop (𝓝 0) := by
      have h := ((rat.add ((tendsto_const_nhds (x := B)).div_atTop degree_grows)).const_mul 2).sub err_small
      simpa only [add_zero,mul_zero,sub_zero] using h
    filter_upwards [degree_grows.eventually (eventually_gt_atTop 0),
      top.eventually (gt_mem_nhds (show 0 < e/2 by positivity))] with n hn lt
    apply lt_of_le_of_lt (estimate (e/4) B (by positivity) hb n hn)
    change 2*((n:ℝ)/degree n + B/degree n) - error n / degree n < e/2 at lt
    linarith

end
end PrimeShells

open PrimeShells

theorem OMA.solution : type_of% @OMA.S_mo_437857.main :=
  ⟨dominance,location,counts,⟨analytic_series,stable⟩,evalScaled,vanish⟩
