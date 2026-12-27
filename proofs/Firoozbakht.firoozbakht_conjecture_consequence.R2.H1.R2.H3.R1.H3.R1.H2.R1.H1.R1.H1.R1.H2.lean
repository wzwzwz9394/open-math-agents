import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Summing the gamma phase correction over unit intervals. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2

open Complex Filter Set MeasureTheory
open scoped Topology Interval

noncomputable section

private def gammaPoint (t : ℝ) : ℂ := (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * I

private def eulerPhase (t : ℝ) (n : ℕ) : ℝ :=
  (gammaPoint t * (Real.log n : ℂ) -
    ∑ j ∈ Finset.range (n + 1), Complex.log (gammaPoint t + j)).im

private def kernel (x : ℝ) : ℝ :=
  let r := Int.fract x
  r * (1 - r) * (2 * r - 1) / 12

private def remainderIntegrand (b x : ℝ) : ℝ :=
  let y := x + 1 / 4
  kernel x * (2 * b * (b ^ 2 - 3 * y ^ 2) / (y ^ 2 + b ^ 2) ^ 3)

private def gammaError (t : ℝ) : ℝ :=
  let b := t / 2
  let a : ℝ := 1 / 4
  b / 2 * Real.log (1 + (a / b) ^ 2) + Real.arctan (a / b) / 4
    - b / (12 * (a ^ 2 + b ^ 2)) + ∫ x in Ioi (0 : ℝ), remainderIntegrand b x

private def correction (w : ℂ) : ℂ :=
  (w + 1 / 2) * (Complex.log (w + 1) - Complex.log w) - 1

private def H2 : Prop :=
  ∀ t : ℝ, 1000 ≤ t →
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (correction (gammaPoint t + k)).im) atTop
      (𝓝 (let b := t / 2;
        - b / (12 * ((1 / 4 : ℝ) ^ 2 + b ^ 2)) +
          ∫ x in Ioi (0 : ℝ), remainderIntegrand b x))


open intervalIntegral

-- The polynomial antiderivative follows the Gudermann calculation in
-- DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.

private def B3 (u : ℝ) : ℝ := u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u

private def hT (w : ℂ) : ℂ := correction w - (1 / (12 * w) - 1 / (12 * (w + 1)))

private lemma slit {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + u ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right; simpa using hw

private lemma ne0 {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + (u : ℂ) ≠ 0 :=
  slitPlane_ne_zero (slit hw u)

private def prim (w t : ℂ) : ℂ :=
  t + (-3 * (w + 1 / 2)) * log (w + t) - (3 * w ^ 2 + 3 * w + 1 / 2) * (w + t)⁻¹
    + (w * (w + 1) * (w + 1 / 2) / 2) * ((w + t) ^ 2)⁻¹

private lemma hasDerivAt_prim {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) :
    HasDerivAt (fun u : ℝ => prim w u) ((B3 u : ℂ) / (w + u) ^ 3) u := by
  have h0 := ne0 hw u
  have hl : HasDerivAt (fun t : ℂ => w + t) 1 (u : ℂ) := (hasDerivAt_id _).const_add w
  have h2 := (hl.clog (slit hw u)).const_mul (-3 * (w + 1 / 2))
  have h3 := (hl.inv h0).const_mul (3 * w ^ 2 + 3 * w + 1 / 2)
  have h4 := ((hl.pow 2).inv (pow_ne_zero 2 h0)).const_mul (w * (w + 1) * (w + 1 / 2) / 2)
  have H := (((hasDerivAt_id (u : ℂ)).add h2).sub h3).add h4
  have H' := H.comp_ofReal
  convert H' using 1
  · funext y; simp only [prim, Pi.add_apply, Pi.sub_apply, Pi.inv_apply, Pi.pow_apply, id]
  · simp only [B3, Pi.pow_apply]; push_cast; field_simp; ring

private lemma continuous_integrand {w : ℂ} (hw : w.im ≠ 0) :
    Continuous fun u : ℝ => (B3 u : ℂ) / (w + u) ^ 3 := by
  refine Continuous.div ?_ (by fun_prop) (fun u => pow_ne_zero 3 (ne0 hw u))
  unfold B3; push_cast; fun_prop

private lemma hT_eq_integral {w : ℂ} (hw : w.im ≠ 0) :
    hT w = -(1 / 3) * ∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3 := by
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_prim hw u)
    ((continuous_integrand hw).intervalIntegrable _ _)]
  have hw0 : w ≠ 0 := by simpa using ne0 hw 0
  have hw1 : w + 1 ≠ 0 := by simpa using ne0 hw 1
  simp only [hT, correction, prim, ofReal_one, ofReal_zero, add_zero]
  field_simp
  ring

private lemma correction_im {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (hT (gammaPoint t + k)).im =
      ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), remainderIntegrand (t / 2) x := by
  let w := gammaPoint t + k
  have hwr : w.re = (k : ℝ) + 1 / 4 := by
    norm_num [w, gammaPoint, Complex.div_re, Complex.normSq_apply] <;> ring
  have hwi : w.im = t / 2 := by
    norm_num [w, gammaPoint, Complex.div_im, Complex.normSq_apply]
  have hw : w.im ≠ 0 := by rw [hwi]; positivity
  change (hT w).im = _
  rw [hT_eq_integral hw]
  have hscalar : (-(1 / 3) : ℂ) = ((-(1 / 3) : ℝ) : ℂ) := by push_cast; ring
  rw [hscalar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have himIntegral :
      (∫ u in (0 : ℝ)..1, ((B3 u : ℂ) / (w + (u : ℂ)) ^ 3).im) =
        (∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + (u : ℂ)) ^ 3).im :=
    Complex.imCLM.intervalIntegral_comp_comm
      ((continuous_integrand hw).intervalIntegrable (μ := volume) (0 : ℝ) 1)
  rw [← himIntegral, ← intervalIntegral.integral_const_mul]
  have htranslate :
      (∫ u in (0 : ℝ)..1, remainderIntegrand (t / 2) (u + (k : ℝ))) =
        ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), remainderIntegrand (t / 2) x := by
    rw [intervalIntegral.integral_comp_add_right, zero_add]
    push_cast
    rw [add_comm (1 : ℝ)]
  rw [← htranslate]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro u hu
  change -(1 / 3) * ((B3 u : ℂ) / (w + (u : ℂ)) ^ 3).im = _
  have hfract : Int.fract (u + (k : ℝ)) = u := by
    rw [Int.fract_add_natCast, Int.fract_eq_self.mpr ⟨hu.1.le, hu.2⟩]
  have hden : normSq ((w + (u : ℂ)) ^ 3) = (((u + k + 1 / 4) ^ 2 + (t / 2) ^ 2) ^ 3) := by
    rw [map_pow, normSq_apply]
    simp only [add_re, add_im, ofReal_re, ofReal_im, add_zero, hwr, hwi]
    ring
  rw [Complex.div_im, hden]
  simp only [remainderIntegrand, kernel, hfract, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, pow_succ, pow_zero, one_mul, mul_im, mul_re, add_re, add_im,
    add_zero, hwr, hwi, B3]
  ring

-- Integrability uses the split at b from the sibling gamma bound proof.
private lemma measurable_kernel : Measurable kernel := by
  have h : Measurable (Int.fract : ℝ → ℝ) := measurable_fract
  unfold kernel
  fun_prop

private lemma measurable_remainder :
    Measurable (fun p : ℝ × ℝ => remainderIntegrand p.1 p.2) := by
  have h := measurable_kernel
  unfold remainderIntegrand
  fun_prop

private lemma kernel_le_one (x : ℝ) : |kernel x| ≤ 1 := by
  let r := Int.fract x
  have h0 : 0 ≤ r := Int.fract_nonneg x
  have h1 : r ≤ 1 := (Int.fract_lt_one x).le
  have h2 : |2 * r - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  change |r * (1 - r) * (2 * r - 1) / 12| ≤ 1
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h1),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)]
  apply (div_le_iff₀ (by norm_num)).mpr
  calc
    r * (1 - r) * |2 * r - 1| ≤ 1 * 1 * 1 := by
      gcongr
      linarith
    _ ≤ 1 * 12 := by norm_num

private lemma remainder_bound (b : ℝ) (hb : 0 < b) (x : ℝ) :
    |remainderIntegrand b x| ≤ 6 * b / ((x + 1 / 4) ^ 2 + b ^ 2) ^ 2 := by
  let y := x + 1 / 4
  let q := y ^ 2 + b ^ 2
  have hq : 0 < q := by dsimp [q]; positivity
  have h : |b ^ 2 - 3 * y ^ 2| ≤ 3 * q := abs_le.mpr
    ⟨by dsimp [q]; nlinarith [sq_nonneg b], by dsimp [q]; nlinarith [sq_nonneg y, sq_nonneg b]⟩
  change |kernel x * (2 * b * (b ^ 2 - 3 * y ^ 2) / q ^ 3)| ≤ 6 * b / q ^ 2
  rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * b),
    abs_of_nonneg (by positivity : 0 ≤ q ^ 3)]
  calc
    |kernel x| * (2 * b * |b ^ 2 - 3 * y ^ 2| / q ^ 3)
        ≤ 1 * (2 * b * (3 * q) / q ^ 3) := by gcongr; exact kernel_le_one x
    _ = 6 * b / q ^ 2 := by
      field_simp
      norm_num

private lemma remainder_integrable {b : ℝ} (hb : 0 < b) :
    IntegrableOn (remainderIntegrand b) (Ioi (0 : ℝ)) := by
  let f := remainderIntegrand b
  let g (x : ℝ) := 6 * b * x ^ (-(4 : ℝ))
  have hm : Measurable f := measurable_remainder.comp
    (measurable_const.prodMk measurable_id)
  have hdom {s : Set ℝ} (hs : MeasurableSet s) {g : ℝ → ℝ}
      (hg : IntegrableOn g s) (hle : ∀ x ∈ s, |f x| ≤ g x) :
      IntegrableOn f s := by
    have hae := (ae_restrict_mem (μ := volume) hs).mono hle
    have hf : IntegrableOn f s := hg.mono' hm.aestronglyMeasurable (by simpa using hae)
    exact hf
  have hleft := hdom (s := Ioc 0 b) measurableSet_Ioc
    (g := fun _ => 6 / b ^ 3) (integrableOn_const (by simp)) (fun x _ => by
      refine (remainder_bound b hb x).trans ?_
      calc
        _ ≤ 6 * b / (b ^ 2) ^ 2 := by
          gcongr
          linarith [sq_nonneg (x + 1 / 4)]
        _ = _ := by field_simp)
  have hright := hdom (s := Ioi b) measurableSet_Ioi (g := g)
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(4 : ℝ) < -1) hb).const_mul (6 * b))
    (fun x hx => by
      have hx' : 0 < x := hb.trans hx
      refine (remainder_bound b hb x).trans ?_
      calc
        _ ≤ 6 * b / (x ^ 2) ^ 2 := by
          gcongr
          nlinarith [sq_nonneg b]
        _ = g x := by
          dsimp [g]
          rw [Real.rpow_neg hx'.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring)
  have hu : Ioc (0 : ℝ) b ∪ Ioi b = Ioi 0 := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact hb.trans h
    · intro hx
      rcases le_or_gt x b with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
  rw [← hu]
  exact hleft.union hright

private lemma first_term {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (1 / (12 * (gammaPoint t + n))).im) atTop (𝓝 0) := by
  let z := gammaPoint t
  have h := tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)
  have hz := ((tendsto_const_div_atTop_nhds_zero_nat z).add_const 1).inv₀ (by norm_num)
  have hh := ((h.mul hz).div_const 12)
  simp only [zero_add, inv_one, zero_mul, zero_div] at hh
  apply Tendsto.congr' (f₁ := fun n : ℕ => (((1 / (n : ℂ)) * (z / n + 1)⁻¹) / 12).im)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hzn : z + n ≠ 0 := by
      intro he
      have he' := congrArg Complex.im he
      norm_num [z, gammaPoint, Complex.div_im, Complex.normSq_apply] at he'
      linarith
    have hf : z + n = (n : ℂ) * (z / n + 1) := by field_simp
    rw [show gammaPoint t = z by rfl, hf]
    congr 1
    simp [mul_inv_rev, div_eq_mul_inv] <;> ring
  · simpa [Function.comp_def] using (Complex.continuous_im.tendsto 0).comp hh

private theorem correction_limit : H2 := by
  intro t ht
  have ht0 : 0 < t := by linarith
  let z := gammaPoint t
  let b := t / 2
  let f := remainderIntegrand b
  have hb : 0 < b := by dsimp [b]; positivity
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := remainder_integrable hb
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hf
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
  have hs : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (hT (z + k)).im) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), f x)) := by
    apply hlim.congr
    intro n
    simpa only [z, f, b, correction_im ht0, Nat.cast_zero] using
      (sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ)) (n := n) (f := f)
        (fun k _ => (intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast Nat.le_succ k)).mpr
          (hf.mono_set fun x hx => lt_of_le_of_lt (Nat.cast_nonneg k) hx.1))).symm
  have hstart : (1 / (12 * z)).im = -b / (12 * ((1 / 4 : ℝ) ^ 2 + b ^ 2)) := by
    have h1 : (1 / (12 * z) : ℂ) = z⁻¹ / 12 := by ring
    rw [h1, Complex.div_ofNat_im, Complex.inv_im, normSq_apply]
    have hpos : 0 < (1 / 4 : ℝ) ^ 2 + b ^ 2 := by positivity
    have hre : z.re = 1 / 4 := by norm_num [z, gammaPoint]
    have him : z.im = b := by norm_num [z, gammaPoint, b]
    rw [hre, him, ← pow_two, ← pow_two]
    field_simp
  have h := ((first_term ht0).const_sub (1 / (12 * z)).im).add hs
  rw [sub_zero] at h
  change Tendsto _ _ (𝓝 (-b / (12 * ((1 / 4 : ℝ) ^ 2 + b ^ 2)) +
    ∫ x in Ioi (0 : ℝ), f x))
  rw [← hstart]
  apply h.congr
  intro n
  have htel : ∑ k ∈ Finset.range n,
      ((1 / (12 * (z + k))).im - (1 / (12 * (z + (k + 1 : ℕ)))).im) =
        (1 / (12 * z)).im - (1 / (12 * (z + n))).im := by
    rw [Finset.sum_range_sub']
    simp
  change (1 / (12 * z)).im - (1 / (12 * (z + n))).im +
    (∑ k ∈ Finset.range n, (hT (z + k)).im) =
      ∑ k ∈ Finset.range n, (correction (z + k)).im
  rw [← htel, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [hT, Complex.sub_im, Nat.cast_add, Nat.cast_one, ← add_assoc]
  ring

end

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2.correction_limit
