import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


-- OAI.MeasureTheory.Falconer.Angular.AngularChart
section
namespace OAI
namespace Falconer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public noncomputable def normalizedLine (a t : E) (u : ℝ) : E :=
  ‖a + u • t‖⁻¹ • (a + u • t)
theorem normalizedLine_norm (a t : E) {u : ℝ} (hne : a + u • t ≠ 0) :
    ‖normalizedLine a t u‖ = 1 := by
  rw [normalizedLine,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
private theorem norm_line_hasDerivAt (a t : E) {u : ℝ} (hne : a + u • t ≠ 0) :
    HasDerivAt (fun x : ℝ => ‖a + x • t‖)
      (inner ℝ (a + u • t) t / ‖a + u • t‖) u := by
  have hz : HasDerivAt (fun x : ℝ => a + x • t) t u := by
    simpa using ((hasDerivAt_id u).smul_const t).const_add a
  have hsq := hz.norm_sq
  have hh := hsq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
  have he : (2 * inner ℝ (a + u • t) t) / (2 * Real.sqrt (‖a+u•t‖^2)) =
      inner ℝ (a+u•t) t / ‖a+u•t‖ := by
    rw [Real.sqrt_sq (norm_nonneg _)]
    ring
  rw [he] at hh
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hh
theorem normalizedLine_hasDerivAt (a t : E) {u : ℝ} (hne : a + u • t ≠ 0) :
    HasDerivAt (normalizedLine a t)
      (‖a + u • t‖⁻¹ • perpendicularPart (normalizedLine a t u) t) u := by
  have hz : HasDerivAt (fun x : ℝ => a + x • t) t u := by
    simpa using ((hasDerivAt_id u).smul_const t).const_add a
  have hi := (norm_line_hasDerivAt a t hne).inv (norm_ne_zero_iff.mpr hne)
  have hh := hi.smul hz
  convert hh using 1
  · rfl
  · simp only [normalizedLine,perpendicularPart,real_inner_smul_left,smul_sub,smul_smul,
      div_eq_mul_inv,neg_mul]
    module
theorem normalizedLine_phase_hasDerivAt (a t Δ : E) {u : ℝ} (hne : a + u • t ≠ 0) :
    HasDerivAt (fun x => inner ℝ (normalizedLine a t x) Δ)
      (‖a+u•t‖⁻¹ * inner ℝ (perpendicularPart (normalizedLine a t u) t) Δ) u := by
  simpa only [inner_zero_right,add_zero,zero_add,real_inner_smul_left] using
    (normalizedLine_hasDerivAt a t hne).inner ℝ (hasDerivAt_const u Δ)
theorem normalizedLine_phase_nonstationary (a t Δ : E) {u τ : ℝ}
    (hne : a+u•t ≠ 0) (hnorm : ‖a+u•t‖ ≤ 2) (hτ : 0 ≤ τ)
    (hderiv : τ/2 ≤ |inner ℝ (perpendicularPart (normalizedLine a t u) t) Δ|) :
    τ/4 ≤ |deriv (fun x => inner ℝ (normalizedLine a t x) Δ) u| := by
  rw [(normalizedLine_phase_hasDerivAt a t Δ hne).deriv,abs_mul,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne))]
  have hhalf : (1/2 : ℝ) ≤ ‖a+u•t‖⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (norm_pos_iff.mpr hne) hnorm
  calc
    τ/4 = (1/2 : ℝ)*(τ/2) := by ring
    _ ≤ ‖a+u•t‖⁻¹ * |inner ℝ (perpendicularPart (normalizedLine a t u) t) Δ| :=
      mul_le_mul hhalf hderiv (by positivity) (by positivity)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ChartGeometry
section
namespace OAI
namespace Falconer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem norm_normalization_sub_le {w z : E} (hw : ‖w‖ = 1) (hz : z ≠ 0) :
    ‖‖z‖⁻¹ • z - w‖ ≤ 2*‖z-w‖ := by
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have he : ‖z‖⁻¹ • z - w = (z-w) + (‖z‖⁻¹-1) • z := by module
  have hnorm : ‖(‖z‖⁻¹-1) • z‖ = |‖z‖-1| := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ = |(‖z‖⁻¹-1)*‖z‖| := by rw [abs_mul,abs_of_nonneg (norm_nonneg z)]
      _ = |1-‖z‖| := by rw [sub_mul,inv_mul_cancel₀ hzn,one_mul]
      _ = _ := abs_sub_comm _ _
  rw [he]
  calc
    _ ≤ ‖z-w‖ + ‖(‖z‖⁻¹-1) • z‖ := norm_add_le _ _
    _ = ‖z-w‖ + |‖z‖-1| := by rw [hnorm]
    _ ≤ ‖z-w‖ + ‖z-w‖ := by
      exact add_le_add le_rfl (by simpa only [hw] using abs_norm_sub_norm_le z w)
    _ = _ := by ring
theorem tangent_chart_nonzero {w h : E} (hw : ‖w‖ = 1) (hh : inner ℝ w h = 0) :
    w+h ≠ 0 := by
  intro he
  have hi := congrArg (inner ℝ w) he
  simp only [inner_add_right,real_inner_self_eq_norm_sq,hw,one_pow,hh,add_zero,
    inner_zero_right] at hi
  norm_num at hi
theorem perpendicular_failure_chart_nonstationary {w₀ d : E}
    (hw₀ : ‖w₀‖ = 1) {τ : ℝ} (hτ : 0 < τ)
    (hbad : τ < ‖perpendicularPart w₀ d‖) :
    ∃ t : E, ‖t‖ = 1 ∧ inner ℝ w₀ t = 0 ∧
      ∀ (y v : E) (u : ℝ), inner ℝ w₀ y = 0 → ‖y+u•t‖ ≤ 1 →
        ‖v-d‖ + 4*‖y+u•t‖*‖d‖ ≤ τ/2 →
        τ/4 ≤ |deriv (fun x => inner ℝ (normalizedLine (w₀+y) t x) v) u| := by
  obtain ⟨t,ht,htan,hfield⟩ := perpendicular_failure_nonstationary hw₀ hτ hbad
  refine ⟨t,ht,htan,?_⟩
  intro y v u hy hsmall herr
  have hh : inner ℝ w₀ (y+u•t) = 0 := by
    simp only [inner_add_right,real_inner_smul_right,hy,htan,mul_zero,add_zero]
  have hne : (w₀+y)+u•t ≠ 0 := by
    rw [add_assoc]
    exact tangent_chart_nonzero hw₀ hh
  have hnorm : ‖(w₀+y)+u•t‖ ≤ 2 := by
    rw [add_assoc]
    exact (norm_add_le _ _).trans (by rw [hw₀]; linarith)
  have hnear : ‖normalizedLine (w₀+y) t u - w₀‖ ≤ 2*‖y+u•t‖ := by
    have hp := norm_normalization_sub_le hw₀ hne
    simpa only [normalizedLine,add_assoc,add_sub_cancel_left] using hp
  have hfield' := hfield (normalizedLine (w₀+y) t u) v
    (normalizedLine_norm _ _ hne) (by
      have hm := mul_le_mul_of_nonneg_right hnear (norm_nonneg d)
      nlinarith)
  exact normalizedLine_phase_nonstationary _ _ _ hne hnorm hτ.le hfield'
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.ChartDerivatives
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
private noncomputable def partialSecond (F : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => F
  | n+1 => fun p => fderiv ℝ (partialSecond F n) p (0,1)
private theorem partialSecond_smooth {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (n : ℕ) : ContDiff ℝ ∞ (partialSecond F n) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const
private theorem partialSecond_eq {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (n : ℕ) (s u : ℝ) :
    partialSecond F n (s,u) = iteratedDeriv n (fun x => F (s,x)) u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have hp : HasDerivAt (fun x : ℝ => (s,x)) (0,1) u :=
      (hasDerivAt_const u s).prodMk (hasDerivAt_id u)
    have hh := ((partialSecond_smooth hF n).differentiable (by simp) (s,u)).hasFDerivAt.comp_hasDerivAt u hp
    rw [iteratedDeriv_succ]
    change fderiv ℝ (partialSecond F n) (s,u) (0,1) = _
    rw [← hh.deriv]
    congr 1
    funext x
    exact ih x
private theorem uniform_section_derivatives {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv n (fun x => F (s,x)) u| ≤ C := by
  have hc := (partialSecond_smooth hF n).continuous.abs
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro s hs u hu
  rw [← partialSecond_eq hF]
  exact (hC ⟨(s,u),⟨hs,hu⟩,rfl⟩).trans (le_max_left _ _)
public noncomputable def chartLineKernel (p : ℝ × ℝ) : ℝ :=
  (Real.sqrt (1+p.1^2+p.2^2))⁻¹
theorem chartLineKernel_smooth : ContDiff ℝ ∞ chartLineKernel := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 1+p.1^2+p.2^2) := by fun_prop
  exact (h.sqrt (fun p => by positivity)).inv (fun p => by positivity)
theorem chartLineKernel_derivatives (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv n (fun x => chartLineKernel (s,x)) u| ≤ C :=
  uniform_section_derivatives chartLineKernel_smooth n
theorem chartLineLinearKernel_derivatives (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv n (fun x => x * chartLineKernel (s,x)) u| ≤ C :=
  uniform_section_derivatives (contDiff_snd.mul chartLineKernel_smooth) n
public noncomputable def chartDensityKernel (d : ℕ) (p : ℝ × ℝ) : ℝ :=
  (1+p.1^2+p.2^2)^(-(d : ℝ)/2)
theorem chartDensityKernel_smooth (d : ℕ) : ContDiff ℝ ∞ (chartDensityKernel d) := by
  have h : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 1+p.1^2+p.2^2) := by fun_prop
  exact h.rpow_const_of_ne (fun p => by positivity)
theorem chartDensityKernel_derivatives (d n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv n (fun x => chartDensityKernel d (s,x)) u| ≤ C :=
  uniform_section_derivatives (chartDensityKernel_smooth d) n
section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem tangent_line_norm_sq {w y t : E} (hw : ‖w‖ = 1) (ht : ‖t‖ = 1)
    (hwy : inner ℝ w y = 0) (hwt : inner ℝ w t = 0)
    (hyt : inner ℝ y t = 0) (u : ℝ) :
    ‖(w+y)+u•t‖^2 = 1+‖y‖^2+u^2 := by
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,real_inner_smul_right,
    real_inner_smul_right,hwy,hwt,hyt,hw,norm_smul,ht,Real.norm_eq_abs]
  simp only [one_pow,mul_zero,zero_add,mul_one,sq_abs]
  ring
theorem tangent_line_phase_eq {w y t : E} (hw : ‖w‖ = 1) (ht : ‖t‖ = 1)
    (hwy : inner ℝ w y = 0) (hwt : inner ℝ w t = 0)
    (hyt : inner ℝ y t = 0) (v : E) (u : ℝ) :
    inner ℝ (normalizedLine (w+y) t u) v =
      inner ℝ (w+y) v * chartLineKernel (‖y‖,u) +
        inner ℝ t v * (u * chartLineKernel (‖y‖,u)) := by
  have hn : ‖(w+y)+u•t‖ = Real.sqrt (1+‖y‖^2+u^2) := by
    rw [← tangent_line_norm_sq hw ht hwy hwt hyt,Real.sqrt_sq (norm_nonneg _)]
  simp only [normalizedLine,real_inner_smul_left,inner_add_left,hn,chartLineKernel]
  ring
theorem tangent_line_phase_smooth {w y t : E} (hw : ‖w‖ = 1) (ht : ‖t‖ = 1)
    (hwy : inner ℝ w y = 0) (hwt : inner ℝ w t = 0)
    (hyt : inner ℝ y t = 0) (v : E) :
    ContDiff ℝ ∞ (fun u => inner ℝ (normalizedLine (w+y) t u) v) := by
  simp_rw [tangent_line_phase_eq hw ht hwy hwt hyt]
  have hk : ContDiff ℝ ∞ (fun u => chartLineKernel (‖y‖,u)) :=
    chartLineKernel_smooth.comp (contDiff_const.prodMk contDiff_id)
  exact (contDiff_const.mul hk).add (contDiff_const.mul (contDiff_id.mul hk))
theorem tangent_line_phase_derivatives (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w y t v : E),
      ‖w‖ = 1 → ‖t‖ = 1 → inner ℝ w y = 0 → inner ℝ w t = 0 →
      inner ℝ y t = 0 → ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
      |iteratedDeriv n (fun x => inner ℝ (normalizedLine (w+y) t x) v) u| ≤ B*‖v‖ := by
  obtain ⟨C,hC,hCb⟩ := chartLineKernel_derivatives n
  obtain ⟨D,hD,hDb⟩ := chartLineLinearKernel_derivatives n
  refine ⟨2*C+D,by positivity,?_⟩
  intro w y t v hw ht hwy hwt hyt hy u hu
  have hys : ‖y‖ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg y],hy⟩
  have hk : ContDiff ℝ ∞ (fun x => chartLineKernel (‖y‖,x)) :=
    chartLineKernel_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hl : ContDiff ℝ ∞ (fun x : ℝ => x * chartLineKernel (‖y‖,x)) :=
    contDiff_id.mul hk
  have ha : |inner ℝ (w+y) v| ≤ 2*‖v‖ := by
    apply (abs_real_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_add_le _ _).trans (by rw [hw]; linarith)
  have hb : |inner ℝ t v| ≤ ‖v‖ := by
    simpa only [ht,one_mul] using abs_real_inner_le_norm t v
  simp_rw [tangent_line_phase_eq hw ht hwy hwt hyt]
  rw [iteratedDeriv_fun_add (f := fun x => inner ℝ (w+y) v * chartLineKernel (‖y‖,x))
    (g := fun x => inner ℝ t v * (x * chartLineKernel (‖y‖,x)))
    ((contDiff_const.mul hk).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    ((contDiff_const.mul hl).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
    iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field]
  calc
    _ ≤ |inner ℝ (w+y) v * iteratedDeriv n (fun x => chartLineKernel (‖y‖,x)) u| +
        |inner ℝ t v * iteratedDeriv n (fun x => x*chartLineKernel (‖y‖,x)) u| := abs_add_le _ _
    _ = |inner ℝ (w+y) v| * |iteratedDeriv n (fun x => chartLineKernel (‖y‖,x)) u| +
        |inner ℝ t v| * |iteratedDeriv n (fun x => x*chartLineKernel (‖y‖,x)) u| := by rw [abs_mul,abs_mul]
    _ ≤ (2*‖v‖)*C + ‖v‖*D := add_le_add
      (mul_le_mul ha (hCb _ hys _ hu) (abs_nonneg _) (by positivity))
      (mul_le_mul hb (hDb _ hys _ hu) (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring
end InnerProduct
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GnomonicChart
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def northLift {n : ℕ} (x : Space n) : Space (n+1) :=
  WithLp.toLp 2 (Fin.cons 1 (WithLp.ofLp x))
@[simp] theorem northLift_zero {n : ℕ} (x : Space n) : northLift x 0 = 1 := rfl
@[simp] theorem northLift_succ {n : ℕ} (x : Space n) (i : Fin n) :
    northLift x i.succ = x i := by simp [northLift]
theorem northLift_ne_zero {n : ℕ} (x : Space n) : northLift x ≠ 0 := by
  intro h
  have hh := congrArg (fun z : Space (n+1) => z 0) h
  simp at hh
theorem northLift_norm_sq {n : ℕ} (x : Space n) : ‖northLift x‖^2 = 1+‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  simp
theorem northLift_continuous (n : ℕ) : Continuous (@northLift n) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_const
  · simpa only [Fin.cons_succ] using (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j)
public noncomputable def gnomonicChart {n : ℕ} (x : Space n) : Sphere (n+1) :=
  ⟨‖northLift x‖⁻¹ • northLift x, by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (northLift_ne_zero x))),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (northLift_ne_zero x))]⟩
theorem gnomonicChart_continuous (n : ℕ) : Continuous (@gnomonicChart n) := by
  apply Continuous.subtype_mk
  exact ((northLift_continuous n).norm.inv₀ (fun x =>
    norm_ne_zero_iff.mpr (northLift_ne_zero x))).smul (northLift_continuous n)
@[simp] theorem gnomonicChart_zero {n : ℕ} (x : Space n) :
    (gnomonicChart x : Space (n+1)) 0 = ‖northLift x‖⁻¹ := by
  simp [gnomonicChart]
@[simp] theorem gnomonicChart_succ {n : ℕ} (x : Space n) (i : Fin n) :
    (gnomonicChart x : Space (n+1)) i.succ = ‖northLift x‖⁻¹ * x i := by
  simp [gnomonicChart]
public def northHemisphere (n : ℕ) : Set (Sphere (n+1)) :=
  {w | 0 < (w : Space (n+1)) 0}
theorem gnomonicChart_mem_hemisphere {n : ℕ} (x : Space n) :
    gnomonicChart x ∈ northHemisphere n := by
  change 0 < (gnomonicChart x : Space (n+1)) 0
  rw [gnomonicChart_zero]
  exact inv_pos.mpr (norm_pos_iff.mpr (northLift_ne_zero x))
theorem gnomonicChart_coordinate_ratio {n : ℕ} (x : Space n) (i : Fin n) :
    (gnomonicChart x : Space (n+1)) i.succ / (gnomonicChart x : Space (n+1)) 0 = x i := by
  rw [gnomonicChart_succ,gnomonicChart_zero]
  have h := norm_ne_zero_iff.mpr (northLift_ne_zero x)
  field_simp
theorem gnomonicChart_injective (n : ℕ) : Function.Injective (@gnomonicChart n) := by
  intro x y h
  apply PiLp.ext
  intro i
  rw [← gnomonicChart_coordinate_ratio x i,← gnomonicChart_coordinate_ratio y i,h]
public noncomputable def gnomonicDensity {n : ℕ} (x : Space n) : ℝ :=
  (1+‖x‖^2)^(-((n+1 : ℕ) : ℝ)/2)
theorem gnomonicDensity_pos {n : ℕ} (x : Space n) : 0 < gnomonicDensity x :=
  Real.rpow_pos_of_pos (by positivity) _
theorem gnomonicDensity_continuous (n : ℕ) : Continuous (@gnomonicDensity n) := by
  change Continuous (fun x : Space n => (1+‖x‖^2)^(-((n+1 : ℕ) : ℝ)/2))
  have h : Continuous (fun x : Space n => 1+‖x‖^2) :=
    continuous_const.add (continuous_norm.pow 2)
  exact h.rpow_const (fun x => Or.inl (ne_of_gt (by positivity)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.PublishedGnomonic
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public def PublishedGnomonicSurface : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    Measure.map (@gnomonicChart n)
      ((volume : Measure (Space n)).withDensity (fun x => ENNReal.ofReal (gnomonicDensity x))) =
        (sphereMeasure (n+1)).restrict (northHemisphere n)
theorem gnomonic_integrable (hpublished : PublishedGnomonicSurface)
    {n : ℕ} (hn : 2 ≤ n) {f : Sphere (n+1) → ℂ}
    (hf : Integrable f (sphereMeasure (n+1))) :
    Integrable (fun x : Space n => gnomonicDensity x • f (gnomonicChart x)) := by
  have hm : MeasurePreserving (@gnomonicChart n)
      ((volume : Measure (Space n)).withDensity (fun x => ENNReal.ofReal (gnomonicDensity x)))
      ((sphereMeasure (n+1)).restrict (northHemisphere n)) :=
    ⟨(gnomonicChart_continuous n).measurable,hpublished n hn⟩
  have hi : Integrable (fun x : Space n => f (gnomonicChart x))
      ((volume : Measure (Space n)).withDensity (fun x => ENNReal.ofReal (gnomonicDensity x))) :=
    hm.integrable_comp_of_integrable hf.restrict
  have hh := (integrable_withDensity_iff_integrable_smul' (μ := (volume : Measure (Space n)))
    ((gnomonicDensity_continuous n).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hi
  simpa only [ENNReal.toReal_ofReal (gnomonicDensity_pos _).le] using hh
theorem gnomonic_sphere_integral (hpublished : PublishedGnomonicSurface)
    {n : ℕ} (hn : 2 ≤ n) (f : Sphere (n+1) → ℂ) (hf : Measurable f)
    (hs : ∀ w, w ∉ northHemisphere n → f w = 0) :
    (∫ w, f w ∂sphereMeasure (n+1)) =
      ∫ x : Space n, gnomonicDensity x • f (gnomonicChart x) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs,← hpublished n hn,
    integral_map_of_stronglyMeasurable (gnomonicChart_continuous n).measurable hf.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      ((gnomonicDensity_continuous n).measurable.ennreal_ofReal)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (gnomonicDensity_pos x).le]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SliceCoordinates
section
namespace OAI
namespace Falconer
open NormedSpace
variable {d m : ℕ}
public noncomputable def sliceCoordinates (V : Submodule ℝ (Space d))
    (hm : Module.finrank ℝ V = m) : V ≃ₗᵢ[ℝ] Space m :=
  ((stdOrthonormalBasis ℝ V).reindex (finCongr hm)).repr
public noncomputable def slicePointCoordinates (V : Submodule ℝ (Space d))
    (hm : Module.finrank ℝ V = m) (x : Space d) : Space m :=
  sliceCoordinates V hm (V.orthogonalProjectionOnto x)
theorem slicePointCoordinates_continuous (V : Submodule ℝ (Space d))
    (hm : Module.finrank ℝ V = m) : Continuous (slicePointCoordinates V hm) :=
  (sliceCoordinates V hm).continuous.comp V.orthogonalProjectionOnto.continuous
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.InversePowerSum
section
namespace OAI
namespace Falconer
theorem inverse_power_dyadic {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (g k : ℕ)
    (hmin : 1/(2:ℝ)^(g+k) ≤ r) :
    (1/r)^s ≤ ((2:ℝ)^g)^s + ∑ j ∈ Finset.range k,
      if r < 1/(2:ℝ)^(g+j) then ((2:ℝ)^(g+j+1))^s else 0 := by
  induction k with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,add_zero] at *
    apply Real.rpow_le_rpow (by positivity) _ hs
    apply (div_le_iff₀ hr).mpr
    have hh := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^g)).mp hmin
    nlinarith
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases hc : 1/(2:ℝ)^(g+k) ≤ r
    · have hh := ih hc
      have hn : 0 ≤ (if r < 1/(2:ℝ)^(g+k) then ((2:ℝ)^(g+k+1))^s else 0) := by
        split_ifs <;> positivity
      linarith
    · rw [if_pos (lt_of_not_ge hc)]
      have hinv : 1/r ≤ (2:ℝ)^(g+k+1) := by
        apply (div_le_iff₀ hr).mpr
        have hh := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(g+(k+1)))).mp hmin
        simpa only [Nat.add_assoc,mul_comm] using hh
      have hp := Real.rpow_le_rpow (by positivity : 0 ≤ 1/r) hinv hs
      have hsum : 0 ≤ ∑ j ∈ Finset.range k,
          if r < 1/(2:ℝ)^(g+j) then ((2:ℝ)^(g+j+1))^s else 0 := by
        apply Finset.sum_nonneg
        intro j _
        split_ifs <;> positivity
      have hz : 0 ≤ ((2:ℝ)^g)^s := by positivity
      linarith
theorem sum_inverse_power_dyadic {ι : Type*} (S : Finset ι) (r : ι → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (g k : ℕ)
    (hr : ∀ i ∈ S, 0 < r i) (hmin : ∀ i ∈ S, 1/(2:ℝ)^(g+k) ≤ r i) :
    (∑ i ∈ S, (1/r i)^s) ≤ (S.card:ℝ)*((2:ℝ)^g)^s +
      ∑ j ∈ Finset.range k,
        ((S.filter fun i => r i < 1/(2:ℝ)^(g+j)).card:ℝ)*((2:ℝ)^(g+j+1))^s := by
  classical
  calc
    _ ≤ ∑ i ∈ S, (((2:ℝ)^g)^s+∑ j ∈ Finset.range k,
        if r i < 1/(2:ℝ)^(g+j) then ((2:ℝ)^(g+j+1))^s else 0) :=
      Finset.sum_le_sum (fun i hi => inverse_power_dyadic (hr i hi) hs g k (hmin i hi))
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_comm]
      simp only [Finset.sum_const,nsmul_eq_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.Schur
section
namespace OAI
namespace PlanarFalconer
open Finset
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.FinsetSchur
section
namespace OAI
namespace PlanarFalconer
theorem finset_bipartite_schur {α β : Type*} (A : Finset α) (B : Finset β)
    (G : α → β → Prop) [DecidableRel G] (u : α → ℝ) (v : β → ℝ) (d : ℝ)
    (hrow : ∀ a ∈ A, ((B.filter (G a)).card : ℝ) ≤ d)
    (hcol : ∀ b ∈ B, ((A.filter (fun a => G a b)).card : ℝ) ≤ d) :
    (∑ a ∈ A, ∑ b ∈ B, if G a b then u a*v b else 0) ≤
      d/2*((∑ a ∈ A, u a^2)+(∑ b ∈ B, v b^2)) := by
  have hp (a : α) (b : β) : 2*(if G a b then u a*v b else 0) ≤
      (if G a b then u a^2 else 0)+(if G a b then v b^2 else 0) := by
    split_ifs
    · nlinarith [sq_nonneg (u a-v b)]
    · norm_num
  have hs := Finset.sum_le_sum (s := A) (fun a _ =>
    Finset.sum_le_sum (s := B) (fun b _ => hp a b))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  have hR : (∑ a ∈ A, ∑ b ∈ B, if G a b then u a^2 else 0) ≤ d*(∑ a ∈ A, u a^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hrow a ha) (sq_nonneg _)
  have hC : (∑ a ∈ A, ∑ b ∈ B, if G a b then v b^2 else 0) ≤ d*(∑ b ∈ B, v b^2) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcol b hb) (sq_nonneg _)
  nlinarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.GridCount
section
namespace OAI
namespace Falconer
public noncomputable def scaledGridPoint {d : ℕ} (s : ℝ) (z : Fin d → ℤ) : Space d :=
  WithLp.toLp 2 (fun i => (z i : ℝ) / s)
@[simp] theorem scaledGridPoint_apply {d : ℕ} (s : ℝ) (z : Fin d → ℤ) (i : Fin d) :
    scaledGridPoint s z i = (z i : ℝ) / s := rfl
theorem grid_coordinate_bound {d L : ℕ} {s r : ℝ} (hs : 0 < s)
    (hL : r * s ≤ L) {z w : Fin d → ℤ}
    (hz : ‖scaledGridPoint s z - scaledGridPoint s w‖ ≤ r) (i : Fin d) :
    |z i - w i| ≤ (L : ℤ) := by
  have hi := (PiLp.norm_apply_le (scaledGridPoint s z - scaledGridPoint s w) i).trans hz
  change |(z i : ℝ) / s - (w i : ℝ) / s| ≤ r at hi
  rw [← sub_div, abs_div, abs_of_pos hs] at hi
  have hb : |(z i : ℝ) - (w i : ℝ)| ≤ (L : ℝ) :=
    ((div_le_iff₀ hs).mp hi).trans hL
  exact_mod_cast hb
theorem grid_box_card {d L : ℕ} (S : Finset (Fin d → ℤ)) (w : Fin d → ℤ)
    (hS : ∀ z ∈ S, ∀ i, |z i - w i| ≤ (L : ℤ)) :
    S.card ≤ (2 * L + 1)^d := by
  classical
  let shift : (Fin d → ℤ) → (Fin d → ℤ) := fun z i => z i - w i
  have hi : Function.Injective shift := by
    intro u v huv
    funext i
    have hi := congrFun huv i
    dsimp [shift] at hi
    omega
  have hsub : S.image shift ⊆
      Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(L : ℤ)) (L : ℤ)) := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_Icc.mpr (abs_le.mp (hS u hu i))
  have hcard : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
    rw [Int.card_Icc]
    omega
  calc
    S.card = (S.image shift).card := (Finset.card_image_of_injective S hi).symm
    _ ≤ (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(L : ℤ)) (L : ℤ))).card :=
      Finset.card_le_card hsub
    _ = (2 * L + 1)^d := by simp [Fintype.card_piFinset, hcard]
theorem grid_ball_card {d L : ℕ} {s r : ℝ} (hs : 0 < s) (hL : r * s ≤ L)
    (S : Finset (Fin d → ℤ)) (w : Fin d → ℤ)
    (hS : ∀ z ∈ S, ‖scaledGridPoint s z - scaledGridPoint s w‖ ≤ r) :
    S.card ≤ (2 * L + 1)^d :=
  grid_box_card S w (fun z hz i => grid_coordinate_bound hs hL (hS z hz) i)
theorem retained_grid_card_translated {d L : ℕ} {s τ c : ℝ}
    (hs : 0 < s) (hL : 4 * τ * s ≤ L)
    (S : Finset (Fin d → ℤ)) (w u : Space d) (hw : ‖w‖ = 1)
    (hlong : ∀ z ∈ S, |inner ℝ w (scaledGridPoint s z - u) - c| ≤ τ)
    (hperp : ∀ z ∈ S, ‖perpendicularPart w (scaledGridPoint s z - u)‖ ≤ τ) :
    S.card ≤ (2 * L + 1)^d := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    apply grid_ball_card hs hL S z₀
    intro z hz
    have hh := retained_candidates_diameter hw (hlong z hz) (hlong z₀ hz₀)
      (hperp z hz) (hperp z₀ hz₀)
    simpa only [sub_sub_sub_cancel_right] using hh
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphDegrees
section
namespace OAI
namespace Falconer
open scoped Classical
@[simp] theorem perpendicularPart_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w v : E) :
    perpendicularPart w (-v) = -perpendicularPart w v := by
  simp only [perpendicularPart, inner_neg_right, neg_smul]
  abel
public def retainedGridEdge {d : ℕ} (s : ℝ) (w₁ w₂ : Space d) (τ : ℝ)
    (row col : (Fin d → ℤ) × (Fin d → ℤ)) : Prop :=
  ‖perpendicularPart w₁ (scaledGridPoint s col.1 - scaledGridPoint s row.1)‖ ≤ τ ∧
  ‖perpendicularPart w₂ (scaledGridPoint s col.2 - scaledGridPoint s row.2)‖ ≤ τ ∧
  |inner ℝ w₁ (scaledGridPoint s col.1 - scaledGridPoint s row.1) +
    inner ℝ w₂ (scaledGridPoint s col.2 - scaledGridPoint s row.2)| ≤ τ
theorem retainedGridEdge_swap {d : ℕ} (s : ℝ) (w₁ w₂ : Space d) (τ : ℝ)
    (row col : (Fin d → ℤ) × (Fin d → ℤ)) :
    retainedGridEdge s w₁ w₂ τ row col ↔
      retainedGridEdge s w₂ w₁ τ row.swap col.swap := by
  simp only [retainedGridEdge, Prod.fst_swap, Prod.snd_swap, add_comm]
  tauto
theorem pair_card_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset (α × β)) (A : Finset α) (K : ℕ)
    (hA : ∀ z ∈ S, z.1 ∈ A)
    (hK : ∀ a ∈ A, ((S.filter (fun z => z.1 = a)).image Prod.snd).card ≤ K) :
    S.card ≤ K * A.card := by
  apply Finset.card_le_mul_card_image_of_maps_to hA K
  intro a ha
  have hinj : Set.InjOn Prod.snd (↑(S.filter (fun z => z.1 = a)) : Set (α × β)) := by
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
  rw [← Finset.card_image_of_injOn hinj]
  exact hK a ha
theorem retainedGrid_degree_first {d L C : ℕ} {s τ : ℝ} (hs : 0 < s)
    (hL : 4 * τ * s ≤ L) (A B : Finset (Fin d → ℤ))
    (w₁ w₂ : Space d) (hw₂ : ‖w₂‖ = 1)
    (row : (Fin d → ℤ) × (Fin d → ℤ))
    (hparallel : (A.filter (fun z =>
      ‖perpendicularPart w₁ (scaledGridPoint s z - scaledGridPoint s row.1)‖ ≤ τ)).card ≤ C) :
    ((A ×ˢ B).filter (retainedGridEdge s w₁ w₂ τ row)).card ≤
      (2 * L + 1)^d * C := by
  classical
  let S := (A ×ˢ B).filter (retainedGridEdge s w₁ w₂ τ row)
  let T := A.filter (fun z =>
    ‖perpendicularPart w₁ (scaledGridPoint s z - scaledGridPoint s row.1)‖ ≤ τ)
  have hcount : S.card ≤ (2 * L + 1)^d * T.card := by
    apply pair_card_le S T
    · intro z hz
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hz).1, he.1⟩
    · intro a _ha
      apply retained_grid_card_translated hs hL _ w₂ (scaledGridPoint s row.2) hw₂
        (c := -inner ℝ w₁ (scaledGridPoint s a - scaledGridPoint s row.1))
      · intro b hb
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hz, hza⟩ := Finset.mem_filter.mp hz
        obtain ⟨_, he⟩ := Finset.mem_filter.mp hz
        simpa only [sub_neg_eq_add, ← hza, add_comm] using he.2.2
      · intro b hb
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2.2.1
  exact hcount.trans (Nat.mul_le_mul_left _ hparallel)
theorem retainedGrid_degree_min {d L C₁ C₂ : ℕ} {s τ : ℝ} (hs : 0 < s)
    (hL : 4 * τ * s ≤ L) (A B : Finset (Fin d → ℤ))
    (w₁ w₂ : Space d) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (row : (Fin d → ℤ) × (Fin d → ℤ))
    (h₁ : (A.filter (fun z =>
      ‖perpendicularPart w₁ (scaledGridPoint s z - scaledGridPoint s row.1)‖ ≤ τ)).card ≤ C₁)
    (h₂ : (B.filter (fun z =>
      ‖perpendicularPart w₂ (scaledGridPoint s z - scaledGridPoint s row.2)‖ ≤ τ)).card ≤ C₂) :
    ((A ×ˢ B).filter (retainedGridEdge s w₁ w₂ τ row)).card ≤
      (2 * L + 1)^d * min C₁ C₂ := by
  classical
  have hfirst := retainedGrid_degree_first hs hL A B w₁ w₂ hw₂ row h₁
  have hsecond := retainedGrid_degree_first hs hL B A w₂ w₁ hw₁ row.swap h₂
  have heq : ((A ×ˢ B).filter (retainedGridEdge s w₁ w₂ τ row)).card =
      ((B ×ˢ A).filter (retainedGridEdge s w₂ w₁ τ row.swap)).card := by
    apply Finset.card_bij (fun z _ => z.swap)
    · intro z hz
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨by simpa only [Finset.mem_product, Prod.fst_swap, Prod.snd_swap] using
        (Finset.mem_product.mp hz).symm, (retainedGridEdge_swap _ _ _ _ _ _).mp he⟩
    · intro a _ b _ hab
      exact Prod.swap_injective hab
    · intro z hz
      refine ⟨z.swap, ?_, Prod.swap_swap z⟩
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨by simpa only [Finset.mem_product, Prod.fst_swap, Prod.snd_swap] using
        (Finset.mem_product.mp hz).symm, (retainedGridEdge_swap _ _ _ _ _ _).mpr he⟩
  rw [← heq] at hsecond
  by_cases h : C₁ ≤ C₂
  · simpa only [min_eq_left h] using hfirst
  · simpa only [min_eq_right (le_of_not_ge h)] using hsecond
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphSchur
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped Classical
theorem finite_graph_schur {ι : Type*} (S : Finset ι)
    (G : ι → ι → Prop) (F : ι → ℂ) (D : ℝ)
    (hrow : ∀ a ∈ S, ((S.filter (G a)).card : ℝ) ≤ D)
    (hcol : ∀ b ∈ S, ((S.filter (fun a => G a b)).card : ℝ) ≤ D) :
    (∑ a ∈ S, ∑ b ∈ S, if G a b then ‖F a * star (F b)‖ else 0) ≤
      D * ∑ a ∈ S, ‖F a‖^2 := by
  have h := PlanarFalconer.finset_bipartite_schur S S G
    (fun a => ‖F a‖) (fun a => ‖F a‖) D hrow hcol
  simp only [norm_mul, norm_star] at ⊢
  convert h using 1
  ring
theorem partition_graph_schur {ι κ : Type*} (S : Finset ι) (K : Finset κ)
    (G : κ → ι → ι → Prop) (F : ι → ℂ) (weight : κ → ℝ) (D : ℝ)
    (hweight : ∀ k ∈ K, 0 ≤ weight k) (hpartition : ∑ k ∈ K, weight k = 1)
    (hrow : ∀ k ∈ K, ∀ a ∈ S, ((S.filter (G k a)).card : ℝ) ≤ D)
    (hcol : ∀ k ∈ K, ∀ b ∈ S, ((S.filter (fun a => G k a b)).card : ℝ) ≤ D) :
    ‖∑ k ∈ K, weight k • (∑ a ∈ S, ∑ b ∈ S,
      if G k a b then F a * star (F b) else 0)‖ ≤ D * ∑ a ∈ S, ‖F a‖^2 := by
  calc
    _ ≤ ∑ k ∈ K, ‖weight k • (∑ a ∈ S, ∑ b ∈ S,
        if G k a b then F a * star (F b) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ K, weight k * (D * ∑ a ∈ S, ‖F a‖^2) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hweight k hk)]
      apply mul_le_mul_of_nonneg_left _ (hweight k hk)
      calc
        _ ≤ ∑ a ∈ S, ∑ b ∈ S, ‖if G k a b then F a * star (F b) else 0‖ := by
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _ => norm_sum_le _ _))
        _ = ∑ a ∈ S, ∑ b ∈ S, if G k a b then ‖F a * star (F b)‖ else 0 := by
          simp only [apply_ite norm, norm_zero]
        _ ≤ _ := finite_graph_schur S (G k) F D (hrow k hk) (hcol k hk)
    _ = _ := by rw [← Finset.sum_mul, hpartition, one_mul]
theorem integral_partition_graph_schur {X ι κ : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Finset ι) (K : Finset κ)
    (G : κ → ι → ι → Prop) (F : ι → X → ℂ) (weight : κ → X → ℝ) (D : ℝ)
    (hF : ∀ a ∈ S, Integrable (fun x => ‖F a x‖^2) μ)
    (hweight : ∀ x k, k ∈ K → 0 ≤ weight k x)
    (hpartition : ∀ x, ∑ k ∈ K, weight k x = 1)
    (hrow : ∀ k ∈ K, ∀ a ∈ S, ((S.filter (G k a)).card : ℝ) ≤ D)
    (hcol : ∀ k ∈ K, ∀ b ∈ S, ((S.filter (fun a => G k a b)).card : ℝ) ≤ D) :
    ‖∫ x, ∑ k ∈ K, weight k x • (∑ a ∈ S, ∑ b ∈ S,
      if G k a b then F a x * star (F b x) else 0) ∂μ‖ ≤
      D * ∑ a ∈ S, ∫ x, ‖F a x‖^2 ∂μ := by
  have hbound := norm_integral_le_of_norm_le ((integrable_finsetSum S hF).const_mul D)
    (Filter.Eventually.of_forall (fun x => partition_graph_schur S K G
      (fun a => F a x) (fun k => weight k x) D (hweight x) (hpartition x) hrow hcol))
  simpa only [integral_const_mul, integral_finsetSum S hF] using hbound
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RadialShellMass
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem sourceAngularShellMeasure_mass_le (v : ℝ) (Ψ : ℝ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ t, Ψ t ≤ B)
    (hs : ∀ t, 4 < t → Ψ t = 0) :
    sourceAngularShellMeasure v Ψ univ ≤ ENNReal.ofReal (4*B) := by
  let A : ℝ := (2:ℝ)^v
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  unfold sourceAngularShellMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (Ψ (r/A)/A)) ≤ _
  calc
    _ ≤ ∫⁻ r in Ioi (0:ℝ), (Iic (4*A)).indicator (fun _ => ENNReal.ofReal (B/A)) r := by
      apply lintegral_mono
      intro r
      dsimp only
      by_cases hr : r ≤ 4*A
      · rw [indicator_of_mem (show r ∈ Iic (4*A) from hr)]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hb _) hA.le)
      · rw [indicator_of_notMem (show r ∉ Iic (4*A) from hr)]
        rw [hs _ ((lt_div_iff₀ hA).mpr (lt_of_not_ge hr)), zero_div, ENNReal.ofReal_zero]
    _ = ENNReal.ofReal (B/A) * ENNReal.ofReal (4*A) := by
      rw [lintegral_indicator measurableSet_Iic, lintegral_const, Measure.restrict_apply_univ,
        Measure.restrict_apply measurableSet_Iic]
      rw [inter_comm, Ioi_inter_Iic, Real.volume_Ioc, sub_zero]
    _ = ENNReal.ofReal (4*B) := by
      rw [← ENNReal.ofReal_mul (div_nonneg hB hA.le)]
      congr 1
      rw [mul_left_comm, div_mul_cancel₀ _ hA.ne']
theorem sourceAngularShellMeasure_finite (v : ℝ) (Ψ : ℝ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ t, Ψ t ≤ B)
    (hs : ∀ t, 4 < t → Ψ t = 0) : IsFiniteMeasure (sourceAngularShellMeasure v Ψ) :=
  ⟨(sourceAngularShellMeasure_mass_le v Ψ hB hb hs).trans_lt ENNReal.ofReal_lt_top⟩
theorem sourceAngularShellMeasure_real_mass_le (v : ℝ) (Ψ : ℝ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ t, Ψ t ≤ B)
    (hs : ∀ t, 4 < t → Ψ t = 0) :
    (sourceAngularShellMeasure v Ψ).real univ ≤ 4*B := by
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (sourceAngularShellMeasure_mass_le v Ψ hB hb hs)).trans_eq
  exact ENNReal.toReal_ofReal (by positivity)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SphericalEnergy
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Classical
public noncomputable def sphereMoment {d : ℕ} (U : ℝ × Sphere d → ℂ) (r : ℝ) : ℝ :=
  ∫ w, ‖U (r,w)‖^2 ∂sphereMeasure d
theorem sphereMoment_nonneg {d : ℕ} (U : ℝ × Sphere d → ℂ) (r : ℝ) :
    0 ≤ sphereMoment U r := integral_nonneg (fun _ => sq_nonneg _)
theorem sphereMoment_measurable {d : ℕ} (U : ℝ × Sphere d → ℂ)
    (hU : Measurable U) : Measurable (sphereMoment U) :=
  (hU.norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
theorem sphere_norm_square_integrable {d : ℕ} (U : Sphere d → ℂ) (hU : Measurable U)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ w, ‖U w‖ ≤ C) :
    Integrable (fun w => ‖U w‖^2) (sphereMeasure d) := by
  apply Integrable.of_bound (hU.norm.pow_const 2).aestronglyMeasurable (C^2)
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) hC).mpr (hb w)
theorem sphereMoment_le {d : ℕ} (U : ℝ × Sphere d → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z, ‖U z‖ ≤ C) (r : ℝ) :
    sphereMoment U r ≤ C^2 * (sphereMeasure d).real univ := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) hC).mpr (hb (r,w))
public noncomputable def independentAngularEnergy {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    (U V : ℝ × Sphere d → ℂ) : ℝ :=
  (2 : ℝ)^((d : ℝ)*(v-a)) *
    ∫ r, sphereMoment U r * sphereMoment V r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ
theorem independentAngularEnergy_nonneg {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    (U V : ℝ × Sphere d → ℂ) : 0 ≤ independentAngularEnergy a v Ψ U V :=
  mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (integral_nonneg (fun r => mul_nonneg (sphereMoment_nonneg U r) (sphereMoment_nonneg V r)))
theorem sphere_product_square_integral {d : ℕ} (U V : Sphere d → ℂ) :
    (∫ z : Sphere d × Sphere d, ‖U z.1 * V z.2‖^2 ∂(sphereMeasure d).prod (sphereMeasure d)) =
      (∫ w, ‖U w‖^2 ∂sphereMeasure d) * (∫ w, ‖V w‖^2 ∂sphereMeasure d) := by
  simp only [norm_mul, mul_pow]
  exact integral_prod_mul (fun w => ‖U w‖^2) (fun w => ‖V w‖^2)
theorem angular_product_square_integrable {d : ℕ} (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (U V : ℝ × Sphere d → ℂ) (hU : Measurable U) (hV : Measurable V)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbU : ∀ z, ‖U z‖ ≤ C) (hbV : ∀ z, ‖V z‖ ≤ D) :
    Integrable (fun z : ℝ × (Sphere d × Sphere d) =>
      ‖U (z.1,z.2.1) * V (z.1,z.2.2)‖^2)
      ((PlanarFalconer.sourceAngularShellMeasure v Ψ).prod
        ((sphereMeasure d).prod (sphereMeasure d))) := by
  have hmU : Measurable (fun z : ℝ × (Sphere d × Sphere d) => U (z.1,z.2.1)) :=
    hU.comp (measurable_fst.prodMk measurable_snd.fst)
  have hmV : Measurable (fun z : ℝ × (Sphere d × Sphere d) => V (z.1,z.2.2)) :=
    hV.comp (measurable_fst.prodMk measurable_snd.snd)
  apply Integrable.of_bound ((hmU.mul hmV).norm.pow_const 2).aestronglyMeasurable ((C*D)^2)
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC hD)).mpr
  change ‖U (z.1,z.2.1) * V (z.1,z.2.2)‖ ≤ C * D
  rw [norm_mul]
  exact mul_le_mul (hbU _) (hbV _) (norm_nonneg _) hC
theorem independentAngularEnergy_product_integral {d : ℕ} (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (U V : ℝ × Sphere d → ℂ) (hU : Measurable U) (hV : Measurable V)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbU : ∀ z, ‖U z‖ ≤ C) (hbV : ∀ z, ‖V z‖ ≤ D) :
    independentAngularEnergy a v Ψ U V = (2 : ℝ)^((d : ℝ)*(v-a)) *
      ∫ z : ℝ × (Sphere d × Sphere d), ‖U (z.1,z.2.1) * V (z.1,z.2.2)‖^2
        ∂(PlanarFalconer.sourceAngularShellMeasure v Ψ).prod
          ((sphereMeasure d).prod (sphereMeasure d)) := by
  have hi := angular_product_square_integrable v Ψ U V hU hV hC hD hbU hbV
  rw [independentAngularEnergy, integral_prod _ hi]
  congr 1
  apply integral_congr_ae
  filter_upwards with r
  exact (sphere_product_square_integral (fun w => U (r,w)) (fun w => V (r,w))).symm
theorem independentAngularEnergy_graph_schur {d : ℕ} {ι κ : Type*}
    (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (S : Finset ι) (K : Finset κ) (G : κ → ι → ι → Prop)
    (U V : ι → ℝ × Sphere d → ℂ)
    (hU : ∀ i ∈ S, Measurable (U i)) (hV : ∀ i ∈ S, Measurable (V i))
    (C D : ι → ℝ) (hC : ∀ i ∈ S, 0 ≤ C i) (hD : ∀ i ∈ S, 0 ≤ D i)
    (hbU : ∀ i ∈ S, ∀ z, ‖U i z‖ ≤ C i) (hbV : ∀ i ∈ S, ∀ z, ‖V i z‖ ≤ D i)
    (weight : κ → ℝ × (Sphere d × Sphere d) → ℝ) (degree : ℝ)
    (hweight : ∀ z k, k ∈ K → 0 ≤ weight k z)
    (hpartition : ∀ z, ∑ k ∈ K, weight k z = 1)
    (hrow : ∀ k ∈ K, ∀ i ∈ S, ((S.filter (G k i)).card : ℝ) ≤ degree)
    (hcol : ∀ k ∈ K, ∀ j ∈ S, ((S.filter (fun i => G k i j)).card : ℝ) ≤ degree) :
    (2 : ℝ)^((d : ℝ)*(v-a)) *
      ‖∫ z : ℝ × (Sphere d × Sphere d), ∑ k ∈ K, weight k z •
        (∑ i ∈ S, ∑ j ∈ S, if G k i j then
          (U i (z.1,z.2.1) * V i (z.1,z.2.2)) *
            star (U j (z.1,z.2.1) * V j (z.1,z.2.2)) else 0)
        ∂(PlanarFalconer.sourceAngularShellMeasure v Ψ).prod
          ((sphereMeasure d).prod (sphereMeasure d))‖ ≤
      degree * ∑ i ∈ S, independentAngularEnergy a v Ψ (U i) (V i) := by
  classical
  let μ := (PlanarFalconer.sourceAngularShellMeasure v Ψ).prod
    ((sphereMeasure d).prod (sphereMeasure d))
  let F := fun i (z : ℝ × (Sphere d × Sphere d)) =>
    U i (z.1,z.2.1) * V i (z.1,z.2.2)
  have hF (i : ι) (hi : i ∈ S) : Integrable (fun z => ‖F i z‖^2) μ :=
    angular_product_square_integrable v Ψ (U i) (V i) (hU i hi) (hV i hi)
      (hC i hi) (hD i hi) (hbU i hi) (hbV i hi)
  have hb := integral_partition_graph_schur μ S K G F weight degree hF
    hweight hpartition hrow hcol
  have he (i : ι) (hi : i ∈ S) : independentAngularEnergy a v Ψ (U i) (V i) =
      (2 : ℝ)^((d : ℝ)*(v-a)) * ∫ z, ‖F i z‖^2 ∂μ :=
    independentAngularEnergy_product_integral a v Ψ (U i) (V i) (hU i hi) (hV i hi)
      (hC i hi) (hD i hi) (hbU i hi) (hbV i hi)
  calc
    _ ≤ (2 : ℝ)^((d : ℝ)*(v-a)) * (degree * ∑ i ∈ S, ∫ z, ‖F i z‖^2 ∂μ) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = degree * ∑ i ∈ S, independentAngularEnergy a v Ψ (U i) (V i) := by
      have hs : (∑ i ∈ S, independentAngularEnergy a v Ψ (U i) (V i)) =
          (2 : ℝ)^((d : ℝ)*(v-a)) * ∑ i ∈ S, ∫ z, ‖F i z‖^2 ∂μ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl he
      rw [hs]
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.RegularizedPotential
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
theorem regularized_potential_dyadic (μ : Measure X)
    (x : X) {s : ℝ} (hs : 0 ≤ s) (g k : ℕ) :
    (∫⁻ y in ball x (1/(2:ℝ)^g),
      ENNReal.ofReal ((1/(dist x y+1/(2:ℝ)^(g+k)))^s) ∂μ) ≤
    ENNReal.ofReal (((2:ℝ)^g)^s)*μ (ball x (1/(2:ℝ)^g))+
      ∑ j ∈ Finset.range k, ENNReal.ofReal (((2:ℝ)^(g+j+1))^s)*
        μ (ball x (1/(2:ℝ)^(g+j))) := by
  let B := ball x (1/(2:ℝ)^g)
  let f : X → ℝ≥0∞ := fun y =>
    ENNReal.ofReal ((1/(dist x y+1/(2:ℝ)^(g+k)))^s)
  let F : X → ℝ≥0∞ := fun y =>
    B.indicator (fun _ => ENNReal.ofReal (((2:ℝ)^g)^s)) y+
      ∑ j ∈ Finset.range k,
        (ball x (1/(2:ℝ)^(g+j))).indicator
          (fun _ => ENNReal.ofReal (((2:ℝ)^(g+j+1))^s)) y
  have hpoint : B.indicator f ≤ F := by
    intro y
    change B.indicator f y ≤ B.indicator (fun _ => ENNReal.ofReal (((2:ℝ)^g)^s)) y+
      ∑ j ∈ Finset.range k, (ball x (1/(2:ℝ)^(g+j))).indicator
        (fun _ => ENNReal.ofReal (((2:ℝ)^(g+j+1))^s)) y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy,show B.indicator (fun _ => ENNReal.ofReal (((2:ℝ)^g)^s)) y =
        ENNReal.ofReal (((2:ℝ)^g)^s) from indicator_of_mem hy _]
      have hi := inverse_power_dyadic (s := s)
        (by positivity : 0 < dist x y+1/(2:ℝ)^(g+k)) hs g k
        (by linarith [dist_nonneg (x := x) (y := y)])
      have hh := ENNReal.ofReal_le_ofReal hi
      rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg (fun j _ => by split_ifs <;> positivity)),
        ENNReal.ofReal_sum_of_nonneg (fun j _ => by split_ifs <;> positivity)] at hh
      apply hh.trans
      apply add_le_add le_rfl
      apply Finset.sum_le_sum
      intro j hj
      by_cases hdist : dist x y+1/(2:ℝ)^(g+k) < 1/(2:ℝ)^(g+j)
      · rw [if_pos hdist]
        have hyj : y ∈ ball x (1/(2:ℝ)^(g+j)) := by
          rw [mem_ball,dist_comm]
          linarith [show (0:ℝ) < 1/(2:ℝ)^(g+k) by positivity]
        rw [indicator_of_mem hyj]
      · rw [if_neg hdist,ENNReal.ofReal_zero]
        exact bot_le
    · rw [indicator_of_notMem hy]
      exact bot_le
  rw [← lintegral_indicator measurableSet_ball]
  apply (lintegral_mono hpoint).trans_eq
  change (∫⁻ y, B.indicator (fun _ => ENNReal.ofReal (((2:ℝ)^g)^s)) y+
      ∑ j ∈ Finset.range k, (ball x (1/(2:ℝ)^(g+j))).indicator
        (fun _ => ENNReal.ofReal (((2:ℝ)^(g+j+1))^s)) y ∂μ) = _
  rw [lintegral_add_left (measurable_const.indicator measurableSet_ball),
    lintegral_indicator_const measurableSet_ball,
    lintegral_finsetSum _ (fun j _ => measurable_const.indicator measurableSet_ball)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact lintegral_indicator_const measurableSet_ball _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PotentialScale
section
namespace OAI
namespace Falconer
theorem dyadic_potential_weight (n : ℕ) (s q : ℝ) :
    (((2:ℝ)^(n+1))^s)*(1/(2:ℝ)^n)^q =
      (2:ℝ)^s*(((2:ℝ)^n)^(s-q)) := by
  rw [pow_succ,Real.mul_rpow (by positivity) (by norm_num : (0:ℝ) ≤ 2),
    one_div,Real.inv_rpow (by positivity),Real.rpow_sub (by positivity)]
  ring
theorem dyadic_potential_start (n : ℕ) (s q : ℝ) :
    (((2:ℝ)^n)^s)*(1/(2:ℝ)^n)^q = (((2:ℝ)^n)^(s-q)) := by
  rw [one_div,Real.inv_rpow (by positivity),Real.rpow_sub (by positivity)]
  ring
theorem dyadic_potential_series (g k : ℕ) {s q : ℝ} (hsq : s < q) :
    (∑ j ∈ Finset.range k, (((2:ℝ)^(g+j))^(s-q))) ≤
      (((2:ℝ)^g)^(s-q))/(1-(2:ℝ)^(s-q)) := by
  let a := (2:ℝ)^(s-q)
  have ha : 0 ≤ a := by positivity
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hsq)
  have hsum : ∑ j ∈ Finset.range k, a^j ≤ (1-a)⁻¹ := by
    rw [← tsum_geometric_of_lt_one ha ha1]
    exact (summable_geometric_of_lt_one ha ha1).sum_le_tsum _ (fun _ _ => pow_nonneg ha _)
  have he (j : ℕ) : (((2:ℝ)^(g+j))^(s-q)) = (((2:ℝ)^g)^(s-q))*a^j := by
    rw [pow_add,Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    dsimp [a]
    rw [← Real.rpow_natCast_mul (by norm_num),← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    ring
  simp_rw [he]
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by rw [div_eq_mul_inv])
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PotentialFrostman
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
theorem regularized_potential_frostman (μ : Measure X) (x : X)
    {K s q : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hsq : s < q) (g k : ℕ)
    (hball : ∀ n : ℕ, n ≤ g+k →
      μ (ball x (1/(2:ℝ)^n)) ≤ ENNReal.ofReal (K*(1/(2:ℝ)^n)^q)) :
    (∫⁻ y in ball x (1/(2:ℝ)^g),
      ENNReal.ofReal ((1/(dist x y+1/(2:ℝ)^(g+k)))^s) ∂μ) ≤
      ENNReal.ofReal (K*(((2:ℝ)^g)^(s-q))*(1+(2:ℝ)^s/(1-(2:ℝ)^(s-q)))) := by
  apply (regularized_potential_dyadic μ x hs g k).trans
  have hstart : ENNReal.ofReal (((2:ℝ)^g)^s)*μ (ball x (1/(2:ℝ)^g)) ≤
      ENNReal.ofReal (K*(((2:ℝ)^g)^(s-q))) := by
    calc
      _ ≤ ENNReal.ofReal (((2:ℝ)^g)^s)*ENNReal.ofReal (K*(1/(2:ℝ)^g)^q) :=
        mul_le_mul_right (hball g (by omega)) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        calc
          _ = K*((((2:ℝ)^g)^s)*(1/(2:ℝ)^g)^q) := by ring
          _ = _ := by rw [dyadic_potential_start]
  have hterm (j : ℕ) (hj : j ∈ Finset.range k) :
      ENNReal.ofReal (((2:ℝ)^(g+j+1))^s)*μ (ball x (1/(2:ℝ)^(g+j))) ≤
      ENNReal.ofReal (K*(2:ℝ)^s*(((2:ℝ)^(g+j))^(s-q))) := by
    calc
      _ ≤ ENNReal.ofReal (((2:ℝ)^(g+j+1))^s)*ENNReal.ofReal (K*(1/(2:ℝ)^(g+j))^q) :=
        mul_le_mul_right (hball (g+j) (by have := Finset.mem_range.mp hj; omega)) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        calc
          _ = K*((((2:ℝ)^(g+j+1))^s)*(1/(2:ℝ)^(g+j))^q) := by ring
          _ = _ := by rw [dyadic_potential_weight]; ring
  calc
    _ ≤ ENNReal.ofReal (K*(((2:ℝ)^g)^(s-q)))+
        ∑ j ∈ Finset.range k, ENNReal.ofReal (K*(2:ℝ)^s*(((2:ℝ)^(g+j))^(s-q))) :=
      add_le_add hstart (Finset.sum_le_sum hterm)
    _ = ENNReal.ofReal (K*(((2:ℝ)^g)^(s-q))+
        K*(2:ℝ)^s*(∑ j ∈ Finset.range k, (((2:ℝ)^(g+j))^(s-q)))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),Finset.mul_sum]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_left (dyadic_potential_series g k hsq)
        (show 0 ≤ K*(2:ℝ)^s by positivity)
      calc
        _ ≤ K*(((2:ℝ)^g)^(s-q))+K*(2:ℝ)^s*
            ((((2:ℝ)^g)^(s-q))/(1-(2:ℝ)^(s-q))) := add_le_add le_rfl hh
        _ = _ := by ring
theorem regularized_potential_global (μ : Measure X) (x : X)
    {K s q : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hsq : s < q) (k : ℕ)
    (hmass : μ univ ≤ 1)
    (hball : ∀ n : ℕ, n ≤ k →
      μ (ball x (1/(2:ℝ)^n)) ≤ ENNReal.ofReal (K*(1/(2:ℝ)^n)^q)) :
    (∫⁻ y, ENNReal.ofReal ((1/(dist x y+1/(2:ℝ)^k))^s) ∂μ) ≤
      ENNReal.ofReal (K*(1+(2:ℝ)^s/(1-(2:ℝ)^(s-q))))+1 := by
  let f : X → ℝ≥0∞ := fun y => ENNReal.ofReal ((1/(dist x y+1/(2:ℝ)^k))^s)
  have hlocal := regularized_potential_frostman μ x hK hs hsq 0 k (by simpa using hball)
  have hout : (∫⁻ y in (ball x 1)ᶜ, f y ∂μ) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ in (ball x 1)ᶜ, (1 : ℝ≥0∞) ∂μ := by
        apply setLIntegral_mono' measurableSet_ball.compl
        intro y hy
        apply ENNReal.ofReal_le_one.mpr
        apply Real.rpow_le_one (by positivity) _ hs
        have hd : 1 ≤ dist x y := by simpa [mem_ball,dist_comm] using hy
        exact (div_le_one (by positivity)).mpr (by linarith [show (0:ℝ) < 1/(2:ℝ)^k by positivity])
      _ = μ ((ball x 1)ᶜ) := by simp
      _ ≤ 1 := (measure_mono (subset_univ _)).trans hmass
  rw [← lintegral_add_compl f measurableSet_ball]
  exact add_le_add (by simpa [f] using hlocal) hout
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PotentialPair
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
theorem regularized_pair_potential (μ : Measure X) [SFinite μ]
    {K s q : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hsq : s < q) (g N : ℕ) (hg : g ≤ N)
    (hmass : μ univ ≤ 1)
    (hball : ∀ x : X, ∀ n : ℕ, n ≤ N →
      μ (ball x (1/(2:ℝ)^n)) ≤ ENNReal.ofReal (K*(1/(2:ℝ)^n)^q)) :
    (∫⁻ z in {z : X × X | dist z.1 z.2 < 1/(2:ℝ)^g},
      ENNReal.ofReal ((1/(dist z.1 z.2+1/(2:ℝ)^N))^s) ∂μ.prod μ) ≤
      ENNReal.ofReal (K*(((2:ℝ)^g)^(s-q))*(1+(2:ℝ)^s/(1-(2:ℝ)^(s-q)))) := by
  let D : Set (X × X) := {z | dist z.1 z.2 < 1/(2:ℝ)^g}
  let f : X × X → ℝ≥0∞ := fun z => ENNReal.ofReal ((1/(dist z.1 z.2+1/(2:ℝ)^N))^s)
  let B := ENNReal.ofReal (K*(((2:ℝ)^g)^(s-q))*(1+(2:ℝ)^s/(1-(2:ℝ)^(s-q))))
  have hD : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  have hp (x : X) : (∫⁻ y in ball x (1/(2:ℝ)^g), f (x,y) ∂μ) ≤ B := by
    have hh := regularized_potential_frostman μ x hK hs hsq g (N-g) (by
      intro n hn
      exact hball x n (by omega))
    simpa only [Nat.add_sub_of_le hg,f,B] using hh
  rw [← lintegral_indicator hD,
    lintegral_prod _ (((by fun_prop : Measurable f).indicator hD).aemeasurable)]
  calc
    _ = ∫⁻ x, ∫⁻ y in ball x (1/(2:ℝ)^g), f (x,y) ∂μ ∂μ := by
      apply lintegral_congr
      intro x
      rw [← lintegral_indicator measurableSet_ball]
      apply lintegral_congr
      intro y
      by_cases hy : dist x y < 1/(2:ℝ)^g
      · have hb : y ∈ ball x (1/(2:ℝ)^g) := by simpa only [mem_ball,dist_comm] using hy
        rw [indicator_of_mem (show (x,y) ∈ D from hy),indicator_of_mem hb]
      · have hb : y ∉ ball x (1/(2:ℝ)^g) := by simpa only [mem_ball,dist_comm] using hy
        rw [indicator_of_notMem (show (x,y) ∉ D from hy),indicator_of_notMem hb]
    _ ≤ ∫⁻ _ : X, B ∂μ := lintegral_mono hp
    _ = B*μ univ := lintegral_const _
    _ ≤ B*1 := mul_le_mul_right hmass B
    _ = _ := mul_one _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularTubes
section
namespace OAI
namespace Falconer
open MeasureTheory Set Metric
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem perpendicularPart_smul (w v : E) (a : ℝ) :
    perpendicularPart w (a • v) = a • perpendicularPart w v := by
  simp only [perpendicularPart,inner_smul_right,smul_sub,smul_smul]
theorem norm_perpendicularPart_sq {w : E} (hw : ‖w‖ = 1) (v : E) :
    ‖perpendicularPart w v‖^2 = ‖v‖^2-(inner ℝ w v)^2 := by
  have h := norm_sub_sq_real v (inner ℝ w v • w)
  rw [real_inner_smul_right,real_inner_comm v w,norm_smul,hw,
    mul_one,Real.norm_eq_abs,sq_abs] at h
  dsimp only [perpendicularPart]
  rw [real_inner_comm v w]
  nlinarith
theorem unit_close_of_perpendicular {w u : E} (hw : ‖w‖ = 1) (hu : ‖u‖ = 1)
    (hinner : 0 ≤ inner ℝ w u) :
    ‖w-u‖ ≤ 2*‖perpendicularPart w u‖ := by
  have hsq := norm_sub_sq_real w u
  have hp := norm_perpendicularPart_sq hw u
  have ha : inner ℝ w u ≤ 1 := by
    have h := (le_abs_self (inner ℝ w u)).trans (abs_real_inner_le_norm w u)
    simpa only [hw,hu,mul_one] using h
  rw [hw,hu] at hsq
  rw [hu] at hp
  have hprod := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 4*inner ℝ w u+2 by linarith)
  nlinarith [norm_nonneg (w-u),norm_nonneg (perpendicularPart w u)]
theorem perpendicular_direction_two_caps {w v : E} (hw : ‖w‖ = 1)
    (hv : v ≠ 0) {W : ℝ} (htube : ‖perpendicularPart w v‖ ≤ W) :
    ‖w-‖v‖⁻¹ • v‖ ≤ 2*W/‖v‖ ∨ ‖w-(-‖v‖⁻¹ • v)‖ ≤ 2*W/‖v‖ := by
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvp),inv_mul_cancel₀ hvp.ne']
  have hpu : ‖perpendicularPart w u‖ ≤ W/‖v‖ := by
    dsimp [u]
    rw [perpendicularPart_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvp)]
    simpa only [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left htube (inv_nonneg.mpr hvp.le)
  have hscale : 2*‖perpendicularPart w u‖ ≤ 2*W/‖v‖ := by
    calc
      _ ≤ 2*(W/‖v‖) := mul_le_mul_of_nonneg_left hpu (by norm_num)
      _ = _ := by ring
  rcases le_total 0 (inner ℝ w u) with hi | hi
  · exact Or.inl ((unit_close_of_perpendicular hw hu hi).trans hscale)
  · have hneg : perpendicularPart w (-u) = -perpendicularPart w u := by
      simp only [perpendicularPart,inner_neg_right,neg_smul]
      abel
    have hh := unit_close_of_perpendicular hw (by simpa only [norm_neg] using hu)
      (show 0 ≤ inner ℝ w (-u) by rw [inner_neg_right]; linarith)
    rw [hneg,norm_neg] at hh
    right
    simpa only [u,neg_smul] using hh.trans hscale
theorem perpendicular_direction_measure {d : ℕ} (ν : Measure (Sphere d))
    {v : Space d} (hv : v ≠ 0) {W L s : ℝ} (hW : 0 < W)
    (hball : ∀ x : Space d, ν {w : Sphere d | dist (w:Space d) x < 3*W/‖v‖} ≤
      ENNReal.ofReal (L*(3*W/‖v‖)^s)) :
    ν {w : Sphere d | ‖perpendicularPart (w:Space d) v‖ ≤ W} ≤
      2*ENNReal.ofReal (L*(3*W/‖v‖)^s) := by
  let u := ‖v‖⁻¹ • v
  have hsmall : 2*W/‖v‖ < 3*W/‖v‖ := by
    apply (div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hv)).mpr
    linarith
  have hsub : {w : Sphere d | ‖perpendicularPart (w:Space d) v‖ ≤ W} ⊆
      {w : Sphere d | dist (w:Space d) u < 3*W/‖v‖} ∪
      {w : Sphere d | dist (w:Space d) (-u) < 3*W/‖v‖} := by
    intro w hw
    rcases perpendicular_direction_two_caps (sphere_norm w) hv hw with h | h
    · exact Or.inl (by simpa only [Set.mem_ofPred_eq,dist_eq_norm,u] using h.trans_lt hsmall)
    · exact Or.inr (by simpa only [Set.mem_ofPred_eq,dist_eq_norm,u,neg_smul] using h.trans_lt hsmall)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (hball u) (hball (-u))).trans_eq (by ring)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianBand
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def gaussianBandConstant : ℝ := 2*(Real.sqrt (2*Real.pi))⁻¹
theorem gaussianBandConstant_pos : 0 < gaussianBandConstant := by
  unfold gaussianBandConstant
  positivity
theorem standard_gaussian_density_bound :
    gaussianReal 0 1 ≤ ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) • (volume : Measure ℝ) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num)]
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards with x
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  have he : Real.exp (-x^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (mul_one _)
theorem standard_gaussian_band {r : ℝ} (_hr : 0 ≤ r) :
    gaussianReal 0 1 (Icc (-r) r) ≤ ENNReal.ofReal (gaussianBandConstant*r) := by
  calc
    _ ≤ (ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹) • (volume : Measure ℝ)) (Icc (-r) r) :=
      standard_gaussian_density_bound _
    _ = _ := by
      rw [Measure.smul_apply,smul_eq_mul,Real.volume_Icc,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold gaussianBandConstant
      ring
theorem gaussian_unit_inner_law {w : Space d} (hw : ‖w‖ = 1) :
    (stdGaussian (Space d)).map (innerSL ℝ w) = gaussianReal 0 1 := by
  rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian,
    innerSL_apply_norm,hw]
  norm_num
theorem gaussian_unit_inner_band {w : Space d} (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    stdGaussian (Space d) {x | |inner ℝ w x| ≤ r} ≤ ENNReal.ofReal (gaussianBandConstant*r) := by
  have he : {x : Space d | |inner ℝ w x| ≤ r} = (innerSL ℝ w) ⁻¹' Icc (-r) r := by
    ext x
    simp only [mem_ofPred_eq,mem_preimage,mem_Icc,innerSL_apply_apply,abs_le]
  rw [he,← Measure.map_apply (innerSL ℝ w).continuous.measurable measurableSet_Icc,
    gaussian_unit_inner_law hw]
  exact standard_gaussian_band hr
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianOrthogonal
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d : ℕ}
theorem gaussian_orthogonal_inner_independent (u v : Space d) (huv : inner ℝ u v = 0) :
    IndepFun (fun x : Space d => inner ℝ u x) (fun x : Space d => inner ℝ v x)
      (stdGaussian (Space d)) := by
  have hpair : HasGaussianLaw (fun x : Space d => (inner ℝ u x,inner ℝ v x))
      (stdGaussian (Space d)) :=
    IsGaussian.hasGaussianLaw_id.map_fun ((innerSL ℝ u).prod (innerSL ℝ v))
  apply hpair.indepFun_of_covariance_eq_zero
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,covarianceBilin_stdGaussian,
    innerSL_apply_apply,huv]
theorem gaussian_orthogonal_pair_band {u v : Space d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    stdGaussian (Space d) {x | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ s} ≤
      ENNReal.ofReal (gaussianBandConstant^2*r*s) := by
  have hi := gaussian_orthogonal_inner_independent u v huv
  have he := hi.measure_inter_preimage_eq_mul (Icc (-r) r) (Icc (-s) s)
    measurableSet_Icc measurableSet_Icc
  have hsets (w : Space d) (t : ℝ) :
      (fun x : Space d => inner ℝ w x) ⁻¹' Icc (-t) t = {x | |inner ℝ w x| ≤ t} := by
    ext x
    simp only [mem_preimage,mem_Icc,mem_ofPred_eq,abs_le]
  rw [hsets,hsets] at he
  change stdGaussian (Space d) ({x | |inner ℝ u x| ≤ r} ∩ {x | |inner ℝ v x| ≤ s}) ≤ _
  rw [he]
  calc
    _ ≤ ENNReal.ofReal (gaussianBandConstant*r)*ENNReal.ofReal (gaussianBandConstant*s) :=
      mul_le_mul' (gaussian_unit_inner_band hu hr) (gaussian_unit_inner_band hv hs)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg gaussianBandConstant_pos.le hr)]
      congr 1
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPairGeometry
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem perpendicular_normalize_orthogonal {u v : Space d} (hu : ‖u‖ = 1) :
    inner ℝ u (normalize (perpendicularPart u v)) = 0 := by
  simp [NormedSpace.normalize,perpendicularPart,inner_sub_right,inner_smul_right,
    hu]
theorem two_band_perpendicular_coordinate {u v x : Space d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r : ℝ} (_hr : 0 ≤ r)
    (hux : |inner ℝ u x| ≤ r) (hvx : |inner ℝ v x| ≤ r)
    (hne : perpendicularPart u v ≠ 0) :
    |inner ℝ (normalize (perpendicularPart u v)) x| ≤ 2*r/‖perpendicularPart u v‖ := by
  have huv : |inner ℝ u v| ≤ 1 := by
    simpa only [hu,hv,mul_one] using abs_real_inner_le_norm u v
  have hinner : |inner ℝ (perpendicularPart u v) x| ≤ 2*r := by
    rw [perpendicularPart,inner_sub_left,real_inner_smul_left]
    calc
      _ ≤ |inner ℝ v x|+|inner ℝ u v*inner ℝ u x| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (inner ℝ v x) (inner ℝ u v*inner ℝ u x)
      _ ≤ r+1*r := add_le_add hvx (by rw [abs_mul]; exact mul_le_mul huv hux (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  rw [NormedSpace.normalize,real_inner_smul_left,abs_mul,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne))]
  simpa only [div_eq_mul_inv,mul_comm] using
    mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr (norm_nonneg (perpendicularPart u v)))
theorem gaussian_two_band_nondegenerate {u v : Space d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 ≤ r)
    (hne : perpendicularPart u v ≠ 0) :
    stdGaussian (Space d) {x | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ r} ≤
      ENNReal.ofReal (2*gaussianBandConstant^2*r^2/‖perpendicularPart u v‖) := by
  have hsub : {x : Space d | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ r} ⊆
      {x : Space d | |inner ℝ u x| ≤ r ∧
        |inner ℝ (normalize (perpendicularPart u v)) x| ≤ 2*r/‖perpendicularPart u v‖} := by
    rintro x ⟨hx,hx'⟩
    exact ⟨hx,two_band_perpendicular_coordinate hu hv hr hx hx' hne⟩
  apply (measure_mono hsub).trans
  have h := gaussian_orthogonal_pair_band hu (norm_normalize hne)
    (perpendicular_normalize_orthogonal hu) hr (by positivity : 0 ≤ 2*r/‖perpendicularPart u v‖)
  convert h using 1
  congr 1
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPairBand
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def gaussianPairBandConstant : ℝ :=
  2*gaussianBandConstant+4*gaussianBandConstant^2
theorem gaussianPairBandConstant_pos : 0 < gaussianPairBandConstant := by
  unfold gaussianPairBandConstant
  have := gaussianBandConstant_pos
  positivity
theorem gaussian_two_band {u v : Space d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    stdGaussian (Space d) {x | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ r} ≤
      ENNReal.ofReal (gaussianPairBandConstant*r^2/(‖perpendicularPart u v‖+r)) := by
  let C := gaussianBandConstant
  let q := ‖perpendicularPart u v‖
  have hC : 0 < C := gaussianBandConstant_pos
  have hq₀ : 0 ≤ q := norm_nonneg _
  have hden : 0 < q+r := by positivity
  have hsub : {x : Space d | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ r} ⊆
      {x : Space d | |inner ℝ u x| ≤ r} := fun _ hx => hx.1
  by_cases hqr : q ≤ r
  · apply ((measure_mono hsub).trans (gaussian_unit_inner_band hu hr.le)).trans
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hden).mpr
    calc
      C*r*(q+r) ≤ C*r*(2*r) := by gcongr; linarith
      _ = (2*C)*r^2 := by ring
      _ ≤ gaussianPairBandConstant*r^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        dsimp [gaussianPairBandConstant,C]
        nlinarith [sq_nonneg gaussianBandConstant]
  · have hqp : 0 < q := hr.trans (lt_of_not_ge hqr)
    have hne : perpendicularPart u v ≠ 0 := norm_pos_iff.mp hqp
    apply (gaussian_two_band_nondegenerate hu hv hr.le hne).trans
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_iff₀ hqp hden).mpr
    calc
      (2*C^2*r^2)*(q+r) ≤ (2*C^2*r^2)*(2*q) := by gcongr; linarith
      _ = (4*C^2)*r^2*q := by ring
      _ ≤ gaussianPairBandConstant*r^2*q := by
        gcongr
        dsimp [gaussianPairBandConstant,C]
        linarith [gaussianBandConstant_pos]
theorem gaussian_two_band_projective_chart {u v : Space d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : 0 ≤ inner ℝ u v)
    {r : ℝ} (hr : 0 < r) :
    stdGaussian (Space d) {x | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ r} ≤
      ENNReal.ofReal (2*gaussianPairBandConstant*r^2/(dist u v+r)) := by
  apply (gaussian_two_band hu hv hr).trans
  apply ENNReal.ofReal_le_ofReal
  have hh := unit_close_of_perpendicular hu hv huv
  have hp : 0 < dist u v+r := by positivity
  have hq : 0 < ‖perpendicularPart u v‖+r := by positivity
  apply (div_le_div_iff₀ hq hp).mpr
  have hc : 0 ≤ gaussianPairBandConstant*r^2 :=
    mul_nonneg gaussianPairBandConstant_pos.le (sq_nonneg _)
  calc
    _ ≤ (gaussianPairBandConstant*r^2)*(2*(‖perpendicularPart u v‖+r)) := by
      apply mul_le_mul_of_nonneg_left _ hc
      rw [dist_eq_norm]
      linarith
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianRows
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianRows (d h : ℕ) : Measure (Fin h → Space d) :=
  Measure.pi (fun _ => stdGaussian (Space d))
public instance gaussianRows_probability : IsProbabilityMeasure (gaussianRows d h) := by
  unfold gaussianRows
  infer_instance
theorem gaussianRows_one_band {w : Space d} (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    gaussianRows d h {A | ∀ i, |inner ℝ w (A i)| ≤ r} ≤
      ENNReal.ofReal ((gaussianBandConstant*r)^h) := by
  have he : {A : Fin h → Space d | ∀ i, |inner ℝ w (A i)| ≤ r} =
      Set.pi univ (fun _ => {x : Space d | |inner ℝ w x| ≤ r}) := by ext A; simp
  rw [gaussianRows,he,Measure.pi_pi]
  calc
    _ ≤ ∏ _ : Fin h, ENNReal.ofReal (gaussianBandConstant*r) :=
      Finset.prod_le_prod' (fun _ _ => gaussian_unit_inner_band hw hr)
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        ← ENNReal.ofReal_pow (mul_nonneg gaussianBandConstant_pos.le hr)]
theorem gaussianRows_pair_band_chart {u v : Space d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : 0 ≤ inner ℝ u v)
    {r : ℝ} (hr : 0 < r) :
    gaussianRows d h {A | ∀ i, |inner ℝ u (A i)| ≤ r ∧ |inner ℝ v (A i)| ≤ r} ≤
      ENNReal.ofReal ((2*gaussianPairBandConstant*r^2/(dist u v+r))^h) := by
  have he : {A : Fin h → Space d | ∀ i, |inner ℝ u (A i)| ≤ r ∧ |inner ℝ v (A i)| ≤ r} =
      Set.pi univ (fun _ => {x : Space d | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ r}) := by
    ext A
    simp
  rw [gaussianRows,he,Measure.pi_pi]
  calc
    _ ≤ ∏ _ : Fin h, ENNReal.ofReal (2*gaussianPairBandConstant*r^2/(dist u v+r)) :=
      Finset.prod_le_prod' (fun _ _ => gaussian_two_band_projective_chart hu hv huv hr)
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← ENNReal.ofReal_pow]
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) gaussianPairBandConstant_pos.le)
        (sq_nonneg _)) (by positivity)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianSliceMoment
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianDirectionBand (A : Fin h → Space d) (r : ℝ) : Set (Sphere d) :=
  {w | ∀ i, |inner ℝ (w:Space d) (A i)| ≤ r}
theorem gaussianDirectionBand_measurable (A : Fin h → Space d) (r : ℝ) :
    MeasurableSet (gaussianDirectionBand A r) := by
  simp only [gaussianDirectionBand,ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le (by fun_prop) measurable_const
theorem gaussian_direction_band_second_moment (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (r : ℝ) :
    (∫⁻ A : Fin h → Space d, (ν (gaussianDirectionBand A r))^2 ∂gaussianRows d h) =
      ∫⁻ z : Sphere d × Sphere d,
        gaussianRows d h {A | ∀ i,
          |inner ℝ (z.1:Space d) (A i)| ≤ r ∧ |inner ℝ (z.2:Space d) (A i)| ≤ r} ∂ν.prod ν := by
  let S : Set ((Fin h → Space d) × (Sphere d × Sphere d)) := {p | ∀ i,
    |inner ℝ (p.2.1:Space d) (p.1 i)| ≤ r ∧ |inner ℝ (p.2.2:Space d) (p.1 i)| ≤ r}
  have hS : MeasurableSet S := by
    simp only [S,ofPred_forall,ofPred_and]
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hsection (A : Fin h → Space d) : Prod.mk A ⁻¹' S =
      (gaussianDirectionBand A r) ×ˢ (gaussianDirectionBand A r) := by
    ext z
    simp only [S,gaussianDirectionBand,mem_preimage,mem_ofPred_eq,mem_prod]
    exact forall_and
  calc
    _ = ∫⁻ A : Fin h → Space d, (ν.prod ν) (Prod.mk A ⁻¹' S) ∂gaussianRows d h := by
      apply lintegral_congr
      intro A
      rw [hsection,Measure.prod_prod,pow_two]
    _ = ((gaussianRows d h).prod (ν.prod ν)) S := (Measure.prod_apply hS).symm
    _ = _ := Measure.prod_apply_symm hS
theorem gaussian_direction_band_second_moment_bound (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r)
    (hchart : ∀ᵐ z : Sphere d × Sphere d ∂ν.prod ν, 0 ≤ inner ℝ (z.1:Space d) (z.2:Space d)) :
    (∫⁻ A : Fin h → Space d, (ν (gaussianDirectionBand A r))^2 ∂gaussianRows d h) ≤
      ∫⁻ z : Sphere d × Sphere d,
        ENNReal.ofReal ((2*gaussianPairBandConstant*r^2/(dist z.1 z.2+r))^h) ∂ν.prod ν := by
  rw [gaussian_direction_band_second_moment]
  apply lintegral_mono_ae
  filter_upwards [hchart] with z hz
  simpa only [Subtype.dist_eq] using gaussianRows_pair_band_chart (h := h)
    (sphere_norm z.1) (sphere_norm z.2) hz hr
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianSliceBound
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_pair_kernel_factor (h : ℕ) (r a : ℝ) :
    (2*gaussianPairBandConstant*r^2/(a+r))^h =
      (2*gaussianPairBandConstant*r^2)^h*(1/(a+r))^(h:ℝ) := by
  rw [Real.rpow_natCast,div_pow,one_div,inv_pow,div_eq_mul_inv]
theorem gaussian_direction_second_moment_frostman
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {K q : ℝ} (hK : 0 ≤ K) (hq : (h:ℝ) < q) (k : ℕ)
    (hmass : ν univ ≤ 1)
    (hball : ∀ w : Sphere d, ∀ n : ℕ, n ≤ k →
      ν (ball w (1/(2:ℝ)^n)) ≤ ENNReal.ofReal (K*(1/(2:ℝ)^n)^q))
    (hchart : ∀ᵐ z : Sphere d × Sphere d ∂ν.prod ν,
      0 ≤ inner ℝ (z.1:Space d) (z.2:Space d)) :
    (∫⁻ A : Fin h → Space d,
      (ν (gaussianDirectionBand A (1/(2:ℝ)^k)))^2 ∂gaussianRows d h) ≤
      ENNReal.ofReal ((2*gaussianPairBandConstant*(1/(2:ℝ)^k)^2)^h)*
        (ENNReal.ofReal (K*(1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q))))+1) := by
  let r : ℝ := 1/(2:ℝ)^k
  let C : ℝ≥0∞ := ENNReal.ofReal ((2*gaussianPairBandConstant*r^2)^h)
  let B : ℝ≥0∞ := ENNReal.ofReal (K*(1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q))))+1
  have hp (w : Sphere d) :
      (∫⁻ v, ENNReal.ofReal ((1/(dist w v+r))^(h:ℝ)) ∂ν) ≤ B :=
    regularized_potential_global ν w hK (Nat.cast_nonneg _) hq k hmass (hball w)
  apply (gaussian_direction_band_second_moment_bound ν (by positivity) hchart).trans
  calc
    _ = C * ∫⁻ z : Sphere d × Sphere d,
        ENNReal.ofReal ((1/(dist z.1 z.2+r))^(h:ℝ)) ∂ν.prod ν := by
      change (∫⁻ z : Sphere d × Sphere d,
        ENNReal.ofReal ((2*gaussianPairBandConstant*r^2/(dist z.1 z.2+r))^h) ∂ν.prod ν) = _
      rw [← lintegral_const_mul' C _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro z
      rw [gaussian_pair_kernel_factor,ENNReal.ofReal_mul
        (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          gaussianPairBandConstant_pos.le) (sq_nonneg r)) h)]
    _ = C * ∫⁻ w, ∫⁻ v, ENNReal.ofReal ((1/(dist w v+r))^(h:ℝ)) ∂ν ∂ν := by
      rw [lintegral_prod _ (by fun_prop)]
    _ ≤ C * ∫⁻ _ : Sphere d, B ∂ν := mul_le_mul_right (lintegral_mono hp) C
    _ = C*(B*ν univ) := by rw [lintegral_const]
    _ ≤ C*(B*1) := by gcongr
    _ = _ := by simp [C,B,r]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianBandLower
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianBandLowerConstant : ℝ :=
  2*(Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(1/2:ℝ))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianSliceMean
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianDirectionMass (ν : Measure (Sphere d))
    (r : ℝ) (A : Fin h → Space d) : ℝ≥0∞ :=
  ENNReal.ofReal (r^(-(h:ℝ)))*ν (gaussianDirectionBand A r)
theorem gaussian_band_normalization {r C : ℝ} (hr : 0 < r) (_hC : 0 ≤ C) :
    ENNReal.ofReal (r^(-(h:ℝ)))*ENNReal.ofReal ((C*r)^h) = ENNReal.ofReal (C^h) := by
  rw [← ENNReal.ofReal_mul (by positivity),Real.rpow_neg hr.le,Real.rpow_natCast,mul_pow]
  congr 1
  field_simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianSliceMass
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussianDirectionMass_measurable (ν : Measure (Sphere d)) [SFinite ν] (r : ℝ) :
    Measurable (gaussianDirectionMass (h := h) ν r) := by
  apply Measurable.const_mul
  let S : Set ((Fin h → Space d) × Sphere d) :=
    {p | ∀ i, |inner ℝ (p.2:Space d) (p.1 i)| ≤ r}
  have hS : MeasurableSet S := by
    simp only [S,ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  exact measurable_measure_prodMk_left hS
theorem gaussian_squared_band_normalization {r C : ℝ} (hr : 0 < r) (_hC : 0 ≤ C) :
    (ENNReal.ofReal (r^(-(h:ℝ))))^2*ENNReal.ofReal ((C*r^2)^h) =
      ENNReal.ofReal (C^h) := by
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    Real.rpow_neg hr.le,Real.rpow_natCast,mul_pow]
  congr 1
  have he : (r^2)^h = (r^h)^2 := by
    simp only [← pow_mul]
    congr 1
    omega
  rw [he]
  field_simp
theorem gaussian_direction_mass_second_moment
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {K q : ℝ} (hK : 0 ≤ K) (hq : (h:ℝ) < q) (k : ℕ)
    (hmass : ν univ ≤ 1)
    (hball : ∀ w : Sphere d, ∀ n : ℕ, n ≤ k →
      ν (ball w (1/(2:ℝ)^n)) ≤ ENNReal.ofReal (K*(1/(2:ℝ)^n)^q))
    (hchart : ∀ᵐ z : Sphere d × Sphere d ∂ν.prod ν,
      0 ≤ inner ℝ (z.1:Space d) (z.2:Space d)) :
    (∫⁻ A : Fin h → Space d,
      (gaussianDirectionMass ν (1/(2:ℝ)^k) A)^2 ∂gaussianRows d h) ≤
      ENNReal.ofReal ((2*gaussianPairBandConstant)^h)*
        (ENNReal.ofReal (K*(1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q))))+1) := by
  simp only [gaussianDirectionMass,mul_pow]
  rw [lintegral_const_mul' _ _ (by
    rw [pow_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  calc
    _ ≤ (ENNReal.ofReal ((1/(2:ℝ)^k)^(-(h:ℝ))))^2*
        (ENNReal.ofReal ((2*gaussianPairBandConstant*(1/(2:ℝ)^k)^2)^h)*
          (ENNReal.ofReal (K*(1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q))))+1)) := by
      exact mul_le_mul_right
        (gaussian_direction_second_moment_frostman ν hK hq k hmass hball hchart) _
    _ = _ := by
      rw [← mul_assoc,gaussian_squared_band_normalization (by positivity)
        (mul_nonneg (by norm_num) gaussianPairBandConstant_pos.le)]
      rw [mul_pow]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianCloseMass
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianDirectionSliceMeasure (ν : Measure (Sphere d))
    (A : Fin h → Space d) (r : ℝ) : Measure (Sphere d) :=
  ENNReal.ofReal (r^(-(h:ℝ))) • ν.restrict (gaussianDirectionBand A r)
public instance gaussianDirectionSliceMeasure_finite (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    (A : Fin h → Space d) (r : ℝ) : IsFiniteMeasure (gaussianDirectionSliceMeasure ν A r) := by
  refine ⟨?_⟩
  change ENNReal.ofReal (r^(-(h:ℝ)))*(ν.restrict (gaussianDirectionBand A r)) univ < ∞
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
public noncomputable def gaussianDirectionCloseMass (ν : Measure (Sphere d))
    (A : Fin h → Space d) (r ρ : ℝ) : ℝ≥0∞ :=
  (ν.prod ν) ({z | dist z.1 z.2 < ρ} ∩
    ((gaussianDirectionBand A r) ×ˢ (gaussianDirectionBand A r)))
theorem gaussianDirectionSlice_close_identity (ν : Measure (Sphere d)) [SFinite ν]
    (A : Fin h → Space d) (r ρ : ℝ) :
    ((gaussianDirectionSliceMeasure ν A r).prod (gaussianDirectionSliceMeasure ν A r))
        {z | dist z.1 z.2 < ρ} =
      (ENNReal.ofReal (r^(-(h:ℝ))))^2*gaussianDirectionCloseMass ν A r ρ := by
  have hD : MeasurableSet {z : Sphere d × Sphere d | dist z.1 z.2 < ρ} :=
    measurableSet_lt (by fun_prop) measurable_const
  simp only [gaussianDirectionSliceMeasure,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.smul_apply,smul_eq_mul,Measure.prod_restrict,Measure.restrict_apply hD,
    gaussianDirectionCloseMass,pow_two,mul_assoc]
theorem gaussian_direction_close_average (ν : Measure (Sphere d)) [SFinite ν] (r ρ : ℝ) :
    (∫⁻ A : Fin h → Space d, gaussianDirectionCloseMass ν A r ρ ∂gaussianRows d h) =
      ∫⁻ z in {z : Sphere d × Sphere d | dist z.1 z.2 < ρ},
        gaussianRows d h {A | ∀ i,
          |inner ℝ (z.1:Space d) (A i)| ≤ r ∧ |inner ℝ (z.2:Space d) (A i)| ≤ r} ∂ν.prod ν := by
  let D : Set (Sphere d × Sphere d) := {z | dist z.1 z.2 < ρ}
  let S : Set ((Fin h → Space d) × (Sphere d × Sphere d)) := {p | ∀ i,
    |inner ℝ (p.2.1:Space d) (p.1 i)| ≤ r ∧ |inner ℝ (p.2.2:Space d) (p.1 i)| ≤ r}
  have hD : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  have hS : MeasurableSet S := by
    simp only [S,ofPred_forall,ofPred_and]
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hsection (A : Fin h → Space d) : Prod.mk A ⁻¹' S =
      (gaussianDirectionBand A r) ×ˢ (gaussianDirectionBand A r) := by
    ext z
    simp only [S,gaussianDirectionBand,mem_preimage,mem_ofPred_eq,mem_prod]
    exact forall_and
  calc
    _ = ∫⁻ A : Fin h → Space d, ((ν.prod ν).restrict D) (Prod.mk A ⁻¹' S) ∂gaussianRows d h := by
      apply lintegral_congr
      intro A
      rw [hsection,Measure.restrict_apply
        ((gaussianDirectionBand_measurable A r).prod (gaussianDirectionBand_measurable A r))]
      simp only [gaussianDirectionCloseMass,D,inter_comm]
    _ = ((gaussianRows d h).prod ((ν.prod ν).restrict D)) S := (Measure.prod_apply hS).symm
    _ = _ := Measure.prod_apply_symm hS
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.QuadraticGaussianPairing
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped FourierTransform SchwartzMap RealInnerProductSpace
public noncomputable def quadraticFourierKernel (a : ℂ) (ξ : ℝ) : ℂ :=
  ((Real.pi:ℂ)/a)^(1/2:ℂ) * Complex.exp (-((2*Real.pi*ξ:ℝ):ℂ)^2/(4*a))
 theorem fourier_quadraticGaussian {a : ℂ} (ha : 0 < a.re) (ξ : ℝ) :
    𝓕 (fun x : ℝ => Complex.exp (-a*(x:ℂ)^2)) ξ = quadraticFourierKernel a ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have he (x : ℝ) : ((-2*Real.pi*x*ξ:ℝ):ℂ)*Complex.I =
      Complex.I * ((-2*Real.pi*ξ:ℝ):ℂ) * (x:ℂ) := by push_cast; ring
  simp_rw [smul_eq_mul,he]
  rw [fourierIntegral_gaussian ha]
  unfold quadraticFourierKernel
  congr 3
  push_cast
  ring
 theorem quadraticGaussian_pairing {a : ℂ} (ha : 0 < a.re) (φ : 𝓢(ℝ,ℂ)) :
    (∫ x : ℝ, Complex.exp (-a*(x:ℂ)^2) * 𝓕 φ x) =
      ∫ ξ : ℝ, quadraticFourierKernel a ξ * φ ξ := by
  have hh := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner (integrable_cexp_neg_mul_sq ha) φ.integrable
  have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    ext; rfl
  rw [hflip] at hh
  have he : (∫ x : ℝ, Complex.exp (-a*(x:ℂ)^2) * 𝓕 φ x) =
      ∫ ξ : ℝ, 𝓕 (fun x : ℝ => Complex.exp (-a*(x:ℂ)^2)) ξ * φ ξ := by
    simpa only [smul_eq_mul] using! hh.symm
  rw [he]
  simp only [fourier_quadraticGaussian ha]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.QuadraticKernelBounds
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
 theorem quadratic_exponential_norm_le_one {a : ℂ} (ha : 0 ≤ a.re) (s : ℝ) :
    ‖Complex.exp (-((s:ℂ)^2)/(4*a))‖ ≤ 1 := by
  have he : -((s:ℂ)^2)/(4*a) = ((-s^2/4:ℝ):ℂ)*a⁻¹ := by
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he,Complex.norm_exp,Complex.re_ofReal_mul]
  apply Real.exp_le_one_iff.mpr
  have hi : 0 ≤ a⁻¹.re := by rw [Complex.inv_re]; exact div_nonneg ha (Complex.normSq_nonneg _)
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg s)) (by norm_num)) hi
 theorem quadraticFourierKernel_norm_bound {a : ℂ} (ha : 0 ≤ a.re)
    {b : ℝ} (hb : 0 < b) (hn : b ≤ ‖a‖) (ξ : ℝ) :
    ‖quadraticFourierKernel a ξ‖ ≤ (Real.pi/b)^(1/2:ℝ) := by
  unfold quadraticFourierKernel
  rw [norm_mul]
  have hpow : ‖((Real.pi:ℂ)/a)^(1/2:ℂ)‖ = (Real.pi/‖a‖)^(1/2:ℝ) := by
    convert Complex.norm_cpow_real ((Real.pi:ℂ)/a) (1/2:ℝ) using 1 <;>
      simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  rw [hpow]
  calc
    _ ≤ (Real.pi/‖a‖)^(1/2:ℝ)*1 := mul_le_mul_of_nonneg_left
      (quadratic_exponential_norm_le_one ha _) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left Real.pi_pos.le hb hn) (by norm_num)
 theorem quadraticFourierKernel_damped_bound {b : ℝ} (hb : 0 < b) {ε : ℝ}
    (hε : 0 ≤ ε) (ξ : ℝ) :
    ‖quadraticFourierKernel ((ε:ℂ)+(b:ℂ)*Complex.I) ξ‖ ≤ (Real.pi/b)^(1/2:ℝ) := by
  apply quadraticFourierKernel_norm_bound (by simpa using hε) hb
  have hh := Complex.abs_im_le_norm ((ε:ℂ)+(b:ℂ)*Complex.I)
  simpa [abs_of_pos hb] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.QuadraticDampingLimit
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped FourierTransform SchwartzMap Topology
 theorem quadraticFourierKernel_continuous_damping {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    ContinuousAt (fun ε : ℝ => quadraticFourierKernel ((ε:ℂ)+(b:ℂ)*Complex.I) ξ) 0 := by
  have hn : (b:ℂ)*Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne') Complex.I_ne_zero
  unfold quadraticFourierKernel
  apply ContinuousAt.mul
  · have ht : ContinuousAt (fun ε : ℝ => (Real.pi:ℂ)/((ε:ℂ)+(b:ℂ)*Complex.I)) 0 :=
      continuousAt_const.div (by fun_prop) (by simpa using hn)
    have hp : ContinuousAt (fun z : ℂ => z^(1/2:ℂ))
        ((Real.pi:ℂ)/((0:ℂ)+(b:ℂ)*Complex.I)) :=
      Complex.continuousAt_cpow_const_of_re_pos
        (Or.inl (show 0 ≤ ((Real.pi:ℂ)/((0:ℂ)+(b:ℂ)*Complex.I)).re by simp [Complex.div_re]))
        (show 0 < (1/2:ℂ).re by norm_num)
    exact hp.comp (f := fun ε : ℝ => (Real.pi:ℂ)/((ε:ℂ)+(b:ℂ)*Complex.I)) (x := 0) ht
  · apply Complex.continuous_exp.continuousAt.comp
    exact continuousAt_const.div (by fun_prop) (by simpa using mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) hn)
 theorem quadraticFourierKernel_integral_limit {b : ℝ} (hb : 0 < b) (φ : 𝓢(ℝ,ℂ)) :
    Tendsto (fun c : ℝ => ∫ ξ : ℝ,
      quadraticFourierKernel (((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I) ξ * φ ξ) atTop
      (𝓝 (∫ ξ : ℝ, quadraticFourierKernel ((b:ℂ)*Complex.I) ξ * φ ξ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ξ => (Real.pi/b)^(1/2:ℝ)*‖φ ξ‖) _ _ (φ.integrable.norm.const_mul _) _
  · filter_upwards with c
    exact (show Continuous (fun ξ : ℝ =>
      quadraticFourierKernel (((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I) ξ * φ ξ) by
        unfold quadraticFourierKernel; fun_prop).aestronglyMeasurable
  · filter_upwards [Ici_mem_atTop (0:ℝ)] with c hc
    filter_upwards with ξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (quadraticFourierKernel_damped_bound hb (inv_nonneg.mpr hc) ξ) (norm_nonneg _)
  · filter_upwards with ξ
    have hh := (quadraticFourierKernel_continuous_damping hb ξ).tendsto.comp tendsto_inv_atTop_zero
    simpa using hh.mul_const (φ ξ)
 theorem quadraticGaussian_integral_limit {b : ℝ} (φ : 𝓢(ℝ,ℂ)) :
    Tendsto (fun c : ℝ => ∫ x : ℝ,
      Complex.exp (-(((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I)*(x:ℂ)^2) * 𝓕 φ x) atTop
      (𝓝 (∫ x : ℝ, Complex.exp (-((b:ℂ)*Complex.I)*(x:ℂ)^2) * 𝓕 φ x)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖𝓕 φ x‖) _ _ (𝓕 φ).integrable.norm _
  · filter_upwards with c
    exact (show Continuous (fun x : ℝ =>
      Complex.exp (-(((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I)*(x:ℂ)^2) * 𝓕 φ x) by fun_prop).aestronglyMeasurable
  · filter_upwards [Ici_mem_atTop (0:ℝ)] with c hc
    filter_upwards with x
    rw [norm_mul]
    have hh : ‖Complex.exp (-(((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I)*(x:ℂ)^2)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.mpr
      simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,← Complex.ofReal_pow]
      simp only [mul_zero,add_zero,zero_add,sub_zero,mul_one]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hc)) (sq_nonneg x)
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq (one_mul _)
  · filter_upwards with x
    have hh := ((tendsto_inv_atTop_zero.ofReal.add_const ((b:ℂ)*Complex.I)).neg.mul_const ((x:ℂ)^2)).cexp
    simpa using hh.mul_const (𝓕 φ x)
 theorem quadratic_oscillatory_pairing {b : ℝ} (hb : 0 < b) (φ : 𝓢(ℝ,ℂ)) :
    (∫ x : ℝ, Complex.exp (-((b:ℂ)*Complex.I)*(x:ℂ)^2) * 𝓕 φ x) =
      ∫ ξ : ℝ, quadraticFourierKernel ((b:ℂ)*Complex.I) ξ * φ ξ := by
  have he : (fun c : ℝ => ∫ x : ℝ,
      Complex.exp (-(((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I)*(x:ℂ)^2) * 𝓕 φ x) =ᶠ[atTop]
      (fun c : ℝ => ∫ ξ : ℝ,
      quadraticFourierKernel (((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I) ξ * φ ξ) := by
    filter_upwards [Ioi_mem_atTop (0:ℝ)] with c hc
    exact quadraticGaussian_pairing (a := ((c⁻¹:ℝ):ℂ)+(b:ℂ)*Complex.I)
      (by simpa using inv_pos.mpr (show 0 < c from hc)) φ
  exact tendsto_nhds_unique (quadraticGaussian_integral_limit φ)
    ((quadraticFourierKernel_integral_limit hb φ).congr' he.symm)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.QuadraticStationaryIdentity
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped FourierTransform SchwartzMap
 theorem quadratic_fresnel_coefficient {b : ℝ} (hb : 0 < b) :
    ((Real.pi:ℂ)/((b:ℂ)*Complex.I))^(1/2:ℂ) =
      (((Real.pi/b)^(1/2:ℝ):ℝ):ℂ) * Complex.exp (-(Real.pi:ℂ)/4*Complex.I) := by
  have hr : 0 < Real.pi/b := div_pos Real.pi_pos hb
  have hi : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have he : (Real.pi:ℂ)/((b:ℂ)*Complex.I) = ((Real.pi/b:ℝ):ℂ)*(-Complex.I) := by
    push_cast
    field_simp
    simp [Complex.I_sq,div_eq_mul_inv]
  rw [he,Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hi),
    Complex.log_ofReal_mul hr hi,Complex.log_neg_I]
  have hex : (((Real.log (Real.pi/b):ℝ):ℂ)+(-((Real.pi:ℂ)/2)*Complex.I))*(1/2:ℂ) =
      ((Real.log (Real.pi/b):ℝ):ℂ)*(1/2:ℂ) + (-(Real.pi:ℂ)/4*Complex.I) := by ring
  rw [hex,Complex.exp_add]
  congr 1
  rw [Real.rpow_def_of_pos hr]
  push_cast
  rfl
 theorem quadratic_imaginary_exponent {b : ℝ} (hb : 0 < b) (s : ℝ) :
    -((s:ℂ)^2)/(4*((b:ℂ)*Complex.I)) = Complex.I*((s:ℂ)^2/(4*(b:ℂ))) := by
  field_simp [Complex.ofReal_ne_zero.mpr hb.ne']
  simp [Complex.I_sq]
 theorem quadratic_stationary_identity {b : ℝ} (hb : 0 < b) (φ : 𝓢(ℝ,ℂ)) :
    (∫ x : ℝ, Complex.exp (-((b:ℂ)*Complex.I)*(x:ℂ)^2) * φ x) =
      ((((Real.pi/b)^(1/2:ℝ):ℝ):ℂ)*Complex.exp (-(Real.pi:ℂ)/4*Complex.I)) *
      ∫ ξ : ℝ, Complex.exp (Complex.I*(((2*Real.pi*ξ:ℝ):ℂ)^2/(4*(b:ℂ)))) * 𝓕⁻ φ ξ := by
  have hh := quadratic_oscillatory_pairing hb (𝓕⁻ φ)
  simp only [FourierTransform.fourier_fourierInv_eq] at hh
  rw [hh]
  simp only [quadraticFourierKernel,quadratic_fresnel_coefficient hb,quadratic_imaginary_exponent hb]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.QuadraticTaylorRemainder
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped FourierTransform SchwartzMap
 theorem schwartz_monomial_integrable (φ : 𝓢(ℝ,ℂ)) (p : ℕ) :
    Integrable (fun x : ℝ => (x:ℂ)^p * φ x) := by
  apply (φ.integrable_pow_mul volume p).mono' (by fun_prop)
  filter_upwards with x
  simp [norm_pow, Complex.norm_real]
 theorem imaginaryTaylor_quadratic_integrable (φ : 𝓢(ℝ,ℂ)) (n : ℕ) (β : ℝ) :
    Integrable (fun x => imaginaryTaylor n (β*x^2) * φ x) := by
  have he : (fun x => imaginaryTaylor n (β*x^2)*φ x) =
      fun x : ℝ => ∑ k ∈ Finset.range (n+1),
        ((((k.factorial:ℝ)⁻¹*β^k):ℝ):ℂ)*Complex.I^k * ((x:ℂ)^(2*k)*φ x) := by
    funext x
    unfold imaginaryTaylor
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,mul_pow,pow_mul]
    ring
  rw [he]
  apply integrable_finsetSum
  intro k _
  exact (schwartz_monomial_integrable φ (2*k)).const_mul _
 theorem imaginaryExponential_quadratic_integrable (φ : 𝓢(ℝ,ℂ)) (β : ℝ) :
    Integrable (fun x => imaginaryExponential (β*x^2)*φ x) := by
  apply φ.integrable.norm.mono' (by unfold imaginaryExponential; fun_prop)
  filter_upwards with x
  have h := imaginaryExponential_derivative_norm 0 (β*x^2)
  simp only [iteratedDeriv_zero] at h
  rw [norm_mul,h,one_mul]
 theorem quadratic_taylor_integral_bound (φ : 𝓢(ℝ,ℂ)) (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ‖(∫ x, imaginaryExponential (β*x^2)*φ x) - (∫ x, imaginaryTaylor n (β*x^2)*φ x)‖ ≤
      (β^(n+1)/(n.factorial:ℝ)) * ∫ x : ℝ, ‖x‖^(2*(n+1))*‖φ x‖ := by
  rw [← integral_sub (imaginaryExponential_quadratic_integrable φ β)
    (imaginaryTaylor_quadratic_integrable φ n β),← integral_const_mul]
  apply norm_integral_le_of_norm_le
    ((φ.integrable_pow_mul volume (2*(n+1))).const_mul _) _
  filter_upwards with x
  rw [← sub_mul,norm_mul]
  have ht : 0 ≤ β*x^2 := mul_nonneg hβ (sq_nonneg x)
  calc
    _ ≤ ((β*x^2)^(n+1)/(n.factorial:ℝ))*‖φ x‖ :=
      mul_le_mul_of_nonneg_right (imaginaryExponential_taylor_bound n ht) (norm_nonneg _)
    _ = _ := by
      rw [Real.norm_eq_abs,pow_mul,sq_abs,mul_pow]
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SchwartzFourierMoments
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped FourierTransform SchwartzMap
 theorem schwartz_fourier_derivative_zero (φ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    iteratedDeriv n (fun x => 𝓕 φ x) 0 =
      (-2*(Real.pi:ℂ)*Complex.I)^n * ∫ x : ℝ, (x:ℂ)^n*φ x := by
  have hh := Real.iteratedDeriv_fourier (f := (φ : ℝ → ℂ)) (N := (⊤ : ℕ∞))
    (fun k _ => by simpa only [Complex.real_smul,Complex.ofReal_pow] using schwartz_monomial_integrable φ k) (n := n) (by simp)
  have hh := congrFun hh 0
  simp only [Real.fourier_eq,inner_zero_right,neg_zero,AddChar.map_zero_eq_one,one_smul,smul_eq_mul] at hh
  change iteratedDeriv n (fun x => 𝓕 φ x) 0 = _ at hh
  rw [hh]
  simp only [mul_pow,mul_assoc]
  simp_rw [integral_const_mul]
 theorem schwartz_inverse_moment (φ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    (∫ x : ℝ, (x:ℂ)^n*𝓕⁻ φ x) =
      ((-2*(Real.pi:ℂ)*Complex.I)^n)⁻¹ * iteratedDeriv n (φ : ℝ → ℂ) 0 := by
  have hh := schwartz_fourier_derivative_zero (𝓕⁻ φ) n
  simp only [FourierTransform.fourier_fourierInv_eq] at hh
  have hn : (-2*(Real.pi:ℂ)*Complex.I)^n ≠ 0 := pow_ne_zero _
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  rw [hh,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.QuadraticStationaryExpansion
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped FourierTransform SchwartzMap
 theorem imaginaryTaylor_integral (φ : 𝓢(ℝ,ℂ)) (n : ℕ) (β : ℝ) :
    (∫ x, imaginaryTaylor n (β*x^2)*φ x) =
      ∑ k ∈ Finset.range (n+1),
        ((((k.factorial:ℝ)⁻¹*β^k):ℝ):ℂ)*Complex.I^k * ∫ x : ℝ, (x:ℂ)^(2*k)*φ x := by
  have he : (fun x => imaginaryTaylor n (β*x^2)*φ x) =
      fun x : ℝ => ∑ k ∈ Finset.range (n+1),
        ((((k.factorial:ℝ)⁻¹*β^k):ℝ):ℂ)*Complex.I^k * ((x:ℂ)^(2*k)*φ x) := by
    funext x
    unfold imaginaryTaylor
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,mul_pow,pow_mul]
    ring
  rw [he,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    exact integral_const_mul _ _
  · intro k _
    exact (schwartz_monomial_integrable φ (2*k)).const_mul _
public noncomputable def quadraticExpansion (φ : 𝓢(ℝ,ℂ)) (n : ℕ) (b : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n+1),
    ((((k.factorial:ℝ)⁻¹*(Real.pi^2/b)^k):ℝ):ℂ)*Complex.I^k *
      (((-2*(Real.pi:ℂ)*Complex.I)^(2*k))⁻¹ * iteratedDeriv (2*k) (φ : ℝ → ℂ) 0)
public noncomputable def fresnelCoefficient (b : ℝ) : ℂ :=
  (((Real.pi/b)^(1/2:ℝ):ℝ):ℂ)*Complex.exp (-(Real.pi:ℂ)/4*Complex.I)
 theorem fresnelCoefficient_norm {b : ℝ} (hb : 0 < b) :
    ‖fresnelCoefficient b‖ = (Real.pi/b)^(1/2:ℝ) := by
  simp [fresnelCoefficient,Complex.norm_exp,Complex.mul_re,
    Complex.norm_real,abs_of_nonneg (Real.rpow_nonneg (div_pos Real.pi_pos hb).le _)]
 theorem quadratic_stationary_expansion {b : ℝ} (hb : 0 < b) (φ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    ‖(∫ x : ℝ, Complex.exp (-((b:ℂ)*Complex.I)*(x:ℂ)^2)*φ x) -
      fresnelCoefficient b * quadraticExpansion φ n b‖ ≤
    (Real.pi/b)^(1/2:ℝ) * ((Real.pi^2/b)^(n+1)/(n.factorial:ℝ)) *
      ∫ ξ : ℝ, ‖ξ‖^(2*(n+1))*‖𝓕⁻ φ ξ‖ := by
  have he : (∫ x, imaginaryTaylor n ((Real.pi^2/b)*x^2)*𝓕⁻ φ x) = quadraticExpansion φ n b := by
    rw [imaginaryTaylor_integral]
    simp only [schwartz_inverse_moment,quadraticExpansion]
  have hex (ξ : ℝ) : Complex.exp (Complex.I*(((2*Real.pi*ξ:ℝ):ℂ)^2/(4*(b:ℂ)))) =
      imaginaryExponential ((Real.pi^2/b)*ξ^2) := by
    unfold imaginaryExponential
    congr 1
    push_cast
    ring
  rw [quadratic_stationary_identity hb φ]
  simp only [hex]
  change ‖fresnelCoefficient b * _ - fresnelCoefficient b * _‖ ≤ _
  rw [← mul_sub,norm_mul,fresnelCoefficient_norm hb,← he]
  have hh := quadratic_taylor_integral_bound (𝓕⁻ φ) n (div_nonneg (sq_nonneg Real.pi) hb.le)
  calc
    _ ≤ (Real.pi/b)^(1/2:ℝ) * (((Real.pi^2/b)^(n+1)/(n.factorial:ℝ)) *
      ∫ ξ : ℝ, ‖ξ‖^(2*(n+1))*‖𝓕⁻ φ ξ‖) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SchwartzFourierMomentBounds
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap RealInnerProductSpace
 theorem schwartz_iteratedDeriv_integrable (φ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    Integrable (iteratedDeriv n (φ : ℝ → ℂ)) := by
  apply (φ.integrable_pow_mul_iteratedFDeriv volume 0 n).mono'
    ((φ.smooth ⊤).continuous_iteratedDeriv n (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).aestronglyMeasurable
  filter_upwards with x
  simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
public noncomputable def fourierDerivativeL1 (φ : 𝓢(ℝ,ℂ)) (n : ℕ) : ℝ :=
  (∫ x : ℝ, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖)/(2*Real.pi)^n
 theorem fourierDerivativeL1_nonneg (φ : 𝓢(ℝ,ℂ)) (n : ℕ) : 0 ≤ fourierDerivativeL1 φ n := by
  unfold fourierDerivativeL1
  exact div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (by positivity)
 theorem schwartz_fourier_weighted_pointwise (φ : 𝓢(ℝ,ℂ)) (n : ℕ) (ξ : ℝ) :
    ‖ξ‖^n * ‖𝓕 φ ξ‖ ≤ fourierDerivativeL1 φ n := by
  have he := congrFun (Real.fourier_iteratedDeriv (N := (⊤ : ℕ∞)) (φ.smooth ⊤)
    (fun k _ => schwartz_iteratedDeriv_integrable φ k) (n := n) (by simp)) ξ
  have hh := VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
    (innerₗ ℝ) (iteratedDeriv n (φ : ℝ → ℂ)) ξ
  have hh' : ‖𝓕 (iteratedDeriv n (φ : ℝ → ℂ)) ξ‖ ≤ ∫ x, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖ := by
    simpa using! hh
  rw [he] at hh'
  simp only [norm_smul,norm_pow,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_I,mul_one] at hh'
  have hh'' : (2*Real.pi)^n * (‖ξ‖^n*‖𝓕 φ ξ‖) ≤ ∫ x, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖ := by
    convert hh' using 1
    simp only [mul_pow,Real.norm_eq_abs,SchwartzMap.fourier_coe]
    ring
  exact (le_div_iff₀ (by positivity : 0 < (2*Real.pi)^n)).mpr (by simpa [mul_comm] using hh'')
 theorem schwartz_fourier_moment_bound (φ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    (∫ ξ : ℝ, ‖ξ‖^n*‖𝓕 φ ξ‖) ≤
      (fourierDerivativeL1 φ n + fourierDerivativeL1 φ (n+2)) *
        ∫ ξ : ℝ, (1+ξ^2)⁻¹ := by
  have hi : Integrable (fun ξ : ℝ => ‖ξ‖^n*‖𝓕 φ ξ‖) := (𝓕 φ).integrable_pow_mul volume n
  rw [← integral_const_mul]
  apply integral_mono hi (integrable_inv_one_add_sq.const_mul _) _
  intro ξ
  have h₀ := schwartz_fourier_weighted_pointwise φ n ξ
  have h₂ := schwartz_fourier_weighted_pointwise φ (n+2) ξ
  have hp : 0 < 1+ξ^2 := by positivity
  dsimp only
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  have he : ‖ξ‖^(n+2)*‖𝓕 φ ξ‖ = (‖ξ‖^n*‖𝓕 φ ξ‖)*ξ^2 := by
    rw [pow_add,Real.norm_eq_abs,sq_abs]
    ring
  rw [he] at h₂
  nlinarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.QuadraticStationaryL1
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped FourierTransform SchwartzMap
 theorem schwartz_inverse_fourier_moment_bound (φ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    (∫ ξ : ℝ, ‖ξ‖^n*‖𝓕⁻ φ ξ‖) ≤
      (fourierDerivativeL1 φ n + fourierDerivativeL1 φ (n+2)) *
        ∫ ξ : ℝ, (1+ξ^2)⁻¹ := by
  have hpoint (ξ : ℝ) : 𝓕⁻ φ ξ = 𝓕 φ (-ξ) := rfl
  simp_rw [hpoint]
  have he := integral_neg_eq_self (fun ξ : ℝ => ‖ξ‖^n*‖𝓕 φ ξ‖) volume
  simp only [norm_neg] at he
  rw [he]
  exact schwartz_fourier_moment_bound φ n
 theorem quadratic_stationary_expansion_L1 {b : ℝ} (hb : 0 < b) (φ : 𝓢(ℝ,ℂ)) (n : ℕ) :
    ‖(∫ x : ℝ, Complex.exp (-((b:ℂ)*Complex.I)*(x:ℂ)^2)*φ x) -
      fresnelCoefficient b * quadraticExpansion φ n b‖ ≤
    ((Real.pi/b)^(1/2:ℝ) * ((Real.pi^2/b)^(n+1)/(n.factorial:ℝ))) *
      ((fourierDerivativeL1 φ (2*(n+1)) + fourierDerivativeL1 φ (2*(n+1)+2)) *
        ∫ ξ : ℝ, (1+ξ^2)⁻¹) := by
  apply (quadratic_stationary_expansion hb φ n).trans
  apply mul_le_mul_of_nonneg_left (schwartz_inverse_fourier_moment_bound φ (2*(n+1)))
  positivity
 theorem quadraticExpansion_zero (φ : 𝓢(ℝ,ℂ)) (b : ℝ) : quadraticExpansion φ 0 b = φ 0 := by
  simp [quadraticExpansion]
 theorem fresnelCoefficient_ne_zero {b : ℝ} (hb : 0 < b) : fresnelCoefficient b ≠ 0 := by
  rw [← norm_pos_iff,fresnelCoefficient_norm hb]
  positivity
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CompactStationaryAmplitude
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff SchwartzMap
 theorem complex_iteratedDeriv_tsupport (f : ℝ → ℂ) (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (tsupport_deriv_subset).trans ih
 theorem compact_derivative_integral_bound (φ : 𝓢(ℝ,ℂ)) {a b C : ℝ}
    (hab : a ≤ b) (hs : tsupport (φ : ℝ → ℂ) ⊆ Icc a b)
    (n : ℕ) (hC : ∀ x, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖ ≤ C) :
    (∫ x : ℝ, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖) ≤ C*(b-a) := by
  have he : (∫ x in Icc a b, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖) =
      ∫ x : ℝ, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply norm_eq_zero.mpr
    by_contra hn
    exact hx (hs (complex_iteratedDeriv_tsupport _ n (subset_closure hn)))
  have hh := norm_setIntegral_le_of_norm_le_const_ae (μ := volume)
    (f := fun x : ℝ => ‖iteratedDeriv n (φ : ℝ → ℂ) x‖)
    (s := Icc a b) (C := C) (by simp) (Filter.Eventually.of_forall (fun x => by simpa using hC x))
  rw [he,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] at hh
  simpa [Real.volume_Icc,Measure.real,ENNReal.toReal_ofReal,sub_nonneg.mpr hab] using hh
 theorem compact_fourierDerivativeL1_bound (φ : 𝓢(ℝ,ℂ)) {a b C D : ℝ}
    (hab : a ≤ b) (hs : tsupport (φ : ℝ → ℂ) ⊆ Icc a b)
    (n : ℕ) (hC : ∀ x, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖ ≤ C*D^n) :
    fourierDerivativeL1 φ n ≤ C*(b-a)*D^n/(2*Real.pi)^n := by
  unfold fourierDerivativeL1
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ (C*D^n)*(b-a) := compact_derivative_integral_bound φ hab hs n hC
    _ = _ := by ring
 theorem compact_smooth_to_schwartz {f : ℝ → ℂ} {a b : ℝ}
    (hs : tsupport f ⊆ Icc a b) (hf : ContDiff ℝ ∞ f) :
    ∃ φ : 𝓢(ℝ,ℂ), (φ : ℝ → ℂ) = f := by
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  exact ⟨hc.toSchwartzMap hf,rfl⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.LinearNonstationary
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped SchwartzMap FourierTransform ContDiff RealInnerProductSpace
 theorem compact_fourier_nonstationary {f : ℝ → ℂ} {a z C D ξ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Icc a z) (haz : a ≤ z)
    (hξ : ξ ≠ 0) (n : ℕ) (hC : ∀ x, ‖iteratedDeriv n f x‖ ≤ C*D^n) :
    ‖𝓕 f ξ‖ ≤ C*(z-a)*D^n/((2*Real.pi)^n*‖ξ‖^n) := by
  obtain ⟨φ,hφ⟩ := compact_smooth_to_schwartz hs hf
  have hs' : tsupport (φ : ℝ → ℂ) ⊆ Icc a z := by simpa [hφ] using hs
  have hC' : ∀ x, ‖iteratedDeriv n (φ : ℝ → ℂ) x‖ ≤ C*D^n := by simpa [hφ] using hC
  have hh := (schwartz_fourier_weighted_pointwise φ n ξ).trans
    (compact_fourierDerivativeL1_bound φ haz hs' n hC')
  rw [SchwartzMap.fourier_coe,hφ] at hh
  have hpos : 0 < ‖ξ‖^n := pow_pos (norm_pos_iff.mpr hξ) _
  have hi : ‖𝓕 f ξ‖ ≤ (C*(z-a)*D^n/(2*Real.pi)^n)/‖ξ‖^n :=
    (le_div_iff₀ hpos).mpr (by simpa only [mul_comm (‖𝓕 f ξ‖)] using hh)
  simpa [div_div] using hi
 theorem compact_linear_phase_bound {f : ℝ → ℂ} {a z C D ξ : ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Icc a z) (haz : a ≤ z)
    (hξ : ξ ≠ 0) (n : ℕ) (hC : ∀ x, ‖iteratedDeriv n f x‖ ≤ C*D^n) :
    ‖∫ x : ℝ, Complex.exp (-(2:ℂ)*(Real.pi:ℂ)*Complex.I*(x:ℂ)*(ξ:ℂ))*f x‖ ≤
      C*(z-a)*D^n/((2*Real.pi)^n*‖ξ‖^n) := by
  have he : 𝓕 f ξ = ∫ x : ℝ,
      Complex.exp (-(2:ℂ)*(Real.pi:ℂ)*Complex.I*(x:ℂ)*(ξ:ℂ))*f x := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with x
    simp only [Real.inner_apply, smul_eq_mul]
    push_cast
    congr 2
    ring
  rw [← he]
  exact compact_fourier_nonstationary hf hs haz hξ n hC
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.PlaneFourierNonstationary
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap
theorem plane_schwartz_fourier_weighted (φ : 𝓢(Plane,ℂ)) (n : ℕ)
    (ξ : Plane) (hξ : ξ ≠ 0) :
    (2*Real.pi)^n*‖ξ‖^n*‖𝓕 (φ : Plane → ℂ) ξ‖ ≤
      ∫ x : Plane, ‖iteratedFDeriv ℝ n (φ : Plane → ℂ) x‖ := by
  have hi (j : ℕ) : Integrable (iteratedFDeriv ℝ j (φ : Plane → ℂ)) := by
    apply (φ.integrable_pow_mul_iteratedFDeriv volume 0 j).mono'
      ((φ.smooth ⊤).continuous_iteratedFDeriv (m := j)
        (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).aestronglyMeasurable
    filter_upwards with x
    simp
  have he := congrFun (Real.fourier_iteratedFDeriv (N := (⊤:ℕ∞))
    (φ.smooth ⊤) (fun j _ => hi j) (n := n) (by simp)) ξ
  have hb : ‖𝓕 (iteratedFDeriv ℝ n (φ : Plane → ℂ)) ξ‖ ≤
      ∫ x : Plane, ‖iteratedFDeriv ℝ n (φ : Plane → ℂ) x‖ := by
    exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ Plane) (iteratedFDeriv ℝ n (φ : Plane → ℂ)) ξ
  let L := VectorFourier.fourierPowSMulRight (-innerSL ℝ) (𝓕 (φ : Plane → ℂ)) ξ n
  have hl : ‖L‖ ≤ ∫ x : Plane, ‖iteratedFDeriv ℝ n (φ : Plane → ℂ) x‖ := by
    simpa only [he] using hb
  have hv := (L.le_opNorm (fun _ => ξ)).trans
    (mul_le_mul_of_nonneg_right hl (by positivity))
  have hinner : innerSL ℝ ξ ξ = ‖ξ‖^2 := real_inner_self_eq_norm_sq ξ
  have hv' : ((2*Real.pi)^n*‖ξ‖^n*‖𝓕 (φ : Plane → ℂ) ξ‖)*‖ξ‖^n ≤
      (∫ x : Plane, ‖iteratedFDeriv ℝ n (φ : Plane → ℂ) x‖)*‖ξ‖^n := by
    simpa [L,VectorFourier.fourierPowSMulRight_apply, norm_smul,
      hinner,Finset.prod_const,
      abs_pow,abs_norm,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
      pow_two,mul_pow,mul_assoc,mul_left_comm,mul_comm] using hv
  exact (mul_le_mul_iff_left₀ (pow_pos (norm_pos_iff.mpr hξ) n)).mp hv'
theorem plane_compact_fourier_bound {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Metric.closedBall (0:Plane) 8) (n : ℕ) {C D : ℝ}
    (hb : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C*D^n) (ξ : Plane) (hξ : ξ ≠ 0) :
    ‖𝓕 f ξ‖ ≤ (C*D^n*volume.real (Metric.closedBall (0:Plane) 8))/
      ((2*Real.pi)^n*‖ξ‖^n) := by
  have hc : HasCompactSupport f :=
    (isCompact_closedBall (0:Plane) 8).of_isClosed_subset isClosed_closure hs
  let φ := hc.toSchwartzMap hf
  have hw := plane_schwartz_fourier_weighted φ n ξ hξ
  change (2*Real.pi)^n*‖ξ‖^n*‖𝓕 f ξ‖ ≤ ∫ x, ‖iteratedFDeriv ℝ n f x‖ at hw
  have hz (x : Plane) (hx : x ∉ Metric.closedBall (0:Plane) 8) :
      ‖iteratedFDeriv ℝ n f x‖ = 0 := by
    apply norm_eq_zero.mpr
    apply Function.notMem_support.mp
    intro hm
    exact hx (hs (support_iteratedFDeriv_subset n hm))
  have he := norm_setIntegral_le_of_norm_le_const_ae (μ := volume)
    (f := fun x : Plane => ‖iteratedFDeriv ℝ n f x‖)
    (s := Metric.closedBall (0:Plane) 8) (C := C*D^n)
    (isCompact_closedBall (0:Plane) 8).measure_lt_top
    (Filter.Eventually.of_forall (fun x => by simpa using hb x))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] at he
  exact (le_div_iff₀ (by positivity : 0 < (2*Real.pi)^n*‖ξ‖^n)).mpr
    (by simpa only [mul_comm (‖𝓕 f ξ‖)] using hw.trans he)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SpatialAnnulusKernel
section
namespace OAI
namespace PlanarFalconer
open Set Metric Filter
open scoped ContDiff Topology SchwartzMap
public noncomputable def spatialInnerBump (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : Plane) :=
  ⟨δ/2, δ, half_pos hδ, half_lt_self hδ⟩
public noncomputable def spatialOuterBump (L : ℝ) (hL : 0 < L) : ContDiffBump (0 : Plane) :=
  ⟨L, L+1, hL, by linarith⟩
public noncomputable def spatialAnnulusKernel (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (z : Plane) : ℂ :=
  ↑(spatialOuterBump L hL z * (1-spatialInnerBump δ hδ z) * (‖z‖^j)⁻¹)
theorem spatialAnnulusKernel_smooth (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : ContDiff ℝ ∞ (spatialAnnulusKernel δ L hδ hL j) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have he : spatialAnnulusKernel δ L hδ hL j =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [(spatialInnerBump δ hδ).eventuallyEq_one] with z hz
      simp [spatialAnnulusKernel, hz]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hn : ContDiffAt ℝ ∞ (fun z : Plane => (‖z‖^j)⁻¹) z :=
      ((contDiffAt_norm ℝ hz).pow j).inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (((spatialOuterBump L hL).contDiffAt.mul
        (contDiffAt_const.sub (spatialInnerBump δ hδ).contDiffAt)).mul hn)
theorem spatialAnnulusKernel_compact (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : HasCompactSupport (spatialAnnulusKernel δ L hδ hL j) := by
  exact (((spatialOuterBump L hL).hasCompactSupport.mul_right).mul_right).comp_left
    (map_zero Complex.ofRealCLM)
theorem spatialAnnulusKernel_eq (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) {z : Plane} (hz₁ : δ ≤ ‖z‖) (hz₂ : ‖z‖ ≤ L) :
    spatialAnnulusKernel δ L hδ hL j z = ↑((‖z‖^j)⁻¹) := by
  have hi : spatialInnerBump δ hδ z = 0 :=
    (spatialInnerBump δ hδ).zero_of_le_dist (by simpa [spatialInnerBump] using hz₁)
  have ho : spatialOuterBump L hL z = 1 :=
    (spatialOuterBump L hL).one_of_mem_closedBall (by simpa [spatialOuterBump] using hz₂)
  simp [spatialAnnulusKernel, hi, ho]
public noncomputable def spatialAnnulusSchwartz (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : 𝓢(Plane, ℂ) :=
  (spatialAnnulusKernel_compact δ L hδ hL j).toSchwartzMap
    (spatialAnnulusKernel_smooth δ L hδ hL j)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SpatialFourierSeparation
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate
public noncomputable def spatialFourierCoeff (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : 𝓢(Plane, ℂ) := 𝓕 (spatialAnnulusSchwartz δ L hδ hL j)
public noncomputable def spatialFourierCost (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : ℝ := ∫ ξ, ‖spatialFourierCoeff δ L hδ hL j ξ‖
public noncomputable def spatialFourierPhase (s : ℝ) (ξ x : Plane) : ℂ :=
  Complex.exp (↑(2*Real.pi*inner ℝ ξ (s⁻¹ • x))*Complex.I)
theorem spatialFourierCost_nonneg (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : 0 ≤ spatialFourierCost δ L hδ hL j :=
  integral_nonneg (fun _ => norm_nonneg _)
theorem spatialFourierPhase_continuous (s : ℝ) :
    Continuous (fun z : Plane × Plane => spatialFourierPhase s z.1 z.2) := by
  unfold spatialFourierPhase
  fun_prop
theorem spatialFourierPhase_norm (s : ℝ) (ξ x : Plane) :
    ‖spatialFourierPhase s ξ x‖ = 1 := by
  simp [spatialFourierPhase, Complex.norm_exp, Complex.mul_re]
theorem spatialFourierPhase_sub (s : ℝ) (ξ x y : Plane) :
    spatialFourierPhase s ξ x * conj (spatialFourierPhase s ξ y) =
      Complex.exp (↑(2*Real.pi*inner ℝ ξ (s⁻¹ • (x-y)))*Complex.I) := by
  simp only [spatialFourierPhase, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add, smul_sub,
    inner_sub_right, mul_sub, Complex.ofReal_sub]
  congr 1
  ring
theorem spatialFourierCoeff_integrable (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) : Integrable (spatialFourierCoeff δ L hδ hL j) :=
  (spatialFourierCoeff δ L hδ hL j).integrable
theorem spatialFourierSeparation_integrable (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (x y : Plane) :
    Integrable (fun ξ => spatialFourierCoeff δ L hδ hL j ξ *
      (spatialFourierPhase s ξ x * conj (spatialFourierPhase s ξ y))) := by
  have hx : Continuous (fun ξ => spatialFourierPhase s ξ x) := by
    unfold spatialFourierPhase
    (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; fun_prop)
  have hy : Continuous (fun ξ => spatialFourierPhase s ξ y) := by
    unfold spatialFourierPhase
    (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; fun_prop)
  apply (spatialFourierCoeff_integrable δ L hδ hL j).norm.mono'
    ((spatialFourierCoeff δ L hδ hL j).continuous.mul
      (hx.mul (Complex.continuous_conj.comp hy))).aestronglyMeasurable
  filter_upwards with ξ
  simp [spatialFourierPhase_norm]
theorem spatialFourierSeparation (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (s : ℝ) (x y : Plane) :
    (∫ ξ, spatialFourierCoeff δ L hδ hL j ξ *
      (spatialFourierPhase s ξ x * conj (spatialFourierPhase s ξ y))) =
      spatialAnnulusKernel δ L hδ hL j (s⁻¹ • (x-y)) := by
  have he := congrArg (fun f : 𝓢(Plane, ℂ) => f (s⁻¹ • (x-y)))
    (show (𝓕⁻ (𝓕 (spatialAnnulusSchwartz δ L hδ hL j) : 𝓢(Plane, ℂ)) :
      𝓢(Plane, ℂ)) = spatialAnnulusSchwartz δ L hδ hL j from
      FourierTransform.fourierInv_fourier_eq _)
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', smul_eq_mul] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with ξ
  rw [spatialFourierPhase_sub]
  exact mul_comm _ _
theorem spatialInverseDistance_separation (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) {s : ℝ} (hs : 0 < s) {x y : Plane}
    (hd₁ : δ ≤ dist x y / s) (hd₂ : dist x y / s ≤ L) :
    (↑((dist x y / s)^j)⁻¹ : ℂ) =
      ∫ ξ, spatialFourierCoeff δ L hδ hL j ξ *
        (spatialFourierPhase s ξ x * conj (spatialFourierPhase s ξ y)) := by
  have hn : ‖s⁻¹ • (x-y)‖ = dist x y / s := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, dist_eq_norm, div_eq_inv_mul]
  rw [spatialFourierSeparation, spatialAnnulusKernel_eq δ L hδ hL j
    (by rwa [hn]) (by rwa [hn]), hn, Complex.ofReal_inv]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.WeightedIntegralSquare
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Filter
theorem weighted_integral_square {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (w f : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hiw : Integrable w μ)
    (hif : Integrable (fun x => w x * f x) μ)
    (hif₂ : Integrable (fun x => w x * (f x)^2) μ) :
    (∫ x, w x * f x ∂μ)^2 ≤ (∫ x, w x ∂μ) * (∫ x, w x * (f x)^2 ∂μ) := by
  let W := ∫ x, w x ∂μ
  let V := ∫ x, w x * f x ∂μ
  let U := ∫ x, w x * (f x)^2 ∂μ
  have hW : 0 ≤ W := integral_nonneg hw
  by_cases hz : W = 0
  · have hwz : w =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hw hiw).mp hz
    have hvz : V = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hwz] with x hx
      simp [hx]
    change V^2 ≤ W*U
    simp [hvz,hz]
  · have hWp : 0 < W := lt_of_le_of_ne hW (Ne.symm hz)
    have hn : 0 ≤ ∫ x, w x * (f x - V/W)^2 ∂μ :=
      integral_nonneg (fun x => mul_nonneg (hw x) (sq_nonneg _))
    have he (x : α) : w x * (f x - V/W)^2 =
        w x*(f x)^2 - (2*(V/W))*(w x*f x) + (V/W)^2*w x := by ring
    simp_rw [he] at hn
    have hiSub : Integrable (fun x => w x*(f x)^2 - (2*(V/W))*(w x*f x)) μ :=
      hif₂.sub (hif.const_mul (2*(V/W)))
    rw [integral_add hiSub (hiw.const_mul ((V/W)^2)),
      integral_sub hif₂ (hif.const_mul (2*(V/W))), integral_const_mul, integral_const_mul] at hn
    change 0 ≤ U - (2*(V/W))*V + (V/W)^2*W at hn
    have hc : U - (2*(V/W))*V + (V/W)^2*W = U - V^2/W := by
      field_simp
      ring
    rw [hc] at hn
    change V^2 ≤ W*U
    have hh := (div_le_iff₀ hWp).mp (show V^2/W ≤ U by linarith)
    nlinarith
theorem norm_integral_coeff_square {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (c F : α → ℂ) (hic : Integrable c μ)
    (hi₁ : Integrable (fun x => ‖c x‖ * ‖F x‖) μ)
    (hi₂ : Integrable (fun x => ‖c x‖ * ‖F x‖^2) μ) :
    ‖∫ x, c x * F x ∂μ‖^2 ≤
      (∫ x, ‖c x‖ ∂μ) * (∫ x, ‖c x‖ * ‖F x‖^2 ∂μ) := by
  have hn : ‖∫ x, c x * F x ∂μ‖ ≤ ∫ x, ‖c x‖ * ‖F x‖ ∂μ := by
    simpa only [norm_mul] using norm_integral_le_integral_norm (fun x => c x * F x)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (weighted_integral_square μ (fun x => ‖c x‖) (fun x => ‖F x‖)
      (fun x => norm_nonneg _) hic.norm hi₁ hi₂)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.Assembly
section
namespace OAI
namespace PlanarFalconer
open Finset
theorem exists_last_crossing (B : ℕ → ℝ) (N : ℕ) (β : ℝ) (h0 : B 0 ≤ β) :
    ∃ c, c ≤ N ∧ B c ≤ β ∧ ∀ n, c < n → n ≤ N → β < B n := by
  classical
  let s := (Finset.range (N+1)).filter fun n => B n ≤ β
  have hs : s.Nonempty := ⟨0, by simp [s,h0]⟩
  refine ⟨s.max' hs, ?_, ?_, ?_⟩
  · have := (Finset.mem_filter.mp (s.max'_mem hs)).1
    exact Nat.le_of_lt_succ (Finset.mem_range.mp this)
  · exact (Finset.mem_filter.mp (s.max'_mem hs)).2
  · intro n hcn hn
    by_contra h
    have hmem : n ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),not_lt.mp h⟩
    have := s.le_max' n hmem
    omega
theorem last_crossing_tail (B : ℕ → ℝ) {N c : ℕ} {β e : ℝ}
    (hcN : c ≤ N) (hc : B c ≤ β) (hN : β < B N) (he : 0 ≤ e)
    (hlast : ∀ n, c < n → n ≤ N → β < B n)
    (hstep : ∀ n < N, B (n+1) ≤ B n+e) :
    c < N ∧ ∀ n, c ≤ n → n ≤ N → β-e ≤ B n := by
  have hcN' : c < N := by
    by_contra h
    have : c = N := by omega
    subst c
    linarith
  refine ⟨hcN', ?_⟩
  intro n hcn hnN
  by_cases hnc : n = c
  · subst n
    have := hlast (c+1) (by omega) (by omega)
    have := hstep c hcN'
    linarith
  · have := hlast n (by omega) hnN
    linarith
theorem min_step (A B : ℕ → ℝ) {n : ℕ} {e : ℝ}
    (hA : A (n+1) ≤ A n+e) (hB : B (n+1) ≤ B n+e) :
    min (A (n+1)) (B (n+1)) ≤ min (A n) (B n)+e := by
  by_cases h : A n ≤ B n
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hA
  · rw [min_eq_right (le_of_not_ge h)]
    exact (min_le_right _ _).trans hB
theorem min_height_le (A B : ℕ → ℝ) (c : ℕ) {β d : ℝ}
    (hc : min (A c) (B c) ≤ β)
    (hA : ∀ n ≤ c, -d ≤ A n) (hB : ∀ n ≤ c, -d ≤ B n) :
    min (height A 0 c) (height B 0 c) ≤ β+d := by
  have hminA : -d ≤ intervalMin A 0 c := by
    obtain ⟨i,_,hi,he⟩ := intervalMin_attained A (Nat.zero_le c)
    rw [he]
    exact hA i hi
  have hminB : -d ≤ intervalMin B 0 c := by
    obtain ⟨i,_,hi,he⟩ := intervalMin_attained B (Nat.zero_le c)
    rw [he]
    exact hB i hi
  rcases le_total (A c) (B c) with h | h
  · rw [min_eq_left h] at hc
    apply (min_le_left _ _).trans
    unfold height
    linarith
  · rw [min_eq_right h] at hc
    apply (min_le_right _ _).trans
    unfold height
    linarith
theorem outer_exponent_identity (a₁ a₂ k V₁ V₂ : ℝ) :
    -a₁-a₂+k+((2*a₁-V₁)+(2*a₂-V₂))/2 = k-(V₁+V₂)/2 := by ring
theorem outer_profile_gain (A B : ℕ → ℝ) {c N Q : ℕ} {β d e : ℝ}
    (hQ : 0 < Q) (hw : c+Q ≤ N)
    (hc : min (A c) (B c) ≤ β)
    (hA : ∀ n ≤ c, -d ≤ A n) (hB : ∀ n ≤ c, -d ≤ B n)
    (htail : ∀ n, c ≤ n → n ≤ N → β-e ≤ min (A n) (B n)) :
    -A c-B c+min (height A 0 c) (height B 0 c)+
      ((2*A c-potential A c N Q)+(2*B c-potential B c N Q))/2 ≤
        -β+d+2*e := by
  rw [outer_exponent_identity]
  have hk := min_height_le A B c hc hA hB
  have hVA := potential_lower A hQ hw (fun n hcn hnN =>
    (htail n hcn hnN).trans (min_le_left _ _))
  have hVB := potential_lower B hQ hw (fun n hcn hnN =>
    (htail n hcn hnN).trans (min_le_right _ _))
  linarith
theorem parameter_loss_bound {β κ lam sig : ℝ}
    (hβ : 0 < β) (hκ : 0 < κ) (hκ1 : κ < 1)
    (_hlam : 0 ≤ lam) (hsig : 0 ≤ sig)
    (hsmall : 1000000*κ < β)
    (hratio : 10000000*(lam+sig)/κ < β/100) :
    500*κ + 1000000*(lam+sig)/κ + 4000*(lam+sig) + 5*lam < β/2 := by
  have hr := (div_lt_iff₀ hκ).mp hratio
  have hβκ : β*κ < β := by nlinarith
  have hsum : 1000000000*(lam+sig) < β := by nlinarith
  have hdiv : 1000000*(lam+sig)/κ < β/1000 := by
    apply (div_lt_iff₀ hκ).mpr
    nlinarith
  linarith
theorem entry_depth_bounds (B : ℕ → ℝ) {c N : ℕ} {β δ lam : ℝ}
    (hN : 0 < (N : ℝ)) (hδ : 0 < δ) (hβ : β = δ/10)
    (hlam : lam < δ/1000) (hlarge : 2 ≤ β*(N : ℝ))
    (_hcN : c < N) (hc : B c ≤ β) (hnext : β < B (c+1))
    (hlower : δ*((c : ℝ)/(N : ℝ))-5*lam ≤ B c)
    (hupper : B (c+1) ≤ ((c+1 : ℕ) : ℝ)/(N : ℝ)) :
    β*(N : ℝ)/2 ≤ (c : ℝ) ∧ (c : ℝ) < (N : ℝ)/4 := by
  have hlo : β*(N : ℝ) < (c : ℝ)+1 := by
    have hh := (lt_div_iff₀ hN).mp (hnext.trans_le hupper)
    simpa only [Nat.cast_add,Nat.cast_one] using hh
  have hratio : (c : ℝ)/(N : ℝ) < 1/4 := by nlinarith
  have hhi := (div_lt_iff₀ hN).mp hratio
  constructor <;> nlinarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.Entry
section
namespace OAI
namespace Falconer
open Set
theorem exists_assembly_entry (A : Fin 2 → ℕ → ℝ) (N Q : ℕ)
    {d χ β ε : ℝ} (hd : 0 < d) (hχ : 0 < χ) (hβ : 0 < β)
    (hε : 0 ≤ ε) (hsmall : β + ε < χ / 4)
    (hN : 0 < N) (hlarge : 2 * d ≤ β * (N : ℝ))
    (hQ : 0 < Q) (hQsmall : 4 * Q ≤ N)
    (hzero : ∀ i, A i 0 = 0)
    (henvelope : ∀ i n, n ≤ N → χ * (n : ℝ) / N - ε ≤ A i n)
    (hlip : ∀ i m n, m ≤ N → n ≤ N →
      |A i n - A i m| ≤ d * |(n : ℝ) - m| / N) :
    ∃ c : ℕ, c < N ∧ β * N / (2 * d) ≤ (c : ℝ) ∧ (c : ℝ) < N / 4 ∧
      c + Q ≤ N ∧
      (∀ i n, c ≤ n → n ≤ N → β - d / N ≤ A i n) ∧
      min (PlanarFalconer.height (A 0) 0 c) (PlanarFalconer.height (A 1) 0 c) ≤ β + ε ∧
      (∀ i, 2 * β - 2 * d / N ≤ PlanarFalconer.potential (A i) c N Q) ∧
      -A 0 c - A 1 c +
        min (PlanarFalconer.height (A 0) 0 c) (PlanarFalconer.height (A 1) 0 c) +
        ((2 * A 0 c - PlanarFalconer.potential (A 0) c N Q) +
          (2 * A 1 c - PlanarFalconer.potential (A 1) c N Q)) / 2 ≤
          -β + ε + 2 * d / N := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let B : ℕ → ℝ := fun n => min (A 0 n) (A 1 n)
  obtain ⟨c, hcN, hc, hlast⟩ := PlanarFalconer.exists_last_crossing B N β (by
    simp only [B, hzero, min_self]
    exact hβ.le)
  have hBN : β < B N := by
    have h0 := henvelope 0 N le_rfl
    have h1 := henvelope 1 N le_rfl
    have hdiv : χ * (N : ℝ) / N = χ := by field_simp
    rw [hdiv] at h0 h1
    exact lt_min (by linarith) (by linarith)
  have hstep (n : ℕ) (hn : n < N) : B (n+1) ≤ B n + d / N := by
    have hi (i : Fin 2) : A i (n+1) ≤ A i n + d / N := by
      have hh := hlip i n (n+1) hn.le (by omega)
      have heq : |((n+1 : ℕ) : ℝ) - n| = 1 := by
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_one]
      rw [heq, mul_one] at hh
      linarith [(abs_le.mp hh).2]
    exact PlanarFalconer.min_step (A 0) (A 1) (hi 0) (hi 1)
  obtain ⟨hcN', htail⟩ := PlanarFalconer.last_crossing_tail B hcN hc hBN
    (div_nonneg hd.le hNr.le) hlast hstep
  have hlowall (i : Fin 2) (n : ℕ) (hn : n ≤ N) : -ε ≤ A i n := by
    have hh := henvelope i n hn
    have hp : 0 ≤ χ * (n : ℝ) / N := by positivity
    linarith
  have htail' (i : Fin 2) (n : ℕ) (hcn : c ≤ n) (hn : n ≤ N) :
      β - d / N ≤ A i n := by
    have hh := htail n hcn hn
    fin_cases i
    · exact hh.trans (min_le_left _ _)
    · exact hh.trans (min_le_right _ _)
  have hnext := hlast (c+1) (by omega) (by omega)
  have hu := hlip 0 0 (c+1) (Nat.zero_le N) (by omega)
  rw [hzero, sub_zero, Nat.cast_zero, sub_zero, abs_of_nonneg (show 0 ≤ ((c+1 : ℕ) : ℝ) from Nat.cast_nonneg _)] at hu
  have hnext0 : β < A 0 (c+1) := hnext.trans_le (min_le_left _ _)
  have hbound : β * (N : ℝ) < d * ((c+1 : ℕ) : ℝ) :=
    (lt_div_iff₀ hNr).mp (hnext0.trans_le (le_abs_self _ |>.trans hu))
  have hdepthlo : β * N / (2 * d) ≤ (c : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * d)).mpr
    push_cast at hbound
    nlinarith
  have henvmin : χ * (c : ℝ) / N - ε ≤ B c :=
    le_min (henvelope 0 c hcN) (henvelope 1 c hcN)
  have hdepthhi : (c : ℝ) < (N : ℝ) / 4 := by
    have hdiv : χ * (c : ℝ) / N < χ / 4 := by linarith
    have hm := (div_lt_iff₀ hNr).mp hdiv
    nlinarith
  have hwidth : c + Q ≤ N := by
    have hQreal : (4 : ℝ) * Q ≤ N := by exact_mod_cast hQsmall
    have hcQ : (c : ℝ) + Q ≤ N := by linarith
    exact_mod_cast hcQ
  have hcost := PlanarFalconer.min_height_le (A 0) (A 1) c hc
    (fun n hn => hlowall 0 n (hn.trans hcN))
    (fun n hn => hlowall 1 n (hn.trans hcN))
  have hpot (i : Fin 2) : 2 * β - 2 * d / N ≤ PlanarFalconer.potential (A i) c N Q := by
    have hh := PlanarFalconer.potential_lower (A i) hQ hwidth (htail' i)
    convert hh using 1; ring
  refine ⟨c, hcN', hdepthlo, hdepthhi, hwidth, htail', hcost, hpot, ?_⟩
  have hg := PlanarFalconer.outer_profile_gain (A 0) (A 1) hQ hwidth hc
    (fun n hn => hlowall 0 n (hn.trans hcN))
    (fun n hn => hlowall 1 n (hn.trans hcN)) htail
  convert hg using 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphNormalization
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem dyadic_rpow_change_base {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ((2 : ℝ)^N) ^ (x / (N : ℝ)) = (2 : ℝ)^x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AllDimensionalAngularProfileSum
section
namespace OAI
namespace Falconer
theorem dyadic_power_rpow_as_R {N : ℕ} (hN : 0 < N) (n : ℕ) (s : ℝ) :
    ((2:ℝ)^n)^s = ((2:ℝ)^N)^(s*(n:ℝ)/N) := by
  rw [dyadic_rpow_change_base hN,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring
theorem angular_profile_power_weight (m : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (s E : ℝ) {g h p : ℕ} (hgh : g ≤ h) (hhp : h ≤ p) :
    (((2:ℝ)^N)^(m p-m h+E)*((2:ℝ)^h)^s)/((2:ℝ)^p)^s ≤
      ((2:ℝ)^N)^(PlanarFalconer.height (fun n : ℕ => m n-s*(n:ℝ)/N) g p+E) := by
  have hp : 0 < (2:ℝ)^N := by positivity
  rw [dyadic_power_rpow_as_R hN h,dyadic_power_rpow_as_R hN p,
    ← Real.rpow_add hp,← Real.rpow_sub hp]
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
  have hh := PlanarFalconer.intervalMin_le (fun n : ℕ => m n-s*(n:ℝ)/N) hgh hhp
  dsimp only [PlanarFalconer.height]
  linarith
theorem angular_profile_power_sum (m : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (s E : ℝ) {g p : ℕ} (hgp : g ≤ p) :
    ((((2:ℝ)^N)^(m p-m g+E)*((2:ℝ)^g)^s +
      ∑ j ∈ Finset.range (p-g),
        ((2:ℝ)^N)^(m p-m (g+j)+E)*((2:ℝ)^(g+j+1))^s))/((2:ℝ)^p)^s ≤
      (1+(2:ℝ)^s*(p-g:ℕ))*
        ((2:ℝ)^N)^(PlanarFalconer.height (fun n : ℕ => m n-s*(n:ℝ)/N) g p+E) := by
  let Z := ((2:ℝ)^N)^(PlanarFalconer.height (fun n : ℕ => m n-s*(n:ℝ)/N) g p+E)
  rw [add_div,Finset.sum_div]
  have hbase := angular_profile_power_weight m hN s E (g := g) le_rfl hgp
  have hsum : (∑ j ∈ Finset.range (p-g),
      (((2:ℝ)^N)^(m p-m (g+j)+E)*((2:ℝ)^(g+j+1))^s)/((2:ℝ)^p)^s) ≤
        (p-g:ℕ)*((2:ℝ)^s*Z) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (p-g), ((2:ℝ)^s*Z) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hh := angular_profile_power_weight m hN s E (g := g) (h := g+j) (p := p)
          (by omega) (by omega)
        simp only [Nat.cast_add] at hh
        rw [pow_succ,Real.mul_rpow (by positivity) (by positivity)]
        have he : (((2:ℝ)^N)^(m p-m (g+j)+E)*(((2:ℝ)^(g+j))^s*(2:ℝ)^s))/((2:ℝ)^p)^s =
            (2:ℝ)^s*((((2:ℝ)^N)^(m p-m (g+j)+E)*((2:ℝ)^(g+j))^s)/((2:ℝ)^p)^s) := by ring
        rw [he]
        exact mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by simp
  change _ ≤ (1+(2:ℝ)^s*(p-g:ℕ))*Z
  change _ ≤ Z at hbase
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.DyadicCube
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public structure DyadicCube (d : ℕ) where
  origin : Space d
  side : ℝ
public def DyadicCube.carrier {d : ℕ} (Q : DyadicCube d) : Set (Space d) :=
  {x | ∀ i, Q.origin i ≤ x i ∧ x i < Q.origin i + Q.side}
public noncomputable def DyadicCube.child {d : ℕ} (Q : DyadicCube d) (b : Fin d → Bool) : DyadicCube d where
  origin := WithLp.toLp 2 (fun i => Q.origin i + if b i then Q.side / 2 else 0)
  side := Q.side / 2
public noncomputable def DyadicCube.center {d : ℕ} (Q : DyadicCube d) : Space d :=
  WithLp.toLp 2 (fun i => Q.origin i + Q.side / 2)
theorem DyadicCube.measurable {d : ℕ} (Q : DyadicCube d) : MeasurableSet Q.carrier := by
  simp only [carrier, ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_le measurable_const (EuclideanSpace.proj i).continuous.measurable).inter
    (measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const)
theorem DyadicCube.child_subset {d : ℕ} (Q : DyadicCube d)
    (b : Fin d → Bool) : (Q.child b).carrier ⊆ Q.carrier := by
  intro x hx i
  have hh := hx i
  cases h : b i <;> simp only [child, PiLp.toLp_apply, h, Bool.false_eq_true,
    ite_false, ite_true, add_zero] at hh <;>
    constructor <;> linarith
theorem DyadicCube.cover_children {d : ℕ} (Q : DyadicCube d) :
    Q.carrier = ⋃ b : Fin d → Bool, (Q.child b).carrier := by
  classical
  apply subset_antisymm
  · intro x hx
    let b : Fin d → Bool := fun i => decide (Q.origin i + Q.side / 2 ≤ x i)
    apply mem_iUnion.mpr
    refine ⟨b, ?_⟩
    intro i
    have hi := hx i
    by_cases h : Q.origin i + Q.side / 2 ≤ x i
    · simp only [child, b, h, decide_true, ite_true, PiLp.toLp_apply]
      exact ⟨trivial, by linarith⟩
    · simp only [child, b, h, decide_false, Bool.false_eq_true, ite_false,
        PiLp.toLp_apply, add_zero]
      exact ⟨hi.1, lt_of_not_ge h⟩
  · exact iUnion_subset fun b => Q.child_subset b
theorem DyadicCube.children_disjoint {d : ℕ} (Q : DyadicCube d)
    {b b' : Fin d → Bool} (hne : b ≠ b') :
    Disjoint (Q.child b).carrier (Q.child b').carrier := by
  classical
  have hex : ∃ i, b i ≠ b' i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have h0 := hx i
  have h1 := hx' i
  cases hb : b i <;> cases hb' : b' i <;>
    simp_all only [child, PiLp.toLp_apply, Bool.false_eq_true,
      ite_false, ite_true, add_zero, ne_eq, not_true_eq_false] <;> linarith
theorem DyadicCube.center_mem {d : ℕ} (Q : DyadicCube d) (hQ : 0 < Q.side) :
    Q.center ∈ Q.carrier := by
  intro i
  change Q.origin i ≤ Q.origin i + Q.side / 2 ∧
    Q.origin i + Q.side / 2 < Q.origin i + Q.side
  constructor <;> linarith
theorem DyadicCube.dist_le {d : ℕ} (Q : DyadicCube d) (hQ : 0 ≤ Q.side)
    {x y : Space d} (hx : x ∈ Q.carrier) (hy : y ∈ Q.carrier) :
    dist x y ≤ Real.sqrt d * Q.side := by
  have hc (i : Fin d) : |x i - y i| ≤ Q.side := by
    have hxi := hx i
    have hyi := hy i
    rw [abs_le]
    constructor <;> linarith
  have hs := EuclideanSpace.dist_sq_eq x y
  have hb : ∑ i : Fin d, dist (x i) (y i)^2 ≤ (d : ℝ) * Q.side^2 := by
    calc
      _ ≤ ∑ _i : Fin d, Q.side^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.dist_eq]
        exact (sq_le_sq₀ (abs_nonneg _) hQ).mpr (hc i)
      _ = _ := by simp
  have hroot := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  rw [← hs] at hb
  have hprod : 0 ≤ Real.sqrt (d : ℝ) * Q.side := mul_nonneg (Real.sqrt_nonneg _) hQ
  nlinarith [dist_nonneg (x := x) (y := y)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicTree
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Classical
public noncomputable def cubePaths (d : ℕ) : ℕ → Finset (List (Fin d → Bool))
  | 0 => {[]}
  | n + 1 => Finset.univ.biUnion fun b => (cubePaths d n).image (List.cons b)
@[simp] theorem mem_cubePaths (d n : ℕ) (p : List (Fin d → Bool)) :
    p ∈ cubePaths d n ↔ p.length = n := by
  induction n generalizing p with
  | zero => simp [cubePaths]
  | succ n ih =>
    cases p with
    | nil => simp [cubePaths]
    | cons b p => simp [cubePaths, ih]
theorem card_cubePaths (d n : ℕ) : (cubePaths d n).card = 2^(d*n) := by
  induction n with
  | zero => simp [cubePaths]
  | succ n ih =>
    rw [cubePaths, Finset.card_biUnion]
    · have hc (b : Fin d → Bool) : Function.Injective (List.cons b) :=
        fun _ _ h => (List.cons.inj h).2
      simp only [Finset.card_image_of_injective _ (hc _), ih,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, smul_eq_mul]
      rw [Nat.mul_succ, pow_add]
      exact Nat.mul_comm _ _
    · intro b _ c _ hbc
      apply Finset.disjoint_left.mpr
      intro p hp hq
      obtain ⟨p', _, hp'⟩ := Finset.mem_image.mp hp
      obtain ⟨q', _, hq'⟩ := Finset.mem_image.mp hq
      exact hbc (List.cons.inj (hp'.trans hq'.symm)).1
public noncomputable def DyadicCube.descendant {d : ℕ} (Q : DyadicCube d) :
    List (Fin d → Bool) → DyadicCube d
  | [] => Q
  | b :: p => (Q.child b).descendant p
@[simp] theorem DyadicCube.descendant_nil {d : ℕ} (Q : DyadicCube d) :
    Q.descendant [] = Q := rfl
theorem DyadicCube.descendant_append {d : ℕ} (Q : DyadicCube d)
    (p q : List (Fin d → Bool)) :
    Q.descendant (p ++ q) = (Q.descendant p).descendant q := by
  induction p generalizing Q with
  | nil => rfl
  | cons b p ih => exact ih (Q.child b)
theorem DyadicCube.descendant_side {d : ℕ} (Q : DyadicCube d)
    (p : List (Fin d → Bool)) :
    (Q.descendant p).side = Q.side / (2 : ℝ)^p.length := by
  induction p generalizing Q with
  | nil => simp [descendant]
  | cons b p ih =>
    simp only [descendant, ih, child, List.length_cons, pow_succ]
    ring
theorem DyadicCube.descendant_side_pos {d : ℕ} (Q : DyadicCube d)
    (hQ : 0 < Q.side) (p : List (Fin d → Bool)) :
    0 < (Q.descendant p).side := by
  rw [Q.descendant_side]
  positivity
theorem DyadicCube.descendant_subset {d : ℕ} (Q : DyadicCube d)
    (p : List (Fin d → Bool)) : (Q.descendant p).carrier ⊆ Q.carrier := by
  induction p generalizing Q with
  | nil => exact Subset.rfl
  | cons b p ih => exact (ih (Q.child b)).trans (Q.child_subset b)
theorem DyadicCube.descendants_disjoint {d : ℕ} (Q : DyadicCube d)
    {p q : List (Fin d → Bool)} (hlen : p.length = q.length) (hne : p ≠ q) :
    Disjoint (Q.descendant p).carrier (Q.descendant q).carrier := by
  induction p generalizing Q q with
  | nil =>
    have hq : q = [] := by cases q <;> simp_all
    exact (hne hq.symm).elim
  | cons b p ih =>
    cases q with
    | nil => simp at hlen
    | cons c q =>
      by_cases hbc : b = c
      · subst c
        exact ih (Q.child b) (by simpa using hlen)
          (fun he => hne (he ▸ rfl))
      · exact (Q.children_disjoint hbc).mono
          ((Q.child b).descendant_subset p) ((Q.child c).descendant_subset q)
theorem DyadicCube.mem_descendant_at_depth {d : ℕ} (Q : DyadicCube d) (n : ℕ)
    {x : Space d} (hx : x ∈ Q.carrier) :
    ∃ p ∈ cubePaths d n, x ∈ (Q.descendant p).carrier := by
  induction n generalizing Q with
  | zero => exact ⟨[], by simp, hx⟩
  | succ n ih =>
    rw [Q.cover_children] at hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp hx
    obtain ⟨p, hp, hxp⟩ := ih (Q.child b) hb
    exact ⟨b :: p, by simpa using hp, hxp⟩
theorem DyadicCube.cover_descendants {d : ℕ} (Q : DyadicCube d) (n : ℕ) :
    Q.carrier = ⋃ p ∈ cubePaths d n, (Q.descendant p).carrier := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := Q.mem_descendant_at_depth n hx
    exact mem_iUnion₂.mpr ⟨p, hp, hxp⟩
  · exact iUnion₂_subset fun p _ => Q.descendant_subset p
theorem DyadicCube.restrict_descendants {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) (n : ℕ) :
    μ.restrict Q.carrier = ∑ p ∈ cubePaths d n, μ.restrict (Q.descendant p).carrier := by
  rw [Q.cover_descendants n]
  rw [Measure.restrict_biUnion_finset]
  · simp only [Measure.sum_fintype, Finset.univ_eq_attach]
    exact Finset.sum_attach (cubePaths d n) (fun p => μ.restrict (Q.descendant p).carrier)
  · intro p hp q hq hpq
    exact Q.descendants_disjoint ((mem_cubePaths d n p).mp hp |>.trans
      ((mem_cubePaths d n q).mp hq).symm) hpq
  · intro p
    exact (Q.descendant p).measurable
public noncomputable def DyadicCube.occupiedPaths {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) (n : ℕ) : Finset (List (Fin d → Bool)) :=
  (cubePaths d n).filter fun p => 0 < μ (Q.descendant p).carrier
theorem DyadicCube.card_occupiedPaths_le {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) (n : ℕ) :
    (Q.occupiedPaths μ n).card ≤ 2^(d*n) := by
  rw [← card_cubePaths]
  exact Finset.card_filter_le _ _
theorem DyadicCube.restrict_occupiedPaths {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) (n : ℕ) :
    μ.restrict Q.carrier =
      ∑ p ∈ Q.occupiedPaths μ n, μ.restrict (Q.descendant p).carrier := by
  rw [Q.restrict_descendants μ n]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hpo
  apply Measure.restrict_eq_zero.mpr
  have hz : ¬ 0 < μ (Q.descendant p).carrier := by
    intro hpos
    exact hpo (Finset.mem_filter.mpr ⟨hp, hpos⟩)
  exact le_antisymm (le_of_not_gt hz) bot_le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.AllDimensionalRegularizationLabels
section
namespace OAI
namespace Falconer.Regularization
public abbrev CellPath (d : ℕ) := List (Fin d → Bool)
variable {d : ℕ}
public noncomputable def labeledChildren (L : Finset (CellPath d)) (f : CellPath d → List ℕ)
    (a b : ℕ) (p : CellPath d) : Finset (CellPath d) := by
  classical
  exact (L.filter fun q => q.take a = p.take a ∧ f q = f p).image (List.take b)
public noncomputable def extendLabel (L : Finset (CellPath d)) (a b : ℕ)
    (f : CellPath d → List ℕ) (p : CellPath d) : List ℕ :=
  Nat.log 2 (labeledChildren L f a b p).card :: f p
public noncomputable def upwardLabels (L : Finset (CellPath d)) :
    List (ℕ × ℕ) → (CellPath d → List ℕ) → CellPath d → List ℕ
  | [], f => f
  | (a,b) :: steps, f => upwardLabels L steps (extendLabel L a b f)
theorem take_eq_of_take_eq {p q : CellPath d} {a c : ℕ}
    (hc : c ≤ a) (h : p.take a = q.take a) : p.take c = q.take c := by
  have := congrArg (List.take c) h
  simpa only [List.take_take, Nat.min_eq_left hc] using this
theorem labeledChildren_eq {L : Finset (CellPath d)} {f : CellPath d → List ℕ}
    {a b : ℕ} {p q : CellPath d} (ha : p.take a = q.take a) (hf : f p = f q) :
    labeledChildren L f a b p = labeledChildren L f a b q := by
  classical
  simp only [labeledChildren, ha, hf]
theorem labeledChildren_nonempty {L : Finset (CellPath d)} (f : CellPath d → List ℕ)
    (a b : ℕ) {p : CellPath d} (hp : p ∈ L) :
    (labeledChildren L f a b p).Nonempty := by
  classical
  exact Finset.image_nonempty.mpr ⟨p, by simp [hp]⟩
theorem extendLabel_old {L : Finset (CellPath d)} {f : CellPath d → List ℕ}
    {a b : ℕ} {p q : CellPath d} (h : extendLabel L a b f p = extendLabel L a b f q) :
    f p = f q := (List.cons.inj h).2
theorem extendLabel_local {L : Finset (CellPath d)} {f : CellPath d → List ℕ}
    {a b : ℕ} {p q : CellPath d} (ha : p.take a = q.take a) :
    extendLabel L a b f p = extendLabel L a b f q ↔ f p = f q := by
  constructor
  · exact extendLabel_old
  · intro hf
    simp only [extendLabel, labeledChildren_eq ha hf, hf]
theorem upwardLabels_old (L : Finset (CellPath d)) (steps : List (ℕ × ℕ))
    (f : CellPath d → List ℕ) {p q : CellPath d}
    (h : upwardLabels L steps f p = upwardLabels L steps f q) : f p = f q := by
  induction steps generalizing f with
  | nil => exact h
  | cons s steps ih => exact extendLabel_old (ih _ h)
theorem upwardLabels_local (L : Finset (CellPath d)) (steps : List (ℕ × ℕ))
    (f : CellPath d → List ℕ) {a : ℕ} (hsteps : ∀ s ∈ steps, s.1 ≤ a)
    {p q : CellPath d} (ha : p.take a = q.take a) :
    upwardLabels L steps f p = upwardLabels L steps f q ↔ f p = f q := by
  induction steps generalizing f with
  | nil => rfl
  | cons s steps ih =>
    rw [upwardLabels, ih _ (fun t ht => hsteps t (by simp [ht]))]
    exact extendLabel_local (take_eq_of_take_eq (hsteps s (by simp)) ha)
theorem final_labeledChildren_eq (L : Finset (CellPath d)) (f : CellPath d → List ℕ)
    (a b : ℕ) (steps : List (ℕ × ℕ)) (hsteps : ∀ s ∈ steps, s.1 ≤ a)
    (p : CellPath d) :
    labeledChildren L (upwardLabels L steps (extendLabel L a b f)) a b p =
      labeledChildren L f a b p := by
  classical
  apply congrArg (Finset.image (List.take b))
  apply Finset.filter_congr
  intro q _
  constructor
  · rintro ⟨ha,hf⟩
    exact ⟨ha, extendLabel_old (upwardLabels_old L steps _ hf)⟩
  · rintro ⟨ha,hf⟩
    exact ⟨ha,(upwardLabels_local L steps _ hsteps ha).mpr
      ((extendLabel_local ha).mpr hf)⟩
theorem final_child_count_bin (L : Finset (CellPath d)) (f : CellPath d → List ℕ)
    (a b : ℕ) (steps : List (ℕ × ℕ)) (hsteps : ∀ s ∈ steps, s.1 ≤ a)
    {p q : CellPath d}
    (hclass : upwardLabels L steps (extendLabel L a b f) p =
      upwardLabels L steps (extendLabel L a b f) q) :
    Nat.log 2 (labeledChildren L (upwardLabels L steps (extendLabel L a b f)) a b p).card =
      Nat.log 2 (labeledChildren L (upwardLabels L steps (extendLabel L a b f)) a b q).card := by
  rw [final_labeledChildren_eq L f a b steps hsteps,
    final_labeledChildren_eq L f a b steps hsteps]
  exact (List.cons.inj (upwardLabels_old L steps _ hclass)).1
theorem final_child_count_bounds (L : Finset (CellPath d)) (f : CellPath d → List ℕ)
    (a b : ℕ) (steps : List (ℕ × ℕ)) (hsteps : ∀ s ∈ steps, s.1 ≤ a)
    {p q : CellPath d} (hq : q ∈ L)
    (hclass : upwardLabels L steps (extendLabel L a b f) p =
      upwardLabels L steps (extendLabel L a b f) q) :
    let F := upwardLabels L steps (extendLabel L a b f)
    let B := 2 ^ Nat.log 2 (labeledChildren L F a b p).card
    0 < B ∧ B ≤ (labeledChildren L F a b q).card ∧
      (labeledChildren L F a b q).card < 2 * B := by
  dsimp only
  rw [final_child_count_bin L f a b steps hsteps hclass]
  have hp := Finset.card_pos.mpr (labeledChildren_nonempty
    (upwardLabels L steps (extendLabel L a b f)) a b hq)
  refine ⟨by positivity, Nat.pow_log_le_self 2 (by omega), ?_⟩
  simpa only [pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by omega : 1 < 2)
    (labeledChildren L (upwardLabels L steps (extendLabel L a b f)) a b q).card
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.AllDimensionalRegularizationCardinality
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
theorem labeledChildren_subset_extensions {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N) (f : CellPath d → List ℕ)
    (p : CellPath d) :
    labeledChildren L f a b p ⊆ (cubePaths d (b-a)).image (fun q => p.take a ++ q) := by
  classical
  intro c hc
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hq,ha,_⟩ := Finset.mem_filter.mp hq
  have hlen : q.length = N := (mem_cubePaths d N q).mp (hL hq)
  refine Finset.mem_image.mpr ⟨(q.take b).drop a, ?_, ?_⟩
  · simp only [mem_cubePaths, List.length_drop, List.length_take, hlen,
      Nat.min_eq_left hbN]
  · have he := List.take_append_drop a (q.take b)
    simpa only [List.take_take, Nat.min_eq_left hab, ha] using he
theorem labeledChildren_card_le {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N) (f : CellPath d → List ℕ)
    (p : CellPath d) : (labeledChildren L f a b p).card ≤ 2 ^ (d*(b-a)) :=
  (Finset.card_le_card (labeledChildren_subset_extensions hab hbN hL f p)).trans
    (Finset.card_image_le.trans_eq (card_cubePaths d (b-a)))
theorem child_bin_le {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N) (f : CellPath d → List ℕ)
    (p : CellPath d) : Nat.log 2 (labeledChildren L f a b p).card ≤ d*(b-a) := by
  have hc := labeledChildren_card_le hab hbN hL f p
  have := Nat.log_mono_right (b := 2) hc
  simpa only [Nat.log_pow (by decide : 1 < 2)] using this
theorem extendLabel_card_le {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N) (f : CellPath d → List ℕ) :
    (L.image (extendLabel L a b f)).card ≤ (d*(b-a)+1) * (L.image f).card := by
  classical
  let S := (Finset.range (d*(b-a)+1)).product (L.image f)
  have hs : L.image (extendLabel L a b f) ⊆ S.image (fun z => z.1 :: z.2) := by
    intro T hT
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_image.mpr ⟨(Nat.log 2 (labeledChildren L f a b p).card, f p),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (child_bin_le hab hbN hL f p)),
        Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩,rfl⟩
  calc
    _ ≤ (S.image (fun z => z.1 :: z.2)).card := Finset.card_le_card hs
    _ ≤ S.card := Finset.card_image_le
    _ = _ := by simp [S]
theorem upwardLabels_card_le {N : ℕ} {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (steps : List (ℕ × ℕ)) (hsteps : ∀ s ∈ steps, s.1 ≤ s.2 ∧ s.2 ≤ N)
    (f : CellPath d → List ℕ) :
    (L.image (upwardLabels L steps f)).card ≤ (d*N+1)^steps.length * (L.image f).card := by
  classical
  induction steps generalizing f with
  | nil => simp [upwardLabels]
  | cons s steps ih =>
    have hs := hsteps s (List.mem_cons_self)
    have htail := ih (fun entry hentry => hsteps entry (List.mem_cons_of_mem _ hentry))
      (extendLabel L s.1 s.2 f)
    have hone := extendLabel_card_le hs.1 hs.2 hL f
    have hbound : d*(s.2-s.1)+1 ≤ d*N+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left d ((Nat.sub_le s.2 s.1).trans hs.2)) 1
    calc
      _ ≤ (d*N+1)^steps.length * (L.image (extendLabel L s.1 s.2 f)).card := htail
      _ ≤ (d*N+1)^steps.length * ((d*N+1)*(L.image f).card) :=
        Nat.mul_le_mul_left _ (hone.trans (Nat.mul_le_mul_right _ hbound))
      _ = _ := by simp only [List.length_cons, pow_succ, Nat.mul_assoc]
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularizationClasses
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def leafUnion (Q : DyadicCube d) (L : Finset (CellPath d)) : Set (Space d) :=
  ⋃ p ∈ L, (Q.descendant p).carrier
theorem leafUnion_measurable (Q : DyadicCube d) (L : Finset (CellPath d)) :
    MeasurableSet (leafUnion Q L) :=
  Finset.measurableSet_biUnion _ (fun p _ => (Q.descendant p).measurable)
theorem leafUnion_subset (Q : DyadicCube d) (_hQ : 0 < Q.side)
    (L : Finset (CellPath d)) : leafUnion Q L ⊆ Q.carrier := by
  intro z hz
  obtain ⟨p,_,hp⟩ := mem_iUnion₂.mp hz
  exact Q.descendant_subset p hp
theorem leafUnion_mono (Q : DyadicCube d) {L T : Finset (CellPath d)}
    (h : L ⊆ T) : leafUnion Q L ⊆ leafUnion Q T := by
  intro z hz
  obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨p,h hp,hz⟩
theorem leafUnion_all (Q : DyadicCube d) (hQ : 0 < Q.side) (N : ℕ) :
    leafUnion Q (cubePaths d N) = Q.carrier := by
  apply Subset.antisymm (leafUnion_subset Q hQ _)
  intro z hz
  obtain ⟨p,hp,hz⟩ := Q.mem_descendant_at_depth N hz
  exact mem_iUnion₂.mpr ⟨p,hp,hz⟩
theorem leafUnion_disjoint (Q : DyadicCube d) (_hQ : 0 < Q.side) {N : ℕ}
    {L T : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (hT : T ⊆ cubePaths d N) (h : Disjoint L T) :
    Disjoint (leafUnion Q L) (leafUnion Q T) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨p,hp,hzp⟩ := mem_iUnion₂.mp hz
  obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hz'
  have hne : p ≠ q := by
    intro he; subst q; exact Finset.disjoint_left.mp h hp hq
  exact Set.disjoint_left.mp (Q.descendants_disjoint
    ((mem_cubePaths _ _ _).mp (hL hp) |>.trans ((mem_cubePaths _ _ _).mp (hT hq)).symm)
    hne) hzp hzq
theorem measure_leafUnion (Q : DyadicCube d) (_hQ : 0 < Q.side) (μ : Measure (Space d))
    {N : ℕ} {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N) :
    μ (leafUnion Q L) = ∑ p ∈ L, μ (Q.descendant p).carrier := by
  apply measure_biUnion_finset
  · intro p hp q hq hne
    exact Q.descendants_disjoint
      (((mem_cubePaths _ _ _).mp (hL hp)).trans ((mem_cubePaths _ _ _).mp (hL hq)).symm)
      hne
  · intro p _; exact (Q.descendant p).measurable
public noncomputable def retainedLeaves (Q : DyadicCube d) (μ : Measure (Space d)) (N : ℕ)
    (t : ℝ≥0∞) : Finset (CellPath d) := by
  classical
  exact (cubePaths d N).filter fun p => t ≤ μ (Q.descendant p).carrier
theorem discarded_leaves_mass (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) (N : ℕ) (t : ℝ≥0∞) :
    μ (leafUnion Q (cubePaths d N \ retainedLeaves Q μ N t)) ≤ (2 : ℝ≥0∞)^(d*N) * t := by
  classical
  rw [measure_leafUnion Q hQ μ Finset.sdiff_subset]
  calc
    _ ≤ ∑ _p ∈ cubePaths d N \ retainedLeaves Q μ N t, t := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := Finset.mem_sdiff.mp hp
      have : ¬ t ≤ μ (Q.descendant p).carrier := by
        intro ht
        exact hp'.2 (Finset.mem_filter.mpr ⟨hp'.1,ht⟩)
      exact (lt_of_not_ge this).le
    _ ≤ (2 : ℝ≥0∞)^(d*N) * t := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_left
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (le_of_eq (card_cubePaths d N))
public noncomputable def classLeaves (L : Finset (CellPath d))
    (f : CellPath d → List ℕ) (T : List ℕ) : Finset (CellPath d) := by
  classical
  exact L.filter fun p => f p = T
public noncomputable def classMeasure (Q : DyadicCube d) (μ : Measure (Space d))
    (L : Finset (CellPath d)) (f : CellPath d → List ℕ) (T : List ℕ) :
    Measure (Space d) := μ.restrict (leafUnion Q (classLeaves L f T))
theorem classLeaves_disjoint (L : Finset (CellPath d))
    (f : CellPath d → List ℕ) {T U : List ℕ} (h : T ≠ U) :
    Disjoint (classLeaves L f T) (classLeaves L f U) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact h ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
theorem leafUnion_classes (Q : DyadicCube d) (L : Finset (CellPath d))
    (f : CellPath d → List ℕ) :
    (⋃ T ∈ L.image f, leafUnion Q (classLeaves L f T)) = leafUnion Q L := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨T,_,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨p,(Finset.mem_filter.mp hp).1,hz⟩
  · intro hz
    obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨f p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,
      mem_iUnion₂.mpr ⟨p,by simp [classLeaves,hp],hz⟩⟩
theorem class_mass_sum (Q : DyadicCube d) (hQ : 0 < Q.side) (μ : Measure (Space d))
    {N : ℕ} {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (f : CellPath d → List ℕ) :
    (∑ T ∈ L.image f, classMeasure Q μ L f T univ) = μ (leafUnion Q L) := by
  classical
  simp only [classMeasure, Measure.restrict_apply_univ]
  rw [← leafUnion_classes Q L f]
  symm
  apply measure_biUnion_finset
  · intro T _ U _ hne
    exact leafUnion_disjoint Q hQ (fun _ hp => hL (Finset.mem_filter.mp hp).1)
      (fun _ hp => hL (Finset.mem_filter.mp hp).1) (classLeaves_disjoint L f hne)
  · intro T _; exact leafUnion_measurable Q _
theorem discarded_classes_mass (Q : DyadicCube d) (μ : Measure (Space d))
    (L : Finset (CellPath d)) (f : CellPath d → List ℕ)
    (t : ℝ≥0∞) :
    μ (⋃ T ∈ (L.image f).filter (fun T => classMeasure Q μ L f T univ < t),
      leafUnion Q (classLeaves L f T)) ≤ ((L.image f).card : ℝ≥0∞) * t := by
  classical
  calc
    _ ≤ ∑ T ∈ (L.image f).filter (fun T => classMeasure Q μ L f T univ < t),
        μ (leafUnion Q (classLeaves L f T)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _T ∈ (L.image f).filter (fun T => classMeasure Q μ L f T univ < t), t := by
      apply Finset.sum_le_sum
      intro T hT
      simpa only [classMeasure, Measure.restrict_apply_univ] using (Finset.mem_filter.mp hT).2.le
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_left
      exact_mod_cast (Finset.card_filter_le (s := L.image f)
        (fun T => classMeasure Q μ L f T univ < t))
public noncomputable def normalizedClass (Q : DyadicCube d) (μ : Measure (Space d))
    (L : Finset (CellPath d)) (f : CellPath d → List ℕ) (T : List ℕ) :
    Measure (Space d) := (classMeasure Q μ L f T univ)⁻¹ • classMeasure Q μ L f T
theorem normalizedClass_probability (Q : DyadicCube d) (μ : Measure (Space d))
    [IsFiniteMeasure μ] (L : Finset (CellPath d))
    (f : CellPath d → List ℕ) (T : List ℕ)
    (h : classMeasure Q μ L f T univ ≠ 0) :
    IsProbabilityMeasure (normalizedClass Q μ L f T) := by
  constructor
  simp only [normalizedClass, Measure.smul_apply, smul_eq_mul]
  apply ENNReal.inv_mul_cancel h
  simp only [classMeasure, Measure.restrict_apply_univ]
  exact measure_ne_top _ _
theorem normalizedClass_apply (Q : DyadicCube d) (μ : Measure (Space d))
    (L : Finset (CellPath d)) (f : CellPath d → List ℕ) (T : List ℕ)
    (S : Set (Space d)) :
    normalizedClass Q μ L f T S =
      (μ (leafUnion Q (classLeaves L f T)))⁻¹ *
        μ (S ∩ leafUnion Q (classLeaves L f T)) := by
  simp only [normalizedClass, classMeasure, univ_inter,
    Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply' (leafUnion_measurable Q _)]
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.LeafMassBins
section
namespace OAI
namespace Falconer.Regularization
open MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def massBinCandidates (d N : ℕ) (w : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range ((d+2)*N+1)).filter fun k => (2:ℝ)^k ≤ (2:ℝ)^((d+2)*N)*w
public noncomputable def leafMassBin (d N : ℕ) (w : ℝ) : ℕ :=
  if h : (massBinCandidates d N w).Nonempty then (massBinCandidates d N w).max' h else 0
theorem massBinCandidates_nonempty {N : ℕ} {w : ℝ}
    (hw : 1 ≤ (2:ℝ)^((d+2)*N)*w) : (massBinCandidates d N w).Nonempty := by
  classical
  exact ⟨0,by simp [massBinCandidates,hw]⟩
theorem leafMassBin_le (N : ℕ) (w : ℝ) : leafMassBin d N w ≤ (d+2)*N := by
  classical
  unfold leafMassBin
  split_ifs with h
  · exact Nat.le_of_lt_succ (Finset.mem_range.mp
      (Finset.mem_filter.mp ((massBinCandidates d N w).max'_mem h)).1)
  · omega
theorem leafMassBin_lower {N : ℕ} {w : ℝ} (hw : 1 ≤ (2:ℝ)^((d+2)*N)*w) :
    (2:ℝ)^(leafMassBin d N w) ≤ (2:ℝ)^((d+2)*N)*w := by
  classical
  unfold leafMassBin
  rw [dif_pos (massBinCandidates_nonempty hw)]
  exact (Finset.mem_filter.mp ((massBinCandidates d N w).max'_mem (massBinCandidates_nonempty hw))).2
theorem leafMassBin_upper {N : ℕ} {w : ℝ} (hw : w ≤ 1) :
    (2:ℝ)^((d+2)*N)*w < (2:ℝ)^(leafMassBin d N w+1) := by
  classical
  by_cases hk : leafMassBin d N w < (d+2)*N
  · by_contra h
    have hm : leafMassBin d N w+1 ∈ massBinCandidates d N w := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),not_lt.mp h⟩
    have hh : leafMassBin d N w+1 ≤ leafMassBin d N w := by
      conv_rhs => rw [leafMassBin, dif_pos ⟨_,hm⟩]
      exact Finset.le_max' _ _ hm
    omega
  · have he : leafMassBin d N w = (d+2)*N := by have := leafMassBin_le (d := d) N w; omega
    rw [he, pow_succ]
    have hp : 0 < (2:ℝ)^((d+2)*N) := by positivity
    nlinarith
public noncomputable def leafBinEndpoint (d N k : ℕ) : ℝ := (2:ℝ)^k / (2:ℝ)^((d+2)*N)
theorem leafBinEndpoint_pos (N k : ℕ) : 0 < leafBinEndpoint d N k := by
  unfold leafBinEndpoint; positivity
theorem leaf_mass_bin_bounds {N : ℕ} {w : ℝ}
    (hlo : 1 ≤ (2:ℝ)^((d+2)*N)*w) (hhi : w ≤ 1) :
    leafBinEndpoint d N (leafMassBin d N w) ≤ w ∧
      w < 2 * leafBinEndpoint d N (leafMassBin d N w) := by
  have hp : 0 < (2:ℝ)^((d+2)*N) := by positivity
  constructor
  · exact (div_le_iff₀ hp).mpr (by simpa [mul_comm] using leafMassBin_lower hlo)
  · have hu := leafMassBin_upper (d := d) (N := N) hhi
    rw [pow_succ] at hu
    unfold leafBinEndpoint
    rw [← mul_div_assoc]
    exact (lt_div_iff₀ hp).mpr (by simpa only [mul_comm] using hu)
public noncomputable def sourceLeafLabel (Q : DyadicCube d) (μ : Measure (Space d)) (N : ℕ)
    (p : CellPath d) : List ℕ := [leafMassBin d N (μ (Q.descendant p).carrier).toReal]
theorem sourceLeafLabel_card_le (Q : DyadicCube d) (μ : Measure (Space d)) (N : ℕ)
    (L : Finset (CellPath d)) : (L.image (sourceLeafLabel Q μ N)).card ≤ (d+2)*N+1 := by
  classical
  have hs : L.image (sourceLeafLabel Q μ N) ⊆
      (Finset.range ((d+2)*N+1)).image (fun k => [k]) := by
    intro T hT
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_image.mpr ⟨leafMassBin d N (μ (Q.descendant p).carrier).toReal,
      Finset.mem_range.mpr (by have := leafMassBin_le (d := d) N (μ (Q.descendant p).carrier).toReal; omega),rfl⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))
theorem retained_leaf_mass_bin_bounds (Q : DyadicCube d) (μ : Measure (Space d))
    [IsProbabilityMeasure μ] (N : ℕ) {p : CellPath d}
    (hp : p ∈ retainedLeaves Q μ N ((2:ℝ≥0∞)^((d+2)*N))⁻¹) :
    let w := (μ (Q.descendant p).carrier).toReal
    leafBinEndpoint d N (leafMassBin d N w) ≤ w ∧ w < 2*leafBinEndpoint d N (leafMassBin d N w) := by
  have hm := (Finset.mem_filter.mp hp).2
  have ht := ENNReal.toReal_mono (measure_ne_top μ _) hm
  simp only [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at ht
  have hp : 0 < (2:ℝ)^((d+2)*N) := by positivity
  apply leaf_mass_bin_bounds
  · exact (inv_le_iff_one_le_mul₀' hp).mp ht
  · have hh : μ (Q.descendant p).carrier ≤ 1 := prob_le_one
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.one_ne_top).mpr hh
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BlockRegularization
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
public abbrev blockDepth (N B i : ℕ) : ℕ := N-i*B
public noncomputable def blockLabel (L : Finset (CellPath d)) (N B : ℕ)
    (f : CellPath d → List ℕ) : ℕ → CellPath d → List ℕ
  | 0 => f
  | i+1 => extendLabel L (blockDepth N B (i+1)) (blockDepth N B i) (blockLabel L N B f i)
theorem blockDepth_antitone (N B : ℕ) : Antitone (blockDepth N B) := by
  intro i j hij
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_right B hij) N
theorem blockDepth_gap (N B i : ℕ) : blockDepth N B i - blockDepth N B (i+1) ≤ B := by
  dsimp only [blockDepth]
  rw [Nat.add_mul, one_mul]
  omega
theorem blockDepth_terminal (N : ℕ) {B : ℕ} (hB : 0 < B) :
    blockDepth N B (N/B+1) = 0 := by
  have h := Nat.lt_mul_div_succ N hB
  simp only [blockDepth]
  rw [Nat.mul_comm] at h
  omega
theorem blockLabel_old (L : Finset (CellPath d)) (N B : ℕ) (f : CellPath d → List ℕ)
    {i j : ℕ} (hij : i ≤ j) {p q : CellPath d}
    (he : blockLabel L N B f j p = blockLabel L N B f j q) :
    blockLabel L N B f i p = blockLabel L N B f i q := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact he
  | succ j ih =>
    by_cases heq : i = j+1
    · simpa only [heq] using he
    · exact ih (by omega) (extendLabel_old he)
theorem blockLabel_local (L : Finset (CellPath d)) (N B : ℕ) (f : CellPath d → List ℕ)
    {i j a : ℕ} (hij : i ≤ j) (ha : blockDepth N B i ≤ a)
    {p q : CellPath d} (hpq : p.take a = q.take a) :
    blockLabel L N B f j p = blockLabel L N B f j q ↔
      blockLabel L N B f i p = blockLabel L N B f i q := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    by_cases heq : i = j+1
    · subst i; rfl
    · have hji : i ≤ j := by omega
      rw [blockLabel, extendLabel_local (take_eq_of_take_eq
        ((blockDepth_antitone N B (by omega : i ≤ j+1)).trans ha) hpq)]
      exact ih hji
theorem block_final_children (L : Finset (CellPath d)) (N B : ℕ) (f : CellPath d → List ℕ)
    {i K : ℕ} (hi : i < K) (p : CellPath d) :
    labeledChildren L (blockLabel L N B f K)
      (blockDepth N B (i+1)) (blockDepth N B i) p =
    labeledChildren L (blockLabel L N B f i)
      (blockDepth N B (i+1)) (blockDepth N B i) p := by
  classical
  apply congrArg (Finset.image (List.take (blockDepth N B i)))
  apply Finset.filter_congr
  intro q _
  constructor
  · rintro ⟨ha,hf⟩
    exact ⟨ha,blockLabel_old L N B f (by omega) hf⟩
  · rintro ⟨ha,hf⟩
    refine ⟨ha,(blockLabel_local L N B f (by omega : i+1 ≤ K) le_rfl ha).mpr ?_⟩
    exact (extendLabel_local ha).mpr hf
theorem block_final_bin_eq (L : Finset (CellPath d)) (N B : ℕ) (f : CellPath d → List ℕ)
    {i K : ℕ} (hi : i < K) {p q : CellPath d}
    (hclass : blockLabel L N B f K p = blockLabel L N B f K q) :
    Nat.log 2 (labeledChildren L (blockLabel L N B f K)
      (blockDepth N B (i+1)) (blockDepth N B i) p).card =
    Nat.log 2 (labeledChildren L (blockLabel L N B f K)
      (blockDepth N B (i+1)) (blockDepth N B i) q).card := by
  rw [block_final_children L N B f hi,block_final_children L N B f hi]
  exact (List.cons.inj (blockLabel_old L N B f (by omega : i+1 ≤ K) hclass)).1
theorem blockLabel_card_le {L : Finset (CellPath d)} {N : ℕ} (hL : L ⊆ cubePaths d N)
    (B : ℕ) (f : CellPath d → List ℕ) (K : ℕ) :
    (L.image (blockLabel L N B f K)).card ≤ (d*N+1)^K * (L.image f).card := by
  classical
  induction K with
  | zero => simp [blockLabel]
  | succ K ih =>
    have hs := extendLabel_card_le (blockDepth_antitone N B (Nat.le_succ K))
      (Nat.sub_le N (K*B)) hL (blockLabel L N B f K)
    have hb : d*(blockDepth N B K-blockDepth N B (K+1))+1 ≤ d*N+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left d ((Nat.sub_le _ _).trans (Nat.sub_le N (K*B)))) 1
    calc
      _ ≤ (d*N+1) * (L.image (blockLabel L N B f K)).card :=
        hs.trans (Nat.mul_le_mul_right _ hb)
      _ ≤ (d*N+1)*((d*N+1)^K*(L.image f).card) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ac_rfl
public noncomputable def regularizationLeaves (Q : DyadicCube d) (μ : MeasureTheory.Measure (Space d))
    (N : ℕ) : Finset (CellPath d) := retainedLeaves Q μ N ((2:ENNReal)^((d+2)*N))⁻¹
public noncomputable def regularizationLabel (Q : DyadicCube d) (μ : MeasureTheory.Measure (Space d))
    (N B : ℕ) : CellPath d → List ℕ :=
  blockLabel (regularizationLeaves Q μ N) N B (sourceLeafLabel Q μ N) (N/B+1)
theorem regularization_label_count (Q : DyadicCube d) (μ : MeasureTheory.Measure (Space d))
    (N B : ℕ) :
    ((regularizationLeaves Q μ N).image (regularizationLabel Q μ N B)).card ≤
      (d*N+1)^(N/B+1) * ((d+2)*N+1) := by
  classical
  exact (blockLabel_card_le (Finset.filter_subset _ _) B (sourceLeafLabel Q μ N) _).trans
    (Nat.mul_le_mul_left _ (sourceLeafLabel_card_le Q μ N _))
theorem regularization_label_mass_bin (Q : DyadicCube d) (μ : MeasureTheory.Measure (Space d))
    (N B : ℕ) {p q : CellPath d}
    (h : regularizationLabel Q μ N B p = regularizationLabel Q μ N B q) :
    leafMassBin d N (μ (Q.descendant p).carrier).toReal =
      leafMassBin d N (μ (Q.descendant q).carrier).toReal := by
  have := blockLabel_old (regularizationLeaves Q μ N) N B (sourceLeafLabel Q μ N)
    (Nat.zero_le (N/B+1)) h
  exact List.singleton_inj.mp this
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularizationSelection
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def regularizationIndex (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (t : ℝ≥0∞) : Finset (List ℕ) :=
  ((regularizationLeaves Q μ N).image (regularizationLabel Q μ N B)).filter
    (fun T => t ≤ classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T univ)
public noncomputable def regularizationSet (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (T : List ℕ) : Set (Space d) :=
  leafUnion Q (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T)
theorem regularizationSet_measurable (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (T : List ℕ) : MeasurableSet (regularizationSet Q μ N B T) :=
  leafUnion_measurable Q _
theorem regularizationIndex_card (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (t : ℝ≥0∞) :
    (regularizationIndex Q μ N B t).card ≤ (d*N+1)^(N/B+1)*((d+2)*N+1) :=
  (Finset.card_filter_le _ _).trans (regularization_label_count Q μ N B)
theorem regularizationSet_disjoint (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) (N B : ℕ) {T U : List ℕ} (h : T ≠ U) :
    Disjoint (regularizationSet Q μ N B T) (regularizationSet Q μ N B U) :=
  leafUnion_disjoint Q hQ
    (fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
    (fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
    (classLeaves_disjoint _ _ h)
theorem regularizationSet_mass (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (t : ℝ≥0∞) {T : List ℕ} (hT : T ∈ regularizationIndex Q μ N B t) :
    t ≤ μ (regularizationSet Q μ N B T) := by
  simpa only [regularizationSet,classMeasure,Measure.restrict_apply_univ] using (Finset.mem_filter.mp hT).2
theorem regularization_small_leaves_mass (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) (N : ℕ) :
    μ (leafUnion Q (cubePaths d N \ regularizationLeaves Q μ N)) ≤ ((2 : ℝ≥0∞)^(2*N))⁻¹ := by
  apply (discarded_leaves_mass Q hQ μ N ((2 : ℝ≥0∞)^((d+2)*N))⁻¹).trans_eq
  rw [Nat.add_mul,pow_add,ENNReal.mul_inv (by simp) (by simp),← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp),one_mul]
theorem regularization_discarded_mass (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) (N B : ℕ) (t : ℝ≥0∞) :
    μ (Q.carrier \ ⋃ T ∈ regularizationIndex Q μ N B t, regularizationSet Q μ N B T) ≤
      ((2 : ℝ≥0∞)^(2*N))⁻¹ + ((d*N+1)^(N/B+1)*((d+2)*N+1) : ℕ)*t := by
  let L := regularizationLeaves Q μ N
  let f := regularizationLabel Q μ N B
  let bad := (L.image f).filter (fun T => classMeasure Q μ L f T univ < t)
  have hsub : (Q.carrier \ ⋃ T ∈ regularizationIndex Q μ N B t, regularizationSet Q μ N B T) ⊆
      leafUnion Q (cubePaths d N \ L) ∪ ⋃ T ∈ bad, leafUnion Q (classLeaves L f T) := by
    intro x hx
    obtain ⟨p,hp,hxp⟩ := Q.mem_descendant_at_depth N hx.1
    by_cases hpL : p ∈ L
    · have hf : f p ∈ L.image f := Finset.mem_image.mpr ⟨p,hpL,rfl⟩
      by_cases hb : classMeasure Q μ L f (f p) univ < t
      · exact Or.inr (mem_iUnion₂.mpr ⟨f p,Finset.mem_filter.mpr ⟨hf,hb⟩,
          mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hpL,rfl⟩,hxp⟩⟩)
      · have hi : f p ∈ regularizationIndex Q μ N B t :=
          Finset.mem_filter.mpr ⟨hf,le_of_not_gt hb⟩
        exact (hx.2 (mem_iUnion₂.mpr ⟨f p,hi,
          mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hpL,rfl⟩,hxp⟩⟩)).elim
    · exact Or.inl (mem_iUnion₂.mpr ⟨p,Finset.mem_sdiff.mpr ⟨hp,hpL⟩,hxp⟩)
  apply (measure_mono hsub).trans (measure_union_le _ _ |>.trans ?_)
  apply add_le_add (regularization_small_leaves_mass Q hQ μ N)
  dsimp only [bad]
  apply (discarded_classes_mass Q μ L f t).trans
  exact mul_le_mul' (by exact_mod_cast regularization_label_count Q μ N B) le_rfl
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularizationCount
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem regularization_count_polynomial (Q : DyadicCube d) (μ : Measure (Space d))
    {N H : ℕ} (hH : 0 < H) (hNH : H ≤ N) (hdN : d+3 ≤ N) (t : ℝ≥0∞) :
    (regularizationIndex Q μ N (N/H) t).card ≤ N^(4*H+2) := by
  have hN : 1 ≤ N := by omega
  have h₁ : d*N+1 ≤ N^2 := by nlinarith
  have h₂ : (d+2)*N+1 ≤ N^2 := by nlinarith
  have hb := (PlanarFalconer.division_blocks_control hH hNH).2
  calc
    _ ≤ (d*N+1)^(N/(N/H)+1)*((d+2)*N+1) := regularizationIndex_card Q μ N (N/H) t
    _ ≤ (N^2)^(2*H)*N^2 := Nat.mul_le_mul
      ((Nat.pow_le_pow_left h₁ _).trans (Nat.pow_le_pow_right (by positivity) hb)) h₂
    _ = N^(4*H+2) := by rw [← pow_mul,← pow_add]; congr 1; omega
theorem regularization_discarded_global (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) (hcarry : μ Q.carrierᶜ = 0)
    {N H : ℕ} (hH : 0 < H) (hNH : H ≤ N) (hdN : d+3 ≤ N) (t : ℝ≥0∞) :
    μ (⋃ T ∈ regularizationIndex Q μ N (N/H) t, regularizationSet Q μ N (N/H) T)ᶜ ≤
      ((2:ℝ≥0∞)^(2*N))⁻¹ + (N^(4*H+2):ℕ)*t := by
  let U := ⋃ T ∈ regularizationIndex Q μ N (N/H) t, regularizationSet Q μ N (N/H) T
  have hsub : Uᶜ ⊆ (Q.carrier \ U) ∪ Q.carrierᶜ := by
    intro x hx
    by_cases h : x ∈ Q.carrier
    · exact Or.inl ⟨h,hx⟩
    · exact Or.inr h
  have hc : (d*N+1)^(N/(N/H)+1)*((d+2)*N+1) ≤ N^(4*H+2) := by
    have hN : 1 ≤ N := by omega
    have h₁ : d*N+1 ≤ N^2 := by nlinarith
    have h₂ : (d+2)*N+1 ≤ N^2 := by nlinarith
    have hb := (PlanarFalconer.division_blocks_control hH hNH).2
    calc
      _ ≤ (N^2)^(2*H)*N^2 := Nat.mul_le_mul
        ((Nat.pow_le_pow_left h₁ _).trans (Nat.pow_le_pow_right (by positivity) hb)) h₂
      _ = _ := by rw [← pow_mul,← pow_add]; congr 1; omega
  calc
    _ ≤ μ (Q.carrier \ U) + μ Q.carrierᶜ := (measure_mono hsub).trans (measure_union_le _ _)
    _ = μ (Q.carrier \ U) := by rw [hcarry,add_zero]
    _ ≤ ((2:ℝ≥0∞)^(2*N))⁻¹ + ((d*N+1)^(N/(N/H)+1)*((d+2)*N+1):ℕ)*t :=
      regularization_discarded_mass Q hQ μ N (N/H) t
    _ ≤ _ := add_le_add le_rfl (mul_le_mul' (by exact_mod_cast hc) le_rfl)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PrefixCounting
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
public noncomputable def prefixFiber (C : Finset (CellPath d)) (a : ℕ) (P : CellPath d) : Finset (CellPath d) := by
  classical
  exact C.filter fun q => q.take a = P
public noncomputable def prefixChildren (C : Finset (CellPath d)) (a b : ℕ) (P : CellPath d) :
    Finset (CellPath d) := (prefixFiber C a P).image (List.take b)
theorem prefixFiber_zero (C : Finset (CellPath d)) : prefixFiber C 0 [] = C := by
  classical
  simp [prefixFiber]
theorem prefixFiber_leaf {N : ℕ} {C : Finset (CellPath d)} (hC : C ⊆ cubePaths d N)
    {p : CellPath d} (hp : p ∈ C) : prefixFiber C N p = {p} := by
  classical
  ext q
  have hlen {path : CellPath d} (hpath : path ∈ C) : path.length = N :=
    (mem_cubePaths d N path).mp (hC hpath)
  simp only [prefixFiber, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hq,he⟩
    simpa only [← hlen hq, List.take_length] using he
  · intro he; subst q
    exact ⟨hp,by rw [← hlen hp,List.take_length]⟩
theorem prefixFiber_nonempty {C : Finset (CellPath d)} {a : ℕ} {P : CellPath d}
    (hP : P ∈ C.image (List.take a)) : (prefixFiber C a P).Nonempty := by
  classical
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hP
  exact ⟨q,by simp [prefixFiber,hq]⟩
theorem prefixChildren_mem_image {C : Finset (CellPath d)} {a b : ℕ} {P q : CellPath d}
    (hq : q ∈ prefixChildren C a b P) : q ∈ C.image (List.take b) := by
  classical
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
  exact Finset.mem_image.mpr ⟨r,(Finset.mem_filter.mp hr).1,rfl⟩
theorem prefixFiber_parent_filter {C : Finset (CellPath d)} {a b : ℕ} (hab : a ≤ b)
    {P c : CellPath d} (hc : c ∈ prefixChildren C a b P) :
    (prefixFiber C a P).filter (fun q => q.take b = c) = prefixFiber C b c := by
  classical
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hc
  have hr := (Finset.mem_filter.mp hr).2
  ext q
  simp only [prefixFiber, Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hq,he⟩
    exact ⟨⟨hq,(take_eq_of_take_eq hab he).trans hr⟩,he⟩
theorem prefixFiber_card_sum {C : Finset (CellPath d)} {a b : ℕ} (hab : a ≤ b)
    (P : CellPath d) :
    (prefixFiber C a P).card =
      ∑ c ∈ prefixChildren C a b P, (prefixFiber C b c).card := by
  classical
  rw [Finset.card_eq_sum_card_image (List.take b) (prefixFiber C a P)]
  apply Finset.sum_congr rfl
  intro c hc
  rw [prefixFiber_parent_filter hab hc]
theorem prefixFiber_count_bounds {C : Finset (CellPath d)} {a b lo hi B : ℕ}
    (hab : a ≤ b) (P : CellPath d)
    (hbranch : B ≤ (prefixChildren C a b P).card ∧ (prefixChildren C a b P).card ≤ 2*B)
    (hchild : ∀ c ∈ prefixChildren C a b P,
      lo ≤ (prefixFiber C b c).card ∧ (prefixFiber C b c).card ≤ hi) :
    B*lo ≤ (prefixFiber C a P).card ∧ (prefixFiber C a P).card ≤ 2*B*hi := by
  classical
  rw [prefixFiber_card_sum hab]
  constructor
  · calc
      B*lo ≤ (prefixChildren C a b P).card*lo := Nat.mul_le_mul_right _ hbranch.1
      _ = ∑ _c ∈ prefixChildren C a b P, lo := by simp
      _ ≤ _ := Finset.sum_le_sum (fun c hc => (hchild c hc).1)
  · calc
      _ ≤ ∑ _c ∈ prefixChildren C a b P, hi := Finset.sum_le_sum (fun c hc => (hchild c hc).2)
      _ = (prefixChildren C a b P).card*hi := by simp
      _ ≤ 2*B*hi := Nat.mul_le_mul_right _ hbranch.2
theorem prefixChildren_class_eq (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (a b : ℕ) {T : List ℕ} {p : CellPath d} (hp : p ∈ classLeaves L F T) :
    prefixChildren (classLeaves L F T) a b (p.take a) = labeledChildren L F a b p := by
  classical
  have hFp := (Finset.mem_filter.mp hp).2
  apply congrArg (Finset.image (List.take b))
  ext q
  simp only [prefixFiber, classLeaves, Finset.mem_filter, hFp]
  tauto
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BlockLeafCounts
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
public noncomputable def blockBin (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B i : ℕ) (p : CellPath d) : ℕ :=
  2 ^ Nat.log 2 (labeledChildren L F (blockDepth N B (i+1)) (blockDepth N B i) p).card
public noncomputable def blockProduct (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B i : ℕ) (p : CellPath d) : ℕ := ∏ j ∈ Finset.range i, blockBin L F N B j p
theorem blockBin_pos (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B i : ℕ) (p : CellPath d) : 0 < blockBin L F N B i p := by
  unfold blockBin; positivity
theorem blockProduct_pos (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B i : ℕ) (p : CellPath d) : 0 < blockProduct L F N B i p := by
  exact Finset.prod_pos (fun j _ => blockBin_pos L F N B j p)
theorem blockBin_le {N : ℕ} {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (F : CellPath d → List ℕ) (B i : ℕ) (p : CellPath d) :
    blockBin L F N B i p ≤ 2 ^ (d*(blockDepth N B i-blockDepth N B (i+1))) := by
  have hlog := child_bin_le (blockDepth_antitone N B (Nat.le_succ i)) (Nat.sub_le _ _) hL F p
  have hp := Nat.pow_le_pow_right (by omega : 0 < 2) hlog
  simpa only [blockBin] using hp
theorem blockClass_child_bounds (L : Finset (CellPath d)) (N B : ℕ) (f : CellPath d → List ℕ)
    {K i : ℕ} (hi : i < K) (p : CellPath d)
    {P : CellPath d}
    (hP : P ∈ (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)).image
      (List.take (blockDepth N B (i+1)))) :
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    blockBin L F N B i p ≤ (prefixChildren C (blockDepth N B (i+1)) (blockDepth N B i) P).card ∧
      (prefixChildren C (blockDepth N B (i+1)) (blockDepth N B i) P).card ≤ 2*blockBin L F N B i p := by
  classical
  dsimp only
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hP
  rw [prefixChildren_class_eq L _ _ _ hq]
  have hqL := (Finset.mem_filter.mp hq).1
  have hclass := (Finset.mem_filter.mp hq).2
  unfold blockBin
  rw [block_final_bin_eq L N B f hi hclass.symm]
  have hpos := Finset.card_pos.mpr (labeledChildren_nonempty
    (blockLabel L N B f K) (blockDepth N B (i+1)) (blockDepth N B i) hqL)
  refine ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos), ?_⟩
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2)
    (labeledChildren L (blockLabel L N B f K) (blockDepth N B (i+1)) (blockDepth N B i) q).card
  simpa only [pow_succ, Nat.mul_comm] using hu.le
theorem blockClass_leaf_count {N : ℕ} {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (B : ℕ) (f : CellPath d → List ℕ) (K : ℕ) (p : CellPath d)
    {i : ℕ} (hi : i ≤ K) {P : CellPath d}
    (hP : P ∈ (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)).image
      (List.take (blockDepth N B i))) :
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    blockProduct L F N B i p ≤ (prefixFiber C (blockDepth N B i) P).card ∧
      (prefixFiber C (blockDepth N B i) P).card ≤ 2^i * blockProduct L F N B i p := by
  classical
  let F := blockLabel L N B f K
  let C := classLeaves L F (F p)
  have hC : C ⊆ cubePaths d N := fun q hq => hL (Finset.mem_filter.mp hq).1
  change blockProduct L F N B i p ≤ (prefixFiber C (blockDepth N B i) P).card ∧
    (prefixFiber C (blockDepth N B i) P).card ≤ 2^i * blockProduct L F N B i p
  change P ∈ C.image (List.take (blockDepth N B i)) at hP
  induction i generalizing P with
  | zero =>
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hP
    have hlen : q.length = N := (mem_cubePaths _ _ _).mp (hC hq)
    simp only [blockDepth, Nat.zero_mul, Nat.sub_zero, ← hlen, List.take_length]
    rw [show q.length = N from hlen, prefixFiber_leaf hC hq]
    simp [blockProduct]
  | succ i ih =>
    have hb := blockClass_child_bounds L N B f (by omega : i < K) p hP
    have hc := prefixFiber_count_bounds (blockDepth_antitone N B (Nat.le_succ i)) P hb
      (fun c hc => ih (by omega) (prefixChildren_mem_image hc))
    dsimp only [blockProduct] at hc ⊢
    rw [Finset.prod_range_succ]
    constructor
    · simpa only [Nat.mul_comm] using hc.1
    · have hh := hc.2
      convert hh using 1
      ring
theorem blockClass_root_count {N : ℕ} {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    {B : ℕ} (hB : 0 < B) (f : CellPath d → List ℕ) {p : CellPath d} (hp : p ∈ L) :
    let K := N/B+1
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    blockProduct L F N B K p ≤ C.card ∧ C.card ≤ 2^K * blockProduct L F N B K p := by
  classical
  have hpC : p ∈ classLeaves L (blockLabel L N B f (N/B+1)) (blockLabel L N B f (N/B+1) p) := by
    simp [classLeaves,hp]
  have hc := blockClass_leaf_count hL B f (N/B+1) p (le_refl (N/B+1))
    (P := []) (by rw [blockDepth_terminal N hB]; exact Finset.mem_image.mpr ⟨p,hpC,rfl⟩)
  simpa only [blockDepth_terminal N hB, prefixFiber_zero] using hc
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.PrefixMass
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
open Set MeasureTheory
open scoped ENNReal
theorem descendant_subset_take (Q : DyadicCube d) (_hQ : 0 < Q.side)
    (p : CellPath d) (a : ℕ) : (Q.descendant p).carrier ⊆ (Q.descendant (p.take a)).carrier := by
  have he := Q.descendant_append (p.take a) (p.drop a)
  rw [List.take_append_drop] at he
  rw [he]
  exact (Q.descendant (p.take a)).descendant_subset _
theorem leafUnion_inter_prefix (Q : DyadicCube d) (hQ : 0 < Q.side)
    {N a : ℕ} (ha : a ≤ N) {C : Finset (CellPath d)} (hC : C ⊆ cubePaths d N)
    {P : CellPath d} (hP : P.length = a) :
    (Q.descendant P).carrier ∩ leafUnion Q C = leafUnion Q (prefixFiber C a P) := by
  classical
  ext z
  constructor
  · rintro ⟨hzP,hzC⟩
    obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hzC
    have hqN := (mem_cubePaths _ _ _).mp (hC hq)
    have hlen : (q.take a).length = P.length := by simp [List.length_take,hqN,ha,hP]
    have he : q.take a = P := by
      by_contra hne
      exact Set.disjoint_left.mp (Q.descendants_disjoint hlen hne)
        (descendant_subset_take Q hQ q a hzq) hzP
    exact mem_iUnion₂.mpr ⟨q,by simp [prefixFiber,hq,he],hzq⟩
  · intro hz
    obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hz
    obtain ⟨hq,he⟩ := Finset.mem_filter.mp hq
    refine ⟨?_,mem_iUnion₂.mpr ⟨q,hq,hzq⟩⟩
    rw [← he]
    exact descendant_subset_take Q hQ q a hzq
theorem restriction_prefix_mass (Q : DyadicCube d) (hQ : 0 < Q.side) (μ : Measure (Space d))
    {N a : ℕ} (ha : a ≤ N) {C : Finset (CellPath d)} (hC : C ⊆ cubePaths d N)
    {P : CellPath d} (hP : P.length = a) :
    (μ.restrict (leafUnion Q C)) (Q.descendant P).carrier =
      ∑ q ∈ prefixFiber C a P, μ (Q.descendant q).carrier := by
  rw [Measure.restrict_apply (Q.descendant P).measurable,
    leafUnion_inter_prefix Q hQ ha hC hP]
  exact measure_leafUnion Q hQ μ (fun q hq => hC (Finset.mem_filter.mp hq).1)
theorem restriction_prefix_mass_real (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {N a : ℕ} (ha : a ≤ N) {C : Finset (CellPath d)} (hC : C ⊆ cubePaths d N)
    {P : CellPath d} (hP : P.length = a) :
    ((μ.restrict (leafUnion Q C)) (Q.descendant P).carrier).toReal =
      ∑ q ∈ prefixFiber C a P, (μ (Q.descendant q).carrier).toReal := by
  rw [restriction_prefix_mass Q hQ μ ha hC hP, ENNReal.toReal_sum]
  intro q _
  exact measure_ne_top _ _
theorem restriction_prefix_mass_bounds (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {N a : ℕ} (ha : a ≤ N) {C : Finset (CellPath d)} (hC : C ⊆ cubePaths d N)
    {P : CellPath d} (hP : P.length = a) {s : ℝ}
    (hm : ∀ q ∈ C, s ≤ (μ (Q.descendant q).carrier).toReal ∧
      (μ (Q.descendant q).carrier).toReal ≤ 2*s) :
    (prefixFiber C a P).card * s ≤
      ((μ.restrict (leafUnion Q C)) (Q.descendant P).carrier).toReal ∧
    ((μ.restrict (leafUnion Q C)) (Q.descendant P).carrier).toReal ≤
      (prefixFiber C a P).card * (2*s) := by
  rw [restriction_prefix_mass_real Q hQ μ ha hC hP]
  constructor
  · calc
      _ = ∑ _q ∈ prefixFiber C a P, s := by simp
      _ ≤ _ := Finset.sum_le_sum fun q hq => (hm q (Finset.mem_filter.mp hq).1).1
  · calc
      _ ≤ ∑ _q ∈ prefixFiber C a P, 2*s :=
        Finset.sum_le_sum fun q hq => (hm q (Finset.mem_filter.mp hq).1).2
      _ = _ := by simp
theorem restriction_total_mass_real (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {N : ℕ} {C : Finset (CellPath d)} (hC : C ⊆ cubePaths d N) :
    (μ (leafUnion Q C)).toReal = ∑ q ∈ C, (μ (Q.descendant q).carrier).toReal := by
  rw [measure_leafUnion Q hQ μ hC, ENNReal.toReal_sum]
  intro q _; exact measure_ne_top _ _
theorem restriction_total_mass_bounds (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {N : ℕ} {C : Finset (CellPath d)} (hC : C ⊆ cubePaths d N) {s : ℝ}
    (hm : ∀ q ∈ C, s ≤ (μ (Q.descendant q).carrier).toReal ∧
      (μ (Q.descendant q).carrier).toReal ≤ 2*s) :
    C.card*s ≤ (μ (leafUnion Q C)).toReal ∧
      (μ (leafUnion Q C)).toReal ≤ C.card*(2*s) := by
  rw [restriction_total_mass_real Q hQ μ hC]
  constructor
  · calc
      _ = ∑ _q ∈ C, s := by simp
      _ ≤ _ := Finset.sum_le_sum fun q hq => (hm q hq).1
  · calc
      _ ≤ ∑ _q ∈ C, 2*s := Finset.sum_le_sum fun q hq => (hm q hq).2
      _ = _ := by simp
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.RegularizedMass
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
open MeasureTheory Set
open scoped ENNReal
theorem regularization_class_leaf_bounds (Q : DyadicCube d) (μ : Measure (Space d))
    [IsProbabilityMeasure μ] (N B : ℕ) {p : CellPath d}
    (_hp : p ∈ regularizationLeaves Q μ N) :
    let L := regularizationLeaves Q μ N
    let F := regularizationLabel Q μ N B
    let s := leafBinEndpoint d N (leafMassBin d N (μ (Q.descendant p).carrier).toReal)
    0 < s ∧ ∀ q ∈ classLeaves L F (F p),
      s ≤ (μ (Q.descendant q).carrier).toReal ∧ (μ (Q.descendant q).carrier).toReal ≤ 2*s := by
  refine ⟨leafBinEndpoint_pos _ _,?_⟩
  intro q hq
  obtain ⟨hq,hF⟩ := Finset.mem_filter.mp hq
  have hb := retained_leaf_mass_bin_bounds Q μ N hq
  have he := regularization_label_mass_bin Q μ N B hF
  dsimp only at hb ⊢
  rw [he] at hb
  exact ⟨hb.1,hb.2.le⟩
theorem ratio_bounds_of_mass_bounds {x t s u v C : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) (hC : 0 < C)
    (hx : u*s ≤ x ∧ x ≤ C*u*s) (ht : v*s ≤ t ∧ t ≤ C*v*s) :
    (u/v)/C ≤ x/t ∧ x/t ≤ C*(u/v) := by
  have htpos : 0 < t := (mul_pos hv hs).trans_le ht.1
  have hxn : 0 ≤ x := (mul_pos hu hs).le.trans hx.1
  constructor
  · have hh : (u*s)/(C*v*s) ≤ x/t := div_le_div₀ hxn hx.1 htpos ht.2
    rw [mul_div_mul_right _ _ hs.ne'] at hh
    simpa only [div_div, mul_comm C v] using hh
  · have hh : x/t ≤ (C*u*s)/(v*s) := div_le_div₀ (by positivity) hx.2 (mul_pos hv hs) ht.1
    simpa only [mul_div_mul_right _ _ hs.ne', mul_div_assoc] using hh
theorem regularization_grid_mass_bounds (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] (N : ℕ) {B : ℕ} (hB : 0 < B)
    {p : CellPath d} (hp : p ∈ regularizationLeaves Q μ N)
    {i : ℕ} (hi : i ≤ N/B+1) {P : CellPath d}
    (hP : P ∈ (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
      (regularizationLabel Q μ N B p)).image (List.take (blockDepth N B i))) :
    let L := regularizationLeaves Q μ N
    let F := regularizationLabel Q μ N B
    let K := N/B+1
    let M := (blockProduct L F N B i p : ℝ) / (blockProduct L F N B K p : ℝ)
    let ρ := normalizedClass Q μ L F (F p)
    M/(2:ℝ)^(K+1) ≤ (ρ (Q.descendant P).carrier).toReal ∧
      (ρ (Q.descendant P).carrier).toReal ≤ (2:ℝ)^(K+1)*M := by
  classical
  let L := regularizationLeaves Q μ N
  let F := regularizationLabel Q μ N B
  let K := N/B+1
  let C := classLeaves L F (F p)
  let s := leafBinEndpoint d N (leafMassBin d N (μ (Q.descendant p).carrier).toReal)
  have hL : L ⊆ cubePaths d N := Finset.filter_subset _ _
  have hC : C ⊆ cubePaths d N := fun q hq => hL (Finset.mem_filter.mp hq).1
  have hleaf := regularization_class_leaf_bounds Q μ N B hp
  have hs : 0 < s := hleaf.1
  have hm : ∀ q ∈ C, s ≤ (μ (Q.descendant q).carrier).toReal ∧
      (μ (Q.descendant q).carrier).toReal ≤ 2*s := hleaf.2
  have hlen : P.length = blockDepth N B i := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hP
    have hqN := (mem_cubePaths _ _ _).mp (hC hq)
    simp [List.length_take,hqN]
  have hc := blockClass_leaf_count hL B (sourceLeafLabel Q μ N) K p hi hP
  have hr := blockClass_root_count hL hB (sourceLeafLabel Q μ N) hp
  change blockProduct L F N B i p ≤ (prefixFiber C (blockDepth N B i) P).card ∧
    (prefixFiber C (blockDepth N B i) P).card ≤ 2^i*blockProduct L F N B i p at hc
  change blockProduct L F N B K p ≤ C.card ∧ C.card ≤ 2^K*blockProduct L F N B K p at hr
  have hmass := restriction_prefix_mass_bounds Q hQ μ (Nat.sub_le _ _) hC hlen hm
  have htotal := restriction_total_mass_bounds Q hQ μ hC hm
  have hpow : (2:ℝ)^i ≤ (2:ℝ)^K := by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hi
  have hu : 0 < (blockProduct L F N B i p : ℝ) := by exact_mod_cast blockProduct_pos L F N B i p
  have hv : 0 < (blockProduct L F N B K p : ℝ) := by exact_mod_cast blockProduct_pos L F N B K p
  have hci : (blockProduct L F N B i p : ℝ) ≤ (prefixFiber C (blockDepth N B i) P).card ∧
    (prefixFiber C (blockDepth N B i) P).card ≤ (2:ℝ)^i*(blockProduct L F N B i p : ℝ) := by
    exact_mod_cast hc
  have hcr : (blockProduct L F N B K p : ℝ) ≤ C.card ∧
    (C.card : ℝ) ≤ (2:ℝ)^K*(blockProduct L F N B K p : ℝ) := by exact_mod_cast hr
  have hx : (blockProduct L F N B i p : ℝ)*s ≤
      ((μ.restrict (leafUnion Q C)) (Q.descendant P).carrier).toReal ∧
      ((μ.restrict (leafUnion Q C)) (Q.descendant P).carrier).toReal ≤
        (2:ℝ)^(K+1)*(blockProduct L F N B i p : ℝ)*s := by
    constructor
    · exact (mul_le_mul_of_nonneg_right hci.1 hs.le).trans hmass.1
    · have hc' := hci.2.trans (mul_le_mul_of_nonneg_right hpow hu.le)
      have hh := hmass.2.trans (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 2*s))
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hh
  have ht : (blockProduct L F N B K p : ℝ)*s ≤ (μ (leafUnion Q C)).toReal ∧
      (μ (leafUnion Q C)).toReal ≤ (2:ℝ)^(K+1)*(blockProduct L F N B K p : ℝ)*s := by
    constructor
    · exact (mul_le_mul_of_nonneg_right hcr.1 hs.le).trans htotal.1
    · have hh := htotal.2.trans (mul_le_mul_of_nonneg_right hcr.2 (by positivity : 0 ≤ 2*s))
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hh
  have hh := ratio_bounds_of_mass_bounds hs hu hv (by positivity) hx ht
  dsimp only
  simpa only [normalizedClass, classMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv,
    mul_comm] using hh
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.AllDimensionalOccupiedClasses
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
open MeasureTheory Set
open scoped ENNReal
theorem normalizedClass_real (Q : DyadicCube d) (μ : Measure (Space d))
    (L : Finset (CellPath d)) (F : CellPath d → List ℕ) (T : List ℕ) (S : Set (Space d)) :
    (normalizedClass Q μ L F T S).toReal =
      ((μ.restrict (leafUnion Q (classLeaves L F T))) S).toReal /
        (μ (leafUnion Q (classLeaves L F T))).toReal := by
  simp only [normalizedClass,classMeasure,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply_univ,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]
theorem normalizedClass_occupied_prefix (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) {N n : ℕ} (hn : n ≤ N) {L : Finset (CellPath d)}
    (hL : L ⊆ cubePaths d N) (F : CellPath d → List ℕ) (T : List ℕ)
    {P : CellPath d} (hP : P.length = n)
    (hp : 0 < (normalizedClass Q μ L F T (Q.descendant P).carrier).toReal) :
    P ∈ (classLeaves L F T).image (List.take n) := by
  classical
  have hC : classLeaves L F T ⊆ cubePaths d N := fun q hq => hL (Finset.mem_filter.mp hq).1
  have hne : (prefixFiber (classLeaves L F T) n P).Nonempty := by
    by_contra he
    have hz : prefixFiber (classLeaves L F T) n P = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    rw [normalizedClass_real,restriction_prefix_mass Q hQ μ hn hC hP,hz] at hp
    simp at hp
  obtain ⟨q,hq⟩ := hne
  obtain ⟨hq,he⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_image.mpr ⟨q,hq,he⟩
theorem regularization_class_positive (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] (N B : ℕ) {p : CellPath d}
    (hp : p ∈ regularizationLeaves Q μ N) :
    0 < (classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
      (regularizationLabel Q μ N B p) univ).toReal := by
  classical
  let L := regularizationLeaves Q μ N
  let F := regularizationLabel Q μ N B
  let C := classLeaves L F (F p)
  have hm := regularization_class_leaf_bounds Q μ N B hp
  have hpC : p ∈ C := Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hC : C ⊆ cubePaths d N := fun q hq =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hcount : 0 < (C.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p,hpC⟩
  have hh := restriction_total_mass_bounds Q hQ μ hC hm.2
  simpa only [classMeasure, Measure.restrict_apply_univ] using (mul_pos hcount hm.1).trans_le hh.1
theorem regularization_class_probability (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] (N B : ℕ) {p : CellPath d}
    (hp : p ∈ regularizationLeaves Q μ N) :
    IsProbabilityMeasure (normalizedClass Q μ (regularizationLeaves Q μ N)
      (regularizationLabel Q μ N B) (regularizationLabel Q μ N B p)) := by
  apply normalizedClass_probability
  intro he
  have hh := regularization_class_positive Q hQ μ N B hp
  rw [he,ENNReal.toReal_zero] at hh
  exact (lt_irrefl 0) hh
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileInterpolation
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
public noncomputable def intervalRamp (a b u : ℝ) : ℝ := min u b - min u a
theorem intervalRamp_increment {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) :
    0 ≤ intervalRamp a b v - intervalRamp a b u ∧
      intervalRamp a b v - intervalRamp a b u ≤ v-u := by
  unfold intervalRamp
  simp only [min_def]
  split_ifs <;> constructor <;> linarith
public noncomputable def finiteRampProfile (d c : ℕ → ℝ) (K : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range K, c i * intervalRamp (d (i+1)) (d i) u
theorem finiteRampProfile_continuous (d c : ℕ → ℝ) (K : ℕ) :
    Continuous (finiteRampProfile d c K) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((continuous_id.min continuous_const).sub
    (continuous_id.min continuous_const))
theorem intervalRamp_sum (d : ℕ → ℝ) (K : ℕ) (u : ℝ) :
    (∑ i ∈ Finset.range K, intervalRamp (d (i+1)) (d i) u) = min u (d 0)-min u (d K) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ,ih]; unfold intervalRamp; ring
theorem finiteRampProfile_zero (d c : ℕ → ℝ) (K : ℕ) (hd : ∀ i, 0 ≤ d i) :
    finiteRampProfile d c K 0 = 0 := by
  simp [finiteRampProfile,intervalRamp, min_eq_left (hd _)]
theorem finiteRampProfile_increment (d c : ℕ → ℝ) (K : ℕ) {N C u v : ℝ}
    (hd : Antitone d) (h0 : d 0 = N) (hK : d K = 0)
    (hc : ∀ i < K, 0 ≤ c i ∧ c i ≤ C)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N) :
    0 ≤ finiteRampProfile d c K v - finiteRampProfile d c K u ∧
      finiteRampProfile d c K v - finiteRampProfile d c K u ≤ C*(v-u) := by
  have he : finiteRampProfile d c K v - finiteRampProfile d c K u =
      ∑ i ∈ Finset.range K, c i * (intervalRamp (d (i+1)) (d i) v -
        intervalRamp (d (i+1)) (d i) u) := by
    simp only [finiteRampProfile, ← Finset.sum_sub_distrib, mul_sub]
  rw [he]
  have hr (i : ℕ) := intervalRamp_increment (hd (Nat.le_succ i)) huv
  constructor
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hc i (Finset.mem_range.mp hi)).1 (hr i).1
  · calc
      _ ≤ ∑ i ∈ Finset.range K, C * (intervalRamp (d (i+1)) (d i) v -
          intervalRamp (d (i+1)) (d i) u) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
          (hc i (Finset.mem_range.mp hi)).2 (hr i).1
      _ = C*(v-u) := by
        rw [← Finset.mul_sum,Finset.sum_sub_distrib,intervalRamp_sum,intervalRamp_sum,h0,hK]
        rw [min_eq_left hv,min_eq_right (hu.trans huv),min_eq_left (huv.trans hv),min_eq_right hu]
        ring
public noncomputable def blockSlope (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B i : ℕ) (p : CellPath d) : ℝ :=
  (Nat.log 2 (labeledChildren L F (blockDepth N B (i+1)) (blockDepth N B i) p).card : ℝ) /
    (N:ℝ) / ((blockDepth N B i : ℝ)-(blockDepth N B (i+1) : ℝ))
public noncomputable def regularizedProfile (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B K : ℕ) (p : CellPath d) : ℝ → ℝ :=
  finiteRampProfile (fun i => (blockDepth N B i : ℝ)) (fun i => blockSlope L F N B i p) K
theorem blockSlope_bounds {N : ℕ} (hN : 0 < N) {L : Finset (CellPath d)}
    (hL : L ⊆ cubePaths d N) (F : CellPath d → List ℕ) (B i : ℕ) (p : CellPath d) :
    0 ≤ blockSlope L F N B i p ∧ blockSlope L F N B i p ≤ (d:ℝ)/(N:ℝ) := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hd := blockDepth_antitone N B (Nat.le_succ i)
  have hd' : (blockDepth N B (i+1):ℝ) ≤ (blockDepth N B i:ℝ) := by exact_mod_cast hd
  have hb := child_bin_le hd (Nat.sub_le _ _) hL F p
  have hb' : (Nat.log 2 (labeledChildren L F (blockDepth N B (i+1))
      (blockDepth N B i) p).card:ℝ) ≤ (d:ℝ)*((blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ)) := by
    have hbR : (Nat.log 2 (labeledChildren L F (blockDepth N B (i+1))
        (blockDepth N B i) p).card:ℝ) ≤ ((d*(blockDepth N B i-blockDepth N B (i+1)):ℕ):ℝ) := by
      exact_mod_cast hb
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hd] using hbR
  unfold blockSlope
  constructor
  · positivity
  · by_cases he : (blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ) = 0
    · rw [he,div_zero]; positivity
    · have hp : 0 < (blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ) := lt_of_le_of_ne (sub_nonneg.mpr hd') (Ne.symm he)
      apply (div_le_iff₀ hp).mpr
      apply (div_le_iff₀ hN').mpr
      have heq : (d:ℝ)/(N:ℝ)*((blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ))*(N:ℝ) =
          (d:ℝ)*((blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ)) := by
        field_simp [hN'.ne']
      rw [heq]
      exact hb'
theorem regularizedProfile_continuous (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B K : ℕ) (p : CellPath d) : Continuous (regularizedProfile L F N B K p) :=
  finiteRampProfile_continuous _ _ _
theorem regularizedProfile_zero (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B K : ℕ) (p : CellPath d) : regularizedProfile L F N B K p 0 = 0 :=
  finiteRampProfile_zero _ _ _ (fun _ => Nat.cast_nonneg _)
theorem regularizedProfile_increment {N : ℕ} (hN : 0 < N) {L : Finset (CellPath d)}
    (hL : L ⊆ cubePaths d N) (F : CellPath d → List ℕ) {B : ℕ} (hB : 0 < B)
    (p : CellPath d) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N) :
    0 ≤ regularizedProfile L F N B (N/B+1) p v - regularizedProfile L F N B (N/B+1) p u ∧
      regularizedProfile L F N B (N/B+1) p v - regularizedProfile L F N B (N/B+1) p u ≤
        (d:ℝ)*(v-u)/(N:ℝ) := by
  have hh := finiteRampProfile_increment (fun i => (blockDepth N B i:ℝ))
    (fun i => blockSlope L F N B i p) (N/B+1)
    (fun _ _ h => Nat.cast_le.mpr (blockDepth_antitone N B h)) (by simp [blockDepth])
    (by simp [blockDepth_terminal N hB]) (fun i _ => blockSlope_bounds hN hL F B i p) hu huv hv
  simpa only [regularizedProfile, div_mul_eq_mul_div] using hh
theorem regularizedProfile_adjusted_increment {N : ℕ} (hN : 0 < N)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (F : CellPath d → List ℕ) {B : ℕ} (hB : 0 < B) (p : CellPath d)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N) :
    |(regularizedProfile L F N B (N/B+1) p v-(d:ℝ)/2*v/N)-
      (regularizedProfile L F N B (N/B+1) p u-(d:ℝ)/2*u/N)| ≤ (d:ℝ)/2*(v-u)/N := by
  have hh := regularizedProfile_increment hN hL F hB p hu huv hv
  have he : (regularizedProfile L F N B (N/B+1) p v-(d:ℝ)/2*v/N)-
      (regularizedProfile L F N B (N/B+1) p u-(d:ℝ)/2*u/N) =
      (regularizedProfile L F N B (N/B+1) p v-regularizedProfile L F N B (N/B+1) p u)-
        (d:ℝ)/2*(v-u)/N := by ring
  rw [he]
  apply abs_le.mpr
  have hhalf : (d:ℝ)*(v-u)/N = 2*((d:ℝ)/2*(v-u)/N) := by ring
  rw [hhalf] at hh
  constructor <;> linarith [hh.1,hh.2]
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileGrid
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
theorem intervalRamp_at_upper {a b : ℝ} (hab : a ≤ b) : intervalRamp a b b = b-a := by
  simp [intervalRamp,min_eq_right hab]
theorem intervalRamp_at_lower {a b : ℝ} (hab : a ≤ b) : intervalRamp a b a = 0 := by
  simp [intervalRamp,min_eq_left hab]
theorem intervalRamp_of_le {a b u : ℝ} (hab : a ≤ b) (hu : u ≤ a) : intervalRamp a b u = 0 := by
  simp [intervalRamp,min_eq_left hu,min_eq_left (hu.trans hab)]
theorem intervalRamp_of_ge {a b u : ℝ} (hab : a ≤ b) (hu : b ≤ u) : intervalRamp a b u = b-a := by
  simp [intervalRamp,min_eq_right hu,min_eq_right (hab.trans hu)]
theorem finiteRampProfile_block_difference (d c : ℕ → ℝ) (hd : Antitone d)
    {K i : ℕ} (hi : i < K) :
    finiteRampProfile d c K (d i) - finiteRampProfile d c K (d (i+1)) =
      c i*(d i-d (i+1)) := by
  classical
  simp only [finiteRampProfile, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · rw [intervalRamp_at_upper (hd (Nat.le_succ i)), intervalRamp_at_lower (hd (Nat.le_succ i))]
    ring
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [intervalRamp_of_le (hd (Nat.le_succ j)) (hd (by omega : j+1 ≤ i)),
        intervalRamp_of_le (hd (Nat.le_succ j)) (hd (by omega : j+1 ≤ i+1))]
      ring
    · rw [intervalRamp_of_ge (hd (Nat.le_succ j)) (hd (by omega : i ≤ j)),
        intervalRamp_of_ge (hd (Nat.le_succ j)) (hd (by omega : i+1 ≤ j))]
      ring
  · intro h; exact (h (Finset.mem_range.mpr hi)).elim
theorem finiteRampProfile_knots_telescope (d c : ℕ → ℝ) (hd : Antitone d)
    {K i : ℕ} (hi : i ≤ K) :
    (∑ j ∈ Finset.range i, c j*(d j-d (j+1))) =
      finiteRampProfile d c K (d 0) - finiteRampProfile d c K (d i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ,ih (by omega)]
    rw [← finiteRampProfile_block_difference d c hd (by omega : i < K)]
    ring
theorem blockSlope_mul_gap {N : ℕ} {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (F : CellPath d → List ℕ) (B i : ℕ) (p : CellPath d) :
    blockSlope L F N B i p * ((blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ)) =
      (Nat.log 2 (labeledChildren L F (blockDepth N B (i+1)) (blockDepth N B i) p).card:ℝ)/(N:ℝ) := by
  have hd := blockDepth_antitone N B (Nat.le_succ i)
  have hb := child_bin_le hd (Nat.sub_le _ _) hL F p
  by_cases he : (blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ) = 0
  · have he' : blockDepth N B i = blockDepth N B (i+1) := by exact_mod_cast sub_eq_zero.mp he
    have hk : Nat.log 2 (labeledChildren L F (blockDepth N B (i+1)) (blockDepth N B i) p).card = 0 := by
      exact Nat.eq_zero_of_le_zero (hb.trans_eq (by rw [he',Nat.sub_self,Nat.mul_zero]))
    simp [blockSlope,hk]
  · unfold blockSlope
    exact div_mul_cancel₀ _ he
public noncomputable def blockLogProduct (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B i : ℕ) (p : CellPath d) : ℕ :=
  ∑ j ∈ Finset.range i,
    Nat.log 2 (labeledChildren L F (blockDepth N B (j+1)) (blockDepth N B j) p).card
theorem blockProduct_eq_pow (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B i : ℕ) (p : CellPath d) : blockProduct L F N B i p = 2 ^ blockLogProduct L F N B i p := by
  unfold blockProduct blockBin blockLogProduct
  rw [← Finset.prod_pow_eq_pow_sum]
theorem regularizedProfile_grid {N : ℕ} {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (F : CellPath d → List ℕ) {B : ℕ} (hB : 0 < B) (p : CellPath d)
    {i : ℕ} (hi : i ≤ N/B+1) :
    regularizedProfile L F N B (N/B+1) p (blockDepth N B i) =
      ((blockLogProduct L F N B (N/B+1) p:ℝ)-(blockLogProduct L F N B i p:ℝ))/(N:ℝ) := by
  let d := fun i => (blockDepth N B i:ℝ)
  let c := fun i => blockSlope L F N B i p
  have hd : Antitone d := fun _ _ h => Nat.cast_le.mpr (blockDepth_antitone N B h)
  have htel (j : ℕ) (hj : j ≤ N/B+1) := finiteRampProfile_knots_telescope d c hd hj
  have hsum (j : ℕ) : (∑ k ∈ Finset.range j, c k*(d k-d (k+1))) =
      (blockLogProduct L F N B j p:ℝ)/(N:ℝ) := by
    unfold c d
    simp only [blockSlope_mul_gap hL F B _ p, ← Finset.sum_div, blockLogProduct, Nat.cast_sum]
  have hi' := htel i hi
  have hK := htel (N/B+1) le_rfl
  rw [hsum] at hi' hK
  have hz : finiteRampProfile d c (N/B+1) (d (N/B+1)) = 0 := by
    change regularizedProfile L F N B (N/B+1) p _ = 0
    rw [show d (N/B+1) = 0 by simp [d,blockDepth_terminal N hB], regularizedProfile_zero]
  rw [hz] at hK
  change finiteRampProfile d c (N/B+1) (d i) = _
  rw [sub_div]
  linarith
theorem regularizedProfile_reference_grid {N : ℕ} (hN : 0 < N)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (F : CellPath d → List ℕ) {B : ℕ} (hB : 0 < B) (p : CellPath d)
    {i : ℕ} (hi : i ≤ N/B+1) :
    ((2:ℝ)^N) ^ (-regularizedProfile L F N B (N/B+1) p (blockDepth N B i)) =
      (blockProduct L F N B i p:ℝ)/(blockProduct L F N B (N/B+1) p:ℝ) := by
  rw [regularizedProfile_grid hL F hB p hi, blockProduct_eq_pow,blockProduct_eq_pow]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rw [← Real.rpow_natCast (2:ℝ) N, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (N:ℝ) * -(((blockLogProduct L F N B (N/B+1) p:ℝ)-(blockLogProduct L F N B i p:ℝ))/(N:ℝ)) =
      (blockLogProduct L F N B i p:ℝ)-(blockLogProduct L F N B (N/B+1) p:ℝ) := by field_simp; ring
  rw [he,Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_natCast,Real.rpow_natCast]
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.IntermediateProfiles
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
open MeasureTheory
open scoped ENNReal
public noncomputable def sourceProfile (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (p : CellPath d) : ℝ → ℝ :=
  regularizedProfile (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) N B (N/B+1) p
public noncomputable def sourceClass (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (p : CellPath d) : Measure (Space d) :=
  normalizedClass Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
    (regularizationLabel Q μ N B p)
theorem sourceClass_grid_comparison (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {p : CellPath d} (hp : p ∈ regularizationLeaves Q μ N)
    {i : ℕ} (hi : i ≤ N/B+1) {P : CellPath d}
    (hP : P ∈ (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
      (regularizationLabel Q μ N B p)).image (List.take (blockDepth N B i))) :
    (((2:ℝ)^N)^(-sourceProfile Q μ N B p (blockDepth N B i)))/(2:ℝ)^(N/B+2) ≤
      (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ∧
    (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ≤
      (2:ℝ)^(N/B+2)*(((2:ℝ)^N)^(-sourceProfile Q μ N B p (blockDepth N B i))) := by
  classical
  rw [sourceProfile,regularizedProfile_reference_grid hN (show regularizationLeaves Q μ N ⊆ cubePaths d N from Finset.filter_subset _ _)
    (regularizationLabel Q μ N B) hB p hi]
  exact regularization_grid_mass_bounds Q hQ μ N hB hp hi hP
theorem profile_bracket_mass_bound {R C lam m₀ mₙ m₁ x₀ xₙ x₁ : ℝ}
    (hR : 1 ≤ R) (hC : 0 < C) (hCL : C ≤ R^lam)
    (hml : m₁-mₙ ≤ (d:ℝ)*lam) (hmu : mₙ-m₀ ≤ (d:ℝ)*lam)
    (hlo : R^(-m₁)/C ≤ x₁) (hhi : x₀ ≤ C*R^(-m₀))
    (hxl : x₁ ≤ xₙ) (hxu : xₙ ≤ x₀) :
    R^(-((d:ℝ)+1)*lam)*R^(-mₙ) ≤ xₙ ∧ xₙ ≤ R^(((d:ℝ)+1)*lam)*R^(-mₙ) := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  constructor
  · apply le_trans ?_ (hlo.trans hxl)
    apply (le_div_iff₀ hC).mpr
    calc
      R^(-((d:ℝ)+1)*lam)*R^(-mₙ)*C ≤ R^(-((d:ℝ)+1)*lam)*R^(-mₙ)*R^lam :=
        mul_le_mul_of_nonneg_left hCL (by positivity)
      _ = R^(-(d:ℝ)*lam-mₙ) := by rw [← Real.rpow_add hRp,← Real.rpow_add hRp]; congr 1; ring
      _ ≤ R^(-m₁) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  · apply le_trans (hxu.trans hhi)
    calc
      C*R^(-m₀) ≤ R^lam*R^(-m₀) := mul_le_mul_of_nonneg_right hCL (by positivity)
      _ = R^(lam-m₀) := by rw [← Real.rpow_add hRp]; rfl
      _ ≤ R^(((d:ℝ)+1)*lam-mₙ) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
      _ = R^(((d:ℝ)+1)*lam)*R^(-mₙ) := Real.rpow_add hRp _ _
theorem sourceProfile_short_increment (Q : DyadicCube d) (μ : Measure (Space d))
    {N B : ℕ} (hN : 0 < N) (hB : 0 < B) (p : CellPath d) {lam u v : ℝ}
    (hwidth : (B:ℝ) ≤ lam*(N:ℝ)) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N)
    (hshort : v-u ≤ B) :
    sourceProfile Q μ N B p v-sourceProfile Q μ N B p u ≤ (d:ℝ)*lam := by
  classical
  have hh := regularizedProfile_increment hN (show regularizationLeaves Q μ N ⊆ cubePaths d N from Finset.filter_subset _ _)
    (regularizationLabel Q μ N B) hB p hu huv hv
  apply hh.2.trans
  apply (div_le_iff₀ (by exact_mod_cast hN : 0 < (N:ℝ))).mpr
  have hmul₁ := mul_le_mul_of_nonneg_left hwidth (Nat.cast_nonneg d)
  have hmul₂ := mul_le_mul_of_nonneg_left hshort (Nat.cast_nonneg d)
  nlinarith
theorem sourceClass_all_depth_comparison (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam : ℝ} (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p : CellPath d} (hp : p ∈ regularizationLeaves Q μ N)
    {n : ℕ} (hn : n ≤ N) {P : CellPath d}
    (hP : P ∈ (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
      (regularizationLabel Q μ N B p)).image (List.take n)) :
    ((2:ℝ)^N)^(-((d:ℝ)+1)*lam)*((2:ℝ)^N)^(-sourceProfile Q μ N B p n) ≤
      (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ∧
    (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ≤
      ((2:ℝ)^N)^(((d:ℝ)+1)*lam)*((2:ℝ)^N)^(-sourceProfile Q μ N B p n) := by
  classical
  let i := (N-n)/B
  have hb := PlanarFalconer.blockDepth_brackets hn hB
  change i < N/B+1 ∧ blockDepth N B (i+1) ≤ n ∧ n ≤ blockDepth N B i ∧
    blockDepth N B i-n ≤ B ∧ n-blockDepth N B (i+1) ≤ B at hb
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hP
  let ρ := sourceClass Q μ N B p
  have : IsProbabilityMeasure ρ := regularization_class_probability Q hQ μ N B hp
  have hgp := sourceClass_grid_comparison Q hQ μ hN hB hp (Nat.le_of_lt hb.1)
    (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
  have hgm := sourceClass_grid_comparison Q hQ μ hN hB hp (by omega : i+1 ≤ N/B+1)
    (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
  have hmono₁ : ρ (Q.descendant (q.take (blockDepth N B i))).carrier ≤
      ρ (Q.descendant (q.take n)).carrier := by
    apply measure_mono
    have hh := descendant_subset_take Q hQ (q.take (blockDepth N B i)) n
    simpa only [List.take_take,Nat.min_eq_left hb.2.2.1] using hh
  have hmono₀ : ρ (Q.descendant (q.take n)).carrier ≤
      ρ (Q.descendant (q.take (blockDepth N B (i+1)))).carrier := by
    apply measure_mono
    have hh := descendant_subset_take Q hQ (q.take n) (blockDepth N B (i+1))
    simpa only [List.take_take,Nat.min_eq_left hb.2.1] using hh
  have hml := sourceProfile_short_increment Q μ hN hB p hwidth
    (Nat.cast_nonneg n) (Nat.cast_le.mpr hb.2.2.1)
    (Nat.cast_le.mpr (Nat.sub_le N (i*B))) (by
      simpa only [Nat.cast_sub hb.2.2.1] using
        (show (((blockDepth N B i-n):ℕ):ℝ) ≤ (B:ℝ) by exact_mod_cast hb.2.2.2.1))
  have hmu := sourceProfile_short_increment Q μ hN hB p hwidth
    (Nat.cast_nonneg (blockDepth N B (i+1))) (Nat.cast_le.mpr hb.2.1) (Nat.cast_le.mpr hn) (by
      simpa only [Nat.cast_sub hb.2.1] using
        (show (((n-blockDepth N B (i+1)):ℕ):ℝ) ≤ (B:ℝ) by exact_mod_cast hb.2.2.2.2))
  exact profile_bracket_mass_bound (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (by positivity) hlarge hml hmu hgp.1 hgm.2
    (ENNReal.toReal_mono (measure_ne_top ρ _) hmono₁)
    (ENNReal.toReal_mono (measure_ne_top ρ _) hmono₀)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileEnvelopes
section
namespace OAI
namespace Falconer.Regularization
open MeasureTheory Set
open scoped ENNReal
variable {d : ℕ}
theorem sourceClass_occupied_comparison (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam : ℝ} (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p : CellPath d} (hp : p ∈ regularizationLeaves Q μ N)
    {n : ℕ} (hn : n ≤ N) {P : CellPath d} (hP : P.length = n)
    (hpos : 0 < sourceClass Q μ N B p (Q.descendant P).carrier) :
    ((2:ℝ)^N)^(-((d:ℝ)+1)*lam)*((2:ℝ)^N)^(-sourceProfile Q μ N B p n) ≤
      (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ∧
    (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ≤
      ((2:ℝ)^N)^(((d:ℝ)+1)*lam)*((2:ℝ)^N)^(-sourceProfile Q μ N B p n) := by
  classical
  have : IsProbabilityMeasure (sourceClass Q μ N B p) := regularization_class_probability Q hQ μ N B hp
  apply sourceClass_all_depth_comparison Q hQ μ hN hB hwidth hlarge hp hn
  apply normalizedClass_occupied_prefix Q hQ μ hn
    (show regularizationLeaves Q μ N ⊆ cubePaths d N from Finset.filter_subset _ _)
    (regularizationLabel Q μ N B) (regularizationLabel Q μ N B p) hP
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top (sourceClass Q μ N B p) _)
theorem normalizedClass_real_le (Q : DyadicCube d) (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (L : Finset (CellPath d)) (F : CellPath d → List ℕ) (T : List ℕ) {t : ℝ} (ht : 0 < t)
    (hmass : t ≤ (classMeasure Q μ L F T univ).toReal) (S : Set (Space d)) :
    (normalizedClass Q μ L F T S).toReal ≤ (μ S).toReal/t := by
  rw [normalizedClass_real]
  have hr : ((μ.restrict (leafUnion Q (classLeaves L F T))) S).toReal ≤ (μ S).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_apply_le _ _)
  have hm : t ≤ (μ (leafUnion Q (classLeaves L F T))).toReal := by
    simpa only [classMeasure,Measure.restrict_apply_univ] using hmass
  exact div_le_div₀ ENNReal.toReal_nonneg hr ht hm
theorem sourceProfile_frostman_lower (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam s : ℝ} (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p : CellPath d} (hp : p ∈ regularizationLeaves Q μ N)
    (hmass : ((2:ℝ)^N)^(-lam) ≤
      (classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
        (regularizationLabel Q μ N B p) Set.univ).toReal)
    (hcell : ∀ n ≤ N, ∀ P : CellPath d, P.length = n →
      (μ (Q.descendant P).carrier).toReal ≤
        ((2:ℝ)^N)^lam * ((2:ℝ)^N)^(-s*(n:ℝ)/(N:ℝ)))
    {n : ℕ} (hn : n ≤ N) :
    s*(n:ℝ)/(N:ℝ)-((d:ℝ)+3)*lam ≤ sourceProfile Q μ N B p n := by
  classical
  let R : ℝ := (2:ℝ)^N
  have hR : 1 < R := one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hN.ne'
  have hRp : 0 < R := (zero_lt_one.trans hR)
  have hpN : p.length = N := (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp).1
  have hPn : (p.take n).length = n := by simp [List.length_take,hpN,hn]
  have hpC : p ∈ classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
      (regularizationLabel Q μ N B p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hcomp := sourceClass_all_depth_comparison Q hQ μ hN hB hwidth hlarge hp hn
    (Finset.mem_image.mpr ⟨p,hpC,rfl⟩)
  have hnorm := normalizedClass_real_le Q μ (regularizationLeaves Q μ N)
    (regularizationLabel Q μ N B) (regularizationLabel Q μ N B p)
    (Real.rpow_pos_of_pos hRp (-lam)) hmass (Q.descendant (p.take n)).carrier
  have hu := hnorm.trans (div_le_div_of_nonneg_right (hcell n hn (p.take n) hPn) (by positivity))
  have hpow : R^(-((d:ℝ)+1)*lam-sourceProfile Q μ N B p n) ≤ R^(2*lam-s*(n:ℝ)/(N:ℝ)) := by
    have hh := hcomp.1.trans hu
    change R^(-((d:ℝ)+1)*lam)*R^(-sourceProfile Q μ N B p n) ≤
      (R^lam*R^(-s*(n:ℝ)/(N:ℝ)))/R^(-lam) at hh
    rw [← Real.rpow_add hRp,← Real.rpow_add hRp,← Real.rpow_sub hRp] at hh
    convert hh using 1
    congr 1
    ring
  have he := (Real.rpow_le_rpow_left_iff hR).mp hpow
  nlinarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.FrostmanProfiles
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
theorem dyadic_rpow_scale {N : ℕ} (hN : 0 < N) (j : ℕ) (s : ℝ) :
    ((2:ℝ)^N)^(-s*(j:ℝ)/(N:ℝ)) = (((2:ℝ)^j)^s)⁻¹ := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (N:ℝ)*(-s*(j:ℝ)/(N:ℝ)) = -((j:ℝ)*s) := by field_simp
  rw [he,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
theorem dyadic_cell_frostman_bound (hd : 0 < d) (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) {s C : ℝ}
    (hball : ∀ x : Space d, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^s))
    (p : CellPath d) :
    μ (Q.descendant p).carrier ≤ ENNReal.ofReal (C*(2*Real.sqrt d*(Q.descendant p).side)^s) := by
  have hside := Q.descendant_side_pos hQ p
  have hsqrt : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  apply (measure_mono (show (Q.descendant p).carrier ⊆
      ball (Q.descendant p).center (2*Real.sqrt d*(Q.descendant p).side) from ?_)).trans
    (hball _ _ (by positivity))
  intro x hx
  have hh := (Q.descendant p).dist_le hside.le hx ((Q.descendant p).center_mem hside)
  exact mem_ball.mpr (by nlinarith [mul_pos hsqrt hside])
theorem dyadic_cell_frostman_profile_bound (hd : 0 < d) (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsFiniteMeasure μ] {s C : ℝ} (hC : 0 ≤ C)
    (hball : ∀ x : Space d, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^s))
    {N : ℕ} (hN : 0 < N) (p : CellPath d) :
    (μ (Q.descendant p).carrier).toReal ≤
      (C*(2*Real.sqrt d*Q.side)^s)*((2:ℝ)^N)^(-s*(p.length:ℝ)/(N:ℝ)) := by
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (dyadic_cell_frostman_bound hd Q hQ μ hball p)
  have hside := Q.descendant_side_pos hQ p
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ C*(2*Real.sqrt d*(Q.descendant p).side)^s)] at hh
  apply hh.trans_eq
  rw [Q.descendant_side,dyadic_rpow_scale hN]
  rw [show 2*Real.sqrt d*(Q.side/(2:ℝ)^p.length) =
    (2*Real.sqrt d*Q.side)/(2:ℝ)^p.length by ring,
    Real.div_rpow (by positivity) (by positivity)]
  ring
theorem fixed_constant_absorbed {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, C ≤ ((2:ℝ)^N)^lam := by
  have ht : Filter.Tendsto (fun N : ℕ => ((2:ℝ)^N)^lam) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hlam).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact Filter.eventually_atTop.mp (ht.eventually (Filter.eventually_ge_atTop C))
theorem retained_label_real_mass_lower (Q : DyadicCube d) (μ : Measure (Space d))
    [IsFiniteMeasure μ] {N B : ℕ} {p : CellPath d} {lam : ℝ}
    (hp : regularizationLabel Q μ N B p ∈ regularizationIndex Q μ N B
      (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))) :
    ((2:ℝ)^N)^(-lam) ≤ (classMeasure Q μ (regularizationLeaves Q μ N)
      (regularizationLabel Q μ N B) (regularizationLabel Q μ N B p) univ).toReal := by
  have hm := regularizationSet_mass Q μ N B _ hp
  have hh := ENNReal.toReal_mono (measure_ne_top μ _) hm
  simpa only [classMeasure,Measure.restrict_apply_univ,regularizationSet,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2:ℝ)^N)^(-lam))] using hh
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.UnitProfiles
section
namespace OAI
namespace Falconer.Regularization
open Set
variable {d : ℕ}
public noncomputable def unitProfile (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B : ℕ) (p : CellPath d) (u : ℝ) : ℝ :=
  regularizedProfile L F N B (N/B+1) p ((N : ℝ)*u)
theorem unitProfile_continuous (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B : ℕ) (p : CellPath d) : Continuous (unitProfile L F N B p) :=
  (regularizedProfile_continuous L F N B (N/B+1) p).comp (continuous_const.mul continuous_id)
theorem unitProfile_zero (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B : ℕ) (p : CellPath d) : unitProfile L F N B p 0 = 0 := by
  simp only [unitProfile,mul_zero,regularizedProfile_zero]
theorem unitProfile_increment {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (F : CellPath d → List ℕ) (p : CellPath d) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    0 ≤ unitProfile L F N B p v-unitProfile L F N B p u ∧
      unitProfile L F N B p v-unitProfile L F N B p u ≤ (d : ℝ)*(v-u) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm := regularizedProfile_increment hN hL F hB p
    (mul_nonneg hN0.le hu) (mul_le_mul_of_nonneg_left huv hN0.le)
    (by nlinarith : (N : ℝ)*v ≤ N)
  refine ⟨hm.1,hm.2.trans_eq ?_⟩
  field_simp
theorem unitProfile_monotoneOn {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (F : CellPath d → List ℕ) (p : CellPath d) :
    MonotoneOn (unitProfile L F N B p) (Icc 0 1) := by
  intro u hu v hv huv
  exact sub_nonneg.mp (unitProfile_increment hN hB hL F p hu.1 huv hv.2).1
theorem unitProfile_lipschitzOn {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (F : CellPath d → List ℕ) (p : CellPath d) :
    LipschitzOnWith (d : NNReal) (unitProfile L F N B p) (Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rcases le_total v u with hvu | huv
  · have hi := unitProfile_increment hN hB hL F p hv.1 hvu hu.2
    simpa only [Real.dist_eq,abs_of_nonneg hi.1,abs_of_nonneg (sub_nonneg.mpr hvu),
      NNReal.coe_natCast] using hi.2
  · have hi := unitProfile_increment hN hB hL F p hu.1 huv hv.2
    rw [dist_comm,Real.dist_eq,abs_of_nonneg hi.1,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr huv)]
    simpa only [NNReal.coe_natCast,neg_sub] using hi.2
theorem unitProfile_range {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (F : CellPath d → List ℕ) (p : CellPath d) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    unitProfile L F N B p u ∈ Icc (0 : ℝ) (d : ℝ) := by
  have h := unitProfile_increment hN hB hL F p (u := 0) (v := u) (by rfl) hu.1 hu.2
  rw [unitProfile_zero,sub_zero,sub_zero] at h
  exact ⟨h.1,h.2.trans (mul_le_of_le_one_right (Nat.cast_nonneg d) hu.2)⟩
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularizationProperties
section
namespace OAI
namespace Falconer.Regularization
open MeasureTheory Set
variable {d : ℕ}
public noncomputable def sourceUnitProfile (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (p : CellPath d) : ℝ → ℝ :=
  unitProfile (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) N B p
theorem sourceUnitProfile_at_depth (Q : DyadicCube d) (μ : Measure (Space d))
    {N : ℕ} (hN : 0 < N) (B : ℕ) (p : CellPath d) (j : ℕ) :
    sourceUnitProfile Q μ N B p ((j:ℝ)/N) = sourceProfile Q μ N B p j := by
  unfold sourceUnitProfile unitProfile sourceProfile
  congr 1
  field_simp
theorem sourceUnitProfile_properties (Q : DyadicCube d) (μ : Measure (Space d))
    {N B : ℕ} (hN : 0 < N) (hB : 0 < B) (p : CellPath d) :
    Continuous (sourceUnitProfile Q μ N B p) ∧
    sourceUnitProfile Q μ N B p 0 = 0 ∧
    MonotoneOn (sourceUnitProfile Q μ N B p) (Icc 0 1) ∧
    LipschitzOnWith (d : NNReal) (sourceUnitProfile Q μ N B p) (Icc 0 1) ∧
    ∀ u ∈ Icc (0:ℝ) 1, sourceUnitProfile Q μ N B p u ∈ Icc (0:ℝ) d := by
  have hL : regularizationLeaves Q μ N ⊆ cubePaths d N := Finset.filter_subset _ _
  exact ⟨unitProfile_continuous _ _ _ _ _,unitProfile_zero _ _ _ _ _,
    unitProfile_monotoneOn hN hB hL _ _,unitProfile_lipschitzOn hN hB hL _ _,
    fun _ hu => unitProfile_range hN hB hL _ _ hu⟩
theorem sourceUnitProfile_lower_from_grid (Q : DyadicCube d) (μ : Measure (Space d))
    {N B : ℕ} (hN : 0 < N) (hB : 0 < B) (p : CellPath d)
    {s E : ℝ} (hs : 0 ≤ s)
    (hgrid : ∀ j ≤ N, s*(j:ℝ)/(N:ℝ)-E ≤ sourceProfile Q μ N B p j)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    s*u-E-s/N ≤ sourceUnitProfile Q μ N B p u := by
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  let j := Nat.floor ((N:ℝ)*u)
  have hfloor : (j:ℝ) ≤ (N:ℝ)*u := Nat.floor_le (mul_nonneg hNp.le hu.1)
  have hnext : (N:ℝ)*u < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j ≤ N := by
    exact_mod_cast hfloor.trans (mul_le_of_le_one_right hNp.le hu.2)
  have hju : (j:ℝ)/(N:ℝ) ≤ u := (div_le_iff₀ hNp).mpr (by simpa [mul_comm] using hfloor)
  have hj0 : 0 ≤ (j:ℝ)/(N:ℝ) := by positivity
  have hm := (sourceUnitProfile_properties Q μ hN hB p).2.2.1
    ⟨hj0,hju.trans hu.2⟩ hu hju
  rw [sourceUnitProfile_at_depth Q μ hN B p j] at hm
  have hsj := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ hNp).mpr (by simpa [mul_comm] using hnext.le)) hs
  have he : s*((j:ℝ)+1)/(N:ℝ) = s*(j:ℝ)/(N:ℝ)+s/N := by ring
  rw [← mul_div_assoc,he] at hsj
  linarith [hgrid j hj]
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularClasses
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
public structure RegularizedProfileData (Q : DyadicCube d) (ρ : Measure (Space d))
    (N : ℕ) (s lam : ℝ) (m : ℝ → ℝ) : Prop where
  probability : IsProbabilityMeasure ρ
  continuous : Continuous m
  zero : m 0 = 0
  monotone : MonotoneOn m (Icc 0 1)
  lipschitz : LipschitzOnWith (d : NNReal) m (Icc 0 1)
  range : ∀ u ∈ Icc (0:ℝ) 1, m u ∈ Icc (0:ℝ) d
  cells : ∀ j ≤ N, ∀ P : CellPath d, P.length = j → 0 < ρ (Q.descendant P).carrier →
    ((2:ℝ)^N)^(-((d:ℝ)+1)*lam)*((2:ℝ)^N)^(-m ((j:ℝ)/N)) ≤
        (ρ (Q.descendant P).carrier).toReal ∧
      (ρ (Q.descendant P).carrier).toReal ≤
        ((2:ℝ)^N)^(((d:ℝ)+1)*lam)*((2:ℝ)^N)^(-m ((j:ℝ)/N))
  envelope : ∀ u ∈ Icc (0:ℝ) 1, s*u-((d:ℝ)+4)*lam ≤ m u
theorem sourceClass_profile_data (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {N B : ℕ} (hN : 0 < N) (hB : 0 < B) {s lam : ℝ} (hs : 0 ≤ s)
    (hsmall : s/(N:ℝ) ≤ lam) (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p : CellPath d} (hp : p ∈ regularizationLeaves Q μ N)
    (hgrid : ∀ j ≤ N, s*(j:ℝ)/(N:ℝ)-((d:ℝ)+3)*lam ≤ sourceProfile Q μ N B p j) :
    RegularizedProfileData Q (sourceClass Q μ N B p) N s lam (sourceUnitProfile Q μ N B p) := by
  obtain ⟨hc,hz,hm,hl,hr⟩ := sourceUnitProfile_properties Q μ hN hB p
  refine ⟨regularization_class_probability Q hQ μ N B hp,hc,hz,hm,hl,hr,?_,?_⟩
  · intro j hj P hP hpos
    simpa only [sourceUnitProfile_at_depth Q μ hN B p j] using
      sourceClass_occupied_comparison Q hQ μ hN hB hwidth hlarge hp hj hP hpos
  · intro u hu
    have hh := sourceUnitProfile_lower_from_grid Q μ hN hB p hs hgrid hu
    linarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicCenters
section
namespace OAI
namespace Falconer
open scoped Classical
public def dyadicCode {d : ℕ} : List (Fin d → Bool) → Fin d → ℤ
  | [] => fun _ => 0
  | b :: p => fun i => (if b i then (2 : ℤ)^p.length else 0) + dyadicCode p i
theorem DyadicCube.descendant_origin {d : ℕ} (Q : DyadicCube d)
    (p : List (Fin d → Bool)) (i : Fin d) :
    (Q.descendant p).origin i =
      Q.origin i + (Q.side / (2 : ℝ)^p.length) * (dyadicCode p i : ℝ) := by
  induction p generalizing Q with
  | nil => simp [DyadicCube.descendant, dyadicCode]
  | cons b p ih =>
    rw [DyadicCube.descendant, ih]
    simp only [DyadicCube.child, PiLp.toLp_apply, dyadicCode, List.length_cons, pow_succ]
    cases b i <;> simp only [Bool.false_eq_true, ite_false, ite_true, add_zero]
    · push_cast
      ring
    · push_cast
      field_simp
      ring
theorem DyadicCube.descendant_center {d : ℕ} (Q : DyadicCube d)
    (p : List (Fin d → Bool)) (i : Fin d) :
    (Q.descendant p).center i =
      Q.origin i + (Q.side / (2 : ℝ)^p.length)/2 +
        (Q.side / (2 : ℝ)^p.length) * (dyadicCode p i : ℝ) := by
  change (Q.descendant p).origin i + (Q.descendant p).side / 2 = _
  rw [Q.descendant_origin, Q.descendant_side]
  ring
theorem dyadicCode_injective_at_depth {d n : ℕ} {p q : List (Fin d → Bool)}
    (hp : p.length = n) (hq : q.length = n) (heq : dyadicCode p = dyadicCode q) : p = q := by
  classical
  let Q : DyadicCube d := ⟨0,1⟩
  have hQ : 0 < Q.side := by norm_num [Q]
  by_contra hne
  have hc : (Q.descendant p).center = (Q.descendant q).center := by
    ext i
    rw [Q.descendant_center, Q.descendant_center, hp, hq, heq]
  have hleft := (Q.descendant p).center_mem (Q.descendant_side_pos hQ p)
  have hright := (Q.descendant q).center_mem (Q.descendant_side_pos hQ q)
  rw [← hc] at hright
  exact Set.disjoint_left.mp (Q.descendants_disjoint (hp.trans hq.symm) hne) hleft hright
theorem DyadicCube.descendant_center_grid {d n : ℕ} (Q : DyadicCube d)
    (p : List (Fin d → Bool)) (hp : p.length = n) :
    (Q.descendant p).center =
      WithLp.toLp 2 (fun i => Q.origin i + (Q.side / (2 : ℝ)^n)/2) +
        scaledGridPoint ((2 : ℝ)^n / Q.side) (dyadicCode p) := by
  ext i
  simp only [PiLp.add_apply, scaledGridPoint_apply,
    Q.descendant_center, hp]
  field_simp
theorem DyadicCube.center_sub_eq_grid_sub {d n : ℕ} (Q : DyadicCube d)
    (p q : List (Fin d → Bool)) (hp : p.length = n) (hq : q.length = n) :
    (Q.descendant p).center - (Q.descendant q).center =
      scaledGridPoint ((2 : ℝ)^n / Q.side) (dyadicCode p) -
      scaledGridPoint ((2 : ℝ)^n / Q.side) (dyadicCode q) := by
  rw [Q.descendant_center_grid p hp, Q.descendant_center_grid q hq]
  abel
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ParallelCount
section
namespace OAI
namespace Falconer
open scoped Classical
theorem parallel_count_from_witnesses {E α β : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq α] [DecidableEq β]
    (A : Finset α) (center : α → E) (ancestor : α → β)
    (w₀ base : E) (hw₀ : ‖w₀‖ = 1) {τ δ L W : ℝ} (hδ : 0 ≤ δ)
    {C G : ℕ} (hgroups : (A.image ancestor).card ≤ G)
    (hwidth : 2 * τ + 2 * δ * L ≤ W)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, ancestor x = ancestor y →
      ‖center x - center y‖ ≤ L)
    (hwitness : ∀ a ∈ A, ∃ w : E, ‖w‖ = 1 ∧ ‖w - w₀‖ ≤ δ ∧
      (A.filter (fun z => ancestor z = ancestor a ∧
        ‖center z - center a‖ ≤ L ∧
        ‖perpendicularPart w (center z - center a)‖ ≤ W)).card ≤ C) :
    (A.filter (fun z => ‖perpendicularPart w₀ (center z - base)‖ ≤ τ)).card ≤ C * G := by
  classical
  let S := A.filter (fun z => ‖perpendicularPart w₀ (center z - base)‖ ≤ τ)
  have hfiber (b : β) (hb : b ∈ S.image ancestor) :
      (S.filter (fun z => ancestor z = b)).card ≤ C := by
    obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb
    obtain ⟨haA, haTube⟩ := Finset.mem_filter.mp ha
    obtain ⟨w, hw, hclose, htest⟩ := hwitness a haA
    apply le_trans (Finset.card_le_card (t := A.filter (fun z =>
      ancestor z = ancestor a ∧ ‖center z - center a‖ ≤ L ∧
        ‖perpendicularPart w (center z - center a)‖ ≤ W)) ?_) htest
    intro z hz
    obtain ⟨hzS, hzb⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzA, hzTube⟩ := Finset.mem_filter.mp hzS
    have hza : ancestor z = ancestor a := hzb.trans hab.symm
    have hsize := hdiam z hzA a haA hza
    exact Finset.mem_filter.mpr ⟨hzA, hza, hsize,
      (witness_tube_bound hw hw₀ hδ hzTube haTube hclose hsize).trans hwidth⟩
  have hcount := Finset.card_le_mul_card_image S C hfiber
  have hsub : S.image ancestor ⊆ A.image ancestor :=
    Finset.image_subset_image (Finset.filter_subset _ _)
  exact hcount.trans (Nat.mul_le_mul_left C ((Finset.card_le_card hsub).trans hgroups))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicAncestors
section
namespace OAI
namespace Falconer
open Set
open scoped Classical
theorem dyadic_ancestor_count {d n g : ℕ} (A : Finset (List (Fin d → Bool)))
    (hA : ∀ p ∈ A, p.length = n) (hg : g ≤ n) :
    (A.image (List.take g)).card ≤ 2^(d*g) := by
  rw [← card_cubePaths]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
  simp only [mem_cubePaths, List.length_take, hA q hq, min_eq_left hg]
theorem DyadicCube.center_mem_ancestor {d : ℕ} (Q : DyadicCube d)
    (hQ : 0 < Q.side) (p : List (Fin d → Bool)) (g : ℕ) :
    (Q.descendant p).center ∈ (Q.descendant (p.take g)).carrier := by
  have he : Q.descendant p = (Q.descendant (p.take g)).descendant (p.drop g) := by
    rw [← Q.descendant_append, List.take_append_drop]
  rw [he]
  exact (Q.descendant (p.take g)).descendant_subset (p.drop g)
    (((Q.descendant (p.take g)).descendant (p.drop g)).center_mem
      ((Q.descendant (p.take g)).descendant_side_pos (Q.descendant_side_pos hQ _) _))
theorem DyadicCube.same_ancestor_center_dist {d n g : ℕ} (Q : DyadicCube d)
    (hQ : 0 < Q.side) (p q : List (Fin d → Bool))
    (hp : p.length = n) (hg : g ≤ n) (heq : p.take g = q.take g) :
    dist (Q.descendant p).center (Q.descendant q).center ≤
      Real.sqrt d * (Q.side / (2 : ℝ)^g) := by
  have hcp := Q.center_mem_ancestor hQ p g
  have hcq := Q.center_mem_ancestor hQ q g
  rw [← heq] at hcq
  have hh := (Q.descendant (p.take g)).dist_le (Q.descendant_side_pos hQ _).le hcp hcq
  simpa only [Q.descendant_side, List.length_take, hp, min_eq_left hg] using hh
theorem DyadicCube.parallel_count {d n g C : ℕ} (Q : DyadicCube d)
    (hQ : 0 < Q.side) (A : Finset (List (Fin d → Bool)))
    (hA : ∀ p ∈ A, p.length = n) (hg : g ≤ n)
    (w₀ base : Space d) (hw₀ : ‖w₀‖ = 1) {τ δ W : ℝ} (hδ : 0 ≤ δ)
    (hwidth : 2*τ + 2*δ*(Real.sqrt d * (Q.side/(2 : ℝ)^g)) ≤ W)
    (hwitness : ∀ a ∈ A, ∃ w : Space d, ‖w‖ = 1 ∧ ‖w-w₀‖ ≤ δ ∧
      (A.filter (fun z => z.take g = a.take g ∧
        ‖(Q.descendant z).center - (Q.descendant a).center‖ ≤
          Real.sqrt d * (Q.side/(2 : ℝ)^g) ∧
        ‖perpendicularPart w ((Q.descendant z).center - (Q.descendant a).center)‖ ≤ W)).card ≤ C) :
    (A.filter (fun z => ‖perpendicularPart w₀
      ((Q.descendant z).center - base)‖ ≤ τ)).card ≤ C*2^(d*g) := by
  apply parallel_count_from_witnesses A (fun p => (Q.descendant p).center)
    (List.take g) w₀ base hw₀ hδ (dyadic_ancestor_count A hA hg) hwidth
  · intro x hx y _ hxy
    simpa only [dist_eq_norm] using Q.same_ancestor_center_dist hQ x y (hA x hx) hg hxy
  · exact hwitness
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.DyadicBallCount
section
namespace OAI
namespace Falconer
open Metric Set
theorem dyadic_center_diameter_count {d n L : ℕ} (Q : DyadicCube d) (hQ : 0 < Q.side)
    (S : Finset (List (Fin d → Bool))) (hS : ∀ p ∈ S, p.length = n)
    {r : ℝ} (hL : r*((2:ℝ)^n/Q.side) ≤ L)
    (hdiam : ∀ p ∈ S, ∀ q ∈ S, dist (Q.descendant p).center (Q.descendant q).center ≤ r) :
    S.card ≤ (2*L+1)^d := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨q,hq⟩ := hne
    have hi : Set.InjOn dyadicCode (S : Set (List (Fin d → Bool))) := by
      intro p hp t ht he
      exact dyadicCode_injective_at_depth (hS p hp) (hS t ht) he
    rw [← Finset.card_image_of_injOn hi]
    apply grid_ball_card (by positivity) hL (S.image dyadicCode) (dyadicCode q)
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [← Q.center_sub_eq_grid_sub p q (hS p hp) (hS q hq)]
    simpa only [dist_eq_norm] using hdiam p hp q hq
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty,Nat.zero_le]
theorem DyadicCube.center_distance_ancestor {d n g : ℕ} (Q : DyadicCube d)
    (hQ : 0 < Q.side) (p : List (Fin d → Bool)) (hp : p.length = n) (hg : g ≤ n) :
    dist (Q.descendant p).center (Q.descendant (p.take g)).center ≤
      Real.sqrt d * (Q.side/(2:ℝ)^g) := by
  have h := (Q.descendant (p.take g)).dist_le (Q.descendant_side_pos hQ _).le
    (Q.center_mem_ancestor hQ p g)
    ((Q.descendant (p.take g)).center_mem (Q.descendant_side_pos hQ _))
  simpa only [Q.descendant_side,List.length_take,hp,min_eq_left hg] using h
theorem dyadic_ancestor_ball_count {d n g : ℕ} (Q : DyadicCube d) (hQ : 0 < Q.side)
    (S : Finset (List (Fin d → Bool))) (hS : ∀ p ∈ S, p.length = n) (hg : g ≤ n)
    (x : Space d) {r C : ℝ} (_hC : 0 ≤ C) (hr : r ≤ C*(Q.side/(2:ℝ)^g))
    (hball : ∀ p ∈ S, dist (Q.descendant p).center x ≤ r) :
    (S.image (List.take g)).card ≤ (2*Nat.ceil (2*C+2*Real.sqrt d)+1)^d := by
  classical
  let a := Q.side/(2:ℝ)^g
  have ha : 0 < a := by dsimp [a]; positivity
  have hcenter (p : List (Fin d → Bool)) (hp : p ∈ S) :
      dist (Q.descendant (p.take g)).center x ≤ r+Real.sqrt d*a := by
    calc
      _ ≤ dist (Q.descendant (p.take g)).center (Q.descendant p).center +
          dist (Q.descendant p).center x := dist_triangle _ _ _
      _ ≤ Real.sqrt d*a+r := add_le_add
        (by simpa only [dist_comm] using Q.center_distance_ancestor hQ p (hS p hp) hg) (hball p hp)
      _ = _ := add_comm _ _
  apply dyadic_center_diameter_count (n := g) Q hQ (S.image (List.take g))
    (fun p hp => by
      obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp hp
      simp only [List.length_take,hS q hq',min_eq_left hg])
    (r := 2*r+2*Real.sqrt d*a)
  · have hc : 2*C+2*Real.sqrt d ≤ (Nat.ceil (2*C+2*Real.sqrt d):ℝ) := Nat.le_ceil _
    have hh : 2*r+2*Real.sqrt d*a ≤ (2*C+2*Real.sqrt d)*a := by nlinarith [hr]
    calc
      _ ≤ ((2*C+2*Real.sqrt d)*a)*((2:ℝ)^g/Q.side) :=
        mul_le_mul_of_nonneg_right hh (by positivity)
      _ = 2*C+2*Real.sqrt d := by dsimp [a]; field_simp
      _ ≤ _ := hc
  · intro p hp q hq
    obtain ⟨p',hp',rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp hq
    calc
      _ ≤ dist (Q.descendant (p'.take g)).center x +
          dist x (Q.descendant (q'.take g)).center := dist_triangle _ _ _
      _ ≤ (r+Real.sqrt d*a)+(r+Real.sqrt d*a) :=
        add_le_add (hcenter p' hp') (by simpa only [dist_comm] using hcenter q' hq')
      _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfilePacking
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
public noncomputable def occupiedCenterCells (Q : DyadicCube d) (ν : Measure (Space d))
    (p : ℕ) (x : Space d) (r : ℝ) : Finset (CellPath d) := by
  classical
  exact (cubePaths d p).filter fun q => 0 < ν (Q.descendant q).carrier ∧
    (Q.descendant q).center ∈ ball x r
theorem occupied_center_count_le (Q : DyadicCube d) (hQ : 0 < Q.side)
    (ν : Measure (Space d)) [IsFiniteMeasure ν] {g p : ℕ} (hgp : g ≤ p)
    (x : Space d) {r C lo hi : ℝ} (hC : 0 ≤ C) (hr : r ≤ C*(Q.side/(2:ℝ)^g))
    (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hfine : ∀ q ∈ cubePaths d p, 0 < ν (Q.descendant q).carrier →
      lo ≤ (ν (Q.descendant q).carrier).toReal)
    (hcoarse : ∀ q ∈ cubePaths d g, 0 < ν (Q.descendant q).carrier →
      (ν (Q.descendant q).carrier).toReal ≤ hi) :
    ((occupiedCenterCells Q ν p x r).card:ℝ) ≤
      ((2*Nat.ceil (2*C+2*Real.sqrt d)+1)^d:ℕ)*hi/lo := by
  classical
  let S := occupiedCenterCells Q ν p x r
  let T := S.image (List.take g)
  have hS : S ⊆ cubePaths d p := Finset.filter_subset _ _
  have hT : T ⊆ cubePaths d g := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    have hl := (mem_cubePaths _ _ _).mp (hS hq)
    simp only [mem_cubePaths,List.length_take,hl,min_eq_left hgp]
  have hpos {q : CellPath d} (hq : q ∈ S) : 0 < ν (Q.descendant q).carrier :=
    (Finset.mem_filter.mp hq).2.1
  have hparent (q : CellPath d) : (Q.descendant q).carrier ⊆
      (Q.descendant (q.take g)).carrier := descendant_subset_take Q hQ q g
  have hcard : (T.card:ℝ) ≤ ((2*Nat.ceil (2*C+2*Real.sqrt d)+1)^d:ℕ) := by
    exact_mod_cast dyadic_ancestor_ball_count Q hQ S
      (fun q hq => (mem_cubePaths _ _ _).mp (hS hq)) hgp x hC hr
      (fun q hq => (mem_ball.mp (Finset.mem_filter.mp hq).2.2).le)
  have hcover : leafUnion Q S ⊆ leafUnion Q T := by
    intro z hz
    obtain ⟨q,hq,hz⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨q.take g,Finset.mem_image.mpr ⟨q,hq,rfl⟩,hparent q hz⟩
  have hsum : (S.card:ℝ)*lo ≤ (T.card:ℝ)*hi := by
    calc
      _ = ∑ _q ∈ S, lo := by simp
      _ ≤ ∑ q ∈ S, (ν (Q.descendant q).carrier).toReal :=
        Finset.sum_le_sum (fun q hq => hfine q (hS hq) (hpos hq))
      _ = (ν (leafUnion Q S)).toReal := (restriction_total_mass_real Q hQ ν hS).symm
      _ ≤ (ν (leafUnion Q T)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcover)
      _ = ∑ q ∈ T, (ν (Q.descendant q).carrier).toReal := restriction_total_mass_real Q hQ ν hT
      _ ≤ ∑ _q ∈ T, hi := by
        apply Finset.sum_le_sum
        intro c hc
        apply hcoarse c (hT hc)
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
        exact (hpos hq).trans_le (measure_mono (hparent q))
      _ = _ := by simp
  exact (le_div_iff₀ hlo).mpr (hsum.trans (mul_le_mul_of_nonneg_right hcard hhi))
theorem sourceClass_local_count (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam : ℝ} (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {g p : ℕ} (hgp : g ≤ p) (hpN : p ≤ N) (x : Space d) {C : ℝ} (hC : 0 ≤ C) :
    ((occupiedCenterCells Q (sourceClass Q μ N B p₀) p x (C/(2:ℝ)^g)).card:ℝ) ≤
      ((2*Nat.ceil (2*(C/Q.side)+2*Real.sqrt d)+1)^d:ℕ)*((2:ℝ)^N)^
        (sourceProfile Q μ N B p₀ p-sourceProfile Q μ N B p₀ g+2*((d:ℝ)+1)*lam) := by
  have : IsProbabilityMeasure (sourceClass Q μ N B p₀) :=
    regularization_class_probability Q hQ μ N B hp₀
  let R : ℝ := (2:ℝ)^N
  have hRp : 0 < R := by dsimp [R]; positivity
  have hh := occupied_center_count_le Q hQ (sourceClass Q μ N B p₀) hgp x
    (C := C/Q.side) (by positivity) (r := C/(2:ℝ)^g)
    (div_mul_div_cancel₀ (ne_of_gt hQ)).ge
    (lo := R^(-((d:ℝ)+1)*lam)*R^(-sourceProfile Q μ N B p₀ p)) (by positivity)
    (hi := R^(((d:ℝ)+1)*lam)*R^(-sourceProfile Q μ N B p₀ g)) (by positivity)
    (fun q hq hpos => (sourceClass_occupied_comparison Q hQ μ hN hB hwidth hlarge hp₀ hpN
      ((mem_cubePaths _ _ _).mp hq) hpos).1)
    (fun q hq hpos => (sourceClass_occupied_comparison Q hQ μ hN hB hwidth hlarge hp₀ (hgp.trans hpN)
      ((mem_cubePaths _ _ _).mp hq) hpos).2)
  apply hh.trans_eq
  rw [mul_div_assoc]
  congr 1
  rw [← Real.rpow_add hRp,← Real.rpow_add hRp,← Real.rpow_sub hRp]
  congr 1
  ring
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileBalls
section
namespace OAI
namespace Falconer.Regularization
open MeasureTheory Set Metric
open scoped ENNReal
variable {d : ℕ}
public noncomputable def cellsMeetingBall (Q : DyadicCube d) (n : ℕ) (x : Space d) (r : ℝ) :
    Finset (CellPath d) := by
  classical
  exact (cubePaths d n).filter fun p => ∃ y ∈ (Q.descendant p).carrier, y ∈ ball x r
theorem cellsMeetingBall_card (Q : DyadicCube d) (hQ : 0 < Q.side)
    (n : ℕ) (x : Space d) {r C : ℝ} (hC : 0 ≤ C) (hr : r ≤ C*(Q.side/(2:ℝ)^n)) :
    (cellsMeetingBall Q n x r).card ≤ (2*Nat.ceil (2*C+4*Real.sqrt d)+1)^d := by
  classical
  let S := cellsMeetingBall Q n x r
  have hS (p) (hp : p ∈ S) : p.length = n :=
    (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp).1
  have hcenter (p) (hp : p ∈ S) :
      dist (Q.descendant p).center x ≤ (C+Real.sqrt d)*(Q.side/(2:ℝ)^n) := by
    obtain ⟨y,hy,hyb⟩ := (Finset.mem_filter.mp hp).2
    have hc := (Q.descendant p).dist_le (Q.descendant_side_pos hQ p).le
      ((Q.descendant p).center_mem (Q.descendant_side_pos hQ p)) hy
    rw [Q.descendant_side,hS p hp] at hc
    have hb := (mem_ball.mp hyb).le
    have hh := (dist_triangle (Q.descendant p).center y x).trans (add_le_add hc hb)
    nlinarith
  have hh := dyadic_ancestor_ball_count Q hQ S hS (le_refl n) x
    (C := C+Real.sqrt d) (by positivity) (le_refl _) hcenter
  have he : S.image (List.take n) = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      simpa only [List.take_of_length_le (hS q hq).le] using hq
    · intro hp
      exact Finset.mem_image.mpr ⟨p,hp,List.take_of_length_le (hS p hp).le⟩
  rw [he] at hh
  have hc : 2*(C+Real.sqrt d)+2*Real.sqrt d = 2*C+4*Real.sqrt d := by ring
  simpa only [hc] using hh
theorem measure_ball_le_cell_count (Q : DyadicCube d) (hQ : 0 < Q.side)
    (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (hcarry : ρ Q.carrierᶜ = 0)
    (n : ℕ) (x : Space d) (r : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hcell : ∀ p ∈ cubePaths d n, 0 < ρ (Q.descendant p).carrier →
      (ρ (Q.descendant p).carrier).toReal ≤ M) :
    (ρ (ball x r)).toReal ≤ (cellsMeetingBall Q n x r).card*M := by
  classical
  let S := cellsMeetingBall Q n x r
  have hcover : ball x r ⊆ leafUnion Q S ∪ Q.carrierᶜ := by
    intro y hy
    by_cases hyQ : y ∈ Q.carrier
    · obtain ⟨p,hp,hyp⟩ := Q.mem_descendant_at_depth n hyQ
      exact Or.inl (mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,y,hyp,hy⟩,hyp⟩)
    · exact Or.inr hyQ
  have hmass : ρ (ball x r) ≤ ρ (leafUnion Q S) := by
    apply (measure_mono hcover).trans
    have hh := measure_union_le (leafUnion Q S) Q.carrierᶜ (μ := ρ)
    rwa [hcarry,add_zero] at hh
  calc
    _ ≤ (ρ (leafUnion Q S)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) hmass
    _ = ∑ p ∈ S, (ρ (Q.descendant p).carrier).toReal :=
      restriction_total_mass_real Q hQ ρ (Finset.filter_subset _ _)
    _ ≤ ∑ _p ∈ S, M := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases hpos : 0 < ρ (Q.descendant p).carrier
      · exact hcell p (Finset.mem_filter.mp hp).1 hpos
      · rw [nonpos_iff_eq_zero.mp (le_of_not_gt hpos),ENNReal.toReal_zero]
        exact hM
    _ = _ := by simp [S]
theorem sourceClass_root_null (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) (N B : ℕ) (p : CellPath d) :
    sourceClass Q μ N B p Q.carrierᶜ = 0 := by
  simp only [sourceClass,normalizedClass,classMeasure,Measure.smul_apply,smul_eq_mul]
  rw [Measure.restrict_apply Q.measurable.compl]
  have he : Q.carrierᶜ ∩ leafUnion Q
      (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
        (regularizationLabel Q μ N B p)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.1 (leafUnion_subset Q hQ _ hx.2)
  rw [he,measure_empty,mul_zero]
theorem sourceClass_ball_upper (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam : ℝ} (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {n : ℕ} (hn : n ≤ N) (x : Space d) {C : ℝ} (hC : 0 ≤ C) :
    (sourceClass Q μ N B p₀ (ball x (C*(Q.side/(2:ℝ)^n)))).toReal ≤
      ((2*Nat.ceil (2*C+4*Real.sqrt d)+1)^d:ℕ)*
        (((2:ℝ)^N)^(((d:ℝ)+1)*lam)*((2:ℝ)^N)^(-sourceProfile Q μ N B p₀ n)) := by
  have : IsProbabilityMeasure (sourceClass Q μ N B p₀) :=
    regularization_class_probability Q hQ μ N B hp₀
  have hh := measure_ball_le_cell_count Q hQ (sourceClass Q μ N B p₀)
    (sourceClass_root_null Q hQ μ N B p₀) n x (C*(Q.side/(2:ℝ)^n)) (by positivity)
    (fun p hp hpos => (sourceClass_occupied_comparison Q hQ μ hN hB hwidth hlarge hp₀ hn
      ((mem_cubePaths _ _ _).mp hp) hpos).2)
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast cellsMeetingBall_card Q hQ n x hC (le_refl _)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ConditionalBalls
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
theorem conditional_real_le (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (A T : Set (Space d)) :
    (ProbabilityTheory.cond ρ A T).toReal ≤ (ρ T).toReal/(ρ A).toReal := by
  unfold ProbabilityTheory.cond
  simp only [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv]
  have hh : ((ρ.restrict A) T).toReal ≤ (ρ T).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_apply_le _ _)
  simpa only [div_eq_mul_inv,mul_comm] using
    mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (show 0 ≤ (ρ A).toReal from ENNReal.toReal_nonneg))
theorem sourceClass_conditional_probability (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] (N B : ℕ)
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N) (P : CellPath d)
    (hPpos : 0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier) :
    IsProbabilityMeasure (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier) := by
  have : IsProbabilityMeasure (sourceClass Q μ N B p₀) :=
    regularization_class_probability Q hQ μ N B hp₀
  exact ProbabilityTheory.cond_isProbabilityMeasure hPpos.ne'
theorem sourceClass_conditional_ball_upper (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam : ℝ} (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {p n : ℕ} (hpN : p ≤ N) (hn : n ≤ N) {P : CellPath d} (hP : P.length = p)
    (hPpos : 0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier)
    (x : Space d) {C : ℝ} (hC : 0 ≤ C) :
    (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier
      (ball x (C*(Q.side/(2:ℝ)^n)))).toReal ≤
      ((2*Nat.ceil (2*C+4*Real.sqrt d)+1)^d:ℕ)*((2:ℝ)^N)^
        (sourceProfile Q μ N B p₀ p-sourceProfile Q μ N B p₀ n+2*((d:ℝ)+1)*lam) := by
  have : IsProbabilityMeasure (sourceClass Q μ N B p₀) :=
    regularization_class_probability Q hQ μ N B hp₀
  let R : ℝ := (2:ℝ)^N
  let c : ℝ := ((d:ℝ)+1)*lam
  let mp := sourceProfile Q μ N B p₀ p
  let mn := sourceProfile Q μ N B p₀ n
  let D : ℝ := ((2*Nat.ceil (2*C+4*Real.sqrt d)+1)^d:ℕ)
  have hRp : 0 < R := by dsimp [R]; positivity
  have hb := sourceClass_ball_upper Q hQ μ hN hB hwidth hlarge hp₀ hn x hC
  have hl := (sourceClass_occupied_comparison Q hQ μ hN hB hwidth hlarge hp₀ hpN hP hPpos).1
  have hc := conditional_real_le (sourceClass Q μ N B p₀) (Q.descendant P).carrier
    (ball x (C*(Q.side/(2:ℝ)^n)))
  have hratio := div_le_div₀ (show 0 ≤ D*(R^c*R^(-mn)) by dsimp [D]; positivity)
    hb (show 0 < R^(-c)*R^(-mp) by positivity) (show R^(-c)*R^(-mp) ≤
      (sourceClass Q μ N B p₀ (Q.descendant P).carrier).toReal by
        simpa only [c,mp,R,neg_mul] using hl)
  apply (hc.trans hratio).trans_eq
  change (D*(R^c*R^(-mn)))/(R^(-c)*R^(-mp)) = D*R^(mp-mn+2*((d:ℝ)+1)*lam)
  rw [mul_div_assoc,← Real.rpow_add hRp,← Real.rpow_add hRp,← Real.rpow_sub hRp]
  congr 2
  dsimp [c]
  ring
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RescaledConditional
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
public noncomputable def cellScaleMap (p : ℕ) (c : Space d) (z : Space d) : Space d :=
  (2:ℝ)^p • (z-c)
theorem cellScaleMap_continuous (p : ℕ) (c : Space d) : Continuous (cellScaleMap p c) := by
  change Continuous (fun z : Space d => (2:ℝ)^p • (z-c))
  exact (continuous_id.sub continuous_const).const_smul ((2:ℝ)^p)
theorem cellScaleMap_preimage_ball (p : ℕ) (c x : Space d) (r : ℝ) :
    cellScaleMap p c ⁻¹' ball x r = ball (c+((2:ℝ)^p)⁻¹ • x) (r/(2:ℝ)^p) := by
  ext z
  have hs : 0 < (2:ℝ)^p := by positivity
  have he : (2:ℝ)^p • (z-c)-x = (2:ℝ)^p • (z-(c+((2:ℝ)^p)⁻¹ • x)) := by
    simp only [smul_sub,smul_add,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    abel
  simp only [mem_preimage,mem_ball,dist_eq_norm,cellScaleMap]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hs,lt_div_iff₀ hs]
  simp only [mul_comm]
theorem rescaled_conditional_ball_apply (ρ : Measure (Space d)) (p : ℕ) (c : Space d)
    (P : Set (Space d)) (x : Space d) (r : ℝ) :
    (Measure.map (cellScaleMap p c) (ProbabilityTheory.cond ρ P)) (ball x r) =
      ProbabilityTheory.cond ρ P (ball (c+((2:ℝ)^p)⁻¹ • x) (r/(2:ℝ)^p)) := by
  rw [Measure.map_apply (cellScaleMap_continuous p c).measurable measurableSet_ball,
    cellScaleMap_preimage_ball]
theorem sourceClass_rescaled_dyadic_ball (Q : DyadicCube d) (hQ : Q.side = 1)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam : ℝ} (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {p n : ℕ} (hpn : p ≤ n) (hn : n ≤ N) {P : CellPath d} (hP : P.length = p)
    (hPpos : 0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier)
    (x : Space d) {C : ℝ} (hC : 0 ≤ C) :
    ((Measure.map (cellScaleMap p (Q.descendant P).center)
      (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier))
        (ball x (C/(2:ℝ)^(n-p)))).toReal ≤
      ((2*Nat.ceil (2*C+4*Real.sqrt d)+1)^d:ℕ)*((2:ℝ)^N)^
        (sourceProfile Q μ N B p₀ p-sourceProfile Q μ N B p₀ n+2*((d:ℝ)+1)*lam) := by
  rw [rescaled_conditional_ball_apply]
  have hr : (C/(2:ℝ)^(n-p))/(2:ℝ)^p = C*(Q.side/(2:ℝ)^n) := by
    rw [div_div,← pow_add,Nat.sub_add_cancel hpn,hQ]
    ring
  rw [hr]
  exact sourceClass_conditional_ball_upper Q (by rw [hQ]; norm_num) μ hN hB hwidth hlarge hp₀
    (hpn.trans hn) hn hP hPpos _ hC
theorem dyadic_radius_bracket {m : ℕ} {r : ℝ}
    (hmin : 1/(2:ℝ)^m ≤ r) (hmax : r ≤ 1) :
    ∃ j ≤ m, r ≤ 1/(2:ℝ)^j ∧ 1/(2:ℝ)^j ≤ 2*r := by
  induction m with
  | zero =>
    refine ⟨0,le_rfl,?_,?_⟩
    · simpa using hmax
    · norm_num at hmin ⊢
      linarith
  | succ m ih =>
    by_cases hcoarse : 1/(2:ℝ)^m ≤ r
    · obtain ⟨j,hj,hr,hjr⟩ := ih hcoarse
      exact ⟨j,hj.trans (Nat.le_succ m),hr,hjr⟩
    · refine ⟨m,Nat.le_succ m,(lt_of_not_ge hcoarse).le,?_⟩
      have he : 1/(2:ℝ)^m = 2*(1/(2:ℝ)^(m+1)) := by rw [pow_succ]; field_simp
      rw [he]
      linarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ConditionalFrostman
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
public noncomputable def profileDrop (m : ℝ → ℝ) (N : ℕ) (s : ℝ) (p t : ℕ) : ℝ :=
  (m p-s*(p:ℝ)/N)-PlanarFalconer.intervalMin (fun n : ℕ => m n-s*(n:ℝ)/N) p t
theorem profileDrop_nonneg (m : ℝ → ℝ) (N : ℕ) (s : ℝ) {p t : ℕ} (hpt : p ≤ t) :
    0 ≤ profileDrop m N s p t := by
  exact sub_nonneg.mpr (PlanarFalconer.intervalMin_le _ le_rfl hpt)
theorem profile_drop_weight (m : ℝ → ℝ) {N : ℕ} (hN : 0 < N) (s E : ℝ)
    {p n t : ℕ} (hpn : p ≤ n) (hnt : n ≤ t) :
    ((2:ℝ)^N)^(m p-m n+E) ≤
      ((2:ℝ)^N)^(profileDrop m N s p t+E)*(1/(2:ℝ)^(n-p))^s := by
  have hR : 0 < (2:ℝ)^N := by positivity
  have hd : (1/(2:ℝ)^(n-p))^s = ((2:ℝ)^N)^(-s*(n-p:ℕ)/N) := by
    rw [one_div,Real.inv_rpow (by positivity),dyadic_power_rpow_as_R hN,
      ← Real.rpow_neg hR.le]
    congr 1
    ring
  rw [hd,← Real.rpow_add hR]
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
  have hh := PlanarFalconer.intervalMin_le (fun k : ℕ => m k-s*(k:ℝ)/N) hpn hnt
  dsimp only [profileDrop]
  rw [Nat.cast_sub hpn]
  calc
    m p-m n+E ≤ m p-(PlanarFalconer.intervalMin
      (fun k : ℕ => m k-s*(k:ℝ)/N) p t+s*(n:ℝ)/N)+E := by linarith
    _ = _ := by ring
theorem sourceClass_conditional_frostman (Q : DyadicCube d) (hQ : Q.side = 1)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam s : ℝ} (hs : 0 ≤ s) (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath d} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {p t : ℕ} (hpt : p ≤ t) (htN : t ≤ N) {P : CellPath d} (hP : P.length = p)
    (hPpos : 0 < sourceClass Q μ N B p₀ (Q.descendant P).carrier) :
    ∀ x : Space d, ∀ r : ℝ, 1/(2:ℝ)^(t-p) ≤ r → r ≤ 1 →
      (Measure.map (cellScaleMap p (Q.descendant P).center)
        (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier)) (ball x r) ≤
      ENNReal.ofReal ((((2*Nat.ceil (2+4*Real.sqrt d)+1)^d:ℕ):ℝ)*(2:ℝ)^s*
        ((2:ℝ)^N)^(profileDrop (sourceProfile Q μ N B p₀) N s p t+2*((d:ℝ)+1)*lam)*r^s) := by
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  let α := Measure.map (cellScaleMap p (Q.descendant P).center)
    (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant P).carrier)
  have : IsProbabilityMeasure (ProbabilityTheory.cond (sourceClass Q μ N B p₀)
      (Q.descendant P).carrier) := sourceClass_conditional_probability Q hside μ N B hp₀ P hPpos
  have : IsFiniteMeasure α := by dsimp [α]; infer_instance
  let m := sourceProfile Q μ N B p₀
  let E := 2*((d:ℝ)+1)*lam
  let D : ℝ := ((2*Nat.ceil (2+4*Real.sqrt d)+1)^d:ℕ)
  let R : ℝ := (2:ℝ)^N
  intro x r hr hr₁
  obtain ⟨j,hj,hrj,hjr⟩ := dyadic_radius_bracket hr hr₁
  have hn : p+j ≤ t := by omega
  have hball := sourceClass_rescaled_dyadic_ball Q hQ μ hN hB hwidth hlarge hp₀
    (Nat.le_add_right p j) (hn.trans htN) hP hPpos x (show (0:ℝ) ≤ 1 by norm_num)
  simp only [Nat.add_sub_cancel_left,mul_one] at hball
  have hmono : (α (ball x r)).toReal ≤ (α (ball x (1/(2:ℝ)^j))).toReal :=
    ENNReal.toReal_mono (measure_ne_top α _) (measure_mono (ball_subset_ball hrj))
  have hweight := profile_drop_weight m hN s E (Nat.le_add_right p j) hn
  simp only [Nat.add_sub_cancel_left] at hweight
  have hrpow : (1/(2:ℝ)^j)^s ≤ (2*r)^s :=
    Real.rpow_le_rpow (by positivity) hjr hs
  have hbound : (α (ball x r)).toReal ≤ D*(2:ℝ)^s*R^(profileDrop m N s p t+E)*r^s := by
    calc
      _ ≤ D*R^(m p-m ((p+j:ℕ):ℝ)+E) := hmono.trans hball
      _ ≤ D*(R^(profileDrop m N s p t+E)*(1/(2:ℝ)^j)^s) :=
        mul_le_mul_of_nonneg_left hweight (by dsimp [D]; positivity)
      _ ≤ D*(R^(profileDrop m N s p t+E)*(2*r)^s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow (by positivity))
          (by dsimp [D]; positivity)
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith [hrj,hjr])]; ring
  change α (ball x r) ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top α _)]
  exact ENNReal.ofReal_le_ofReal hbound
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianMass
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
public noncomputable def gaussianBallConstant (k : ℕ) : ℝ :=
  ∑' n : ℕ, Real.exp (-(n:ℝ))*((n:ℝ)+1)^k
theorem gaussianBallConstant_summable (k : ℕ) :
    Summable (fun n : ℕ => Real.exp (-(n:ℝ))*((n:ℝ)+1)^k) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul k (r := 1) zero_lt_one)
  have he (n : ℕ) : Real.exp (-(n:ℝ))*((n:ℝ)+1)^k =
      Real.exp 1 * (((n+1:ℕ):ℝ)^k*Real.exp (-1*((n+1:ℕ):ℝ))) := by
    have he' : Real.exp 1*Real.exp (-1*((n+1:ℕ):ℝ)) = Real.exp (-(n:ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [← he']
    push_cast
    ring
  simpa only [he] using h.mul_left (Real.exp 1)
theorem gaussianBallConstant_nonneg (k : ℕ) : 0 ≤ gaussianBallConstant k :=
  tsum_nonneg (fun n => by positivity)
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
public noncomputable def gaussianMassTerm (x : X) (B : ℝ) (n : ℕ) : X → ℝ≥0∞ :=
  (ball x (((n:ℝ)+1)/B)).indicator (fun _ => ENNReal.ofReal (Real.exp (-(n:ℝ))))
omit [MeasurableSpace X] [BorelSpace X] in
theorem gaussian_pointwise_majorant {B : ℝ} (hB : 0 < B) (x y : X) :
    ENNReal.ofReal (Real.exp (-(B*dist x y)^2)) ≤
      ∑' n : ℕ, gaussianMassTerm x B n y := by
  let n := Nat.floor (B*dist x y)
  have hn : (n:ℝ) ≤ B*dist x y := Nat.floor_le (by positivity)
  have hn' : B*dist x y < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hball : y ∈ ball x (((n:ℝ)+1)/B) := by
    rw [mem_ball,dist_comm,lt_div_iff₀ hB]
    simpa only [mul_comm] using hn'
  have hsq : (n:ℝ) ≤ (n:ℝ)^2 := by
    have hh : n ≤ n^2 := by nlinarith
    exact_mod_cast hh
  have hle : Real.exp (-(B*dist x y)^2) ≤ Real.exp (-(n:ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (B*dist x y-(n:ℝ))]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))) := ENNReal.ofReal_le_ofReal hle
    _ = gaussianMassTerm x B n y := by
      rw [gaussianMassTerm,indicator_of_mem hball]
    _ ≤ _ := ENNReal.le_tsum (f := fun j => gaussianMassTerm x B j y) n
theorem gaussian_mass_bound (μ : Measure X) {B K s : ℝ} {k : ℕ}
    (hB : 0 < B) (hK : 0 ≤ K) (hsk : s ≤ k)
    (hb : ∀ x : X, ∀ r : ℝ, 1/B ≤ r → μ (ball x r) ≤ ENNReal.ofReal (K*r^s))
    (x : X) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-(B*dist x y)^2)) ∂μ) ≤
      ENNReal.ofReal (K*(1/B)^s*gaussianBallConstant k) := by
  have hterm (n : ℕ) : (∫⁻ y, gaussianMassTerm x B n y ∂μ) ≤
      ENNReal.ofReal (K*(1/B)^s) *
        ENNReal.ofReal (Real.exp (-(n:ℝ))*((n:ℝ)+1)^k) := by
    rw [gaussianMassTerm,lintegral_indicator_const measurableSet_ball]
    have hr : 1/B ≤ ((n:ℝ)+1)/B := by
      exact (div_le_div_iff_of_pos_right hB).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hp : (((n:ℝ)+1)/B)^s ≤ (1/B)^s*((n:ℝ)+1)^k := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hB.le),one_div]
      have hh : ((n:ℝ)+1)^s ≤ ((n:ℝ)+1)^(k:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hsk
      rw [Real.rpow_natCast] at hh
      nlinarith [Real.rpow_nonneg (inv_nonneg.mpr hB.le) s]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ)))*ENNReal.ofReal (K*(((n:ℝ)+1)/B)^s) :=
        mul_le_mul_right (hb x _ hr) _
      _ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ)))*
          ENNReal.ofReal (K*((1/B)^s*((n:ℝ)+1)^k)) := by
        gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  calc
    _ ≤ ∫⁻ y, ∑' n : ℕ, gaussianMassTerm x B n y ∂μ :=
      lintegral_mono (gaussian_pointwise_majorant hB x)
    _ = ∑' n : ℕ, ∫⁻ y, gaussianMassTerm x B n y ∂μ :=
      lintegral_tsum (fun n => (measurable_const.indicator measurableSet_ball).aemeasurable)
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (K*(1/B)^s)*
        ENNReal.ofReal (Real.exp (-(n:ℝ))*((n:ℝ)+1)^k) := ENNReal.tsum_le_tsum hterm
    _ = _ := by
      rw [ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg
        (fun n : ℕ => by positivity) (gaussianBallConstant_summable k),
        ← ENNReal.ofReal_mul (by positivity)]
      rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianEnergy
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace
variable {d : ℕ}
theorem gaussian_mass_bound_real (μ : Measure (Space d)) {B K s : ℝ} {k : ℕ}
    (hB : 0 < B) (hK : 0 ≤ K) (hsk : s ≤ k)
    (hb : ∀ x : Space d, ∀ r : ℝ, 1/B ≤ r →
      μ (ball x r) ≤ ENNReal.ofReal (K*r^s)) (x : Space d) :
    (∫ y, Real.exp (-(B*dist x y)^2) ∂μ) ≤ K*(1/B)^s*gaussianBallConstant k := by
  rw [integral_eq_lintegral_of_nonneg_ae (by filter_upwards with y; positivity)
    (by fun_prop)]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (gaussian_mass_bound μ hB hK hsk hb x)
  rwa [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hK (by positivity))
    (gaussianBallConstant_nonneg k))] at h
theorem gaussian_energy_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {B K s : ℝ} {k : ℕ} (hB : 0 < B) (hK : 0 ≤ K) (hsk : s ≤ k)
    (hb : ∀ x : Space d, ∀ r : ℝ, 1/B ≤ r →
      μ (ball x r) ≤ ENNReal.ofReal (K*r^s)) :
    (∫ x, ∫ y, Real.exp (-(B*dist x y)^2) ∂μ ∂μ) ≤
      μ.real univ*(K*(1/B)^s*gaussianBallConstant k) := by
  have hi : Integrable (fun z : Space d × Space d =>
      Real.exp (-(B*dist z.1 z.2)^2)) (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono (by fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  calc
    _ ≤ ∫ _ : Space d, K*(1/B)^s*gaussianBallConstant k ∂μ :=
      integral_mono hi.integral_prod_left (integrable_const _)
        (gaussian_mass_bound_real μ hB hK hsk hb)
    _ = _ := by rw [integral_const,smul_eq_mul]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianLocalization
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem gaussian_localization_pointwise {B : ℝ} (hB : 1 ≤ B) (u v : Space d)
    (hv : ‖v‖ ≤ 2*B) :
    Real.exp (-2*(dist u v)^2) ≤
      (Real.exp 1*Real.exp (-‖u‖^2/(16*B^2)))*Real.exp (-(dist u v)^2) := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have htri : ‖u‖ ≤ dist u v+‖v‖ := by
    simpa only [dist_zero_right] using dist_triangle u v 0
  have hsq : ‖u‖^2 ≤ 2*(dist u v)^2+8*B^2 := by
    have hsum : ‖u‖ ≤ dist u v+2*B := htri.trans (by linarith)
    have ha := sq_nonneg (dist u v-2*B)
    have hb := mul_nonneg (sub_nonneg.mpr hsum) (show 0 ≤ dist u v+2*B+‖u‖ by positivity)
    nlinarith
  have hnum : ‖u‖^2 ≤ (16*B^2)*((dist u v)^2+1) := by
    have hbase : 1 ≤ B^2 := by nlinarith
    have hh := mul_nonneg (show 0 ≤ 16*B^2-2 by linarith) (sq_nonneg (dist u v))
    nlinarith
  have hdiv : ‖u‖^2/(16*B^2) ≤ (dist u v)^2+1 :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [hnum])
  rw [← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [neg_div]
  linarith
theorem gaussian_localized_mass (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    {B A q : ℝ} {k : ℕ} (hB : 1 ≤ B) (hA : 0 ≤ A) (hq : q ≤ k)
    (hsupport : ∀ᵐ v ∂ρ, ‖v‖ ≤ 2*B)
    (hball : ∀ x : Space d, ∀ r : ℝ, 1 ≤ r →
      ρ (ball x r) ≤ ENNReal.ofReal (A*r^q)) (u : Space d) :
    (∫ v, Real.exp (-2*(dist u v)^2) ∂ρ) ≤
      Real.exp 1*A*gaussianBallConstant k*Real.exp (-‖u‖^2/(16*B^2)) := by
  have hint (a : ℝ) (ha : 0 ≤ a) :
      Integrable (fun v => Real.exp (-a*(dist u v)^2)) ρ := by
    apply (integrable_const (1:ℝ)).mono (by fun_prop)
    filter_upwards with v
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_one]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg _))
  have hpotential : (∫ v, Real.exp (-(dist u v)^2) ∂ρ) ≤ A*gaussianBallConstant k := by
    have h := gaussian_mass_bound_real ρ (B := 1) zero_lt_one hA hq
      (by simpa only [div_one] using hball) u
    simpa using h
  have h1 : Integrable (fun v => Real.exp (-(dist u v)^2)) ρ := by
    simpa only [neg_mul,one_mul] using hint 1 zero_le_one
  calc
    _ ≤ ∫ v, (Real.exp 1*Real.exp (-‖u‖^2/(16*B^2)))*
        Real.exp (-(dist u v)^2) ∂ρ := by
      apply integral_mono_ae (hint 2 (by norm_num))
        (h1.const_mul _)
      filter_upwards [hsupport] with v hv
      exact gaussian_localization_pointwise hB u v hv
    _ = (Real.exp 1*Real.exp (-‖u‖^2/(16*B^2)))*
        (∫ v, Real.exp (-(dist u v)^2) ∂ρ) := integral_const_mul _ _
    _ ≤ (Real.exp 1*Real.exp (-‖u‖^2/(16*B^2)))*(A*gaussianBallConstant k) :=
      mul_le_mul_of_nonneg_left hpotential (by positivity)
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianConvolution
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace
variable {d : ℕ}
public noncomputable def euclideanFourierPhase (v x : Space d) : ℂ :=
  Complex.exp (((-(2*Real.pi)*inner ℝ x v:ℝ):ℂ)*Complex.I)
theorem sourceFourier_phase (μ : Measure (Space d)) (v : Space d) :
    PlanarFalconer.sourceFourier μ v = ∫ x, euclideanFourierPhase v x ∂μ := by
  simp only [PlanarFalconer.sourceFourier,charFun_apply,inner_smul_right,euclideanFourierPhase]
theorem shifted_gaussian_fourier (v x : Space d) :
    𝓕 (fun u : Space d => (Real.exp (-2*‖u-v‖^2):ℂ)) x =
      euclideanFourierPhase v x*
        (((Real.pi/2)^((d:ℝ)/2)*Real.exp (-(Real.pi^2/2)*‖x‖^2):ℝ):ℂ) := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    (volume : Measure (Space d)) (innerₗ (Space d))
    (fun u : Space d => (Real.exp (-2*‖u‖^2):ℂ)) (-v)) x
  change 𝓕 (fun u : Space d => (Real.exp (-2*‖u+(-v)‖^2):ℂ)) x =
    Real.fourierChar (inner ℝ (-v) x) •
      𝓕 (fun u : Space d => (Real.exp (-2*‖u‖^2):ℂ)) x at h
  rw [PlanarFalconer.source_gaussian_fourier (by norm_num : (0:ℝ) < 2)] at h
  have hp : (Real.fourierChar (inner ℝ (-v) x) : ℂ) = euclideanFourierPhase v x := by
    rw [Real.fourierChar_apply,euclideanFourierPhase,inner_neg_left,real_inner_comm x v]
    congr 1
    push_cast
    ring
  have hd : Module.finrank ℝ (Space d) = d := by simp [Space]
  simpa only [hd,sub_eq_add_neg,Circle.smul_def,smul_eq_mul,hp] using h
theorem gaussian_convolution_identity (β : Measure (Space d)) [IsFiniteMeasure β]
    (v : Space d) :
    (∫ u : Space d, (Real.exp (-2*‖u-v‖^2):ℂ)*PlanarFalconer.sourceFourier β u) =
      (((Real.pi/2:ℝ)^((d:ℝ)/2):ℝ):ℂ)*
        ∫ x, (Real.exp (-(Real.pi^2/2)*‖x‖^2):ℂ)*euclideanFourierPhase v x ∂β := by
  have hi : Integrable (fun u : Space d => (Real.exp (-2*‖u-v‖^2):ℂ)) :=
    ((PlanarFalconer.gaussian_lebesgue_integrable (V := Space d) (by norm_num : (0:ℝ)<2)).comp_sub_right v).ofReal
  rw [PlanarFalconer.sourceFourier_integral_swap β _ hi]
  simp only [shifted_gaussian_fourier,Complex.ofReal_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ProjectedDirections
section
namespace OAI
namespace Falconer
open NormedSpace
section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem normalize_dist_le {v w : E} {c : ℝ} (hc : 0 < c)
    (hv : c ≤ ‖v‖) (hw : c ≤ ‖w‖) :
    dist (normalize v) (normalize w) ≤ (2 / c) * dist v w := by
  have hvpos : 0 < ‖v‖ := hc.trans_le hv
  have hwne : w ≠ 0 := norm_pos_iff.mp (hc.trans_le hw)
  have hscale : ‖v‖ * dist (normalize v) (normalize w) ≤ 2 * dist v w := by
    calc
      ‖v‖ * dist (normalize v) (normalize w) =
          dist (‖v‖ • normalize v) (‖v‖ • normalize w) := by
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      _ ≤ dist (‖v‖ • normalize v) (‖w‖ • normalize w) +
          dist (‖w‖ • normalize w) (‖v‖ • normalize w) := dist_triangle _ _ _
      _ = dist v w + |‖w‖ - ‖v‖| := by
        have he : dist (‖w‖ • normalize w) (‖v‖ • normalize w) = |‖w‖ - ‖v‖| := by
          rw [dist_eq_norm, ← sub_smul, norm_smul, norm_normalize hwne,
            Real.norm_eq_abs, mul_one]
        rw [he, norm_smul_normalize, norm_smul_normalize]
      _ ≤ dist v w + dist w v :=
        add_le_add le_rfl (by simpa only [dist_eq_norm] using abs_norm_sub_norm_le w v)
      _ = 2 * dist v w := by rw [dist_comm w v]; ring
  calc
    dist (normalize v) (normalize w) ≤ (2 * dist v w) / ‖v‖ := by
      apply (le_div_iff₀ hvpos).mpr
      simpa only [mul_comm] using hscale
    _ ≤ (2 * dist v w) / c :=
      div_le_div_of_nonneg_left (by positivity) hc hv
    _ = (2 / c) * dist v w := by ring
theorem normalize_map_radial (P : E →L[ℝ] F) {x y : E} (hxy : y ≠ x) :
    normalize (P (normalize (y - x))) = normalize (P y - P x) := by
  change normalize (P (‖y - x‖⁻¹ • (y - x))) = _
  rw [map_smul, normalize_smul_of_pos
    (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))), map_sub]
theorem normalized_projection_dist_le (P : E →L[ℝ] F) {c : ℝ} (hc : 0 < c)
    (hP : ‖P‖ ≤ 1) {v w : E} (hv : c ≤ ‖P v‖) (hw : c ≤ ‖P w‖) :
    dist (normalize (P v)) (normalize (P w)) ≤ (2 / c) * dist v w := by
  apply (normalize_dist_le hc hv hw).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    dist (P v) (P w) ≤ ‖P‖ * dist v w := by
      simpa only [dist_eq_norm, map_sub] using P.le_opNorm (v - w)
    _ ≤ 1 * dist v w := mul_le_mul_of_nonneg_right hP dist_nonneg
    _ = dist v w := one_mul _
end
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SliceGeometry
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
variable {d : ℕ}
public noncomputable def pointSliceBand (V : Submodule ℝ (Space d)) (z : Space d) (δ : ℝ) :
    Set (Space d) := {x | ‖Vᗮ.starProjection x-z‖ ≤ δ}
public noncomputable def directionSliceBand (V : Submodule ℝ (Space d)) (δ : ℝ) :
    Set (Sphere d) := {w | ‖Vᗮ.starProjection (w:Space d)‖ ≤ δ}
theorem directionSliceBand_projection_lower (V : Submodule ℝ (Space d))
    {w : Sphere d} {δ : ℝ} (hw : w ∈ directionSliceBand V δ) :
    1-δ ≤ ‖V.starProjection (w:Space d)‖ := by
  have he : (w:Space d) = V.starProjection (w:Space d)+Vᗮ.starProjection (w:Space d) := by
    rw [Submodule.starProjection_orthogonal_val]
    abel
  have hh := norm_add_le (V.starProjection (w:Space d)) (Vᗮ.starProjection (w:Space d))
  rw [← he,sphere_norm] at hh
  change ‖Vᗮ.starProjection (w:Space d)‖ ≤ δ at hw
  linarith
theorem norm_sub_normalize (v : Space d) (hv : v ≠ 0) :
    ‖v-normalize v‖ = |‖v‖-1| := by
  calc
    _ = ‖(‖v‖-1) • normalize v‖ := by
      congr 1
      rw [sub_smul,norm_smul_normalize,one_smul]
    _ = _ := by rw [norm_smul,norm_normalize hv,Real.norm_eq_abs,mul_one]
theorem directionSliceBand_normalize_error (V : Submodule ℝ (Space d))
    {w : Sphere d} {δ : ℝ} (hδ : δ < 1) (hw : w ∈ directionSliceBand V δ) :
    ‖normalize (V.starProjection (w:Space d))-(w:Space d)‖ ≤ 2*δ := by
  have hp : V.starProjection (w:Space d) ≠ 0 := norm_pos_iff.mp
    ((sub_pos.mpr hδ).trans_le (directionSliceBand_projection_lower V hw))
  have herr : ‖V.starProjection (w:Space d)-(w:Space d)‖ ≤ δ := by
    change ‖Vᗮ.starProjection (w:Space d)‖ ≤ δ at hw
    simpa only [Submodule.starProjection_orthogonal_val,norm_sub_rev] using hw
  have hnorm : |‖V.starProjection (w:Space d)‖-1| ≤ δ := by
    simpa only [sphere_norm] using (abs_norm_sub_norm_le _ (w:Space d)).trans herr
  calc
    _ ≤ ‖normalize (V.starProjection (w:Space d))-V.starProjection (w:Space d)‖+
        ‖V.starProjection (w:Space d)-(w:Space d)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ+δ := add_le_add (by rw [norm_sub_rev,norm_sub_normalize _ hp]; exact hnorm) herr
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianProjection
section
namespace OAI
namespace Falconer
open MeasureTheory ProbabilityTheory
variable {d : ℕ}
theorem gaussian_orthogonal_projection (V : Submodule ℝ (Space d)) :
    (stdGaussian (Space d)).map V.orthogonalProjectionOnto = stdGaussian V := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply,integral_map V.orthogonalProjectionOnto.continuous.measurable.aemeasurable
    (by fun_prop)]
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [← charFun_apply,charFun_stdGaussian,charFun_stdGaussian]
  rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianLebesgue
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal FourierTransform
variable {d : ℕ}
public noncomputable def gaussianLebesgue (d : ℕ) : Measure (Space d) :=
  (volume : Measure (Space d)).withDensity (fun x => ENNReal.ofReal (Real.exp (-(1/2:ℝ)*‖x‖^2)))
public instance gaussianLebesgue_finite : IsFiniteMeasure (gaussianLebesgue d) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal
    (PlanarFalconer.gaussian_lebesgue_integrable (by norm_num : (0:ℝ) < 1/2))
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
  exact ENNReal.ofReal_ne_top
theorem gaussianLebesgue_sourceFourier (v : Space d) :
    PlanarFalconer.sourceFourier (gaussianLebesgue d) v =
      (((2*Real.pi)^((d:ℝ)/2)*Real.exp (-(2*Real.pi^2)*‖v‖^2):ℝ):ℂ) := by
  have he : PlanarFalconer.sourceFourier (gaussianLebesgue d) v =
      𝓕 (fun x : Space d => (Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ)) v := by
    rw [sourceFourier_phase,gaussianLebesgue,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,Complex.real_smul]
    simp only [euclideanFourierPhase,smul_eq_mul]
    rw [mul_comm]
    congr 2
    ring_nf
  rw [he,PlanarFalconer.source_gaussian_fourier (by norm_num : (0:ℝ) < 1/2)]
  simp only [Space,finrank_euclideanSpace,Fintype.card_fin]
  congr 1
  congr 1 <;> ring_nf
public noncomputable def gaussianVolumeNormalization (d : ℕ) : ℝ := ((2*Real.pi)^((d:ℝ)/2))⁻¹
public noncomputable def normalizedGaussianLebesgue (d : ℕ) : Measure (Space d) :=
  ENNReal.ofReal (gaussianVolumeNormalization d) • gaussianLebesgue d
public instance normalizedGaussianLebesgue_finite : IsFiniteMeasure (normalizedGaussianLebesgue d) := by
  refine ⟨?_⟩
  change ENNReal.ofReal (gaussianVolumeNormalization d)*gaussianLebesgue d univ < ∞
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
theorem normalizedGaussianLebesgue_sourceFourier (v : Space d) :
    PlanarFalconer.sourceFourier (normalizedGaussianLebesgue d) v =
      (Real.exp (-(2*Real.pi^2)*‖v‖^2):ℂ) := by
  have hpos : 0 < (2*Real.pi)^((d:ℝ)/2) := by positivity
  rw [PlanarFalconer.sourceFourier,charFun_apply,normalizedGaussianLebesgue,integral_smul_measure]
  change (ENNReal.ofReal (gaussianVolumeNormalization d)).toReal •
    PlanarFalconer.sourceFourier (gaussianLebesgue d) v = _
  rw [ENNReal.toReal_ofReal (by unfold gaussianVolumeNormalization; positivity),
    gaussianLebesgue_sourceFourier,Complex.real_smul]
  unfold gaussianVolumeNormalization
  push_cast
  rw [← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hpos.ne'),one_mul]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianDensity
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d : ℕ}
theorem gaussian_frequency_scale (t : Space d) :
    2*Real.pi^2*‖((-(2*Real.pi))⁻¹) • t‖^2 = ‖t‖^2/2 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
theorem normalizedGaussianLebesgue_eq_standard :
    normalizedGaussianLebesgue d = stdGaussian (Space d) := by
  apply Measure.ext_of_charFun
  ext t
  let v : Space d := ((-(2*Real.pi))⁻¹) • t
  have he : (-(2*Real.pi)) • v = t := by
    dsimp [v]
    rw [smul_smul,mul_inv_cancel₀
      (neg_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)),one_smul]
  have hh := normalizedGaussianLebesgue_sourceFourier v
  change charFun (normalizedGaussianLebesgue d) ((-(2*Real.pi)) • v) = _ at hh
  rw [he] at hh
  rw [hh,charFun_stdGaussian]
  dsimp [v]
  have hs := gaussian_frequency_scale t
  rw [show -(2*Real.pi^2)*‖((-(2*Real.pi))⁻¹) • t‖^2 = -‖t‖^2/2 by linarith]
  simp only [Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_pow,
    Complex.ofReal_ofNat]
theorem gaussianLebesgue_le_volume : gaussianLebesgue d ≤ (volume : Measure (Space d)) := by
  calc
    _ ≤ (volume : Measure (Space d)).withDensity (fun _ => (1:ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards with x
      have he : Real.exp (-(1/2:ℝ)*‖x‖^2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal he
    _ = _ := by rw [withDensity_const,one_smul]
theorem standard_gaussian_le_volume : stdGaussian (Space d) ≤
    ENNReal.ofReal (gaussianVolumeNormalization d) • (volume : Measure (Space d)) := by
  rw [← normalizedGaussianLebesgue_eq_standard]
  unfold normalizedGaussianLebesgue
  gcongr
  exact gaussianLebesgue_le_volume
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianBox
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {j : ℕ}
public noncomputable def coordinateBox (j : ℕ) (r : ℝ) : Set (Space j) :=
  {x | ∀ i, |x i| ≤ r}
theorem coordinateBox_measurable (r : ℝ) : MeasurableSet (coordinateBox j r) := by
  simp only [coordinateBox,ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le (by fun_prop) measurable_const
theorem coordinateBox_volume {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Space j)) (coordinateBox j r) = ENNReal.ofReal ((2*r)^j) := by
  rw [← (PiLp.volume_preserving_toLp (Fin j)).measure_preimage
    (coordinateBox_measurable r).nullMeasurableSet]
  have he : (@WithLp.toLp 2 (Fin j → ℝ)) ⁻¹' coordinateBox j r =
      Set.pi univ (fun _ : Fin j => Icc (-r) r) := by
    ext x
    simp [coordinateBox,abs_le,Pi.le_def,forall_and]
  rw [he,volume_pi_pi]
  simp only [Real.volume_Icc,sub_neg_eq_add,← two_mul,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*r)]
theorem gaussian_linear_bands (L : Space j →L[ℝ] Space j)
    (hL : LinearMap.det (L : Space j →ₗ[ℝ] Space j) ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) :
    stdGaussian (Space j) {x | ∀ i, |L x i| ≤ r} ≤
      ENNReal.ofReal (gaussianVolumeNormalization j*
        |(LinearMap.det (L : Space j →ₗ[ℝ] Space j))⁻¹| * (2*r)^j) := by
  have hc : 0 ≤ gaussianVolumeNormalization j := by unfold gaussianVolumeNormalization; positivity
  calc
    _ ≤ (ENNReal.ofReal (gaussianVolumeNormalization j) • (volume : Measure (Space j)))
        (L ⁻¹' coordinateBox j r) := standard_gaussian_le_volume _
    _ = _ := by
      rw [Measure.smul_apply,smul_eq_mul,Measure.addHaar_preimage_continuousLinearMap volume hL,
        coordinateBox_volume hr,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by unfold gaussianVolumeNormalization; positivity)]
      congr 1
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianVectorBand
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianVectorBandConstant : ℝ := 2*(1+gaussianBandConstant)
theorem gaussianVectorBandConstant_pos : 0 < gaussianVectorBandConstant := by
  unfold gaussianVectorBandConstant
  linarith [gaussianBandConstant_pos]
theorem gaussian_vector_band (z : Space d) {r : ℝ} (hr : 0 < r) :
    stdGaussian (Space d) {x | |inner ℝ z x| ≤ r} ≤
      ENNReal.ofReal (gaussianVectorBandConstant*r/(‖z‖+r)) := by
  have hc := gaussianBandConstant_pos
  have hd : 0 < ‖z‖+r := add_pos_of_nonneg_of_pos (norm_nonneg _) hr
  by_cases hz : ‖z‖ ≤ r
  · apply (prob_le_one : stdGaussian (Space d) {x | |inner ℝ z x| ≤ r} ≤ 1).trans
    apply ENNReal.one_le_ofReal.mpr
    apply (le_div_iff₀ hd).mpr
    unfold gaussianVectorBandConstant
    nlinarith
  · have hn : 0 < ‖z‖ := lt_trans hr (lt_of_not_ge hz)
    let u : Space d := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by simp [u,norm_smul,hn.ne']
    have he : {x : Space d | |inner ℝ z x| ≤ r} =
        {x : Space d | |inner ℝ u x| ≤ r/‖z‖} := by
      ext x
      simp only [mem_ofPred_eq,u,inner_smul_left,conj_trivial,abs_mul,abs_inv,abs_norm]
      rw [inv_mul_eq_div,div_le_div_iff_of_pos_right hn]
    rw [he]
    apply (gaussian_unit_inner_band hu (div_nonneg hr.le hn.le)).trans
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hn hd).mpr
    unfold gaussianVectorBandConstant
    have hh := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hz))
      (mul_nonneg hc.le hr.le)
    nlinarith [mul_pos hc (mul_pos hr hn)]
theorem gaussianRows_vector_band (z : Space d) {r : ℝ} (hr : 0 < r) :
    gaussianRows d h {A | ∀ i, |inner ℝ z (A i)| ≤ r} ≤
      ENNReal.ofReal ((gaussianVectorBandConstant*r/(‖z‖+r))^h) := by
  have he : {A : Fin h → Space d | ∀ i, |inner ℝ z (A i)| ≤ r} =
      Set.pi univ (fun _ => {x : Space d | |inner ℝ z x| ≤ r}) := by ext A; simp
  rw [gaussianRows,he,Measure.pi_pi]
  calc
    _ ≤ ∏ _ : Fin h, ENNReal.ofReal (gaussianVectorBandConstant*r/(‖z‖+r)) :=
      Finset.prod_le_prod' (fun _ _ => gaussian_vector_band z hr)
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        ← ENNReal.ofReal_pow (div_nonneg
          (mul_nonneg gaussianVectorBandConstant_pos.le hr.le) (by positivity))]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPointBand
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianRowCoordinates (A : Fin h → Space d) (x : Space d) : Space h :=
  WithLp.toLp 2 (fun i => inner ℝ x (A i))
public noncomputable def gaussianPointBand (A : Fin h → Space d) (z : Space h) (r : ℝ) : Set (Space d) :=
  {x | ∀ i, |inner ℝ x (A i)-z i| ≤ r}
theorem gaussianPointBand_measurable (A : Fin h → Space d) (z : Space h) (r : ℝ) :
    MeasurableSet (gaussianPointBand A z r) := by
  simp only [gaussianPointBand,ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_le (by fun_prop) measurable_const
theorem gaussianPointBand_parameter_measure (A : Fin h → Space d) (x : Space d)
    {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Space h)) {z | x ∈ gaussianPointBand A z r} = ENNReal.ofReal ((2*r)^h) := by
  have he : {z : Space h | x ∈ gaussianPointBand A z r} =
      (fun z => z-gaussianRowCoordinates A x) ⁻¹' coordinateBox h r := by
    ext z
    simp only [gaussianPointBand,coordinateBox,gaussianRowCoordinates,mem_ofPred_eq,
      mem_preimage,PiLp.sub_apply,abs_sub_comm]
  rw [he]
  simpa only [sub_eq_add_neg] using
    (measure_preimage_add_right (volume : Measure (Space h)) (-gaussianRowCoordinates A x)
      (coordinateBox h r)).trans (coordinateBox_volume hr)
theorem gaussianPointBand_integrated_mass (μ : Measure (Space d)) [SFinite μ]
    (A : Fin h → Space d) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ z : Space h, μ (gaussianPointBand A z r)) = ENNReal.ofReal ((2*r)^h)*μ univ := by
  let S : Set (Space h × Space d) := {p | p.2 ∈ gaussianPointBand A p.1 r}
  have hS : MeasurableSet S := by
    change MeasurableSet {p : Space h × Space d | ∀ i, |inner ℝ p.2 (A i)-p.1 i| ≤ r}
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  calc
    _ = ((volume : Measure (Space h)).prod μ) S := (Measure.prod_apply hS).symm
    _ = ∫⁻ x, (volume : Measure (Space h)) {z | x ∈ gaussianPointBand A z r} ∂μ :=
      Measure.prod_apply_symm hS
    _ = ∫⁻ _ : Space d, ENNReal.ofReal ((2*r)^h) ∂μ := by
      apply lintegral_congr
      intro x
      exact gaussianPointBand_parameter_measure A x hr
    _ = _ := lintegral_const _
theorem gaussianPointBand_pair_difference (A : Fin h → Space d) (z : Space h) {r : ℝ}
    {x y : Space d} (hx : x ∈ gaussianPointBand A z r) (hy : y ∈ gaussianPointBand A z r) :
    ∀ i, |inner ℝ (x-y) (A i)| ≤ 2*r := by
  intro i
  calc
    _ = |(inner ℝ x (A i)-z i)-(inner ℝ y (A i)-z i)| := by rw [inner_sub_left]; congr 1; ring
    _ ≤ |inner ℝ x (A i)-z i|+|inner ℝ y (A i)-z i| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (inner ℝ x (A i)-z i) (inner ℝ y (A i)-z i)
    _ ≤ 2*r := by linarith [hx i,hy i]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianRowMap
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianRowMap (A : Fin h → Space d) : Space d →L[ℝ] Space h :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin h => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => innerSL ℝ (A i)))
@[simp] theorem gaussianRowMap_apply (A : Fin h → Space d) (x : Space d) (i : Fin h) :
    gaussianRowMap A x i = inner ℝ x (A i) := by
  change inner ℝ (A i) x = inner ℝ x (A i)
  exact real_inner_comm _ _
theorem gaussianRowMap_adjoint_basis (A : Fin h → Space d) (i : Fin h) :
    (gaussianRowMap A).adjoint (EuclideanSpace.basisFun (Fin h) ℝ i) = A i := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left,EuclideanSpace.basisFun_inner,gaussianRowMap_apply]
  exact real_inner_comm _ _
theorem coordinate_norm_le_card_mul (x : Space h) {r : ℝ}
    (hx : ∀ i, |x i| ≤ r) : ‖x‖ ≤ (h:ℝ)*r := by
  calc
    _ = ‖∑ i : Fin h, x i • EuclideanSpace.basisFun (Fin h) ℝ i‖ := by
      exact congrArg norm ((EuclideanSpace.basisFun (Fin h) ℝ).sum_repr x).symm
    _ ≤ ∑ i : Fin h, ‖x i • EuclideanSpace.basisFun (Fin h) ℝ i‖ := norm_sum_le _ _
    _ = ∑ i : Fin h, |x i| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul,Real.norm_eq_abs,(EuclideanSpace.basisFun (Fin h) ℝ).norm_eq_one,mul_one]
    _ ≤ ∑ _ : Fin h, r := Finset.sum_le_sum (fun i _ => hx i)
    _ = _ := by simp
theorem gaussianRowMap_norm_le_of_bands (A : Fin h → Space d) (x : Space d) {r : ℝ}
    (hx : ∀ i, |inner ℝ x (A i)| ≤ r) : ‖gaussianRowMap A x‖ ≤ (h:ℝ)*r :=
  coordinate_norm_le_card_mul _ (by simpa only [gaussianRowMap_apply] using hx)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.FrameEmbedding
section
namespace OAI
namespace Falconer
variable {d h : ℕ}
public noncomputable def frameLinearMap (v : Fin h → Space d) : Space h →ₗ[ℝ] Space d :=
  (EuclideanSpace.basisFun (Fin h) ℝ).toBasis.constr ℝ v
@[simp] theorem frameLinearMap_basis (v : Fin h → Space d) (i : Fin h) :
    frameLinearMap v (EuclideanSpace.basisFun (Fin h) ℝ i) = v i :=
  (EuclideanSpace.basisFun (Fin h) ℝ).toBasis.constr_basis ℝ v i
theorem frameLinearMap_orthonormal {v : Fin h → Space d} (hv : Orthonormal ℝ v) :
    Orthonormal ℝ (frameLinearMap v ∘ (EuclideanSpace.basisFun (Fin h) ℝ).toBasis) := by
  rw [orthonormal_iff_ite] at hv ⊢
  intro i j
  change inner ℝ (frameLinearMap v (EuclideanSpace.basisFun (Fin h) ℝ i))
    (frameLinearMap v (EuclideanSpace.basisFun (Fin h) ℝ j)) = _
  simpa only [frameLinearMap_basis] using hv i j
theorem orthonormal_frame_embedding {v : Fin h → Space d} (hv : Orthonormal ℝ v) :
    ∃ e : Space h →ₗᵢ[ℝ] Space d,
      ∀ i, e (EuclideanSpace.basisFun (Fin h) ℝ i) = v i := by
  let e : Space h →ₗᵢ[ℝ] Space d := (frameLinearMap v).isometryOfOrthonormal
    (v := (EuclideanSpace.basisFun (Fin h) ℝ).toBasis)
    (EuclideanSpace.basisFun (Fin h) ℝ).orthonormal (frameLinearMap_orthonormal hv)
  refine ⟨e,?_⟩
  intro i
  change frameLinearMap v (EuclideanSpace.basisFun (Fin h) ℝ i) = v i
  exact frameLinearMap_basis v i
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianSlabBox
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n : ℕ}
theorem gaussian_lower_volume_bounded (S : Set (Space n)) (hS : MeasurableSet S)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x ∈ S, ‖x‖ ≤ B) :
    ENNReal.ofReal (gaussianVolumeNormalization n*Real.exp (-(1/2:ℝ)*B^2))*volume S ≤
      stdGaussian (Space n) S := by
  rw [← normalizedGaussianLebesgue_eq_standard,normalizedGaussianLebesgue,
    Measure.smul_apply,smul_eq_mul,gaussianLebesgue,withDensity_apply _ hS,
    ENNReal.ofReal_mul (by unfold gaussianVolumeNormalization; positivity)]
  rw [mul_assoc]
  apply mul_le_mul_right
  rw [← setLIntegral_const]
  apply setLIntegral_mono' hS
  intro x hx
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hh := hbound x hx
  nlinarith [norm_nonneg x]
public def coordinateSlabBox (c : Space (n+1)) (r ρ : ℝ) : Set (Space (n+1)) :=
  {x | |x 0| ≤ r ∧ ∀ i : Fin n, |x i.succ-c i.succ| ≤ ρ}
theorem coordinateSlabBox_measurable (c : Space (n+1)) (r ρ : ℝ) :
    MeasurableSet (coordinateSlabBox c r ρ) := by
  simp only [coordinateSlabBox,ofPred_and,ofPred_forall]
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const))
theorem coordinateSlabBox_volume (c : Space (n+1)) {r ρ : ℝ}
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) :
    volume (coordinateSlabBox c r ρ) = ENNReal.ofReal ((2*r)*(2*ρ)^n) := by
  rw [← (PiLp.volume_preserving_toLp (Fin (n+1))).measure_preimage
    (coordinateSlabBox_measurable c r ρ).nullMeasurableSet]
  have he : (@WithLp.toLp 2 (Fin (n+1) → ℝ)) ⁻¹' coordinateSlabBox c r ρ =
      Set.pi univ (Fin.cases (Icc (-r) r)
        (fun i : Fin n => Icc (c i.succ-ρ) (c i.succ+ρ))) := by
    ext x
    simp only [mem_preimage,coordinateSlabBox,mem_ofPred_eq,mem_pi,mem_univ,true_implies,
      Fin.forall_fin_succ,Fin.cases_zero,Fin.cases_succ,mem_Icc,abs_le]
    constructor
    · rintro ⟨hx,ht⟩
      exact ⟨hx,fun i => by have hh := ht i; constructor <;> linarith [hh.1,hh.2]⟩
    · rintro ⟨hx,ht⟩
      exact ⟨hx,fun i => by have hh := ht i; constructor <;> linarith [hh.1,hh.2]⟩
  rw [he,volume_pi_pi,Fin.prod_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,Real.volume_Icc,sub_neg_eq_add,
    ← two_mul,show ∀ a : ℝ, a+ρ-(a-ρ) = 2*ρ by intro a; ring,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2*ρ),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r)]
theorem coordinateSlabBox_distance (c : Space (n+1)) {r ρ : ℝ}
    (hrρ : r ≤ ρ) (hc : |c 0| ≤ ρ) {x : Space (n+1)}
    (hx : x ∈ coordinateSlabBox c r ρ) : ‖x-c‖ ≤ (n+1:ℝ)*(2*ρ) := by
  rw [show (n+1:ℝ) = ((n+1:ℕ):ℝ) by norm_cast]
  apply coordinate_norm_le_card_mul
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change |x 0-c 0| ≤ 2*ρ
    calc
      _ ≤ |x 0|+|c 0| := abs_sub _ _
      _ ≤ 2*ρ := by linarith [hx.1]
  · change |x j.succ-c j.succ| ≤ 2*ρ
    have hnonneg : 0 ≤ ρ := (abs_nonneg _).trans hc
    exact (hx.2 j).trans (by linarith)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianLocalBand
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n : ℕ}
public noncomputable def gaussianLocalBandConstant (n : ℕ) (ρ : ℝ) : ℝ :=
  gaussianVolumeNormalization (n+1)*
    Real.exp (-(1/2:ℝ)*(1+(n+1:ℝ)*(2*ρ))^2)*2*(2*ρ)^n
theorem gaussianLocalBandConstant_pos {ρ : ℝ} (hρ : 0 < ρ) :
    0 < gaussianLocalBandConstant n ρ := by
  unfold gaussianLocalBandConstant gaussianVolumeNormalization
  positivity
theorem gaussian_local_band_lower {w b : Space (n+1)}
    (hw : ‖w‖ = 1) (hb : ‖b‖ ≤ 1) {r ρ : ℝ}
    (hr : 0 ≤ r) (hrρ : r ≤ ρ) (hρ : 0 ≤ ρ)
    (hwb : |inner ℝ w b| ≤ ρ) :
    ENNReal.ofReal (gaussianLocalBandConstant n ρ*r) ≤
      stdGaussian (Space (n+1))
        {x | ‖x-b‖ ≤ (n+1:ℝ)*(2*ρ) ∧ |inner ℝ w x| ≤ r} := by
  let u : Space (n+1) := EuclideanSpace.basisFun (Fin (n+1)) ℝ 0
  let e : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1) := (ℝ ∙ (u-w))ᗮ.reflection
  have he : e u = w := Submodule.reflection_sub
    (((EuclideanSpace.basisFun (Fin (n+1)) ℝ).norm_eq_one 0).trans hw.symm)
  let c := e.symm b
  have hc : |c 0| ≤ ρ := by
    have hi : c 0 = inner ℝ w b := by
      rw [← he,← e.apply_symm_apply b,e.inner_map_map]
      exact (EuclideanSpace.basisFun_inner (Fin (n+1)) ℝ _ 0).symm
    rwa [hi]
  have hn (x : Space (n+1)) (hx : x ∈ coordinateSlabBox c r ρ) :
      ‖x‖ ≤ 1+(n+1:ℝ)*(2*ρ) := by
    calc
      _ ≤ ‖x-c‖+‖c‖ := by simpa only [sub_add_cancel] using norm_add_le (x-c) c
      _ ≤ (n+1:ℝ)*(2*ρ)+1 := add_le_add (coordinateSlabBox_distance c hrρ hc hx)
        (by simpa only [c,e.symm.norm_map] using hb)
      _ = _ := by ring
  have hl := gaussian_lower_volume_bounded (coordinateSlabBox c r ρ)
    (coordinateSlabBox_measurable c r ρ) (by positivity) hn
  rw [coordinateSlabBox_volume c hr hρ,← ENNReal.ofReal_mul
    (by unfold gaussianVolumeNormalization; positivity)] at hl
  have hl' : ENNReal.ofReal (gaussianLocalBandConstant n ρ*r) ≤
      stdGaussian (Space (n+1)) (coordinateSlabBox c r ρ) := by
    convert hl using 1
    unfold gaussianLocalBandConstant
    congr 1
    ring
  let T : Set (Space (n+1)) :=
    {x | ‖x-b‖ ≤ (n+1:ℝ)*(2*ρ) ∧ |inner ℝ w x| ≤ r}
  have hT : MeasurableSet T := by
    simp only [T,ofPred_and]
    apply MeasurableSet.inter
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact measurableSet_le (by fun_prop) measurable_const
  have hs : coordinateSlabBox c r ρ ⊆ e ⁻¹' T := by
    intro x hx
    constructor
    · rw [← e.apply_symm_apply b,← e.map_sub,e.norm_map]
      exact coordinateSlabBox_distance c hrρ hc hx
    · rw [← he,e.inner_map_map]
      simpa only [u,EuclideanSpace.basisFun_inner] using hx.1
  calc
    _ ≤ stdGaussian (Space (n+1)) (coordinateSlabBox c r ρ) := hl'
    _ ≤ stdGaussian (Space (n+1)) (e ⁻¹' T) := measure_mono hs
    _ = stdGaussian (Space (n+1)) T := by
      rw [← Measure.map_apply e.continuous.measurable hT,stdGaussian_map]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianKernelGeometry
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d h : ℕ}
theorem linearMap_orthogonal_kernel_projection (L : Space d →L[ℝ] Space h) (x : Space d) :
    L (L.kerᗮ.starProjection x) = L x := by
  rw [Submodule.starProjection_orthogonal_val,map_sub]
  have hz : L (L.ker.starProjection x) = 0 := (L.ker.orthogonalProjectionOnto x).property
  rw [hz,sub_zero]
theorem gaussian_direction_band_kernel_distance (A : Fin h → Space d)
    {K r : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    {w : Sphere d} (hw : w ∈ gaussianDirectionBand A r) :
    ‖(gaussianRowMap A).kerᗮ.starProjection (w:Space d)‖ ≤ K*((h:ℝ)*r) := by
  exact (hbound w).trans (mul_le_mul_of_nonneg_left (gaussianRowMap_norm_le_of_bands A w hw) hK)
theorem gaussian_point_band_kernel_difference (A : Fin h → Space d) (z : Space h)
    {K r : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    {x y : Space d} (hx : x ∈ gaussianPointBand A z r) (hy : y ∈ gaussianPointBand A z r) :
    ‖(gaussianRowMap A).kerᗮ.starProjection (x-y)‖ ≤ K*((h:ℝ)*(2*r)) :=
  (hbound (x-y)).trans (mul_le_mul_of_nonneg_left
    (gaussianRowMap_norm_le_of_bands A (x-y) (gaussianPointBand_pair_difference A z hx hy)) hK)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianRowStability
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d h : ℕ}
theorem gaussianRowMap_adjoint_apply (A : Fin h → Space d) (a : Space h) :
    (gaussianRowMap A).adjoint a = ∑ i, a i • A i := by
  calc
    _ = (gaussianRowMap A).adjoint
        (∑ i, a i • EuclideanSpace.basisFun (Fin h) ℝ i) := by
      congr 1
      exact (EuclideanSpace.basisFun (Fin h) ℝ).sum_repr a |>.symm
    _ = _ := by simp only [map_sum,map_smul,gaussianRowMap_adjoint_basis]
theorem row_adjoint_near_isometry (A : Fin h → Space d)
    (e : Space h →ₗᵢ[ℝ] Space d) {ε : ℝ}
    (hA : ∀ i, ‖A i-e (EuclideanSpace.basisFun (Fin h) ℝ i)‖ ≤ ε)
    (a : Space h) :
    ‖(gaussianRowMap A).adjoint a-e a‖ ≤ (h:ℝ)*ε*‖a‖ := by
  have he : e a = ∑ i, a i • e (EuclideanSpace.basisFun (Fin h) ℝ i) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin h) ℝ).sum_repr a]
    simp only [map_sum,map_smul]
    rfl
  rw [gaussianRowMap_adjoint_apply,he,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin h, ‖a i • A i-a i • e (EuclideanSpace.basisFun (Fin h) ℝ i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin h, ‖a‖*ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [← smul_sub,norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le a i) (hA i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring
theorem row_adjoint_lower_near_isometry (A : Fin h → Space d)
    (e : Space h →ₗᵢ[ℝ] Space d) {ε : ℝ}
    (hA : ∀ i, ‖A i-e (EuclideanSpace.basisFun (Fin h) ℝ i)‖ ≤ ε)
    (hε : (h:ℝ)*ε ≤ 1/2) (a : Space h) :
    ‖a‖ ≤ 2*‖(gaussianRowMap A).adjoint a‖ := by
  have h1 := row_adjoint_near_isometry A e hA a
  have h2 := norm_sub_norm_le (e a) ((gaussianRowMap A).adjoint a)
  rw [e.norm_map,norm_sub_rev] at h2
  have h3 := mul_le_mul_of_nonneg_right hε (norm_nonneg a)
  nlinarith
theorem kernel_projection_bound_of_adjoint_lower (L : Space d →L[ℝ] Space h)
    {K : ℝ} (hK : 0 ≤ K) (hL : ∀ a : Space h, ‖a‖ ≤ K*‖L.adjoint a‖)
    (x : Space d) : ‖L.kerᗮ.starProjection x‖ ≤ K*‖L x‖ := by
  let y := L.kerᗮ.starProjection x
  have hy : y ∈ L.kerᗮ := L.kerᗮ.starProjection_apply_mem x
  have hr : y ∈ L.adjoint.range := by
    rw [← ContinuousLinearMap.adjoint_toLinearMap,← LinearMap.orthogonal_ker]
    exact hy
  obtain ⟨a,ha⟩ := hr
  change L.adjoint a = y at ha
  have hnorm : ‖y‖^2 ≤ ‖a‖*‖L x‖ := by
    calc
      _ = inner ℝ y y := (real_inner_self_eq_norm_sq y).symm
      _ = inner ℝ (L.adjoint a) y := by rw [ha]
      _ = inner ℝ a (L y) := ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = inner ℝ a (L x) := congrArg (inner ℝ a)
        (linearMap_orthogonal_kernel_projection L x)
      _ ≤ _ := real_inner_le_norm _ _
  have hla := hL a
  rw [ha] at hla
  have hh := mul_le_mul_of_nonneg_right hla (norm_nonneg (L x))
  by_cases hz : ‖y‖ = 0
  · change ‖y‖ ≤ _
    rw [hz]
    exact mul_nonneg hK (norm_nonneg _)
  · have hp : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    change ‖y‖ ≤ _
    nlinarith
theorem row_kernel_projection_bound (A : Fin h → Space d)
    (e : Space h →ₗᵢ[ℝ] Space d) {ε : ℝ}
    (hA : ∀ i, ‖A i-e (EuclideanSpace.basisFun (Fin h) ℝ i)‖ ≤ ε)
    (hε : (h:ℝ)*ε ≤ 1/2) (x : Space d) :
    ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ 2*‖gaussianRowMap A x‖ :=
  kernel_projection_bound_of_adjoint_lower _ (by norm_num)
    (row_adjoint_lower_near_isometry A e hA hε) x
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianRowDimension
section
namespace OAI
namespace Falconer
variable {d h : ℕ}
theorem adjoint_injective_of_lower (L : Space d →L[ℝ] Space h)
    {K : ℝ} (hL : ∀ a : Space h, ‖a‖ ≤ K*‖L.adjoint a‖) :
    Function.Injective L.adjoint := by
  apply LinearMap.ker_eq_bot.mp
  apply (LinearMap.ker_eq_bot').mpr
  intro a ha
  change L.adjoint a = 0 at ha
  have hn := hL a
  rw [ha,norm_zero,mul_zero] at hn
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
theorem kernel_finrank_of_adjoint_lower (L : Space d →L[ℝ] Space h)
    {K : ℝ} (hL : ∀ a : Space h, ‖a‖ ≤ K*‖L.adjoint a‖) :
    Module.finrank ℝ L.ker = d-h := by
  have hr := LinearMap.finrank_range_of_inj (adjoint_injective_of_lower L hL)
  have ha := LinearMap.finrank_range_adjoint L.toLinearMap
  rw [ContinuousLinearMap.adjoint_toLinearMap] at ha
  have hn := L.toLinearMap.finrank_range_add_finrank_ker
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hr hn
  omega
theorem row_kernel_finrank (A : Fin h → Space d)
    (e : Space h →ₗᵢ[ℝ] Space d) {ε : ℝ}
    (hA : ∀ i, ‖A i-e (EuclideanSpace.basisFun (Fin h) ℝ i)‖ ≤ ε)
    (hε : (h:ℝ)*ε ≤ 1/2) :
    Module.finrank ℝ (gaussianRowMap A).ker = d-h :=
  kernel_finrank_of_adjoint_lower _ (row_adjoint_lower_near_isometry A e hA hε)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianControlledRows
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ}
public def gaussianRowNeighborhood (B : Fin h → Space (n+1)) (ε : ℝ) :
    Set (Fin h → Space (n+1)) := {A | ∀ i, ‖A i-B i‖ ≤ ε}
theorem gaussianRowNeighborhood_measurable (B : Fin h → Space (n+1)) (ε : ℝ) :
    MeasurableSet (gaussianRowNeighborhood B ε) := by
  simp only [gaussianRowNeighborhood,ofPred_forall]
  exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
theorem gaussianRows_controlled_band_lower (B : Fin h → Space (n+1))
    (hB : ∀ i, ‖B i‖ ≤ 1) {w : Space (n+1)} (hw : ‖w‖ = 1)
    {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ) (hρ : 0 ≤ ρ)
    (hwB : ∀ i, |inner ℝ w (B i)| ≤ ρ) :
    ENNReal.ofReal ((gaussianLocalBandConstant n ρ*r)^h) ≤
      gaussianRows (n+1) h ({A | ∀ i, |inner ℝ w (A i)| ≤ r} ∩
        gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))) := by
  have he : {A : Fin h → Space (n+1) | ∀ i, |inner ℝ w (A i)| ≤ r} ∩
      gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ)) =
      Set.pi univ (fun i => {x | ‖x-B i‖ ≤ (n+1:ℝ)*(2*ρ) ∧ |inner ℝ w x| ≤ r}) := by
    ext A
    simp only [mem_inter_iff,mem_ofPred_eq,gaussianRowNeighborhood,mem_pi,mem_univ,true_implies]
    constructor
    · rintro ⟨ha,hb⟩ i
      exact ⟨hb i,ha i⟩
    · intro ha
      exact ⟨fun i => (ha i).2,fun i => (ha i).1⟩
  rw [he,gaussianRows,Measure.pi_pi]
  calc
    _ = ∏ _ : Fin h, ENNReal.ofReal (gaussianLocalBandConstant n ρ*r) := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← ENNReal.ofReal_pow]
      unfold gaussianLocalBandConstant gaussianVolumeNormalization
      positivity
    _ ≤ _ := Finset.prod_le_prod' (fun i _ => gaussian_local_band_lower hw (hB i) hr hrρ hρ (hwB i))
theorem direction_band_first_moment {d : ℕ}
    (γ : Measure (Fin h → Space d)) [SFinite γ]
    (ν : Measure (Sphere d)) [SFinite ν] (r : ℝ) :
    (∫⁻ A : Fin h → Space d, ν (gaussianDirectionBand A r) ∂γ) =
      ∫⁻ w : Sphere d, γ {A | ∀ i, |inner ℝ (w:Space d) (A i)| ≤ r} ∂ν := by
  let S : Set ((Fin h → Space d) × Sphere d) :=
    {p | ∀ i, |inner ℝ (p.2:Space d) (p.1 i)| ≤ r}
  have hS : MeasurableSet S := by
    simp only [S,ofPred_forall]
    exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
  exact (Measure.prod_apply hS).symm.trans (Measure.prod_apply_symm hS)
theorem gaussian_controlled_direction_mean_lower (B : Fin h → Space (n+1))
    (hB : ∀ i, ‖B i‖ ≤ 1) (ν : Measure (Sphere (n+1))) [SFinite ν]
    {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) (hρ : 0 ≤ ρ)
    (hwB : ∀ᵐ (w : Sphere (n+1)) ∂ν, ∀ i, |inner ℝ (w:Space (n+1)) (B i)| ≤ ρ) :
    ENNReal.ofReal (gaussianLocalBandConstant n ρ^h)*ν univ ≤
      ∫⁻ A : Fin h → Space (n+1), gaussianDirectionMass ν r A
        ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))) := by
  simp only [gaussianDirectionMass]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,direction_band_first_moment]
  have hl : ENNReal.ofReal ((gaussianLocalBandConstant n ρ*r)^h)*ν univ ≤
      ∫⁻ w : Sphere (n+1), ((gaussianRows (n+1) h).restrict
        (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))))
        {A | ∀ i, |inner ℝ (w:Space (n+1)) (A i)| ≤ r} ∂ν := by
    rw [← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hwB] with w hw
    rw [Measure.restrict_apply]
    · exact gaussianRows_controlled_band_lower B hB (sphere_norm w) hr.le hrρ hρ hw
    · simp only [ofPred_forall]
      exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
  calc
    _ = ENNReal.ofReal (r^(-(h:ℝ)))*
        (ENNReal.ofReal ((gaussianLocalBandConstant n ρ*r)^h)*ν univ) := by
      rw [← mul_assoc,gaussian_band_normalization hr]
      unfold gaussianLocalBandConstant gaussianVolumeNormalization
      positivity
    _ ≤ _ := mul_le_mul_right hl _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPointMoment
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussianPointBand_pair_parameter_bound (A : Fin h → Space d) (x y : Space d)
    {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Space h)) {z | x ∈ gaussianPointBand A z r ∧ y ∈ gaussianPointBand A z r} ≤
      if ∀ i, |inner ℝ (x-y) (A i)| ≤ 2*r then ENNReal.ofReal ((2*r)^h) else 0 := by
  split_ifs with hh
  · exact (measure_mono (fun _ hz => hz.1)).trans_eq (gaussianPointBand_parameter_measure A x hr)
  · have he : {z : Space h | x ∈ gaussianPointBand A z r ∧ y ∈ gaussianPointBand A z r} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hh (gaussianPointBand_pair_difference A z hz.1 hz.2)
    rw [he,measure_empty]
theorem gaussianPointBand_pair_average (x y : Space d) {r : ℝ} (hr : 0 ≤ r) :
    ((gaussianRows d h).prod (volume : Measure (Space h)))
      {p | x ∈ gaussianPointBand p.1 p.2 r ∧ y ∈ gaussianPointBand p.1 p.2 r} ≤
      ENNReal.ofReal ((2*r)^h)*gaussianRows d h {A | ∀ i, |inner ℝ (x-y) (A i)| ≤ 2*r} := by
  let D : Set (Fin h → Space d) := {A | ∀ i, |inner ℝ (x-y) (A i)| ≤ 2*r}
  have hD : MeasurableSet D := by
    simp only [D,ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  have hS : MeasurableSet {p : (Fin h → Space d) × Space h |
      x ∈ gaussianPointBand p.1 p.2 r ∧ y ∈ gaussianPointBand p.1 p.2 r} := by
    change MeasurableSet {p : (Fin h → Space d) × Space h |
      (∀ i, |inner ℝ x (p.1 i)-p.2 i| ≤ r) ∧ (∀ i, |inner ℝ y (p.1 i)-p.2 i| ≤ r)}
    simp only [ofPred_and,ofPred_forall]
    apply MeasurableSet.inter <;> apply MeasurableSet.iInter <;> intro i <;>
      exact measurableSet_le (by fun_prop) measurable_const
  rw [Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ A, D.indicator (fun _ => ENNReal.ofReal ((2*r)^h)) A ∂gaussianRows d h := by
      apply lintegral_mono
      intro A
      change (volume : Measure (Space h))
        {z | x ∈ gaussianPointBand A z r ∧ y ∈ gaussianPointBand A z r} ≤ _
      simpa only [D,indicator_apply,mem_ofPred_eq] using gaussianPointBand_pair_parameter_bound A x y hr
    _ = _ := lintegral_indicator_const hD _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPointBound
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_point_pair_kernel (x y : Space d) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal ((2*r)^h)*gaussianRows d h
      {A | ∀ i, |inner ℝ (x-y) (A i)| ≤ 2*r} ≤
      ENNReal.ofReal ((4*gaussianVectorBandConstant*r^2/(dist x y+r))^h) := by
  have hC := gaussianVectorBandConstant_pos
  calc
    _ ≤ ENNReal.ofReal ((2*r)^h)*
        ENNReal.ofReal ((gaussianVectorBandConstant*(2*r)/(‖x-y‖+2*r))^h) :=
      mul_le_mul_right (gaussianRows_vector_band (x-y) (by positivity)) _
    _ = ENNReal.ofReal ((4*gaussianVectorBandConstant*r^2/(dist x y+2*r))^h) := by
      rw [← ENNReal.ofReal_mul (by positivity),← mul_pow]
      congr 2
      rw [dist_eq_norm]
      field_simp
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply pow_le_pow_left₀ (by positivity)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPointMass
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianPointSliceMeasure (μ : Measure (Space d))
    (A : Fin h → Space d) (z : Space h) (r : ℝ) : Measure (Space d) :=
  ENNReal.ofReal (r^(-(h:ℝ))) • μ.restrict (gaussianPointBand A z r)
public noncomputable def gaussianPointMass (μ : Measure (Space d)) (r : ℝ)
    (p : (Fin h → Space d) × Space h) : ℝ≥0∞ :=
  ENNReal.ofReal (r^(-(h:ℝ)))*μ (gaussianPointBand p.1 p.2 r)
theorem gaussianPointSliceMeasure_univ (μ : Measure (Space d))
    (A : Fin h → Space d) (z : Space h) (r : ℝ) :
    gaussianPointSliceMeasure μ A z r univ = gaussianPointMass μ r (A,z) := by
  simp [gaussianPointSliceMeasure,gaussianPointMass,Measure.smul_apply]
theorem gaussianPointMass_measurable (μ : Measure (Space d)) [SFinite μ] (r : ℝ) :
    Measurable (gaussianPointMass (h := h) μ r) := by
  apply Measurable.const_mul
  let S : Set (((Fin h → Space d) × Space h) × Space d) :=
    {p | p.2 ∈ gaussianPointBand p.1.1 p.1.2 r}
  have hS : MeasurableSet S := by
    change MeasurableSet {p : ((Fin h → Space d) × Space h) × Space d |
      ∀ i, |inner ℝ p.2 (p.1.1 i)-p.1.2 i| ≤ r}
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  exact measurable_measure_prodMk_left hS
theorem gaussianPointMass_integrated (μ : Measure (Space d)) [SFinite μ]
    (A : Fin h → Space d) {r : ℝ} (hr : 0 < r) :
    (∫⁻ z : Space h, gaussianPointMass μ r (A,z)) = ENNReal.ofReal ((2:ℝ)^h)*μ univ := by
  simp only [gaussianPointMass]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,gaussianPointBand_integrated_mass μ A hr.le,
    ← mul_assoc,gaussian_band_normalization hr (by norm_num : (0:ℝ) ≤ 2)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPointClose
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianPointCloseMass (μ : Measure (Space d))
    (p : (Fin h → Space d) × Space h) (r ρ : ℝ) : ℝ≥0∞ :=
  (μ.prod μ) ({z | dist z.1 z.2 < ρ} ∩
    ((gaussianPointBand p.1 p.2 r) ×ˢ (gaussianPointBand p.1 p.2 r)))
public instance gaussianPointSliceMeasure_finite (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (A : Fin h → Space d) (z : Space h) (r : ℝ) : IsFiniteMeasure (gaussianPointSliceMeasure μ A z r) := by
  refine ⟨?_⟩
  change ENNReal.ofReal (r^(-(h:ℝ)))*(μ.restrict (gaussianPointBand A z r)) univ < ∞
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
theorem gaussianPointSlice_close_identity (μ : Measure (Space d)) [SFinite μ]
    (p : (Fin h → Space d) × Space h) (r ρ : ℝ) :
    ((gaussianPointSliceMeasure μ p.1 p.2 r).prod (gaussianPointSliceMeasure μ p.1 p.2 r))
        {z | dist z.1 z.2 < ρ} =
      (ENNReal.ofReal (r^(-(h:ℝ))))^2*gaussianPointCloseMass μ p r ρ := by
  have hD : MeasurableSet {z : Space d × Space d | dist z.1 z.2 < ρ} :=
    measurableSet_lt (by fun_prop) measurable_const
  simp only [gaussianPointSliceMeasure,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.smul_apply,smul_eq_mul,Measure.prod_restrict,Measure.restrict_apply hD,
    gaussianPointCloseMass,pow_two,mul_assoc]
theorem gaussian_point_close_average (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {r : ℝ} (hr : 0 ≤ r) (ρ : ℝ) :
    (∫⁻ p : (Fin h → Space d) × Space h, gaussianPointCloseMass μ p r ρ
      ∂(gaussianRows d h).prod volume) ≤
      ∫⁻ z in {z : Space d × Space d | dist z.1 z.2 < ρ}, ENNReal.ofReal ((2*r)^h)*
        gaussianRows d h {A | ∀ i, |inner ℝ (z.1-z.2) (A i)| ≤ 2*r} ∂μ.prod μ := by
  let D : Set (Space d × Space d) := {z | dist z.1 z.2 < ρ}
  let S : Set (((Fin h → Space d) × Space h) × (Space d × Space d)) :=
    {p | p.2.1 ∈ gaussianPointBand p.1.1 p.1.2 r ∧ p.2.2 ∈ gaussianPointBand p.1.1 p.1.2 r}
  have hS : MeasurableSet S := by
    change MeasurableSet {p : ((Fin h → Space d) × Space h) × (Space d × Space d) |
      (∀ i, |inner ℝ p.2.1 (p.1.1 i)-p.1.2 i| ≤ r) ∧
      (∀ i, |inner ℝ p.2.2 (p.1.1 i)-p.1.2 i| ≤ r)}
    simp only [ofPred_and,ofPred_forall]
    apply MeasurableSet.inter <;> apply MeasurableSet.iInter <;> intro i <;>
      exact measurableSet_le (by fun_prop) measurable_const
  have hsection (p : (Fin h → Space d) × Space h) : Prod.mk p ⁻¹' S =
      (gaussianPointBand p.1 p.2 r) ×ˢ (gaussianPointBand p.1 p.2 r) := rfl
  calc
    _ = ∫⁻ p : (Fin h → Space d) × Space h, ((μ.prod μ).restrict D) (Prod.mk p ⁻¹' S)
        ∂(gaussianRows d h).prod volume := by
      apply lintegral_congr
      intro p
      rw [hsection,Measure.restrict_apply
        ((gaussianPointBand_measurable p.1 p.2 r).prod (gaussianPointBand_measurable p.1 p.2 r))]
      simp only [gaussianPointCloseMass,D,inter_comm]
    _ = (((gaussianRows d h).prod volume).prod ((μ.prod μ).restrict D)) S :=
      (Measure.prod_apply hS).symm
    _ = ∫⁻ z in D, ((gaussianRows d h).prod (volume : Measure (Space h)))
        {p | z.1 ∈ gaussianPointBand p.1 p.2 r ∧ z.2 ∈ gaussianPointBand p.1 p.2 r} ∂μ.prod μ :=
      Measure.prod_apply_symm hS
    _ ≤ _ := lintegral_mono (fun z => gaussianPointBand_pair_average z.1 z.2 hr)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianIncidenceAverage
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_point_band_label_average
    (ξ : Measure (Space d × Sphere d)) [SFinite ξ]
    (A : Fin h → Space d) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ z : Space h, ξ {t | t.1 ∈ gaussianPointBand A z r}) =
      ENNReal.ofReal ((2*r)^h)*ξ univ := by
  let S : Set (Space h × (Space d × Sphere d)) := {p | p.2.1 ∈ gaussianPointBand A p.1 r}
  have hS : MeasurableSet S := by
    change MeasurableSet {p : Space h × (Space d × Sphere d) |
      ∀ i, |inner ℝ p.2.1 (A i)-p.1 i| ≤ r}
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  calc
    _ = ((volume : Measure (Space h)).prod ξ) S := (Measure.prod_apply hS).symm
    _ = ∫⁻ t : Space d × Sphere d, (volume : Measure (Space h))
        {z | t.1 ∈ gaussianPointBand A z r} ∂ξ := Measure.prod_apply_symm hS
    _ = ∫⁻ _ : Space d × Sphere d, ENNReal.ofReal ((2*r)^h) ∂ξ := by
      apply lintegral_congr
      intro t
      exact gaussianPointBand_parameter_measure A t.1 hr
    _ = _ := lintegral_const _
theorem gaussian_incidence_raw_point_average
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set (Space d × Sphere d)) (_hE : MeasurableSet E)
    (A : Fin h → Space d) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ z : Space h, (μ.prod ν) (E ∩ ((gaussianPointBand A z r) ×ˢ (gaussianDirectionBand A r)))) =
      ENNReal.ofReal ((2*r)^h)*(μ.prod ν) (E ∩ (univ ×ˢ (gaussianDirectionBand A r))) := by
  let F := E ∩ (univ ×ˢ (gaussianDirectionBand A r))
  have hh := gaussian_point_band_label_average ((μ.prod ν).restrict F) A hr
  have he (z : Space h) : ((μ.prod ν).restrict F) {t | t.1 ∈ gaussianPointBand A z r} =
      (μ.prod ν) (E ∩ ((gaussianPointBand A z r) ×ˢ (gaussianDirectionBand A r))) := by
    rw [Measure.restrict_apply (show MeasurableSet {t : Space d × Sphere d |
      t.1 ∈ gaussianPointBand A z r} from
        (gaussianPointBand_measurable A z r).preimage measurable_fst)]
    congr 1
    ext t
    simp only [F,mem_inter_iff,mem_prod,mem_univ,mem_ofPred_eq,true_and]
    tauto
  simpa only [he,Measure.restrict_apply_univ,F] using hh
theorem gaussian_slice_incidence_point_average
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set (Space d × Sphere d)) (hE : MeasurableSet E)
    (A : Fin h → Space d) {r : ℝ} (hr : 0 < r) :
    (∫⁻ z : Space h, (gaussianPointSliceMeasure μ A z r).prod
      (gaussianDirectionSliceMeasure ν A r) E) =
      ENNReal.ofReal ((2:ℝ)^h)*
        gaussianDirectionMass (((μ.prod ν).restrict E).map Prod.snd) r A := by
  have he (z : Space h) : (gaussianPointSliceMeasure μ A z r).prod
      (gaussianDirectionSliceMeasure ν A r) E =
      (ENNReal.ofReal (r^(-(h:ℝ))))^2*
        (μ.prod ν) (E ∩ ((gaussianPointBand A z r) ×ˢ (gaussianDirectionBand A r))) := by
    simp only [gaussianPointSliceMeasure,gaussianDirectionSliceMeasure,Measure.prod_smul_left,
      Measure.prod_smul_right,Measure.smul_apply,smul_eq_mul,Measure.prod_restrict,
      Measure.restrict_apply hE,pow_two,mul_assoc]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (by
    rw [pow_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    gaussian_incidence_raw_point_average μ ν E hE A hr.le]
  have hmap : (((μ.prod ν).restrict E).map Prod.snd) (gaussianDirectionBand A r) =
      (μ.prod ν) (E ∩ (univ ×ˢ (gaussianDirectionBand A r))) := by
    rw [Measure.map_apply measurable_snd (gaussianDirectionBand_measurable A r),
      Measure.restrict_apply ((gaussianDirectionBand_measurable A r).preimage measurable_snd)]
    congr 1
    ext t
    simp only [mem_inter_iff,mem_preimage,mem_prod,mem_univ,true_and]
    tauto
  rw [gaussianDirectionMass,hmap,pow_two]
  calc
    _ = (ENNReal.ofReal (r^(-(h:ℝ)))*ENNReal.ofReal ((2*r)^h))*
        (ENNReal.ofReal (r^(-(h:ℝ)))*(μ.prod ν) (E ∩ (univ ×ˢ gaussianDirectionBand A r))) := by ac_rfl
    _ = _ := by rw [gaussian_band_normalization hr (by norm_num : (0:ℝ) ≤ 2)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianControlledIncidence
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ}
theorem incidence_direction_ae (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set (Space (n+1) × Sphere (n+1))) {P : Sphere (n+1) → Prop}
    (hP : ∀ᵐ w ∂ν, P w) :
    ∀ᵐ w ∂(((μ.prod ν).restrict E).map Prod.snd), P w := by
  have hd : ((μ.prod ν).restrict E).map Prod.snd ≤ (μ univ) • ν := by
    calc
      _ ≤ (μ.prod ν).map Prod.snd := Measure.map_mono Measure.restrict_le_self measurable_snd
      _ = _ := Measure.map_snd_prod
  exact (Measure.absolutelyContinuous_of_le hd).ae_le (Measure.ae_smul_measure hP _)
theorem gaussian_controlled_incidence_mean_lower (B : Fin h → Space (n+1))
    (hB : ∀ i, ‖B i‖ ≤ 1)
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set (Space (n+1) × Sphere (n+1))) (hE : MeasurableSet E)
    {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) (hρ : 0 ≤ ρ)
    (hwB : ∀ᵐ (w : Sphere (n+1)) ∂ν, ∀ i, |inner ℝ (w:Space (n+1)) (B i)| ≤ ρ) :
    ENNReal.ofReal ((2:ℝ)^h)*ENNReal.ofReal (gaussianLocalBandConstant n ρ^h)*(μ.prod ν) E ≤
      ∫⁻ A : Fin h → Space (n+1), (∫⁻ z : Space h,
        (gaussianPointSliceMeasure μ A z r).prod (gaussianDirectionSliceMeasure ν A r) E)
        ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))) := by
  simp_rw [gaussian_slice_incidence_point_average μ ν E hE _ hr]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hh := gaussian_controlled_direction_mean_lower B hB
    (((μ.prod ν).restrict E).map Prod.snd) hr hrρ hρ (incidence_direction_ae μ ν E hwB)
  rw [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ] at hh
  simpa only [mul_assoc] using mul_le_mul_right hh (ENNReal.ofReal ((2:ℝ)^h))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.TransverseFrame
section
namespace OAI
namespace Falconer
variable {n h : ℕ}
theorem exists_transverse_row_frame (hhn : h ≤ n) {w : Space (n+1)} (hw : ‖w‖ = 1) :
    ∃ e : Space h →ₗᵢ[ℝ] Space (n+1),
      ∀ i, inner ℝ w (e (EuclideanSpace.basisFun (Fin h) ℝ i)) = 0 := by
  let u := EuclideanSpace.basisFun (Fin (n+1)) ℝ 0
  let R : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1) := (ℝ ∙ (u-w))ᗮ.reflection
  have hR : R u = w := Submodule.reflection_sub
    (((EuclideanSpace.basisFun (Fin (n+1)) ℝ).norm_eq_one 0).trans hw.symm)
  let f : Fin h → Fin (n+1) := fun i => ⟨i.val+1,by omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have he := congrArg Fin.val hij
    dsimp [f] at he
    omega
  let v : Fin h → Space (n+1) := fun i => R (EuclideanSpace.basisFun (Fin (n+1)) ℝ (f i))
  have hv : Orthonormal ℝ v := by
    exact ((EuclideanSpace.basisFun (Fin (n+1)) ℝ).orthonormal.comp f hf).comp_linearIsometryEquiv R
  obtain ⟨e,he⟩ := orthonormal_frame_embedding hv
  refine ⟨e,fun i => ?_⟩
  rw [he,← hR]
  change inner ℝ (R u) (R (EuclideanSpace.basisFun (Fin (n+1)) ℝ (f i))) = 0
  rw [R.inner_map_map]
  exact (EuclideanSpace.basisFun (Fin (n+1)) ℝ).orthonormal.2 (by
    intro heq
    have hz := congrArg Fin.val heq
    dsimp [f] at hz
    omega)
theorem transverse_frame_chart_bound (e : Space h →ₗᵢ[ℝ] Space (n+1))
    (w₀ : Space (n+1))
    (he : ∀ i, inner ℝ w₀ (e (EuclideanSpace.basisFun (Fin h) ℝ i)) = 0)
    {w : Space (n+1)} {ρ : ℝ} (hw : dist w w₀ ≤ ρ) (i : Fin h) :
    |inner ℝ w (e (EuclideanSpace.basisFun (Fin h) ℝ i))| ≤ ρ := by
  let b := e (EuclideanSpace.basisFun (Fin h) ℝ i)
  have hi : inner ℝ w b = inner ℝ (w-w₀) b := by rw [inner_sub_left,he i,sub_zero]
  rw [hi]
  calc
    _ ≤ ‖w-w₀‖*‖b‖ := abs_real_inner_le_norm _ _
    _ = dist w w₀ := by
      rw [show ‖b‖ = 1 from (e.norm_map _).trans
        ((EuclideanSpace.basisFun (Fin h) ℝ).norm_eq_one i),mul_one,dist_eq_norm]
    _ ≤ _ := hw
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.PlanarSliceGeometry
section
namespace OAI
namespace Falconer
open NormedSpace
theorem exists_unit_axis_isometry {m : ℕ} (hm : 0 < m)
    {v : Space m} (hv : ‖v‖ = 1) :
    ∃ R : Space m ≃ₗᵢ[ℝ] Space m,
      R v = EuclideanSpace.basisFun (Fin m) ℝ ⟨0,hm⟩ := by
  let u := EuclideanSpace.basisFun (Fin m) ℝ ⟨0,hm⟩
  let S : Space m ≃ₗᵢ[ℝ] Space m := (ℝ ∙ (u-v))ᗮ.reflection
  have he : S u = v := Submodule.reflection_sub
    (((EuclideanSpace.basisFun (Fin m) ℝ).norm_eq_one ⟨0,hm⟩).trans hv.symm)
  exact ⟨S.symm,by rw [← he,S.symm_apply_apply]⟩
public noncomputable def planarSlope (w : Space 2) : ℝ := w 1 / w 0
public noncomputable def planarIntercept (w x : Space 2) : ℝ := x 1-planarSlope w*x 0
theorem planarSlope_small_of_axis_close {w : Space 2}
    (hw : dist w (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4) :
    0 < w 0 ∧ |planarSlope w| ≤ 1/2 := by
  have hzero := (PiLp.dist_apply_le w (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0).trans hw
  have hone := (PiLp.dist_apply_le w (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1).trans hw
  have hz : |w 0-1| ≤ 1/4 := by simpa [Real.dist_eq] using hzero
  have ho : |w 1| ≤ 1/4 := by simpa [Real.dist_eq] using hone
  have hpos : 0 < w 0 := by have := (abs_le.mp hz).1; linarith
  refine ⟨hpos,?_⟩
  rw [planarSlope,abs_div,abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  have := (abs_le.mp hz).1
  linarith
theorem planarIntercept_sub (w x a : Space 2) :
    planarIntercept w (x-a) = planarIntercept w x-planarIntercept w a := by
  simp only [planarIntercept,PiLp.sub_apply]
  ring
theorem planarIntercept_perpendicular {w : Space 2} (hw : w 0 ≠ 0) (x : Space 2) :
    planarIntercept w (perpendicularPart w x) = planarIntercept w x := by
  simp only [planarIntercept,planarSlope,perpendicularPart,PiLp.sub_apply,PiLp.smul_apply,
    smul_eq_mul]
  field_simp
  ring
theorem planarIntercept_norm_bound (w x : Space 2) :
    |planarIntercept w x| ≤ (1+|planarSlope w|)*‖x‖ := by
  calc
    _ ≤ |x 1|+|planarSlope w*x 0| := abs_sub _ _
    _ = |x 1|+|planarSlope w| * |x 0| := by rw [abs_mul]
    _ ≤ ‖x‖+|planarSlope w| * ‖x‖ :=
      add_le_add (PiLp.norm_apply_le x 1)
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) (abs_nonneg _))
    _ = _ := by ring
theorem planar_tube_strip {w x a : Space 2} {ε : ℝ}
    (hw : w 0 ≠ 0) (hslope : |planarSlope w| ≤ 1/2)
    (htube : ‖perpendicularPart w (x-a)‖ ≤ ε) :
    |x 1-planarSlope w*x 0-planarIntercept w a| ≤ (3/2)*ε := by
  change |planarIntercept w x-planarIntercept w a| ≤ _
  rw [← planarIntercept_sub,← planarIntercept_perpendicular hw]
  exact (planarIntercept_norm_bound w _).trans
    (mul_le_mul (by linarith) htube (norm_nonneg _) (by norm_num))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.PlanarSlopeBalls
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
theorem normalize_dist_le_twice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x y : E} (hx : 1 ≤ ‖x‖) (hy : y ≠ 0) :
    dist (normalize x) (normalize y) ≤ 2*dist x y := by
  have he : ‖x‖ • (normalize x-normalize y) =
      x-y+(‖y‖-‖x‖) • normalize y := by
    rw [smul_sub,norm_smul_normalize,sub_smul,norm_smul_normalize]
    abel
  have hb := norm_add_le (x-y) ((‖y‖-‖x‖) • normalize y)
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    norm_smul,Real.norm_eq_abs,norm_normalize hy,mul_one] at hb
  have hn := abs_norm_sub_norm_le y x
  rw [norm_sub_rev y x] at hn
  rw [dist_eq_norm,dist_eq_norm]
  nlinarith [norm_nonneg (normalize x-normalize y)]
public noncomputable def slopeVector (m : ℝ) : Space 2 := WithLp.toLp 2 ![1,m]
@[simp] theorem slopeVector_zero (m : ℝ) : slopeVector m 0 = 1 := rfl
@[simp] theorem slopeVector_one (m : ℝ) : slopeVector m 1 = m := rfl
theorem slopeVector_norm_lower (m : ℝ) : 1 ≤ ‖slopeVector m‖ := by
  simpa only [slopeVector_zero,Real.norm_eq_abs,abs_one] using
    PiLp.norm_apply_le (slopeVector m) 0
theorem slopeVector_dist (m t : ℝ) : dist (slopeVector m) (slopeVector t) = |m-t| := by
  have hh := EuclideanSpace.dist_sq_eq (slopeVector m) (slopeVector t)
  simp only [Fin.sum_univ_two,slopeVector_zero,slopeVector_one,Real.dist_eq,sq_abs,sub_self,
    zero_pow (by omega : 2 ≠ 0),zero_add] at hh
  nlinarith [dist_nonneg (x := slopeVector m) (y := slopeVector t),abs_nonneg (m-t),sq_abs (m-t)]
theorem slopeDirection_dist (m t : ℝ) :
    dist (normalize (slopeVector m)) (normalize (slopeVector t)) ≤ 2*|m-t| := by
  have ht : slopeVector t ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (slopeVector_norm_lower t))
  simpa only [slopeVector_dist] using normalize_dist_le_twice (slopeVector_norm_lower m) ht
theorem planar_unit_eq_slopeDirection {w : Space 2} (hw : ‖w‖ = 1) (hpos : 0 < w 0) :
    w = normalize (slopeVector (planarSlope w)) := by
  have he : w = w 0 • slopeVector (planarSlope w) := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change w 0 = w 0 * 1
      ring
    · change w 1 = w 0 * (w 1 / w 0)
      field_simp
  have hn := normalize_eq_self_of_norm_eq_one hw
  rw [he,normalize_smul_of_pos hpos] at hn
  exact he.trans hn.symm
theorem planar_slope_ball_subset {W : Type*} (q : W → Space 2)
    (hunit : ∀ w, ‖q w‖ = 1) (hpos : ∀ w, 0 < q w 0) (a r : ℝ) :
    {w | |planarSlope (q w)-a| ≤ r} ⊆
      {w | dist (q w) (normalize (slopeVector a)) ≤ 2*r} := by
  intro w hw
  change dist (q w) (normalize (slopeVector a)) ≤ 2*r
  rw [planar_unit_eq_slopeDirection (hunit w) (hpos w)]
  exact (slopeDirection_dist _ a).trans (mul_le_mul_of_nonneg_left hw (by norm_num))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GnomonicInverse
section
namespace OAI
namespace Falconer
open NormedSpace
variable {n : ℕ}
public noncomputable def gnomonicCoordinates (w : Sphere (n+1)) : Space n :=
  WithLp.toLp 2 (fun i => (w:Space (n+1)) i.succ / (w:Space (n+1)) 0)
@[simp] theorem gnomonicCoordinates_apply (w : Sphere (n+1)) (i : Fin n) :
    gnomonicCoordinates w i = (w:Space (n+1)) i.succ / (w:Space (n+1)) 0 := rfl
theorem gnomonicCoordinates_measurable : Measurable (@gnomonicCoordinates n) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  fun_prop
theorem northLift_gnomonicCoordinates (w : Sphere (n+1))
    (hw : 0 < (w:Space (n+1)) 0) :
    northLift (gnomonicCoordinates w) = ((w:Space (n+1)) 0)⁻¹ • (w:Space (n+1)) := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [northLift_zero,PiLp.smul_apply,smul_eq_mul]
    exact (inv_mul_cancel₀ hw.ne').symm
  · simp only [northLift_succ,gnomonicCoordinates_apply,PiLp.smul_apply,smul_eq_mul,div_eq_mul_inv]
    exact mul_comm _ _
theorem gnomonicChart_gnomonicCoordinates (w : Sphere (n+1))
    (hw : 0 < (w:Space (n+1)) 0) :
    gnomonicChart (gnomonicCoordinates w) = w := by
  apply Subtype.ext
  change ‖northLift (gnomonicCoordinates w)‖⁻¹ • northLift (gnomonicCoordinates w) = _
  rw [northLift_gnomonicCoordinates w hw,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hw),sphere_norm,mul_one,inv_inv,smul_smul]
  rw [mul_inv_cancel₀ hw.ne',one_smul]
theorem northLift_distance (p q : Space n) : dist (northLift p) (northLift q) = dist p q := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_eq_norm,dist_eq_norm,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ]
  simp only [PiLp.sub_apply,northLift_zero,northLift_succ,sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add]
theorem gnomonicChart_distance_le (p q : Space n) :
    dist (gnomonicChart p) (gnomonicChart q) ≤ 2*dist p q := by
  have hp : 1 ≤ ‖northLift p‖ := by
    have he := northLift_norm_sq p
    nlinarith [norm_nonneg (northLift p),sq_nonneg ‖p‖]
  have hh := normalize_dist_le_twice hp (northLift_ne_zero q)
  simpa only [Subtype.dist_eq,NormedSpace.normalize,gnomonicChart,northLift_distance] using hh
end Falconer
namespace Falconer
open Set MeasureTheory
open scoped Pointwise
public noncomputable def gnomonicRatio {n : ℕ} (z : Space (n+1)) : Space n :=
  WithLp.toLp 2 (fun i => z i.succ/z 0)
@[simp] theorem gnomonicRatio_apply {n : ℕ} (z : Space (n+1)) (i : Fin n) :
    gnomonicRatio z i = z i.succ/z 0 := rfl
theorem northLift_gnomonicRatio {n : ℕ} (z : Space (n+1)) (hz : z 0 ≠ 0) :
    northLift (gnomonicRatio z) = (z 0)⁻¹ • z := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [hz]
  · simp only [northLift_succ,gnomonicRatio_apply,PiLp.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
@[simp] theorem gnomonicRatio_chart {n : ℕ} (x : Space n) :
    gnomonicRatio (gnomonicChart x) = x := by
  apply PiLp.ext
  intro i
  exact gnomonicChart_coordinate_ratio x i
theorem northLift_ratio_norm {n : ℕ} (w : Sphere (n+1))
    (hw : 0 < (w : Space (n+1)) 0) :
    ‖northLift (gnomonicRatio (w : Space (n+1)))‖ = ((w : Space (n+1)) 0)⁻¹ := by
  have he := northLift_gnomonicRatio (w : Space (n+1)) hw.ne'
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw)]
  rw [sphere_norm,mul_one]
theorem gnomonicChart_ratio {n : ℕ} (w : Sphere (n+1)) (hw : w ∈ northHemisphere n) :
    gnomonicChart (gnomonicRatio (w : Space (n+1))) = w := by
  have hw0 : 0 < (w : Space (n+1)) 0 := hw
  have he := northLift_gnomonicRatio (w : Space (n+1)) hw0.ne'
  have hn := northLift_ratio_norm w hw0
  apply Subtype.ext
  change ‖northLift (gnomonicRatio (w : Space (n+1)))‖⁻¹ •
    northLift (gnomonicRatio (w : Space (n+1))) = (w : Space (n+1))
  rw [hn,he,inv_inv,smul_smul,mul_inv_cancel₀ hw0.ne',one_smul]
theorem gnomonicChart_range (n : ℕ) : Set.range (@gnomonicChart n) = northHemisphere n := by
  apply Set.Subset.antisymm
  · rintro w ⟨x,rfl⟩
    exact gnomonicChart_mem_hemisphere x
  · intro w hw
    exact ⟨gnomonicRatio w,gnomonicChart_ratio w hw⟩
theorem gnomonicChart_measurableEmbedding (n : ℕ) : MeasurableEmbedding (@gnomonicChart n) :=
  (gnomonicChart_continuous n).measurableEmbedding (gnomonicChart_injective n)
public noncomputable def gnomonicConePoint {n : ℕ} (r : ℝ) (x : Space n) : Space (n+1) :=
  r • northLift x
@[simp] theorem gnomonicConePoint_zero {n : ℕ} (r : ℝ) (x : Space n) :
    gnomonicConePoint r x 0 = r := by simp [gnomonicConePoint]
@[simp] theorem gnomonicConePoint_succ {n : ℕ} (r : ℝ) (x : Space n) (i : Fin n) :
    gnomonicConePoint r x i.succ = r*x i := by simp [gnomonicConePoint]
theorem gnomonicRatio_conePoint {n : ℕ} (r : ℝ) (hr : r ≠ 0) (x : Space n) :
    gnomonicRatio (gnomonicConePoint r x) = x := by
  apply PiLp.ext
  intro i
  simp [hr]
theorem gnomonicConePoint_radius {n : ℕ} (r : ℝ) (x : Space n) :
    gnomonicConePoint r x = (r*‖northLift x‖) • (gnomonicChart x : Space (n+1)) := by
  change r • northLift x = (r*‖northLift x‖) • (‖northLift x‖⁻¹ • northLift x)
  rw [smul_smul,mul_inv_cancel_right₀ (norm_ne_zero_iff.mpr (northLift_ne_zero x))]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GnomonicCone
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Pointwise
public noncomputable def gnomonicCone {n : ℕ} (A : Set (Space n)) : Set (Space (n+1)) :=
  Ioo (0:ℝ) 1 • (Subtype.val '' (gnomonicChart '' A))
theorem gnomonicRatio_measurable (n : ℕ) : Measurable (@gnomonicRatio n) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  exact (EuclideanSpace.proj i.succ).continuous.measurable.div
    (EuclideanSpace.proj 0).continuous.measurable
theorem gnomonicRatio_smul {n : ℕ} (r : ℝ) (hr : r ≠ 0) (z : Space (n+1)) :
    gnomonicRatio (r • z) = gnomonicRatio z := by
  apply PiLp.ext
  intro i
  simp only [gnomonicRatio_apply,PiLp.smul_apply,smul_eq_mul]
  exact mul_div_mul_left _ _ hr
theorem gnomonicCone_eq {n : ℕ} (A : Set (Space n)) :
    gnomonicCone A = {z | 0 < z 0 ∧ gnomonicRatio z ∈ A ∧ ‖z‖ < 1} := by
  ext z
  constructor
  · rintro ⟨r,hr,_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    refine ⟨?_,?_,?_⟩
    · simp only [PiLp.smul_apply,smul_eq_mul,gnomonicChart_zero]
      exact mul_pos hr.1 (inv_pos.mpr (norm_pos_iff.mpr (northLift_ne_zero x)))
    · rw [gnomonicRatio_smul r hr.1.ne',gnomonicRatio_chart]
      exact hx
    · simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,sphere_norm,mul_one] using hr.2
  · rintro ⟨hz,hA,hbound⟩
    have hpoint : gnomonicConePoint (z 0) (gnomonicRatio z) = z := by
      rw [gnomonicConePoint,northLift_gnomonicRatio z hz.ne',smul_smul,
        mul_inv_cancel₀ hz.ne',one_smul]
    have hn : z 0*‖northLift (gnomonicRatio z)‖ = ‖z‖ := by
      conv_rhs => rw [← hpoint]
      rw [gnomonicConePoint,norm_smul,Real.norm_eq_abs,abs_of_pos hz]
    refine ⟨z 0*‖northLift (gnomonicRatio z)‖,?_,
      (gnomonicChart (gnomonicRatio z) : Space (n+1)),?_,?_⟩
    · exact ⟨mul_pos hz (norm_pos_iff.mpr (northLift_ne_zero _)),hn.trans_lt hbound⟩
    · exact ⟨gnomonicChart (gnomonicRatio z),⟨gnomonicRatio z,hA,rfl⟩,rfl⟩
    · exact (gnomonicConePoint_radius (z 0) (gnomonicRatio z)).symm.trans hpoint
theorem gnomonicCone_measurable {n : ℕ} {A : Set (Space n)} (hA : MeasurableSet A) :
    MeasurableSet (gnomonicCone A) := by
  rw [gnomonicCone_eq]
  exact (measurableSet_lt measurable_const (EuclideanSpace.proj 0).continuous.measurable).inter
    ((hA.preimage (gnomonicRatio_measurable n)).inter (measurableSet_lt measurable_norm measurable_const))
theorem gnomonicConePoint_mem_iff {n : ℕ} (A : Set (Space n)) (r : ℝ) (hr : 0 < r)
    (x : Space n) : gnomonicConePoint r x ∈ gnomonicCone A ↔
      x ∈ A ∧ r < ‖northLift x‖⁻¹ := by
  rw [gnomonicCone_eq]
  simp only [mem_ofPred_eq,gnomonicConePoint_zero,gnomonicRatio_conePoint r hr.ne',
    hr,true_and]
  rw [gnomonicConePoint,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have hn := norm_pos_iff.mpr (northLift_ne_zero x)
  rw [← one_div,lt_div_iff₀ hn]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.ConeIntegration
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def euclideanTail {n : ℕ} (z : Space (n+1)) : Space n :=
  WithLp.toLp 2 (fun i => z i.succ)
theorem euclidean_coordinate_split_preserving (n : ℕ) :
    MeasurePreserving (fun z : Space (n+1) => (z 0,euclideanTail z))
      volume ((volume : Measure ℝ).prod (volume : Measure (Space n))) := by
  have h₁ := PiLp.volume_preserving_ofLp (Fin (n+1))
  have h₂ := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have h₃ := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin n))
  exact h₃.comp (h₂.comp h₁)
theorem lintegral_euclidean_coordinate_split {n : ℕ}
    (f : ℝ × Space n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : Space (n+1), f (z 0,euclideanTail z)) = ∫⁻ r : ℝ, ∫⁻ x : Space n, f (r,x) := by
  rw [(euclidean_coordinate_split_preserving n).lintegral_comp hf]
  exact lintegral_prod _ hf.aemeasurable
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ConeSections
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal Pointwise
public noncomputable def euclideanCons {n : ℕ} (r : ℝ) (y : Space n) : Space (n+1) :=
  WithLp.toLp 2 (Fin.cons r (WithLp.ofLp y))
@[simp] theorem euclideanCons_zero {n : ℕ} (r : ℝ) (y : Space n) : euclideanCons r y 0 = r := rfl
@[simp] theorem euclideanCons_succ {n : ℕ} (r : ℝ) (y : Space n) (i : Fin n) :
    euclideanCons r y i.succ = y i := by simp [euclideanCons]
@[simp] theorem euclideanCons_self {n : ℕ} (z : Space (n+1)) :
    euclideanCons (z 0) (euclideanTail z) = z := by
  apply PiLp.ext
  intro i
  refine Fin.cases rfl (fun _ => rfl) i
theorem euclideanCons_continuous (n : ℕ) : Continuous (fun z : ℝ × Space n => euclideanCons z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
  apply continuous_pi
  intro i
  refine Fin.cases continuous_fst (fun j => ?_) i
  exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp continuous_snd
theorem euclideanCons_smul {n : ℕ} (r : ℝ) (x : Space n) :
    euclideanCons r (r • x) = gnomonicConePoint r x := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp
theorem gnomonicCone_section_positive {n : ℕ} (A : Set (Space n)) (r : ℝ) (hr : 0 < r) :
    {y : Space n | euclideanCons r y ∈ gnomonicCone A} =
      r • {x : Space n | x ∈ A ∧ r < ‖northLift x‖⁻¹} := by
  ext y
  constructor
  · intro hy
    refine ⟨r⁻¹ • y,?_,smul_inv_smul₀ hr.ne' y⟩
    apply (gnomonicConePoint_mem_iff A r hr (r⁻¹ • y)).mp
    rw [← euclideanCons_smul,smul_inv_smul₀ hr.ne']
    exact hy
  · rintro ⟨x,hx,rfl⟩
    change euclideanCons r (r • x) ∈ gnomonicCone A
    rw [euclideanCons_smul]
    exact (gnomonicConePoint_mem_iff A r hr x).mpr hx
theorem gnomonicCone_section_volume {n : ℕ} (A : Set (Space n)) (r : ℝ) (hr : 0 < r) :
    volume {y : Space n | euclideanCons r y ∈ gnomonicCone A} =
      ENNReal.ofReal (r^n)*volume {x : Space n | x ∈ A ∧ r < ‖northLift x‖⁻¹} := by
  rw [gnomonicCone_section_positive A r hr,Measure.addHaar_smul_of_nonneg volume hr.le]
  simp [Space]
theorem gnomonicCone_section_nonpositive {n : ℕ} (A : Set (Space n)) (r : ℝ) (hr : r ≤ 0) :
    {y : Space n | euclideanCons r y ∈ gnomonicCone A} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  rw [gnomonicCone_eq] at hy
  exact (not_lt.mpr hr) hy.1
theorem gnomonicCone_volume_slices {n : ℕ} {A : Set (Space n)} (hA : MeasurableSet A) :
    volume (gnomonicCone A) = ∫⁻ r : ℝ,
      volume {y : Space n | euclideanCons r y ∈ gnomonicCone A} := by
  let F : ℝ × Space n → ℝ≥0∞ := fun z => (gnomonicCone A).indicator (fun _ => (1 : ℝ≥0∞)) (euclideanCons z.1 z.2)
  have hC := gnomonicCone_measurable hA
  have hF : Measurable F := (measurable_const.indicator hC).comp (euclideanCons_continuous n).measurable
  calc
    volume (gnomonicCone A) = ∫⁻ z : Space (n+1), F (z 0,euclideanTail z) := by
      simp only [F,euclideanCons_self]
      exact (lintegral_indicator_one hC).symm
    _ = ∫⁻ r : ℝ, ∫⁻ y : Space n, F (r,y) := lintegral_euclidean_coordinate_split F hF
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards with r
      have hm : MeasurableSet {y : Space n | euclideanCons r y ∈ gnomonicCone A} :=
        hC.preimage ((euclideanCons_continuous n).comp (continuous_const.prodMk continuous_id)).measurable
      change (∫⁻ y : Space n, (gnomonicCone A).indicator (fun _ => (1 : ℝ≥0∞)) (euclideanCons r y)) = _
      have he : (fun y : Space n => (gnomonicCone A).indicator (fun _ => (1 : ℝ≥0∞)) (euclideanCons r y)) =
          {y : Space n | euclideanCons r y ∈ gnomonicCone A}.indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext y
        by_cases hy : euclideanCons r y ∈ gnomonicCone A <;> simp [hy]
      rw [he]
      exact lintegral_indicator_one hm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ConeRadialIntegral
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem lintegral_nonnegative_power_Ioo (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∫⁻ r : ℝ in Ioo 0 t, ENNReal.ofReal (r^n)) = ENNReal.ofReal (t^(n+1)/(n+1)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow n).1,
    ← intervalIntegral.integral_of_le ht]
  · simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact pow_nonneg hr.1.le _
theorem gnomonic_radial_height_power {n : ℕ} (x : Space n) :
    (‖northLift x‖⁻¹)^(n+1) = gnomonicDensity x := by
  have hn : 0 < ‖northLift x‖ := norm_pos_iff.mpr (northLift_ne_zero x)
  rw [gnomonicDensity,← northLift_norm_sq]
  rw [← Real.rpow_natCast (‖northLift x‖⁻¹),Real.inv_rpow hn.le]
  rw [← Real.rpow_neg hn.le]
  rw [← Real.rpow_natCast ‖northLift x‖ 2,← Real.rpow_mul hn.le]
  congr 1
  push_cast
  ring
theorem gnomonic_radial_integral {n : ℕ} (x : Space n) :
    (∫⁻ r : ℝ in Ioo 0 ‖northLift x‖⁻¹, ENNReal.ofReal (r^n)) =
      ENNReal.ofReal (gnomonicDensity x/((n+1:ℕ):ℝ)) := by
  rw [lintegral_nonnegative_power_Ioo _ _ (inv_nonneg.mpr (norm_nonneg _)),gnomonic_radial_height_power]
  norm_cast
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GnomonicConeVolume
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem gnomonicCone_volume {n : ℕ} {A : Set (Space n)} (hA : MeasurableSet A) :
    volume (gnomonicCone A) = ∫⁻ x : Space n in A,
      ENNReal.ofReal (gnomonicDensity x/((n+1:ℕ):ℝ)) := by
  classical
  let b : Space n → ℝ := fun x => ‖northLift x‖⁻¹
  have hb : Continuous b := (northLift_continuous n).norm.inv₀
    (fun x => norm_ne_zero_iff.mpr (northLift_ne_zero x))
  let F : ℝ × Space n → ℝ≥0∞ := fun z =>
    if z.2 ∈ A ∧ 0 < z.1 ∧ z.1 < b z.2 then ENNReal.ofReal (z.1^n) else 0
  have hreg : MeasurableSet {z : ℝ × Space n | z.2 ∈ A ∧ 0 < z.1 ∧ z.1 < b z.2} :=
    (hA.preimage measurable_snd).inter ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst (hb.measurable.comp measurable_snd)))
  have hF : Measurable F := Measurable.ite hreg
    (measurable_fst.pow_const n).ennreal_ofReal measurable_const
  have hslice (r : ℝ) : volume {y : Space n | euclideanCons r y ∈ gnomonicCone A} =
      ∫⁻ x : Space n, F (r,x) := by
    by_cases hr : 0 < r
    · rw [gnomonicCone_section_volume A r hr]
      have hset : MeasurableSet {x : Space n | x ∈ A ∧ r < b x} :=
        hA.inter (measurableSet_lt measurable_const hb.measurable)
      have he : (fun x : Space n => F (r,x)) =
          fun x => ENNReal.ofReal (r^n)*{x : Space n | x ∈ A ∧ r < b x}.indicator (fun _ => (1 : ℝ≥0∞)) x := by
        funext x
        by_cases hx : x ∈ A ∧ r < b x <;> simp [F,hr,hx]
      rw [he,lintegral_const_mul _ (measurable_const.indicator hset),lintegral_indicator_fun_one hset]
    · rw [gnomonicCone_section_nonpositive A r (le_of_not_gt hr),measure_empty]
      simp [F,hr]
  have hinner (x : Space n) : (∫⁻ r : ℝ, F (r,x)) =
      A.indicator (fun x => ENNReal.ofReal (gnomonicDensity x/((n+1:ℕ):ℝ))) x := by
    by_cases hx : x ∈ A
    · have he : (fun r : ℝ => F (r,x)) =
          (Ioo 0 (b x)).indicator (fun r : ℝ => ENNReal.ofReal (r^n)) := by
        funext r
        by_cases hr : 0 < r ∧ r < b x <;> simp [F,hx,Set.mem_Ioo,hr]
      rw [he,lintegral_indicator measurableSet_Ioo]
      rw [Set.indicator_of_mem hx]
      exact gnomonic_radial_integral x
    · simp [F,hx]
  calc
    volume (gnomonicCone A) = ∫⁻ r : ℝ, ∫⁻ x : Space n, F (r,x) := by
      rw [gnomonicCone_volume_slices hA]
      exact lintegral_congr_ae (Filter.Eventually.of_forall hslice)
    _ = ∫⁻ x : Space n, ∫⁻ r : ℝ, F (r,x) := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ x : Space n, A.indicator (fun x => ENNReal.ofReal (gnomonicDensity x/((n+1:ℕ):ℝ))) x :=
      lintegral_congr_ae (Filter.Eventually.of_forall hinner)
    _ = _ := lintegral_indicator hA _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GnomonicDischarge
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal Pointwise
theorem gnomonic_sphere_image {n : ℕ} {A : Set (Space n)} (hA : MeasurableSet A) :
    sphereMeasure (n+1) (gnomonicChart '' A) =
      ((volume : Measure (Space n)).withDensity (fun x => ENNReal.ofReal (gnomonicDensity x))) A := by
  have hchart : MeasurableSet (gnomonicChart '' A) :=
    (gnomonicChart_measurableEmbedding n).measurableSet_image.mpr hA
  have hd : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  rw [sphereMeasure,Measure.toSphere_apply' _ hchart]
  change (Module.finrank ℝ (Space (n+1)) : ℝ≥0∞)*volume (gnomonicCone A) = _
  rw [show Module.finrank ℝ (Space (n+1)) = n+1 by simp [Space],gnomonicCone_volume hA,
    withDensity_apply _ hA]
  rw [← ENNReal.ofReal_natCast,← lintegral_const_mul _
    (((gnomonicDensity_continuous n).measurable.div_const _).ennreal_ofReal)]
  apply lintegral_congr_ae
  filter_upwards with x
  rw [← ENNReal.ofReal_mul hd.le]
  congr 1
  field_simp
theorem published_gnomonic_surface : PublishedGnomonicSurface := by
  intro n _hn
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply (gnomonicChart_continuous n).measurable hB]
  have hA : MeasurableSet (gnomonicChart ⁻¹' B) := hB.preimage (gnomonicChart_continuous n).measurable
  rw [← gnomonic_sphere_image hA,Set.image_preimage_eq_inter_range,gnomonicChart_range,
    Measure.restrict_apply hB]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularBinKernel
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff Topology
public noncomputable def angularBinKernel (t : ℝ) : ℝ :=
  Real.smoothTransition (t+1) - Real.smoothTransition t
theorem angularBinKernel_contDiff : ContDiff ℝ ∞ angularBinKernel :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff
theorem angularBinKernel_nonneg (t : ℝ) : 0 ≤ angularBinKernel t :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))
theorem angularBinKernel_zero_left {t : ℝ} (ht : t ≤ -1) : angularBinKernel t = 0 := by
  unfold angularBinKernel
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
theorem angularBinKernel_zero_right {t : ℝ} (ht : 1 ≤ t) : angularBinKernel t = 0 := by
  unfold angularBinKernel
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le ht, sub_self]
theorem angularBinKernel_tsupport : tsupport angularBinKernel ⊆ Icc (-1 : ℝ) 1 := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  constructor
  · by_contra h
    exact ht (angularBinKernel_zero_left (le_of_not_ge h))
  · by_contra h
    exact ht (angularBinKernel_zero_right (le_of_not_ge h))
theorem angularBinKernel_compact : HasCompactSupport angularBinKernel :=
  isCompact_Icc.of_isClosed_subset isClosed_closure angularBinKernel_tsupport
theorem angularBinKernel_two_terms {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    angularBinKernel t + angularBinKernel (t-1) = 1 := by
  unfold angularBinKernel
  rw [Real.smoothTransition.one_of_one_le (show 1 ≤ t+1 by linarith),
    Real.smoothTransition.zero_of_nonpos (show t-1 ≤ 0 by linarith),
    sub_add_cancel]
  ring
theorem angularBinKernel_translate_zero (t : ℝ) (k : ℤ)
    (hk : k ≠ ⌊t⌋ ∧ k ≠ ⌊t⌋+1) : angularBinKernel (t-k) = 0 := by
  have hlow := Int.floor_le t
  have hhigh := Int.lt_floor_add_one t
  by_cases h : k ≤ ⌊t⌋-1
  · apply angularBinKernel_zero_right
    have hh : (k : ℝ) ≤ (⌊t⌋ : ℝ)-1 := by exact_mod_cast h
    linarith
  · apply angularBinKernel_zero_left
    have hh : ⌊t⌋+2 ≤ k := by omega
    have hh : (⌊t⌋ : ℝ)+2 ≤ (k : ℝ) := by exact_mod_cast hh
    linarith
theorem angularBinKernel_floor_partition (t : ℝ) :
    angularBinKernel (t-(⌊t⌋ : ℤ)) + angularBinKernel (t-(⌊t⌋+1 : ℤ)) = 1 := by
  have h := angularBinKernel_two_terms (sub_nonneg.mpr (Int.floor_le t))
    (show t-(⌊t⌋ : ℤ) ≤ 1 by linarith [Int.lt_floor_add_one t])
  simpa only [Int.cast_add, Int.cast_one, sub_add_eq_sub_sub] using h
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularBinSelection
section
namespace OAI
namespace PlanarFalconer
open scoped Classical
open Set Filter
open scoped ContDiff Topology
public noncomputable def angularBinSelection (p : ℤ → Prop) (t : ℝ) : ℝ := by
  classical
  exact ∑' k : ℤ, if p k then angularBinKernel (t-k) else 0
theorem angularBinSelection_two_terms (p : ℤ → Prop) (t : ℝ) :
    angularBinSelection p t =
      (if p ⌊t⌋ then angularBinKernel (t-(⌊t⌋ : ℤ)) else 0) +
      (if p (⌊t⌋+1) then angularBinKernel (t-(⌊t⌋+1 : ℤ)) else 0) := by
  classical
  unfold angularBinSelection
  rw [tsum_eq_sum (s := {⌊t⌋, ⌊t⌋+1})]
  · simp [show ⌊t⌋ ≠ ⌊t⌋+1 by omega]
  · intro k hk
    have hz := angularBinKernel_translate_zero t k (by simpa using hk)
    simp [hz]
theorem angularBinSelection_bounds (p : ℤ → Prop) (t : ℝ) :
    0 ≤ angularBinSelection p t ∧ angularBinSelection p t ≤ 1 := by
  classical
  rw [angularBinSelection_two_terms]
  have h0 := angularBinKernel_nonneg (t-(⌊t⌋ : ℤ))
  have h1 := angularBinKernel_nonneg (t-(⌊t⌋+1 : ℤ))
  have he := angularBinKernel_floor_partition t
  split_ifs <;> constructor <;> linarith
theorem angularBinSelection_local (p : ℤ → Prop) (t : ℝ) :
    angularBinSelection p =ᶠ[𝓝 t] (fun u =>
      ∑ k ∈ Finset.Icc (⌊t⌋-2) (⌊t⌋+3), if p k then angularBinKernel (u-k) else 0) := by
  classical
  filter_upwards [Ioo_mem_nhds (show t-1 < t by linarith) (show t < t+1 by linarith)] with u hu
  unfold angularBinSelection
  apply tsum_eq_sum
  intro k hk
  have hz : angularBinKernel (u-k) = 0 := by
    have hk : k < ⌊t⌋-2 ∨ ⌊t⌋+3 < k := by simpa only [Finset.mem_Icc, not_and_or, not_le] using hk
    rcases hk with hk | hk
    · apply angularBinKernel_zero_right
      have hc : (k : ℝ) < (⌊t⌋ : ℝ)-2 := by exact_mod_cast hk
      linarith [Int.floor_le t, hu.1]
    · apply angularBinKernel_zero_left
      have hc : (⌊t⌋ : ℝ)+3 < (k : ℝ) := by exact_mod_cast hk
      linarith [Int.lt_floor_add_one t, hu.2]
  simp [hz]
theorem angularBinSelection_contDiff (p : ℤ → Prop) : ContDiff ℝ ∞ (angularBinSelection p) := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro t
  apply ContDiffAt.congr_of_eventuallyEq _ (angularBinSelection_local p t)
  apply ContDiff.contDiffAt
  apply ContDiff.sum
  intro k _
  by_cases hk : p k
  · simp only [hk, ↓reduceIte]
    exact angularBinKernel_contDiff.comp (contDiff_id.sub contDiff_const)
  · simp only [hk, ↓reduceIte]
    exact contDiff_const
theorem angularBinKernel_derivative_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedDeriv j angularBinKernel t‖ ≤ C := by
  have hc : HasCompactSupport (iteratedDeriv j angularBinKernel) :=
    angularBinKernel_compact.of_isClosed_subset isClosed_closure (iteratedDeriv_tsupport j)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous
    (angularBinKernel_contDiff.continuous_iteratedDeriv j (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩
theorem angularBinSelection_derivative_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℤ → Prop) (t : ℝ),
      ‖iteratedDeriv j (angularBinSelection p) t‖ ≤ C := by
  classical
  obtain ⟨C, hC0, hC⟩ := angularBinKernel_derivative_bound j
  refine ⟨6*C, by positivity, ?_⟩
  intro p t
  rw [EventuallyEq.iteratedDeriv_eq j (angularBinSelection_local p t)]
  have hf (k : ℤ) : ContDiff ℝ ∞ (fun u => if p k then angularBinKernel (u-k) else 0) := by
    by_cases hk : p k
    · simp only [hk, ↓reduceIte]
      exact angularBinKernel_contDiff.comp (contDiff_id.sub contDiff_const)
    · simp only [hk, ↓reduceIte]
      exact contDiff_const
  rw [iteratedDeriv_fun_sum (fun k _ => ((hf k).of_le
    (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).contDiffAt)]
  calc
    _ ≤ ∑ k ∈ Finset.Icc (⌊t⌋-2) (⌊t⌋+3), C := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : p k
      · simp only [hk, ↓reduceIte, iteratedDeriv_comp_sub_const]
        exact hC _
      · simpa only [hk, ↓reduceIte, iteratedDeriv_fun_const_zero, norm_zero] using hC0
    _ = _ := by
      have hcard : (Finset.Icc (⌊t⌋-2) (⌊t⌋+3)).card = 6 := by
        rw [Int.card_Icc]
        omega
      simp [hcard]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.PeriodicAngularBins
section
namespace OAI
namespace PlanarFalconer
open scoped Classical
open Set
open scoped ContDiff Topology
public noncomputable def periodicAngularBin (n j : ℕ) (θ : ℝ) : ℝ :=
  angularBinSelection (fun k => (k % (n : ℤ)).toNat = j) ((n : ℝ)/(2*Real.pi)*θ)
theorem angularBinSelection_periodic (p : ℤ → Prop) (n : ℤ)
    (hp : ∀ k, p (k+n) ↔ p k) : Function.Periodic (angularBinSelection p) (n : ℝ) := by
  intro t
  unfold angularBinSelection
  rw [← (Equiv.addRight n).tsum_eq]
  apply tsum_congr
  intro k
  change (if p (k+n) then angularBinKernel (t+(n:ℝ)-(k+n : ℤ)) else 0) = _
  rw [show t+(n:ℝ)-(k+n : ℤ) = t-k by push_cast; ring]
  simp only [hp]
theorem periodicAngularBin_periodic (n j : ℕ) :
    Function.Periodic (periodicAngularBin n j) (2*Real.pi) := by
  have hp := angularBinSelection_periodic (fun k => (k % (n : ℤ)).toNat = j) (n : ℤ)
    (fun k => by simp)
  intro θ
  unfold periodicAngularBin
  convert hp ((n : ℝ)/(2*Real.pi)*θ) using 1
  congr 1
  push_cast
  field_simp
theorem periodicAngularBin_contDiff (n j : ℕ) : ContDiff ℝ ∞ (periodicAngularBin n j) :=
  (angularBinSelection_contDiff _).comp (contDiff_const.mul contDiff_id)
theorem periodicAngularBin_bounds (n j : ℕ) (θ : ℝ) :
    0 ≤ periodicAngularBin n j θ ∧ periodicAngularBin n j θ ≤ 1 :=
  angularBinSelection_bounds _ _
theorem angularBinResidue_lt {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (k % (n : ℤ)).toNat < n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have h0 := Int.emod_nonneg k hn'.ne'
  have h1 := Int.emod_lt_of_pos k hn'
  have he := Int.toNat_of_nonneg h0
  have ht : ((k % (n : ℤ)).toNat : ℤ) < n := by rwa [he]
  exact_mod_cast ht
theorem periodicAngularBin_partition {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    ∑ j ∈ Finset.range n, periodicAngularBin n j θ = 1 := by
  have hsum (k : ℤ) (w : ℝ) :
      (∑ j ∈ Finset.range n, if (k % (n : ℤ)).toNat = j then w else 0) = w := by
    calc
      _ = if (k % (n : ℤ)).toNat ∈ Finset.range n then w else 0 :=
        Finset.sum_ite_eq _ _ (fun _ => w)
      _ = _ := by simp [angularBinResidue_lt hn]
  unfold periodicAngularBin
  simp_rw [angularBinSelection_two_terms]
  rw [Finset.sum_add_distrib]
  let t := (n : ℝ)/(2*Real.pi)*θ
  convert (congrArg₂ (fun a b : ℝ => a+b)
    (hsum ⌊t⌋ (angularBinKernel (t-(⌊t⌋ : ℤ))))
    (hsum (⌊t⌋+1) (angularBinKernel (t-(⌊t⌋+1 : ℤ))))).trans
      (angularBinKernel_floor_partition t) using 1
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;> split_ifs <;> rfl
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SelectedAngularBins
section
namespace OAI
namespace PlanarFalconer
open scoped Classical
open scoped ContDiff Topology
theorem periodicAngularBin_sum (n : ℕ) (S : Finset ℕ) :
    (fun θ => ∑ j ∈ S, periodicAngularBin n j θ) =
      fun θ => angularBinSelection (fun k => (k % (n : ℤ)).toNat ∈ S)
        ((n : ℝ)/(2*Real.pi)*θ) := by
  funext θ
  have hsum (q : ℕ) (w : ℝ) :
      (∑ j ∈ S, if q = j then w else 0) = if q ∈ S then w else 0 :=
    Finset.sum_ite_eq _ _ (fun _ => w)
  simp only [periodicAngularBin, angularBinSelection_two_terms, Finset.sum_add_distrib]
  let t := (n : ℝ)/(2*Real.pi)*θ
  convert congrArg₂ (fun a b : ℝ => a+b)
    (hsum (⌊t⌋ % (n : ℤ)).toNat (angularBinKernel (t-(⌊t⌋ : ℤ))))
    (hsum ((⌊t⌋+1) % (n : ℤ)).toNat (angularBinKernel (t-(⌊t⌋+1 : ℤ)))) using 1
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;> split_ifs <;> rfl
  congr 1 <;> split_ifs <;> rfl
theorem selectedAngularBins_bounds (n : ℕ) (S : Finset ℕ) (θ : ℝ) :
    0 ≤ ∑ j ∈ S, periodicAngularBin n j θ ∧
      (∑ j ∈ S, periodicAngularBin n j θ) ≤ 1 := by
  have he := congrFun (periodicAngularBin_sum n S) θ
  rw [he]
  exact angularBinSelection_bounds _ _
theorem selectedAngularBins_derivative_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (S : Finset ℕ) θ,
      ‖iteratedDeriv j (fun φ => ∑ k ∈ S, periodicAngularBin n k φ) θ‖ ≤
        C * ((n : ℝ)/(2*Real.pi))^j := by
  obtain ⟨C,hC0,hC⟩ := angularBinSelection_derivative_bound j
  refine ⟨C,hC0,?_⟩
  intro n S θ
  rw [periodicAngularBin_sum, iteratedDeriv_comp_const_mul
    ((angularBinSelection_contDiff _).of_le
      (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)))]
  simp only [norm_mul, Real.norm_eq_abs, abs_pow,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)/(2*Real.pi))]
  simpa only [mul_comm, Real.norm_eq_abs] using mul_le_mul_of_nonneg_left (hC _ _)
    (by positivity : 0 ≤ ((n : ℝ)/(2*Real.pi))^j)
public noncomputable def angularBinCount (δ : ℝ) : ℕ := ⌈2*Real.pi/δ⌉₊
theorem angularBinCount_pos {δ : ℝ} (hδ : 0 < δ) : 0 < angularBinCount δ := by
  exact Nat.ceil_pos.mpr (by positivity)
theorem angularBinCount_bounds {δ : ℝ} (hδ : 0 < δ) (hcap : δ ≤ 2*Real.pi) :
    2*Real.pi/(angularBinCount δ : ℝ) ≤ δ ∧
      (angularBinCount δ : ℝ)/(2*Real.pi) ≤ 2/δ := by
  have hn : (0 : ℝ) < angularBinCount δ := by exact_mod_cast angularBinCount_pos hδ
  have hlo := Nat.le_ceil (2*Real.pi/δ)
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ 2*Real.pi/δ by positivity)
  change 2*Real.pi/δ ≤ (angularBinCount δ : ℝ) at hlo
  change (angularBinCount δ : ℝ) < 2*Real.pi/δ+1 at hhi
  constructor
  · apply (div_le_iff₀ hn).mpr
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hlo
  · apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
    have hbase : 1 ≤ 2*Real.pi/δ := (le_div_iff₀ hδ).mpr (by simpa using hcap)
    calc
      _ ≤ 2*(2*Real.pi/δ) := by linarith
      _ = _ := by ring
theorem selectedAngularBins_scale_derivatives (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ, 0 < δ → δ ≤ 2*Real.pi → ∀ (S : Finset ℕ) θ,
      ‖iteratedDeriv j (fun φ => ∑ k ∈ S, periodicAngularBin (angularBinCount δ) k φ) θ‖ ≤
        C * δ⁻¹^j := by
  obtain ⟨C,hC0,hC⟩ := selectedAngularBins_derivative_bound j
  refine ⟨C*2^j, by positivity, ?_⟩
  intro δ hδ hcap S θ
  apply (hC _ S θ).trans
  calc
    _ ≤ C*(2/δ)^j := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (angularBinCount_bounds hδ hcap).2 j) hC0
    _ = _ := by rw [div_eq_mul_inv, mul_pow]; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationarySineChart
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def stationarySineChart (θ : ℝ) : ℝ := 2 * Real.sin (θ / 2)
public noncomputable def stationarySineInverse (u : ℝ) : ℝ := 2 * Real.arcsin (u / 2)
public noncomputable def stationarySineJacobian (u : ℝ) : ℝ := (Real.sqrt (1 - u^2/4))⁻¹
 theorem stationarySineChart_inverse {u : ℝ} (hu : u ∈ Icc (-2:ℝ) 2) :
    stationarySineChart (stationarySineInverse u) = u := by
  unfold stationarySineChart stationarySineInverse
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.sin_arcsin (by linarith [hu.1]) (by linarith [hu.2])]
  ring
 theorem stationarySineInverse_chart {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi) :
    stationarySineInverse (stationarySineChart θ) = θ := by
  unfold stationarySineChart stationarySineInverse
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.arcsin_sin (by linarith [hθ.1]) (by linarith [hθ.2])]
  ring
 theorem stationarySineChart_cos (θ : ℝ) :
    Real.cos θ = 1 - (stationarySineChart θ)^2/2 := by
  have h := Real.cos_two_mul (θ/2)
  have hs := Real.sin_sq_add_cos_sq (θ/2)
  have he : 2*(θ/2) = θ := by ring
  rw [he] at h
  unfold stationarySineChart
  nlinarith
 theorem stationarySineInverse_cos {u : ℝ} (hu : u ∈ Icc (-2:ℝ) 2) :
    Real.cos (stationarySineInverse u) = 1 - u^2/2 := by
  rw [stationarySineChart_cos,stationarySineChart_inverse hu]
 theorem stationarySineInverse_hasDerivAt {u : ℝ} (hu : u ∈ Ioo (-2:ℝ) 2) :
    HasDerivAt stationarySineInverse (stationarySineJacobian u) u := by
  have h := ((Real.hasDerivAt_arcsin (by linarith [hu.1] : u/2 ≠ -1)
    (by linarith [hu.2] : u/2 ≠ 1)).comp u ((hasDerivAt_id u).div_const 2)).const_mul 2
  have he : 1 - (u/2)^2 = 1 - u^2/4 := by ring
  have hc : 2 * (1 / Real.sqrt (1-(u/2)^2) * (1/2)) = stationarySineJacobian u := by
    rw [he]
    unfold stationarySineJacobian
    ring
  rw [hc] at h
  exact h
 theorem stationarySineInverse_contDiffAt {u : ℝ} (hu : u ∈ Ioo (-2:ℝ) 2) :
    ContDiffAt ℝ ∞ stationarySineInverse u := by
  have hi : ContDiffAt ℝ ∞ (fun x : ℝ => x/2) u := contDiffAt_id.div_const 2
  have hh : ContDiffAt ℝ ∞ Real.arcsin (u/2) :=
    Real.contDiffAt_arcsin (by linarith [hu.1]) (by linarith [hu.2])
  have ht : ContDiffAt ℝ ∞ (fun x : ℝ => Real.arcsin (x/2)) u :=
    ContDiffAt.comp (f := fun x : ℝ => x/2) (g := Real.arcsin) u hh hi
  exact contDiffAt_const.mul ht
 theorem stationarySineJacobian_continuousOn :
    ContinuousOn stationarySineJacobian (Ioo (-2:ℝ) 2) := by
  apply ContinuousOn.inv₀
  · exact (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_id.pow 2).div_const 4))).continuousOn
  · intro u hu
    apply ne_of_gt
    apply Real.sqrt_pos.2
    nlinarith [hu.1,hu.2,sq_nonneg (u-2),sq_nonneg (u+2)]
 theorem stationarySine_substitution {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ u in a..b, (stationarySineJacobian u : ℂ) * f (stationarySineInverse u)) =
      ∫ θ in stationarySineInverse a..stationarySineInverse b, f θ := by
  have hs : uIcc a b ⊆ Ioo (-2:ℝ) 2 := by
    rw [uIcc_of_le hab]
    intro u hu
    exact ⟨ha.trans_le hu.1,hu.2.trans_lt hb⟩
  simpa only [Complex.real_smul,Function.comp_apply] using
    intervalIntegral.integral_deriv_smul_comp
      (fun u hu => stationarySineInverse_hasDerivAt (hs hu))
      (stationarySineJacobian_continuousOn.mono hs) hf
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryChartCutoffs
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def stationaryCutoff : ContDiffBump (0:ℝ) :=
  ⟨1/2,1,by norm_num,by norm_num⟩
public noncomputable def stationaryChartCutoff : ContDiffBump (0:ℝ) :=
  ⟨1,3/2,by norm_num,by norm_num⟩
 theorem stationaryCutoff_tsupport : tsupport (stationaryCutoff : ℝ → ℝ) = Icc (-1:ℝ) 1 := by
  rw [ContDiffBump.tsupport_eq,Real.closedBall_eq_Icc]
  norm_num [stationaryCutoff]
 theorem stationaryChartCutoff_tsupport :
    tsupport (stationaryChartCutoff : ℝ → ℝ) = Icc (-3/2:ℝ) (3/2) := by
  rw [ContDiffBump.tsupport_eq,Real.closedBall_eq_Icc]
  norm_num [stationaryChartCutoff]
 theorem stationaryChartCutoff_one {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) :
    stationaryChartCutoff u = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  simpa [Real.closedBall_eq_Icc,stationaryChartCutoff] using hu
 theorem contDiff_localized_real {χ f : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hf : ∀ x ∈ tsupport χ, ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ (fun x => χ x * f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.mul (hf x hx)
  · have he : (fun y => χ y * f y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      simp only [image_eq_zero_of_notMem_tsupport hy,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq he
 theorem stationarySineJacobian_contDiffAt {u : ℝ} (hu : u ∈ Ioo (-2:ℝ) 2) :
    ContDiffAt ℝ ∞ stationarySineJacobian u := by
  have hp : 0 < 1-u^2/4 := by nlinarith [hu.1,hu.2]
  have hf : ContDiffAt ℝ ∞ (fun u : ℝ => 1-u^2/4) u :=
    contDiffAt_const.sub ((contDiffAt_id.pow 2).div_const 4)
  exact (hf.sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'
public noncomputable def extendedStationaryInverse (u : ℝ) : ℝ :=
  stationaryChartCutoff u * stationarySineInverse u
public noncomputable def stationaryWeight (u : ℝ) : ℝ :=
  stationaryCutoff u * stationarySineJacobian u
 theorem extendedStationaryInverse_contDiff : ContDiff ℝ ∞ extendedStationaryInverse := by
  apply contDiff_localized_real stationaryChartCutoff.contDiff
  intro u hu
  rw [stationaryChartCutoff_tsupport] at hu
  exact stationarySineInverse_contDiffAt ⟨by linarith [hu.1],by linarith [hu.2]⟩
 theorem stationaryWeight_contDiff : ContDiff ℝ ∞ stationaryWeight := by
  apply contDiff_localized_real stationaryCutoff.contDiff
  intro u hu
  rw [stationaryCutoff_tsupport] at hu
  exact stationarySineJacobian_contDiffAt ⟨by linarith [hu.1],by linarith [hu.2]⟩
 theorem extendedStationaryInverse_eq {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) :
    extendedStationaryInverse u = stationarySineInverse u := by
  simp [extendedStationaryInverse,stationaryChartCutoff_one hu]
 theorem stationaryWeight_tsupport : tsupport stationaryWeight ⊆ Icc (-1:ℝ) 1 := by
  exact tsupport_mul_subset_left.trans stationaryCutoff_tsupport.subset
 theorem extendedStationaryInverse_tsupport :
    tsupport extendedStationaryInverse ⊆ Icc (-3/2:ℝ) (3/2) := by
  exact tsupport_mul_subset_left.trans stationaryChartCutoff_tsupport.subset
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SmoothCompositionScale
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
public noncomputable def compositionDerivativeCost (g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ c : OrderedFinpartition n, ∏ j, ‖iteratedDeriv (c.partSize j) g x‖
 theorem compositionDerivativeCost_nonneg (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ compositionDerivativeCost g n x := by
  unfold compositionDerivativeCost
  positivity
 theorem compositionDerivativeCost_continuous {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (n : ℕ) : Continuous (compositionDerivativeCost g n) := by
  apply continuous_finsetSum
  intro c _
  apply continuous_finsetProd
  intro j _
  exact (hg.continuous_iteratedDeriv _ (by exact_mod_cast (le_top : (c.partSize j:ℕ∞) ≤ ⊤))).norm
 theorem composition_derivative_scale {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (n : ℕ) (x : ℝ)
    (hb : ∀ k ≤ n, ‖iteratedDeriv k f (g x)‖ ≤ C*D^k) :
    ‖iteratedDeriv n (f ∘ g) x‖ ≤ compositionDerivativeCost g n x * (C*D^n) := by
  rw [iteratedDeriv_scomp_eq_sum_orderedFinpartition hf.contDiffAt hg.contDiffAt
    (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))]
  rw [compositionDerivativeCost,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  rw [norm_smul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  exact (hb c.length c.length_le).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD c.length_le) hC)
public noncomputable def weightedCompositionCost (w : ℝ → ℂ) (g : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k:ℝ) * ‖iteratedDeriv k w x‖ * compositionDerivativeCost g (n-k) x
 theorem weightedCompositionCost_nonneg (w : ℝ → ℂ) (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ weightedCompositionCost w g n x := by
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    (compositionDerivativeCost_nonneg _ _ _)
 theorem weightedCompositionCost_continuous {w : ℝ → ℂ} {g : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    Continuous (weightedCompositionCost w g n) := by
  apply continuous_finsetSum
  intro k _
  exact (continuous_const.mul (hw.continuous_iteratedDeriv k
    (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤))).norm).mul
      (compositionDerivativeCost_continuous hg (n-k))
 theorem weighted_composition_derivative_scale {w f : ℝ → ℂ} {g : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (n : ℕ) (x : ℝ)
    (hb : ∀ k ≤ n, ‖iteratedDeriv k f (g x)‖ ≤ C*D^k) :
    ‖iteratedDeriv n (fun x => w x * f (g x)) x‖ ≤
      weightedCompositionCost w g n x * (C*D^n) := by
  have hwn : ContDiffAt ℝ n w x := (hw.of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).contDiffAt
  have hfn : ContDiffAt ℝ n (f ∘ g) x :=
    ((hf.comp hg).of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).contDiffAt
  change ‖iteratedDeriv n (fun y => w y * (f ∘ g) y) x‖ ≤ _
  rw [iteratedDeriv_fun_mul hwn hfn,weightedCompositionCost,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  simp only [norm_mul,Complex.norm_natCast]
  have hc := composition_derivative_scale hf hg hC hD (n-k) x
    (fun l hl => hb l (hl.trans (Nat.sub_le _ _)))
  have hp : C*D^(n-k) ≤ C*D^n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD (Nat.sub_le _ _)) hC
  calc
    _ ≤ (n.choose k:ℝ) * ‖iteratedDeriv k w x‖ *
        (compositionDerivativeCost g (n-k) x * (C*D^n)) := by
      gcongr
      exact hc.trans (mul_le_mul_of_nonneg_left hp (compositionDerivativeCost_nonneg _ _ _))
    _ = _ := by ring
 theorem compact_weighted_composition_scale {w : ℝ → ℂ} {g : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hg : ContDiff ℝ ∞ g)
    {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : ℝ → ℂ), ContDiff ℝ ∞ f →
      ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ k ≤ n, ∀ y, ‖iteratedDeriv k f y‖ ≤ C*D^k) →
      ∀ x ∈ K, ‖iteratedDeriv n (fun y => w y * f (g y)) x‖ ≤ A*C*D^n := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (weightedCompositionCost_continuous hw hg n).continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro f hf C D hC hD hb x hx
  have hA : weightedCompositionCost w g n x ≤ max 0 B :=
    (le_abs_self _).trans ((hB x hx).trans (le_max_right _ _))
  calc
    _ ≤ weightedCompositionCost w g n x * (C*D^n) :=
      weighted_composition_derivative_scale hw hf hg hC hD n x (fun k hk => hb k hk _)
    _ ≤ max 0 B * (C*D^n) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = _ := by ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryChartAmplitude
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff SchwartzMap
public noncomputable def stationaryAmplitude (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  (stationaryWeight u : ℂ) * f (extendedStationaryInverse u)
 theorem stationaryAmplitude_eq {u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) (f : ℝ → ℂ) :
    stationaryAmplitude f u =
      (stationarySineJacobian u : ℂ) * (stationaryCutoff u : ℂ) * f (stationarySineInverse u) := by
  simp only [stationaryAmplitude,stationaryWeight,Complex.ofReal_mul,extendedStationaryInverse_eq hu]
  ring
 theorem stationaryAmplitude_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (stationaryAmplitude f) := by
  exact (Complex.ofRealCLM.contDiff.comp stationaryWeight_contDiff).mul
    (hf.comp extendedStationaryInverse_contDiff)
 theorem stationaryAmplitude_tsupport (f : ℝ → ℂ) :
    tsupport (stationaryAmplitude f) ⊆ Icc (-1:ℝ) 1 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hn
  have hw : stationaryWeight x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hn (stationaryWeight_tsupport h))
  exact hx (by simp [stationaryAmplitude,hw])
 theorem stationaryAmplitude_uniform_derivatives (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
      ∀ C D : ℝ, 0 ≤ C → 1 ≤ D →
      (∀ k ≤ n, ∀ y, ‖iteratedDeriv k f y‖ ≤ C*D^k) →
      ∀ x, ‖iteratedDeriv n (stationaryAmplitude f) x‖ ≤ A*C*D^n := by
  obtain ⟨A,hA,hbound⟩ := compact_weighted_composition_scale
    (Complex.ofRealCLM.contDiff.comp stationaryWeight_contDiff)
    extendedStationaryInverse_contDiff (K := Icc (-1:ℝ) 1) isCompact_Icc n
  refine ⟨A,hA,?_⟩
  intro f hf C D hC hD hb x
  by_cases hx : x ∈ Icc (-1:ℝ) 1
  · exact hbound f hf C D hC hD hb x hx
  · have he : iteratedDeriv n (stationaryAmplitude f) x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hx
        (stationaryAmplitude_tsupport f (complex_iteratedDeriv_tsupport _ n hh)))
    rw [he,norm_zero]
    positivity
 theorem stationaryAmplitude_schwartz {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ∃ φ : 𝓢(ℝ,ℂ), (φ : ℝ → ℂ) = stationaryAmplitude f :=
  compact_smooth_to_schwartz (stationaryAmplitude_tsupport f) (stationaryAmplitude_contDiff hf)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryChartIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def localizedCircleIntegral (Λ : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∫ θ in stationarySineInverse (-1)..stationarySineInverse 1,
    Complex.exp (Complex.I*(Λ:ℂ)*(Real.cos θ:ℂ)) *
      (stationaryCutoff (stationarySineChart θ) : ℂ) * f θ
 theorem stationaryAmplitude_support (f : ℝ → ℂ) :
    Function.support (stationaryAmplitude f) ⊆ Ioo (-1:ℝ) 1 := by
  intro u hu
  have hw : stationaryCutoff u ≠ 0 := by
    intro h
    exact hu (by simp [stationaryAmplitude,stationaryWeight,h])
  have hh : u ∈ Metric.ball (0:ℝ) 1 := by
    change u ∈ Function.support (stationaryCutoff : ℝ → ℝ) at hw
    rw [ContDiffBump.support_eq] at hw
    exact hw
  simpa [Real.ball_eq_Ioo] using hh
 theorem localizedCircleIntegral_quadratic (Λ : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    localizedCircleIntegral Λ f = Complex.exp (Complex.I*(Λ:ℂ)) *
      ∫ u : ℝ, Complex.exp (-(((Λ/2:ℝ):ℂ)*Complex.I)*(u:ℂ)^2) * stationaryAmplitude f u := by
  let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I*(Λ:ℂ)*(Real.cos θ:ℂ)) *
    (stationaryCutoff (stationarySineChart θ) : ℂ) * f θ
  have hchart : Continuous stationarySineChart := by
    unfold stationarySineChart
    fun_prop
  have hF : Continuous F := by
    apply Continuous.mul _ hf
    apply Continuous.mul
    · exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos))
    · exact Complex.continuous_ofReal.comp (stationaryCutoff.continuous.comp hchart)
  change (∫ θ in stationarySineInverse (-1)..stationarySineInverse 1, F θ) = _
  rw [← stationarySine_substitution (by norm_num : (-2:ℝ) < -1) (by norm_num) (by norm_num) F hF]
  have he : (∫ u in (-1:ℝ)..1, (stationarySineJacobian u : ℂ)*F (stationarySineInverse u)) =
      ∫ u in (-1:ℝ)..1, Complex.exp (Complex.I*(Λ:ℂ)) *
        (Complex.exp (-(((Λ/2:ℝ):ℂ)*Complex.I)*(u:ℂ)^2)*stationaryAmplitude f u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Icc (-1:ℝ) 1 := by simpa using hu
    have hu2 : u ∈ Icc (-2:ℝ) 2 := ⟨by linarith [hu'.1],by linarith [hu'.2]⟩
    dsimp [F]
    rw [stationarySineInverse_cos hu2,stationarySineChart_inverse hu2,
      stationaryAmplitude_eq hu']
    have hp : Complex.I*(Λ:ℂ)*((1-u^2/2:ℝ):ℂ) =
        Complex.I*(Λ:ℂ) + -(((Λ/2:ℝ):ℂ)*Complex.I)*(u:ℂ)^2 := by
      push_cast
      ring
    rw [hp,Complex.exp_add]
    ring
  rw [he,intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro u hu
  have hs : u ∈ Ioo (-1:ℝ) 1 := stationaryAmplitude_support f (by
    intro h
    exact hu (by simp [h]))
  exact ⟨hs.1,hs.2.le⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.CompactQuadraticExpansion
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped SchwartzMap ContDiff
 theorem compact_quadratic_stationary_expansion {b a z C D : ℝ} (hb : 0 < b)
    (haz : a ≤ z) (φ : 𝓢(ℝ,ℂ)) (hs : tsupport (φ : ℝ → ℂ) ⊆ Icc a z) (n : ℕ)
    (h₀ : ∀ x, ‖iteratedDeriv (2*(n+1)) (φ : ℝ → ℂ) x‖ ≤ C*D^(2*(n+1)))
    (h₂ : ∀ x, ‖iteratedDeriv (2*(n+1)+2) (φ : ℝ → ℂ) x‖ ≤ C*D^(2*(n+1)+2)) :
    ‖(∫ x : ℝ, Complex.exp (-((b:ℂ)*Complex.I)*(x:ℂ)^2)*φ x) -
      fresnelCoefficient b * quadraticExpansion φ n b‖ ≤
    ((Real.pi/b)^(1/2:ℝ) * ((Real.pi^2/b)^(n+1)/(n.factorial:ℝ))) *
      ((C*(z-a)*D^(2*(n+1))/(2*Real.pi)^(2*(n+1)) +
        C*(z-a)*D^(2*(n+1)+2)/(2*Real.pi)^(2*(n+1)+2)) *
        ∫ ξ : ℝ, (1+ξ^2)⁻¹) := by
  apply (quadratic_stationary_expansion_L1 hb φ n).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun _ => by positivity))
  exact add_le_add (compact_fourierDerivativeL1_bound φ haz hs _ h₀)
    (compact_fourierDerivativeL1_bound φ haz hs _ h₂)
 theorem compact_quadratic_derivative_scale {a z C D : ℝ} (haz : a ≤ z)
    (hC : 0 ≤ C) (hD : 1 ≤ D) (n : ℕ) :
    C*(z-a)*D^(2*(n+1))/(2*Real.pi)^(2*(n+1)) +
      C*(z-a)*D^(2*(n+1)+2)/(2*Real.pi)^(2*(n+1)+2) ≤
    (C*(z-a)*((2*Real.pi)^(2*(n+1)))⁻¹ +
      C*(z-a)*((2*Real.pi)^(2*(n+1)+2))⁻¹) * D^(2*(n+1)+2) := by
  have hp : D^(2*(n+1)) ≤ D^(2*(n+1)+2) := pow_le_pow_right₀ hD (by omega)
  calc
    _ ≤ C*(z-a)*D^(2*(n+1)+2)/(2*Real.pi)^(2*(n+1)) +
      C*(z-a)*D^(2*(n+1)+2)/(2*Real.pi)^(2*(n+1)+2) := by
      exact add_le_add
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp (mul_nonneg hC (sub_nonneg.mpr haz)))
          (show 0 ≤ (2 * Real.pi) ^ (2 * (n + 1)) by positivity)) le_rfl
    _ = _ := by ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.LocalizedStationaryExpansion
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff SchwartzMap
public noncomputable def stationaryDerivativeExpansion (f : ℝ → ℂ) (n : ℕ) (Λ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n+1),
    ((((k.factorial:ℝ)⁻¹*(Real.pi^2/(Λ/2))^k):ℝ):ℂ)*Complex.I^k *
      (((-2*(Real.pi:ℂ)*Complex.I)^(2*k))⁻¹ * iteratedDeriv (2*k) (stationaryAmplitude f) 0)
 theorem localized_stationary_expansion {Λ C D : ℝ} (hΛ : 0 < Λ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (h₀ : ∀ x, ‖iteratedDeriv (2*(n+1)) (stationaryAmplitude f) x‖ ≤ C*D^(2*(n+1)))
    (h₂ : ∀ x, ‖iteratedDeriv (2*(n+1)+2) (stationaryAmplitude f) x‖ ≤ C*D^(2*(n+1)+2)) :
    ‖localizedCircleIntegral Λ f - Complex.exp (Complex.I*(Λ:ℂ)) *
      (fresnelCoefficient (Λ/2) * stationaryDerivativeExpansion f n Λ)‖ ≤
    ((Real.pi/(Λ/2))^(1/2:ℝ) * ((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ))) *
      ((C*2*D^(2*(n+1))/(2*Real.pi)^(2*(n+1)) +
        C*2*D^(2*(n+1)+2)/(2*Real.pi)^(2*(n+1)+2)) *
        ∫ ξ : ℝ, (1+ξ^2)⁻¹) := by
  obtain ⟨φ,hφ⟩ := stationaryAmplitude_schwartz hf
  have hs : tsupport (φ : ℝ → ℂ) ⊆ Icc (-1:ℝ) 1 := by
    rw [hφ]
    exact stationaryAmplitude_tsupport f
  have h₀' : ∀ x, ‖iteratedDeriv (2*(n+1)) (φ : ℝ → ℂ) x‖ ≤ C*D^(2*(n+1)) := by simpa [hφ] using h₀
  have h₂' : ∀ x, ‖iteratedDeriv (2*(n+1)+2) (φ : ℝ → ℂ) x‖ ≤ C*D^(2*(n+1)+2) := by simpa [hφ] using h₂
  have hh := compact_quadratic_stationary_expansion (half_pos hΛ) (by norm_num : (-1:ℝ) ≤ 1)
    φ hs n h₀' h₂'
  have he : quadraticExpansion φ n (Λ/2) = stationaryDerivativeExpansion f n Λ := by
    unfold quadraticExpansion stationaryDerivativeExpansion
    rw [hφ]
  have hn : ‖Complex.exp (Complex.I*(Λ:ℂ))‖ = 1 := by simp [Complex.norm_exp]
  rw [localizedCircleIntegral_quadratic Λ hf.continuous,← mul_sub,norm_mul,hn,one_mul]
  have hφ' : ∀ x, φ x = stationaryAmplitude f x := congrFun hφ
  simpa only [hφ',he,show (1:ℝ)- -1 = 2 by norm_num] using hh
 theorem localized_stationary_uniform_remainder (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
    ∀ {Λ C D : ℝ}, 0 < Λ → 0 ≤ C → 1 ≤ D →
    (∀ k ≤ 2*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖localizedCircleIntegral Λ f - Complex.exp (Complex.I*(Λ:ℂ)) *
      (fresnelCoefficient (Λ/2) * stationaryDerivativeExpansion f n Λ)‖ ≤
    ((Real.pi/(Λ/2))^(1/2:ℝ) * ((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ))) *
      (A*C*D^(2*(n+1)+2)) := by
  obtain ⟨A₀,hA₀,h₀⟩ := stationaryAmplitude_uniform_derivatives (2*(n+1))
  obtain ⟨A₂,hA₂,h₂⟩ := stationaryAmplitude_uniform_derivatives (2*(n+1)+2)
  let B := max A₀ A₂
  let V : ℝ := ∫ ξ : ℝ, (1+ξ^2)⁻¹
  let A : ℝ := (B*2*((2*Real.pi)^(2*(n+1)))⁻¹ + B*2*((2*Real.pi)^(2*(n+1)+2))⁻¹)*V
  have hB : 0 ≤ B := hA₀.trans (le_max_left _ _)
  have hV : 0 ≤ V := integral_nonneg (fun _ => by positivity)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  intro f hf Λ C D hΛ hC hD hb
  have hD_nonneg : 0 ≤ D := zero_le_one.trans hD
  have hb₀ (x : ℝ) : ‖iteratedDeriv (2*(n+1)) (stationaryAmplitude f) x‖ ≤ (B*C)*D^(2*(n+1)) :=
    (h₀ f hf C D hC hD (fun k hk => hb k (by omega)) x).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left A₀ A₂) hC) (pow_nonneg hD_nonneg _))
  have hb₂ (x : ℝ) : ‖iteratedDeriv (2*(n+1)+2) (stationaryAmplitude f) x‖ ≤ (B*C)*D^(2*(n+1)+2) :=
    (h₂ f hf C D hC hD hb x).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right A₀ A₂) hC) (pow_nonneg hD_nonneg _))
  apply (localized_stationary_expansion hΛ hf n hb₀ hb₂).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := compact_quadratic_derivative_scale (by norm_num : (-1:ℝ) ≤ 1)
    (mul_nonneg hB hC) hD n
  have he : ((B*C)*2*D^(2*(n+1))/(2*Real.pi)^(2*(n+1)) +
      (B*C)*2*D^(2*(n+1)+2)/(2*Real.pi)^(2*(n+1)+2)) ≤
      ((B*C)*2*((2*Real.pi)^(2*(n+1)))⁻¹ +
      (B*C)*2*((2*Real.pi)^(2*(n+1)+2))⁻¹)*D^(2*(n+1)+2) := by
    simpa only [show (1:ℝ)- -1 = 2 by norm_num] using hh
  calc
    _ ≤ (((B*C)*2*((2*Real.pi)^(2*(n+1)))⁻¹ +
        (B*C)*2*((2*Real.pi)^(2*(n+1)+2))⁻¹)*D^(2*(n+1)+2))*V :=
      mul_le_mul_of_nonneg_right he hV
    _ = _ := by dsimp [A]; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryOppositePhase
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ContDiff ComplexConjugate
 theorem complex_iteratedDeriv_conj {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n (fun x => conj (f x)) = fun x => conj (iteratedDeriv n f x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    have hd := (hf.differentiable_iteratedDeriv n
      (by exact_mod_cast (ENat.natCast_lt_top n))).differentiableAt (x := x)
    have hh := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt
    change HasDerivAt (fun y => conj (iteratedDeriv n f y))
      (conj (deriv (iteratedDeriv n f) x)) x at hh
    simpa only [iteratedDeriv_succ] using hh.deriv
 theorem localizedCircleIntegral_neg (Λ : ℝ) (f : ℝ → ℂ) :
    localizedCircleIntegral (-Λ) f = conj (localizedCircleIntegral Λ (fun x => conj (f x))) := by
  unfold localizedCircleIntegral intervalIntegral
  rw [map_sub,← integral_conj,← integral_conj]
  congr 1 <;> apply integral_congr_ae <;> filter_upwards with θ
  all_goals
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj,← Complex.exp_conj,
      Complex.conj_I,Complex.ofReal_neg]
    congr 2
    ring_nf
 theorem localized_stationary_opposite_remainder (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
    ∀ {Λ C D : ℝ}, 0 < Λ → 0 ≤ C → 1 ≤ D →
    (∀ k ≤ 2*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖localizedCircleIntegral (-Λ) f -
      conj (Complex.exp (Complex.I*(Λ:ℂ)) * (fresnelCoefficient (Λ/2) *
        stationaryDerivativeExpansion (fun x => conj (f x)) n Λ))‖ ≤
    ((Real.pi/(Λ/2))^(1/2:ℝ) * ((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ))) *
      (A*C*D^(2*(n+1)+2)) := by
  obtain ⟨A,hA,hh⟩ := localized_stationary_uniform_remainder n
  refine ⟨A,hA,?_⟩
  intro f hf Λ C D hΛ hC hD hb
  have hf' : ContDiff ℝ ∞ (fun x => conj (f x)) := Complex.conjCLE.contDiff.comp hf
  have hb' : ∀ k ≤ 2*(n+1)+2, ∀ x,
      ‖iteratedDeriv k (fun x => conj (f x)) x‖ ≤ C*D^k := by
    intro k hk x
    rw [complex_iteratedDeriv_conj hf]
    simpa only [Complex.norm_conj] using hb k hk x
  rw [localizedCircleIntegral_neg,← map_sub,Complex.norm_conj]
  exact hh hf' hΛ hC hD hb'
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularIntegrationByParts
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def cosineOscillator (Λ x : ℝ) : ℂ :=
  Complex.exp (Complex.I*(Λ:ℂ)*(Real.cos x:ℂ))
public noncomputable def angularTransport (q f : ℝ → ℂ) : ℝ → ℂ :=
  deriv (fun x => q x * f x)
 theorem cosineOscillator_hasDerivAt (Λ x : ℝ) :
    HasDerivAt (cosineOscillator Λ)
      (-Complex.I*(Λ:ℂ)*(Real.sin x:ℂ)*cosineOscillator Λ x) x := by
  have h := (((Real.hasDerivAt_cos x).ofReal_comp).const_mul (Complex.I*(Λ:ℂ))).cexp
  have he : Complex.exp (Complex.I*(Λ:ℂ)*(Real.cos x:ℂ)) *
      (Complex.I*(Λ:ℂ)*(-Real.sin x:ℝ)) =
        -Complex.I*(Λ:ℂ)*(Real.sin x:ℂ)*cosineOscillator Λ x := by
    simp only [cosineOscillator,Complex.ofReal_neg]
    ring
  rw [he] at h
  exact h
 theorem cosineOscillator_continuous (Λ : ℝ) : Continuous (cosineOscillator Λ) :=
  continuous_iff_continuousAt.mpr (fun x => (cosineOscillator_hasDerivAt Λ x).continuousAt)
 theorem cosineOscillator_norm (Λ x : ℝ) : ‖cosineOscillator Λ x‖ = 1 := by
  simp [cosineOscillator,Complex.norm_exp]
 theorem angularTransport_support (q f : ℝ → ℂ) :
    tsupport (angularTransport q f) ⊆ tsupport f :=
  tsupport_deriv_subset.trans tsupport_mul_subset_right
 theorem angular_integration_by_parts {q f : ℝ → ℂ}
    (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hqs : ∀ x ∈ tsupport f, (Real.sin x:ℂ)*q x = 1) (Λ : ℝ) :
    (∫ x : ℝ, cosineOscillator Λ x * angularTransport q f x) =
      (Complex.I*(Λ:ℂ)) * ∫ x : ℝ, cosineOscillator Λ x * f x := by
  let v : ℝ → ℂ := fun x => q x * f x
  have hv : ContDiff ℝ ∞ v := hq.mul hf
  have hvc : HasCompactSupport v := hc.mul_left
  have hE := cosineOscillator_continuous Λ
  have hv' : Continuous (angularTransport q f) := hv.continuous_deriv (by simp)
  have hi₁ : Integrable (fun x => cosineOscillator Λ x * angularTransport q f x) :=
    (hE.mul hv').integrable_of_hasCompactSupport hvc.deriv.mul_left
  have hE' : Continuous (fun x => -Complex.I*(Λ:ℂ)*(Real.sin x:ℂ)*cosineOscillator Λ x) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).mul hE
  have hi₂ : Integrable (fun x => (-Complex.I*(Λ:ℂ)*(Real.sin x:ℂ)*cosineOscillator Λ x)*v x) :=
    (hE'.mul hv.continuous).integrable_of_hasCompactSupport hvc.mul_left
  have hi₃ : Integrable (fun x => cosineOscillator Λ x * v x) :=
    (hE.mul hv.continuous).integrable_of_hasCompactSupport hvc.mul_left
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := cosineOscillator Λ) (v := v) (v' := angularTransport q f)
    (fun x _ => cosineOscillator_hasDerivAt Λ x)
    (fun x _ => (hv.differentiable (by simp)).differentiableAt.hasDerivAt) hi₁ hi₂ hi₃
  change (∫ x : ℝ, cosineOscillator Λ x * angularTransport q f x) = _ at hh
  rw [hh]
  have he : (fun x => (-Complex.I*(Λ:ℂ)*(Real.sin x:ℂ)*cosineOscillator Λ x)*v x) =
      fun x => -(Complex.I*(Λ:ℂ)) * (cosineOscillator Λ x * f x) := by
    funext x
    by_cases hx : x ∈ tsupport f
    · dsimp [v]
      calc
        _ = -(Complex.I*(Λ:ℂ)) * cosineOscillator Λ x * ((Real.sin x:ℂ)*q x) * f x := by ring
        _ = _ := by rw [hqs x hx]; ring
    · simp [v,image_eq_zero_of_notMem_tsupport hx]
  rw [he,integral_const_mul]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CircleStationaryPartition
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def stationaryCosineChart (θ : ℝ) : ℝ := 2*Real.cos (θ/2)
public noncomputable def circleStationaryResidual (θ : ℝ) : ℝ :=
  1-stationaryCutoff (stationarySineChart θ)-stationaryCutoff (stationaryCosineChart θ)
 theorem stationary_charts_sq (θ : ℝ) :
    stationarySineChart θ^2 + stationaryCosineChart θ^2 = 4 := by
  have h := Real.sin_sq_add_cos_sq (θ/2)
  unfold stationarySineChart stationaryCosineChart
  nlinarith
 theorem stationary_charts_product (θ : ℝ) :
    stationarySineChart θ * stationaryCosineChart θ = 2*Real.sin θ := by
  have h := Real.sin_two_mul (θ/2)
  rw [show 2*(θ/2)=θ by ring] at h
  unfold stationarySineChart stationaryCosineChart
  nlinarith
 theorem stationaryCutoff_one_of_abs_le {u : ℝ} (hu : |u| ≤ 1/2) : stationaryCutoff u = 1 := by
  exact stationaryCutoff.one_of_mem_closedBall (by simpa [stationaryCutoff,Real.dist_eq] using hu)
 theorem stationaryCutoff_zero_of_abs_le {u : ℝ} (hu : 1 ≤ |u|) : stationaryCutoff u = 0 := by
  exact stationaryCutoff.zero_of_le_dist (by simpa [stationaryCutoff,Real.dist_eq] using hu)
 theorem circleStationaryResidual_zero_sine {θ : ℝ} (hθ : |stationarySineChart θ| ≤ 1/2) :
    circleStationaryResidual θ = 0 := by
  have h := stationary_charts_sq θ
  have hv : 1 ≤ |stationaryCosineChart θ| := by
    nlinarith [sq_abs (stationarySineChart θ),sq_abs (stationaryCosineChart θ),
      abs_nonneg (stationarySineChart θ),abs_nonneg (stationaryCosineChart θ)]
  simp [circleStationaryResidual,stationaryCutoff_one_of_abs_le hθ,stationaryCutoff_zero_of_abs_le hv]
 theorem circleStationaryResidual_zero_cosine {θ : ℝ} (hθ : |stationaryCosineChart θ| ≤ 1/2) :
    circleStationaryResidual θ = 0 := by
  have h := stationary_charts_sq θ
  have hv : 1 ≤ |stationarySineChart θ| := by
    nlinarith [sq_abs (stationarySineChart θ),sq_abs (stationaryCosineChart θ),
      abs_nonneg (stationarySineChart θ),abs_nonneg (stationaryCosineChart θ)]
  simp [circleStationaryResidual,stationaryCutoff_one_of_abs_le hθ,stationaryCutoff_zero_of_abs_le hv]
 theorem circleStationaryResidual_support :
    tsupport circleStationaryResidual ⊆ {θ : ℝ | (1:ℝ)/8 ≤ |Real.sin θ|} := by
  apply closure_minimal
  · intro θ hθ
    have hu : 1/2 < |stationarySineChart θ| := lt_of_not_ge (fun hh => hθ (circleStationaryResidual_zero_sine hh))
    have hv : 1/2 < |stationaryCosineChart θ| := lt_of_not_ge (fun hh => hθ (circleStationaryResidual_zero_cosine hh))
    have he := congrArg abs (stationary_charts_product θ)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    dsimp
    nlinarith [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)]
  · exact isClosed_le continuous_const Real.continuous_sin.abs
 theorem circleStationaryResidual_contDiff : ContDiff ℝ ∞ circleStationaryResidual := by
  have hs : ContDiff ℝ ∞ stationarySineChart := by unfold stationarySineChart; fun_prop
  have hc : ContDiff ℝ ∞ stationaryCosineChart := by unfold stationaryCosineChart; fun_prop
  exact (contDiff_const.sub (stationaryCutoff.contDiff.comp hs)).sub (stationaryCutoff.contDiff.comp hc)
 theorem circleStationaryResidual_eventually_zero {θ : ℝ} (hθ : Real.cos (θ/2) = 0) :
    circleStationaryResidual =ᶠ[𝓝 θ] (fun _ => 0) := by
  have hc : Continuous stationaryCosineChart := by unfold stationaryCosineChart; fun_prop
  have he : stationaryCosineChart θ = 0 := by simp [stationaryCosineChart,hθ]
  have hn : ∀ᶠ x in 𝓝 θ, |stationaryCosineChart x| < 1/2 := by
    exact hc.abs.continuousAt.eventually (gt_mem_nhds (by simp [he]))
  filter_upwards [hn] with x hx
  exact circleStationaryResidual_zero_cosine hx.le
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CircleLocalIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def circlePositivePiece (Λ : ℝ) (f : ℝ → ℂ) : ℂ :=
  ∫ θ in (-Real.pi)..Real.pi, cosineOscillator Λ θ *
    (stationaryCutoff (stationarySineChart θ):ℂ)*f θ
 theorem stationarySineInverse_mem (u : ℝ) :
    stationarySineInverse u ∈ Icc (-Real.pi) Real.pi := by
  unfold stationarySineInverse
  constructor
  · linarith [Real.neg_pi_div_two_le_arcsin (u/2)]
  · linarith [Real.arcsin_le_pi_div_two (u/2)]
 theorem stationarySineInverse_mono : Monotone stationarySineInverse := by
  intro a b hab
  unfold stationarySineInverse
  have h := Real.arcsin_le_arcsin (show a/2 ≤ b/2 by linarith)
  linarith
 theorem stationaryCutoff_angle_support {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi) Real.pi)
    (hc : stationaryCutoff (stationarySineChart θ) ≠ 0) :
    θ ∈ Ioo (stationarySineInverse (-1)) (stationarySineInverse 1) := by
  have hh : stationarySineChart θ ∈ Function.support (stationaryCutoff : ℝ → ℝ) := hc
  rw [ContDiffBump.support_eq] at hh
  have hu : |stationarySineChart θ| < 1 := by simpa [stationaryCutoff,Real.dist_eq] using hh
  have ha := Real.arcsin_lt_arcsin (by norm_num : (-1:ℝ) ≤ -1/2)
    (show (-1:ℝ)/2 < stationarySineChart θ/2 by linarith [(abs_lt.mp hu).1])
    (show stationarySineChart θ/2 ≤ 1 by linarith [(abs_lt.mp hu).2])
  have hb := Real.arcsin_lt_arcsin
    (show (-1:ℝ) ≤ stationarySineChart θ/2 by linarith [(abs_lt.mp hu).1])
    (show stationarySineChart θ/2 < (1:ℝ)/2 by linarith [(abs_lt.mp hu).2]) (by norm_num)
  have he := stationarySineInverse_chart hθ
  unfold stationarySineInverse at he ⊢
  constructor <;> linarith
 theorem circlePositivePiece_localized (Λ : ℝ) (f : ℝ → ℂ) :
    circlePositivePiece Λ f = localizedCircleIntegral Λ f := by
  let F : ℝ → ℂ := fun θ => cosineOscillator Λ θ *
    (stationaryCutoff (stationarySineChart θ):ℂ)*f θ
  let P : ℝ → ℂ := (Ioc (-Real.pi) Real.pi).indicator F
  have hP : Function.support P ⊆ Ioc (stationarySineInverse (-1)) (stationarySineInverse 1) := by
    intro θ hθ
    have ht : θ ∈ Ioc (-Real.pi) Real.pi := by
      by_contra hh
      exact hθ (indicator_of_notMem hh F)
    have hc : stationaryCutoff (stationarySineChart θ) ≠ 0 := by
      intro hh
      exact hθ (by simp [P,F,ht,hh])
    have h := stationaryCutoff_angle_support ⟨ht.1.le,ht.2⟩ hc
    exact ⟨h.1,h.2.le⟩
  have he : (∫ θ : ℝ, P θ) = circlePositivePiece Λ f := by
    rw [integral_indicator measurableSet_Ioc]
    exact (intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)).symm
  rw [← he,← intervalIntegral.integral_eq_integral_of_support_subset hP]
  change (∫ θ in stationarySineInverse (-1)..stationarySineInverse 1, P θ) =
    ∫ θ in stationarySineInverse (-1)..stationarySineInverse 1, F θ
  apply intervalIntegral.integral_congr_ae
  filter_upwards with θ hθ
  have hθ' : θ ∈ Ioc (stationarySineInverse (-1)) (stationarySineInverse 1) := by
    simpa only [uIoc_of_le (stationarySineInverse_mono (by norm_num : (-1:ℝ) ≤ 1))] using hθ
  have ht : θ ∈ Ioc (-Real.pi) Real.pi :=
    ⟨(stationarySineInverse_mem (-1)).1.trans_lt hθ'.1,hθ'.2.trans (stationarySineInverse_mem 1).2⟩
  exact indicator_of_mem ht F
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.InheritedSymbolMeasurability
section
namespace OAI
namespace PlanarFalconer
open scoped Classical
open Set MeasureTheory
open scoped ContDiff Topology
 theorem spatialAnchorMask_derivative_formula (Q : DyadicSquare) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) (x : Plane) (j : ℕ) (θ : ℝ) :
    iteratedDeriv j (fun φ => spatialAnchorMask Q ρ n G d hd x (sourceUnitDirection φ)) θ =
      ∑ P ∈ occupiedAnchorPaths Q ρ n,
        if x ∈ (Q.descendant P).carrier then iteratedDeriv j (sourceTestMask (G P) d hd) θ else 0 := by
  classical
  unfold spatialAnchorMask
  simp only [circleTestMask_comp]
  rw [iteratedDeriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro P _
    by_cases hx : x ∈ (Q.descendant P).carrier <;> simp [hx]
  · intro P _
    by_cases hx : x ∈ (Q.descendant P).carrier
    · simp only [hx, ↓reduceIte]
      exact ((sourceTestMask_contDiff (G P) d hd).of_le
        (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).contDiffAt
    · simp only [hx, ↓reduceIte]
      exact contDiffAt_const
 theorem measurable_spatialAnchorMask_derivative (Q : DyadicSquare) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) (j : ℕ) :
    Measurable (fun z : Plane × UnitCircle =>
      iteratedDeriv j (fun φ => spatialAnchorMask Q ρ n G d hd z.1 (sourceUnitDirection φ)) (sourceAngle z.2)) := by
  simp only [spatialAnchorMask_derivative_formula]
  apply Finset.measurable_sum
  intro P _
  apply Measurable.ite ((Q.descendant P).measurable.preimage measurable_fst) _ measurable_const
  exact ((smooth_iteratedDeriv (sourceTestMask_contDiff (G P) d hd) j).continuous.measurable.comp
    measurable_sourceAngle).comp measurable_snd
 theorem measurable_inheritedCircleSymbol {ι : Type*} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (hh : Measurable h) :
    Measurable (fun z : Plane × UnitCircle => inheritedCircleSymbol S b k Q ρ m N lam sig J i h z.1 z.2) := by
  unfold inheritedCircleSymbol
  apply (hh.comp measurable_fst).mul
  apply Complex.measurable_ofReal.comp
  apply Finset.measurable_prod
  intro a _
  apply measurable_const.mul
  exact measurable_spatialAnchorMask_derivative Q ρ _ _ _ _ (k a)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.InheritedSymbolSupport
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
 theorem uniform_descriptorAngleMask_support {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ Q : DyadicSquare, Q.side = 1 →
    ∀ (ρ : Measure Plane) (m : ℝ → ℝ) (lam : ℝ) (i : ℕ) (b : PolicyDescriptor),
    ValidDescriptor N b → ∀ (P : CellPath), P ∈ occupiedAnchorPaths Q ρ (descriptorAnchor b) →
    ∀ x ∈ (Q.descendant P).carrier,
    tsupport (descriptorAngleMask Q ρ m N lam sig J i b x) ⊆
      sourceUnitDirection ⁻¹' descriptorGoodSet Q ρ m N lam sig J (i+1) P b := by
  obtain ⟨N₁,h₁⟩ := uniform_parallel_mask_support hsig hJ
  obtain ⟨N₂,h₂⟩ := uniform_projection_mask_support hsig hJ
  refine ⟨max N₁ N₂,?_⟩
  intro N hN Q hQ ρ m lam i b hb P hP x hx
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have he : descriptorAngleMask Q ρ m N lam sig J i b x =
      sourceTestMask (descriptorGoodSet Q ρ m N lam sig J i P b)
        (sourceAngularRadius N sig (descriptorLength b)) (sourceAngularRadius_pos _ _ _) := by
    funext θ
    exact (spatialAnchorMask_eq Q hQpos ρ _ _ _ _ hP hx _).trans (circleTestMask_comp _ _ _ _)
  rw [he]
  have hlen := (mem_dyadicPaths _ P).mp (Finset.mem_filter.mp hP).1
  cases b with
  | parallel g p => exact h₁ N ((le_max_left _ _).trans hN) Q ρ g p hb.1 P i _
  | projection p u => exact h₂ N ((le_max_right _ _).trans hN) Q hQ ρ p u hb.1 P hlen i _
 theorem uniform_inheritedMaskProduct_support {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    ∀ Q : DyadicSquare, Q.side = 1 → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (i : ℕ) (x : ι → Plane) (j : ℕ),
    ∀ a ∈ S, ValidDescriptor N (b a) → ∀ P ∈ occupiedAnchorPaths Q ρ (descriptorAnchor (b a)),
    x a ∈ (Q.descendant P).carrier →
    tsupport (iteratedDeriv j (inheritedMaskProduct S b k Q ρ m N lam sig J i x)) ⊆
      sourceUnitDirection ⁻¹' descriptorGoodSet Q ρ m N lam sig J (i+1) P (b a) := by
  obtain ⟨N₀,h₀⟩ := uniform_descriptorAngleMask_support hsig hJ
  refine ⟨N₀,?_⟩
  intro N hN ι inst S b k Q hQ ρ m lam i x j a ha hb P hP hx
  exact (inheritedMaskProduct_support S b k Q ρ m N lam sig J i x ha j).trans
    (h₀ N hN Q hQ ρ m lam i (b a) hb P hP (x a) hx)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.ActualSymbolEstimates
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
 theorem uniform_actual_symbol_derivatives {sig : ℝ} (hsig : 0 < sig) (K j : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    S.card ≤ (N+1)^3+1 → (∑ a ∈ S, k a) ≤ K →
    ∀ L : ℕ, (∀ a ∈ S, descriptorLength (b a) ≤ L) →
    ∀ Q : DyadicSquare, 0 < Q.side → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane), ‖h x‖ ≤ 1 → ∀ θ : ℝ,
    ‖iteratedDeriv j (fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x
      (sourceUnitDirection φ)) θ‖ ≤
      symbolDerivativeConstant (K+j)^(K+j) * sourceSymbolScale N sig L^j := by
  obtain ⟨N₀,h₀⟩ := uniform_inheritedMaskProduct_bound hsig K j
  refine ⟨N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hL Q hQ ρ m lam J i h x hx θ
  rw [inheritedCircleSymbol_derivative_norm S b k Q hQ]
  apply (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans
  rw [one_mul]
  exact h₀ N hN S b k hcard hK L hL Q hQ ρ m lam J i (fun _ => x) θ
 theorem actual_symbol_derivative_support {ι : Type*} (S : Finset ι)
    (b : ι → PolicyDescriptor) (k : ι → ℕ) (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (h : Plane → ℂ) (x : Plane) (j : ℕ) :
    tsupport (iteratedDeriv j (fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x
      (sourceUnitDirection φ))) ⊆
    tsupport (iteratedDeriv j (inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x))) := by
  apply closure_mono
  intro θ hθ
  contrapose! hθ
  simp only [Function.mem_support,not_not] at hθ ⊢
  apply norm_eq_zero.mp
  rw [inheritedCircleSymbol_derivative_norm S b k Q hQ]
  change iteratedDeriv j (inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x)) θ = 0 at hθ
  rw [hθ,norm_zero,mul_zero]
 theorem uniform_actual_symbol_support {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    ∀ Q : DyadicSquare, Q.side = 1 → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (i : ℕ) (h : Plane → ℂ) (x : Plane) (j : ℕ),
    ∀ a ∈ S, ValidDescriptor N (b a) → ∀ P ∈ occupiedAnchorPaths Q ρ (descriptorAnchor (b a)),
    x ∈ (Q.descendant P).carrier →
    tsupport (iteratedDeriv j (fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x
      (sourceUnitDirection φ))) ⊆
      sourceUnitDirection ⁻¹' descriptorGoodSet Q ρ m N lam sig J (i+1) P (b a) := by
  obtain ⟨N₀,h₀⟩ := uniform_inheritedMaskProduct_support hsig hJ
  refine ⟨N₀,?_⟩
  intro N hN ι inst S b k Q hQ ρ m lam i h x j a ha hb P hP hx
  exact (actual_symbol_derivative_support S b k Q (by rw [hQ]; norm_num) ρ m N lam sig J i h x j).trans
    (h₀ N hN S b k Q hQ ρ m lam i (fun _ => x) j a ha hb P hP hx)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryArcLength
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
 theorem sourceUnitDirection_periodic : Function.Periodic sourceUnitDirection (2*Real.pi) := by
  intro θ
  rw [show θ+2*Real.pi = (θ+Real.pi)+Real.pi by ring,
    sourceUnitDirection_add_pi,sourceUnitDirection_add_pi]
  apply Subtype.ext
  simp [circleAntipode]
 theorem sourceArcLength_integral_period {F : UnitCircle → ℂ}
    (hF : AEStronglyMeasurable F sourceArcLength) :
    (∫ ω, F ω ∂sourceArcLength) = ∫ θ in (-Real.pi)..Real.pi, F (sourceUnitDirection θ) := by
  have he : (∫ ω, F ω ∂sourceArcLength) = ∫ θ in (0:ℝ)..2*Real.pi, F (sourceUnitDirection θ) := by
    rw [sourceArcLength,integral_map continuous_sourceUnitDirection.measurable.aemeasurable hF]
    exact (intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi)).symm
  rw [he]
  have hp : Function.Periodic (fun θ => F (sourceUnitDirection θ)) (2*Real.pi) :=
    fun θ => congrArg F (sourceUnitDirection_periodic θ)
  have hh := hp.intervalIntegral_add_eq 0 (-Real.pi)
  have he' : -Real.pi+2*Real.pi = Real.pi := by ring
  simpa only [zero_add,he'] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CircleAngularBins
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def circleAngularBin (n j : ℕ) (dir : UnitCircle) : ℝ :=
  periodicAngularBin n j (sourceAngle dir)
 theorem circleAngularBin_comp (n j : ℕ) (θ : ℝ) :
    circleAngularBin n j (sourceUnitDirection θ) = periodicAngularBin n j θ :=
  periodic_sourceAngle (periodicAngularBin_periodic n j) θ
 theorem circleAngularBin_continuous (n j : ℕ) : Continuous (circleAngularBin n j) := by
  let A := Icc (-Real.pi) Real.pi
  let : CompactSpace A := isCompact_iff_compactSpace.mp (show IsCompact A from isCompact_Icc)
  let f : A → UnitCircle := fun θ => sourceUnitDirection θ
  have hf : Continuous f := continuous_sourceUnitDirection.comp continuous_subtype_val
  have hs : Function.Surjective f := by
    intro dir
    refine ⟨⟨sourceAngle dir, (Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩,
      sourceUnitDirection_sourceAngle dir⟩
  apply (hf.isClosedMap.isQuotientMap hf hs).continuous_iff.mpr
  have he : circleAngularBin n j ∘ f = fun θ : A => periodicAngularBin n j θ := by
    funext θ
    exact circleAngularBin_comp n j θ
  rw [he]
  exact (periodicAngularBin_contDiff n j).continuous.comp continuous_subtype_val
 theorem circleAngularBin_partition {n : ℕ} (hn : 0 < n) (dir : UnitCircle) :
    ∑ j ∈ Finset.range n, circleAngularBin n j dir = 1 :=
  periodicAngularBin_partition hn (sourceAngle dir)
 theorem circleAngularBin_bounds (n j : ℕ) (dir : UnitCircle) :
    0 ≤ circleAngularBin n j dir ∧ circleAngularBin n j dir ≤ 1 :=
  periodicAngularBin_bounds n j (sourceAngle dir)
 theorem angularBinSelection_witness (p : ℤ → Prop) (t : ℝ)
    (h : angularBinSelection p t ≠ 0) : ∃ k : ℤ, p k ∧ |t-k| ≤ 1 := by
  classical
  have he : ∃ k : ℤ, (if p k then angularBinKernel (t-k) else 0) ≠ 0 := by
    by_contra hh
    push Not at hh
    exact h (by unfold angularBinSelection; simp only [hh, tsum_zero])
  obtain ⟨k,hk⟩ := he
  by_cases hp : p k
  · simp only [hp, ↓reduceIte] at hk
    have hs := angularBinKernel_tsupport (subset_closure hk)
    exact ⟨k,hp,abs_le.mpr hs⟩
  · simp [hp] at hk
 theorem angularBin_center_residue {n : ℕ} (hn : 0 < n) (j : ℕ) (k : ℤ)
    (hk : (k % (n : ℤ)).toNat = j) :
    sourceUnitDirection (2*Real.pi/(n : ℝ)*(k : ℝ)) =
      sourceUnitDirection (2*Real.pi/(n : ℝ)*(j : ℝ)) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  have hr : k % (n : ℤ) = (j : ℤ) := by
    rw [← hk, Int.toNat_of_nonneg (Int.emod_nonneg k hn'.ne')]
  have he : (k : ℝ) = (j : ℝ)+(n : ℝ)*(k/(n : ℤ) : ℤ) := by
    exact_mod_cast (show k = (j : ℤ)+(n : ℤ)*(k/(n : ℤ)) by
      rw [← hr]; exact (Int.emod_add_mul_ediv k (n : ℤ)).symm)
  rw [he, show 2*Real.pi/(n : ℝ)*((j : ℝ)+(n : ℝ)*(k/(n : ℤ) : ℤ)) =
      2*Real.pi/(n : ℝ)*(j : ℝ)+(k/(n : ℤ) : ℤ)*(2*Real.pi) by field_simp]
  exact sourceUnitDirection_periodic.int_mul (k/(n : ℤ)) _
 theorem circleAngularBin_support_radius {n : ℕ} (hn : 0 < n) (j : ℕ) :
    Function.support (circleAngularBin n j) ⊆
      closedBall (sourceUnitDirection (2*Real.pi/(n : ℝ)*(j : ℝ))) (4*Real.pi/(n : ℝ)) := by
  intro dir hdir
  let θ := sourceAngle dir
  let t := (n : ℝ)/(2*Real.pi)*θ
  obtain ⟨k,hk,hnear⟩ := angularBinSelection_witness _ t hdir
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hπ : (0 : ℝ) < 2*Real.pi := by positivity
  have hid : θ-2*Real.pi/(n : ℝ)*(k : ℝ) = (2*Real.pi/(n : ℝ))*(t-k) := by
    dsimp [t]
    field_simp
  have hdist : dist θ (2*Real.pi/(n : ℝ)*(k : ℝ)) ≤ 2*Real.pi/(n : ℝ) := by
    rw [Real.dist_eq, hid, abs_mul, abs_of_pos (by positivity)]
    simpa using mul_le_mul_of_nonneg_left hnear (by positivity : 0 ≤ 2*Real.pi/(n : ℝ))
  change dist dir _ ≤ _
  rw [← angularBin_center_residue hn j k hk, ← sourceUnitDirection_sourceAngle dir]
  change dist (sourceDirection θ) (sourceDirection _) ≤ _
  apply (sourceDirection_dist_le θ _).trans
  calc
    _ ≤ 2*(2*Real.pi/(n : ℝ)) := mul_le_mul_of_nonneg_left hdist (by norm_num)
    _ = _ := by ring
 theorem circleAngularBin_tsupport_radius {n : ℕ} (hn : 0 < n) (j : ℕ) :
    tsupport (circleAngularBin n j) ⊆
      closedBall (sourceUnitDirection (2*Real.pi/(n : ℝ)*(j : ℝ))) (4*Real.pi/(n : ℝ)) :=
  closure_minimal (circleAngularBin_support_radius hn j) isClosed_closedBall
 theorem circleAngularBin_diameter {n : ℕ} (hn : 0 < n) (j : ℕ)
    {dir φ : UnitCircle} (hdir : dir ∈ tsupport (circleAngularBin n j))
    (hφ : φ ∈ tsupport (circleAngularBin n j)) : dist dir φ ≤ 8*Real.pi/(n : ℝ) := by
  have h1 := circleAngularBin_tsupport_radius hn j hdir
  have h2 := circleAngularBin_tsupport_radius hn j hφ
  have hd := dist_triangle dir (sourceUnitDirection (2*Real.pi/(n : ℝ)*(j : ℝ))) φ
  rw [dist_comm (sourceUnitDirection (2*Real.pi/(n : ℝ)*(j : ℝ))) φ] at hd
  exact hd.trans ((add_le_add h1 h2).trans_eq (by ring))
 theorem circleAngularBin_scale_diameter {δ : ℝ} (hδ : 0 < δ) (hcap : δ ≤ 2*Real.pi)
    (j : ℕ) {dir φ : UnitCircle}
    (hdir : dir ∈ tsupport (circleAngularBin (angularBinCount δ) j))
    (hφ : φ ∈ tsupport (circleAngularBin (angularBinCount δ) j)) : dist dir φ ≤ 4*δ := by
  have hb := (angularBinCount_bounds hδ hcap).1
  apply (circleAngularBin_diameter (angularBinCount_pos hδ) j hdir hφ).trans
  calc
    _ = 4*(2*Real.pi/(angularBinCount δ : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularDifferentialExpr
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology
public inductive AngularDifferentialExpr where
  | term (coefficient : ℂ) (order : ℕ)
  | add (p q : AngularDifferentialExpr)
  | comp (p q : AngularDifferentialExpr)
namespace AngularDifferentialExpr
public def order : AngularDifferentialExpr → ℕ
  | .term _ k => k
  | .add p q => max p.order q.order
  | .comp p q => p.order + q.order
public noncomputable def apply : AngularDifferentialExpr → (ℝ → ℂ) → (ℝ → ℂ)
  | .term c k, f => fun x => c * iteratedDeriv k f x
  | .add p q, f => fun x => p.apply f x + q.apply f x
  | .comp p q, f => p.apply (q.apply f)
public noncomputable def cost : AngularDifferentialExpr → ℝ
  | .term c _ => ‖c‖
  | .add p q => p.cost + q.cost
  | .comp p q => p.cost * q.cost
theorem cost_nonneg (p : AngularDifferentialExpr) : 0 ≤ p.cost := by
  induction p with
  | term c k => exact norm_nonneg c
  | add p q hp hq => exact add_nonneg hp hq
  | comp p q hp hq => exact mul_nonneg hp hq
theorem smooth_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
theorem apply_contDiff (p : AngularDifferentialExpr) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (p.apply f) := by
  induction p generalizing f with
  | term c k => exact contDiff_const.mul (smooth_iteratedDeriv hf k)
  | add p q hp hq => exact (hp hf).add (hq hf)
  | comp p q hp hq => exact hp (hq hf)
theorem iteratedDeriv_iterated (m k : ℕ) (f : ℝ → ℂ) :
    iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m+k) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
public def sum : List AngularDifferentialExpr → AngularDifferentialExpr
  | [] => .term 0 0
  | p :: ps => .add p (sum ps)
theorem sum_apply (ps : List AngularDifferentialExpr) (f : ℝ → ℂ) (x : ℝ) :
    (sum ps).apply f x = (ps.map (fun p => p.apply f x)).sum := by
  induction ps with
  | nil => simp [sum, apply]
  | cons p ps ih => simp [sum, apply, ih]
theorem sum_order_le (ps : List AngularDifferentialExpr) (n : ℕ)
    (h : ∀ p ∈ ps, p.order ≤ n) : (sum ps).order ≤ n := by
  induction ps with
  | nil => exact Nat.zero_le n
  | cons p ps ih =>
    exact max_le (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))
end AngularDifferentialExpr
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularDifferentialBounds
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology
namespace AngularDifferentialExpr
theorem smooth_finite {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (m : ℕ) (x : ℝ) :
    ContDiffAt ℝ m f x :=
  (hf.of_le (WithTop.coe_le_coe.mpr (show (m:ℕ∞) ≤ ⊤ from le_top))).contDiffAt
theorem derivative_bound (p : AngularDifferentialExpr) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D)
    (m : ℕ) (x : ℝ)
    (hb : ∀ k ≤ m+p.order, ‖iteratedDeriv k f x‖ ≤ C*D^k) :
    ‖iteratedDeriv m (p.apply f) x‖ ≤ p.cost * (C*D^(m+p.order)) := by
  induction p generalizing f C m with
  | term c k =>
    simp only [apply, cost, order, iteratedDeriv_const_mul_field, iteratedDeriv_iterated,
      norm_mul]
    exact mul_le_mul_of_nonneg_left (hb (m+k) le_rfl) (norm_nonneg c)
  | add p q hp hq =>
    have hpord : m+p.order ≤ m+max p.order q.order := Nat.add_le_add_left (le_max_left _ _) _
    have hqord : m+q.order ≤ m+max p.order q.order := Nat.add_le_add_left (le_max_right _ _) _
    have hp' := hp hf hC m (fun k hk => hb k (hk.trans hpord))
    have hq' := hq hf hC m (fun k hk => hb k (hk.trans hqord))
    change ‖iteratedDeriv m (fun y => p.apply f y + q.apply f y) x‖ ≤ _
    rw [iteratedDeriv_fun_add (smooth_finite (p.apply_contDiff hf) m x)
      (smooth_finite (q.apply_contDiff hf) m x)]
    apply (norm_add_le _ _).trans
    calc
      _ ≤ p.cost * (C*D^(m+max p.order q.order)) +
          q.cost * (C*D^(m+max p.order q.order)) := add_le_add
        (hp'.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hpord) hC) p.cost_nonneg))
        (hq'.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hqord) hC) q.cost_nonneg))
      _ = _ := by simp only [cost, order]; ring
  | comp p q hp hq =>
    have hCq : 0 ≤ q.cost*C*D^q.order := by
      exact mul_nonneg (mul_nonneg q.cost_nonneg hC) (pow_nonneg (zero_le_one.trans hD) _)
    have hbq : ∀ k ≤ m+p.order,
        ‖iteratedDeriv k (q.apply f) x‖ ≤ (q.cost*C*D^q.order)*D^k := by
      intro k hk
      have h := hq hf hC k (fun l hl => hb l (by
        simp only [order]; omega))
      apply h.trans_eq
      rw [pow_add]
      ring
    have h := hp (q.apply_contDiff hf) hCq m hbq
    apply h.trans_eq
    simp only [cost, order, pow_add]
    ring
theorem derivative_bound_of_order_le (p : AngularDifferentialExpr) {n : ℕ}
    (hn : p.order ≤ n) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (m : ℕ) (x : ℝ)
    (hb : ∀ k ≤ m+n, ‖iteratedDeriv k f x‖ ≤ C*D^k) :
    ‖iteratedDeriv m (p.apply f) x‖ ≤ p.cost * (C*D^(m+n)) := by
  have hm := Nat.add_le_add_left hn m
  exact (p.derivative_bound hf hC hD m x (fun k hk => hb k (hk.trans hm))).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hm) hC) p.cost_nonneg)
theorem iteratedDeriv_tsupport (k : ℕ) (f : ℝ → ℂ) :
    tsupport (iteratedDeriv k f) ⊆ tsupport f := by
  induction k with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
theorem apply_tsupport (p : AngularDifferentialExpr) (f : ℝ → ℂ) :
    tsupport (p.apply f) ⊆ tsupport f := by
  induction p generalizing f with
  | term c k => exact tsupport_mul_subset_right.trans (iteratedDeriv_tsupport k f)
  | add p q hp hq => exact (tsupport_add (p.apply f) (q.apply f)).trans (Set.union_subset (hp f) (hq f))
  | comp p q hp hq => exact (hp (q.apply f)).trans (hq f)
end AngularDifferentialExpr
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryJetOperators
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
 theorem extendedStationaryInverse_zero : extendedStationaryInverse 0 = 0 := by
  rw [extendedStationaryInverse_eq (by norm_num)]
  simp [stationarySineInverse]
 theorem stationaryWeight_zero : stationaryWeight 0 = 1 := by
  have h : stationaryCutoff (0:ℝ) = 1 := stationaryCutoff.one_of_mem_closedBall
    (by simp [stationaryCutoff])
  simp [stationaryWeight,stationarySineJacobian,h]
 theorem stationaryAmplitude_zero (f : ℝ → ℂ) : stationaryAmplitude f 0 = f 0 := by
  simp [stationaryAmplitude,stationaryWeight_zero,extendedStationaryInverse_zero]
public noncomputable def stationaryJet (n : ℕ) (f : ℝ → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k:ℂ) *
    iteratedDeriv k (fun u => (stationaryWeight u : ℂ)) 0 *
      ∑ c : OrderedFinpartition (n-k),
        ((∏ j, iteratedDeriv (c.partSize j) extendedStationaryInverse 0 : ℝ):ℂ) *
          iteratedDeriv c.length f 0
 theorem stationaryJet_order {n k : ℕ} (_hk : k ∈ Finset.range (n+1))
    (c : OrderedFinpartition (n-k)) : c.length ≤ n := by
  exact c.length_le.trans (Nat.sub_le _ _)
 theorem stationaryAmplitude_jet (n : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv n (stationaryAmplitude f) 0 = stationaryJet n f := by
  have hw : ContDiff ℝ ∞ (fun u => (stationaryWeight u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp stationaryWeight_contDiff
  have hfn : ContDiffAt ℝ n (f ∘ extendedStationaryInverse) 0 :=
    ((hf.comp extendedStationaryInverse_contDiff).of_le
      (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).contDiffAt
  have hwn : ContDiffAt ℝ n (fun u => (stationaryWeight u : ℂ)) 0 :=
    (hw.of_le (by exact_mod_cast (le_top : (n:ℕ∞) ≤ ⊤))).contDiffAt
  change iteratedDeriv n (fun u => (stationaryWeight u : ℂ) *
    (f ∘ extendedStationaryInverse) u) 0 = _
  rw [iteratedDeriv_fun_mul hwn hfn]
  unfold stationaryJet
  apply Finset.sum_congr rfl
  intro k hk
  rw [iteratedDeriv_scomp_eq_sum_orderedFinpartition hf.contDiffAt
    extendedStationaryInverse_contDiff.contDiffAt
      (WithTop.coe_le_coe.mpr (show ((n-k:ℕ):ℕ∞) ≤ ⊤ from le_top))]
  simp only [extendedStationaryInverse_zero,Complex.real_smul]
 theorem stationaryJet_zero {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    stationaryJet 0 f = f 0 := by
  rw [← stationaryAmplitude_jet 0 hf,iteratedDeriv_zero,stationaryAmplitude_zero]
public noncomputable def directStationaryOperator (j : ℕ) (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  ((Real.sqrt (2*Real.pi):ℂ) * Complex.exp (-(Real.pi:ℂ)/4*Complex.I)) *
    (((j.factorial:ℝ)⁻¹:ℝ):ℂ) * (-Complex.I/2)^j *
      stationaryJet (2*j) (fun u => f (u+θ))
 theorem directStationaryOperator_zero {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (θ : ℝ) :
    directStationaryOperator 0 f θ =
      ((Real.sqrt (2*Real.pi):ℂ) * Complex.exp (-(Real.pi:ℂ)/4*Complex.I)) * f θ := by
  unfold directStationaryOperator
  have ht : ContDiff ℝ ∞ (fun u => f (u+θ)) := hf.comp (contDiff_id.add contDiff_const)
  simp only [mul_zero]
  rw [stationaryJet_zero ht]
  simp
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryDifferentialExpr
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
public noncomputable def angularFiniteSum {α : Type*} (s : Finset α)
    (p : α → AngularDifferentialExpr) : AngularDifferentialExpr :=
  AngularDifferentialExpr.sum (s.toList.map p)
theorem angularFiniteSum_apply {α : Type*} (s : Finset α)
    (p : α → AngularDifferentialExpr) (f : ℝ → ℂ) (x : ℝ) :
    (angularFiniteSum s p).apply f x = ∑ a ∈ s, (p a).apply f x := by
  simp [angularFiniteSum, AngularDifferentialExpr.sum_apply, List.map_map,
    Finset.sum_map_toList, Function.comp_def]
theorem angularFiniteSum_order {α : Type*} (s : Finset α)
    (p : α → AngularDifferentialExpr) (n : ℕ) (h : ∀ a ∈ s, (p a).order ≤ n) :
    (angularFiniteSum s p).order ≤ n := by
  apply AngularDifferentialExpr.sum_order_le
  intro q hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  exact h a (Finset.mem_toList.mp ha)
public noncomputable def stationaryLeadingConstant : ℂ :=
  (Real.sqrt (2*Real.pi):ℂ) * Complex.exp (-(Real.pi:ℂ)/4*Complex.I)
theorem stationaryLeadingConstant_ne_zero : stationaryLeadingConstant ≠ 0 := by
  apply mul_ne_zero
  · exact_mod_cast (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'
  · exact Complex.exp_ne_zero _
public noncomputable def stationaryJetExpr (n : ℕ) : AngularDifferentialExpr :=
  angularFiniteSum (Finset.range (n+1)) (fun k =>
    angularFiniteSum Finset.univ (fun c : OrderedFinpartition (n-k) =>
      .term ((n.choose k:ℂ) * iteratedDeriv k (fun u => (stationaryWeight u:ℂ)) 0 *
        ((∏ j, iteratedDeriv (c.partSize j) extendedStationaryInverse 0:ℝ):ℂ)) c.length))
theorem stationaryJetExpr_order (n : ℕ) : (stationaryJetExpr n).order ≤ n := by
  apply angularFiniteSum_order
  intro k hk
  apply angularFiniteSum_order
  intro c _
  exact stationaryJet_order hk c
theorem stationaryJetExpr_apply (n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    (stationaryJetExpr n).apply f x = stationaryJet n (fun u => f (u+x)) := by
  simp only [stationaryJetExpr, angularFiniteSum_apply, AngularDifferentialExpr.apply,
    stationaryJet, iteratedDeriv_comp_add_const, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring
public noncomputable def directStationaryExpr (j : ℕ) : AngularDifferentialExpr :=
  .comp (.term (stationaryLeadingConstant * (((j.factorial:ℝ)⁻¹:ℝ):ℂ) *
    (-Complex.I/2)^j) 0) (stationaryJetExpr (2*j))
theorem directStationaryExpr_order (j : ℕ) : (directStationaryExpr j).order ≤ 2*j := by
  simpa [directStationaryExpr, AngularDifferentialExpr.order] using stationaryJetExpr_order (2*j)
theorem directStationaryExpr_apply (j : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    (directStationaryExpr j).apply f x = directStationaryOperator j f x := by
  simp [directStationaryExpr, AngularDifferentialExpr.apply, stationaryJetExpr_apply,
    directStationaryOperator, stationaryLeadingConstant]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.InverseStationaryOperators
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
public noncomputable def inverseStationaryExpr : ℕ → AngularDifferentialExpr
  | 0 => .term stationaryLeadingConstant⁻¹ 0
  | n+1 => .comp (.term (-stationaryLeadingConstant⁻¹) 0)
      (angularFiniteSum (Finset.range (n+1)) (fun k =>
        .comp (directStationaryExpr (k+1)) (inverseStationaryExpr (n-k))))
termination_by n => n
decreasing_by omega
public noncomputable def inverseStationaryOperator (j : ℕ) (f : ℝ → ℂ) : ℝ → ℂ :=
  (inverseStationaryExpr j).apply f
theorem inverseStationaryExpr_order (n : ℕ) : (inverseStationaryExpr n).order ≤ 2*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [inverseStationaryExpr, AngularDifferentialExpr.order]
    | succ n =>
      simp only [inverseStationaryExpr, AngularDifferentialExpr.order, zero_add]
      apply angularFiniteSum_order
      intro k hk
      have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
      have hi := ih (n-k) (by omega)
      have hd := directStationaryExpr_order (k+1)
      change (directStationaryExpr (k+1)).order + (inverseStationaryExpr (n-k)).order ≤ _
      omega
theorem inverseStationaryOperator_contDiff (n : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (inverseStationaryOperator n f) :=
  (inverseStationaryExpr n).apply_contDiff hf
theorem inverseStationaryOperator_zero (f : ℝ → ℂ) (x : ℝ) :
    inverseStationaryOperator 0 f x = stationaryLeadingConstant⁻¹ * f x := by
  simp [inverseStationaryOperator, inverseStationaryExpr, AngularDifferentialExpr.apply]
theorem inverseStationaryOperator_succ (n : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    inverseStationaryOperator (n+1) f x = -stationaryLeadingConstant⁻¹ *
      ∑ k ∈ Finset.range (n+1),
        directStationaryOperator (k+1) (inverseStationaryOperator (n-k) f) x := by
  simp only [inverseStationaryOperator, inverseStationaryExpr, AngularDifferentialExpr.apply,
    iteratedDeriv_zero, angularFiniteSum_apply, directStationaryExpr_apply]
theorem inverseStationaryOperator_derivative_bound (n m : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) (x : ℝ)
    (hb : ∀ k ≤ m+2*n, ‖iteratedDeriv k f x‖ ≤ C*D^k) :
    ‖iteratedDeriv m (inverseStationaryOperator n f) x‖ ≤
      (inverseStationaryExpr n).cost * (C*D^(m+2*n)) :=
  (inverseStationaryExpr n).derivative_bound_of_order_le
    (inverseStationaryExpr_order n) hf hC hD m x hb
theorem inverseStationaryOperator_cancellation_zero {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    directStationaryOperator 0 (inverseStationaryOperator 0 f) x = f x := by
  rw [directStationaryOperator_zero (inverseStationaryOperator_contDiff 0 hf),
    inverseStationaryOperator_zero]
  change stationaryLeadingConstant * (stationaryLeadingConstant⁻¹ * f x) = f x
  rw [← mul_assoc, mul_inv_cancel₀ stationaryLeadingConstant_ne_zero, one_mul]
theorem inverseStationaryOperator_cancellation_succ (n : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    directStationaryOperator 0 (inverseStationaryOperator (n+1) f) x +
      (∑ k ∈ Finset.range (n+1),
        directStationaryOperator (k+1) (inverseStationaryOperator (n-k) f) x) = 0 := by
  rw [directStationaryOperator_zero (inverseStationaryOperator_contDiff (n+1) hf),
    inverseStationaryOperator_succ]
  change stationaryLeadingConstant * (-stationaryLeadingConstant⁻¹ * _) + _ = 0
  rw [← mul_assoc, mul_neg, mul_inv_cancel₀ stationaryLeadingConstant_ne_zero]
  ring
theorem inverseStationaryOperator_cancellation (n : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (∑ h ∈ Finset.range (n+1),
      directStationaryOperator h (inverseStationaryOperator (n-h) f) x) =
        if n = 0 then f x else 0 := by
  cases n with
  | zero => simpa using inverseStationaryOperator_cancellation_zero hf x
  | succ n =>
    rw [Finset.sum_range_succ']
    simpa [Nat.succ_sub_succ_eq_sub, add_comm] using
      inverseStationaryOperator_cancellation_succ n hf x
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.InverseStationaryCancellation
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.InverseStationaryTriangle
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
theorem inverseStationaryOperator_cancellation_reverse (n : ℕ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (∑ j ∈ Finset.range (n+1),
      directStationaryOperator (n-j) (inverseStationaryOperator j f) x) =
        if n = 0 then f x else 0 := by
  rw [← inverseStationaryOperator_cancellation n hf x,
    ← Finset.sum_range_reflect (fun h =>
      directStationaryOperator h (inverseStationaryOperator (n-h) f) x) (n+1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
  simp [Nat.sub_sub_self hj']
theorem inverseStationaryOperator_triangle_reverse (n : ℕ) (z : ℂ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (∑ j ∈ Finset.range (n+1), ∑ h ∈ Finset.range (n+1-j),
      z^(j+h) * directStationaryOperator h (inverseStationaryOperator j f) x) = f x := by
  rw [← Finset.sum_range_diag_flip]
  have he : ∀ k ∈ Finset.range (n+1),
      (∑ j ∈ Finset.range (k+1),
        z^(j+(k-j)) * directStationaryOperator (k-j) (inverseStationaryOperator j f) x) =
          z^k * (if k = 0 then f x else 0) := by
    intro k hk
    rw [← inverseStationaryOperator_cancellation_reverse k hf x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ k := by have := Finset.mem_range.mp hj; omega
    rw [Nat.add_sub_of_le hj']
  rw [Finset.sum_congr rfl he]
  simp
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularTransportBounds
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
public noncomputable def angularTransportIterate (q : ℝ → ℂ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, f => f
  | n+1, f => deriv (fun x => q x * angularTransportIterate q n f x)
 theorem angularTransportIterate_contDiff {q f : ℝ → ℂ}
    (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (angularTransportIterate q n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact (contDiff_infty_iff_deriv.mp (hq.mul ih)).2
 theorem angularTransportIterate_support (q f : ℝ → ℂ) (n : ℕ) :
    tsupport (angularTransportIterate q n f) ⊆ tsupport f := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact tsupport_deriv_subset.trans (tsupport_mul_subset_right.trans ih)
public noncomputable def angularTransportCost (q : ℝ → ℂ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 1
  | n+1, m, x => ∑ k ∈ Finset.range (m+2),
      ((m+1).choose k:ℝ) * ‖iteratedDeriv k q x‖ * angularTransportCost q n (m+1-k) x
 theorem angularTransportCost_nonneg (q : ℝ → ℂ) (n m : ℕ) (x : ℝ) :
    0 ≤ angularTransportCost q n m x := by
  induction n generalizing m with
  | zero => exact zero_le_one
  | succ n ih =>
    apply Finset.sum_nonneg
    intro k _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (ih _)
 theorem angularTransportCost_continuous {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (n m : ℕ) :
    Continuous (angularTransportCost q n m) := by
  induction n generalizing m with
  | zero => exact continuous_const
  | succ n ih =>
    apply continuous_finsetSum
    intro k _
    exact (continuous_const.mul (hq.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr (show (k:ℕ∞) ≤ ⊤ from le_top))).norm).mul (ih _)
 theorem angularTransportIterate_derivative_bound {q f : ℝ → ℂ}
    (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) {C D : ℝ}
    (hC : 0 ≤ C) (hD : 1 ≤ D) (n m : ℕ) (x : ℝ)
    (hb : ∀ k ≤ n+m, ‖iteratedDeriv k f x‖ ≤ C*D^k) :
    ‖iteratedDeriv m (angularTransportIterate q n f) x‖ ≤
      angularTransportCost q n m x * (C*D^(n+m)) := by
  induction n generalizing m with
  | zero => simpa [angularTransportIterate,angularTransportCost] using hb m (by omega)
  | succ n ih =>
    have hqn : ContDiffAt ℝ (m+1:ℕ) q x :=
      (hq.of_le (WithTop.coe_le_coe.mpr (show ((m+1:ℕ):ℕ∞) ≤ ⊤ from le_top))).contDiffAt
    have hin : ContDiffAt ℝ (m+1:ℕ) (angularTransportIterate q n f) x :=
      ((angularTransportIterate_contDiff hq hf n).of_le (WithTop.coe_le_coe.mpr (show ((m+1:ℕ):ℕ∞) ≤ ⊤ from le_top))).contDiffAt
    change ‖iteratedDeriv m (deriv (fun y => q y * angularTransportIterate q n f y)) x‖ ≤ _
    rw [← iteratedDeriv_succ',iteratedDeriv_fun_mul hqn hin]
    change ‖_‖ ≤ (∑ k ∈ Finset.range (m+2), _) * _
    rw [Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k hk
    simp only [norm_mul,Complex.norm_natCast]
    have hl : n+(m+1-k) ≤ n+1+m := by omega
    have hh := ih (m+1-k) (fun j hj => hb j (hj.trans hl))
    have hp : C*D^(n+(m+1-k)) ≤ C*D^(n+1+m) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hl) hC
    calc
      _ ≤ ((m+1).choose k:ℝ) * ‖iteratedDeriv k q x‖ *
          (angularTransportCost q n (m+1-k) x * (C*D^(n+1+m))) := by
        gcongr
        exact hh.trans (mul_le_mul_of_nonneg_left hp (angularTransportCost_nonneg _ _ _ _))
      _ = _ := by ring
 theorem angularTransportIterate_uniform_bound {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q)
    {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
      ∀ {C D : ℝ}, 0 ≤ C → 1 ≤ D →
      (∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
      ∀ x ∈ K, ‖angularTransportIterate q n f x‖ ≤ A*C*D^n := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (angularTransportCost_continuous hq n 0).continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro f hf C D hC hD hb x hx
  have hh := angularTransportIterate_derivative_bound hq hf hC hD n 0 x (by simpa using fun k hk => hb k hk x)
  simp only [iteratedDeriv_zero,Nat.add_zero] at hh
  have hA : angularTransportCost q n 0 x ≤ max 0 B :=
    (le_abs_self _).trans ((hB x hx).trans (le_max_right _ _))
  apply hh.trans
  calc
    _ ≤ max 0 B * (C*D^n) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = _ := by ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SmoothInverseSine
section
namespace OAI
namespace PlanarFalconer
open Set Metric
open scoped ContDiff Topology
public noncomputable def sineZeroCutoff (η : ℝ) (hη : 0 < η) : ContDiffBump (0:ℝ) :=
  ⟨η/2,η,half_pos hη,half_lt_self hη⟩
public noncomputable def smoothInverseSine (η : ℝ) (hη : 0 < η) (θ : ℝ) : ℝ :=
  (1-sineZeroCutoff η hη (Real.sin θ))*(Real.sin θ)⁻¹
 theorem smoothInverseSine_contDiff (η : ℝ) (hη : 0 < η) :
    ContDiff ℝ ∞ (smoothInverseSine η hη) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : Real.sin x = 0
  · have hb : (sineZeroCutoff η hη : ℝ → ℝ) =ᶠ[𝓝 (Real.sin x)] (fun _ => 1) := by
      rw [hx]
      exact (sineZeroCutoff η hη).eventuallyEq_one
    have he : smoothInverseSine η hη =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hb.comp_tendsto Real.continuous_sin.continuousAt] with y hy
      simp only [Function.comp_apply] at hy
      simp [smoothInverseSine,hy]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hb : ContDiffAt ℝ ∞ (fun y => sineZeroCutoff η hη (Real.sin y)) x :=
      (sineZeroCutoff η hη).contDiffAt.comp x Real.contDiff_sin.contDiffAt
    exact (contDiffAt_const.sub hb).mul (Real.contDiff_sin.contDiffAt.inv hx)
 theorem smoothInverseSine_eq {η : ℝ} (hη : 0 < η) {θ : ℝ}
    (hθ : η ≤ |Real.sin θ|) : (Real.sin θ)*smoothInverseSine η hη θ = 1 := by
  have hb : sineZeroCutoff η hη (Real.sin θ) = 0 :=
    (sineZeroCutoff η hη).zero_of_le_dist (by simpa [sineZeroCutoff,Real.dist_eq] using hθ)
  have hs : Real.sin θ ≠ 0 := by intro he; simp [he] at hθ; linarith
  simp [smoothInverseSine,hb,hs]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularNonstationary
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff SchwartzMap
 theorem angularTransportIterate_integral {q f : ℝ → ℂ}
    (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hqs : ∀ x ∈ tsupport f, (Real.sin x:ℂ)*q x = 1) (Λ : ℝ) (n : ℕ) :
    (∫ x : ℝ, cosineOscillator Λ x * angularTransportIterate q n f x) =
      (Complex.I*(Λ:ℂ))^n * ∫ x : ℝ, cosineOscillator Λ x * f x := by
  induction n with
  | zero => simp [angularTransportIterate]
  | succ n ih =>
    have hi := angularTransportIterate_contDiff hq hf n
    have hc' : HasCompactSupport (angularTransportIterate q n f) :=
      hc.mono' (fun x hx => angularTransportIterate_support q f n (subset_closure hx))
    have hh := angular_integration_by_parts hq hi hc'
      (fun x hx => hqs x (angularTransportIterate_support q f n hx)) Λ
    change (∫ x : ℝ, cosineOscillator Λ x * angularTransport q (angularTransportIterate q n f) x) = _
    rw [hh,ih,pow_succ]
    ring
 theorem angular_nonstationary_uniform {η a b : ℝ} (hη : 0 < η) (hab : a ≤ b) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
    tsupport f ⊆ Icc a b → (∀ x ∈ tsupport f, η ≤ |Real.sin x|) →
    ∀ {C D Λ : ℝ}, 0 ≤ C → 1 ≤ D → 0 < Λ →
    (∀ k ≤ n, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖∫ x : ℝ, cosineOscillator Λ x * f x‖ ≤ A*C*D^n/Λ^n := by
  let q : ℝ → ℂ := fun x => (smoothInverseSine η hη x : ℂ)
  have hq : ContDiff ℝ ∞ q := Complex.ofRealCLM.contDiff.comp (smoothInverseSine_contDiff η hη)
  obtain ⟨A,hA,hbound⟩ := angularTransportIterate_uniform_bound hq (K := Icc a b) isCompact_Icc n
  refine ⟨A*(b-a),mul_nonneg hA (sub_nonneg.mpr hab),?_⟩
  intro f hf hs haway C D Λ hC hD hΛ hb
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  have hqs : ∀ x ∈ tsupport f, (Real.sin x:ℂ)*q x = 1 := by
    intro x hx
    change (Real.sin x:ℂ)*(smoothInverseSine η hη x:ℂ) = 1
    exact_mod_cast smoothInverseSine_eq hη (haway x hx)
  have hit := angularTransportIterate_contDiff hq hf n
  have hist : tsupport (angularTransportIterate q n f) ⊆ Icc a b :=
    (angularTransportIterate_support q f n).trans hs
  have hib : ∀ x, ‖angularTransportIterate q n f x‖ ≤ A*C*D^n := by
    intro x
    by_cases hx : x ∈ Icc a b
    · exact hbound hf hC hD hb x hx
    · rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hist hh)),norm_zero]
      positivity
  obtain ⟨φ,hφ⟩ := compact_smooth_to_schwartz hist hit
  have hsφ : tsupport (φ : ℝ → ℂ) ⊆ Icc a b := by simpa [hφ] using hist
  have hbφ : ∀ x, ‖iteratedDeriv 0 (φ : ℝ → ℂ) x‖ ≤ A*C*D^n := by simpa [hφ] using hib
  have hL := compact_derivative_integral_bound φ hab hsφ 0 hbφ
  simp only [iteratedDeriv_zero] at hL
  have hφ' : ∀ x, φ x = angularTransportIterate q n f x := congrFun hφ
  simp only [hφ'] at hL
  have hi : ‖∫ x : ℝ, cosineOscillator Λ x * angularTransportIterate q n f x‖ ≤
      (A*C*D^n)*(b-a) := by
    apply (norm_integral_le_integral_norm _).trans
    simpa only [norm_mul,cosineOscillator_norm,one_mul] using hL
  rw [angularTransportIterate_integral hq hf hc hqs Λ n,norm_mul,norm_pow,norm_mul,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΛ] at hi
  apply (le_div_iff₀ (pow_pos hΛ n)).mpr
  calc
    _ = Λ^n * ‖∫ x : ℝ, cosineOscillator Λ x * f x‖ := by ring
    _ ≤ (A*C*D^n)*(b-a) := hi
    _ = _ := by ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualStationaryAmplitude
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem sourceSymbolScale_one_le (N : ℕ) {sig : ℝ} (hsig : 0 ≤ sig) (L : ℕ) :
    1 ≤ sourceSymbolScale N sig L := by
  apply one_le_mul_of_one_le_of_one_le
  · exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) hsig
  · exact le_max_left _ _
 theorem uniform_actual_stationary_amplitude {sig : ℝ} (hsig : 0 < sig) (K n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    S.card ≤ (N+1)^3+1 → (∑ a ∈ S, k a) ≤ K →
    ∀ L : ℕ, (∀ a ∈ S, descriptorLength (b a) ≤ L) →
    ∀ Q : DyadicSquare, 0 < Q.side → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane), ‖h x‖ ≤ 1 → ∀ u : ℝ,
    ‖iteratedDeriv n (stationaryAmplitude (fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x
      (sourceUnitDirection φ))) u‖ ≤ A * sourceSymbolScale N sig L^n := by
  choose N₀ h₀ using fun j => uniform_actual_symbol_derivatives hsig K j
  let C : ℝ := ∑ j ∈ Finset.range (n+1), symbolDerivativeConstant (K+j)^(K+j)
  have hCj (j : ℕ) : 0 ≤ symbolDerivativeConstant (K+j)^(K+j) :=
    pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hCj j)
  obtain ⟨A,hA,hbound⟩ := stationaryAmplitude_uniform_derivatives n
  refine ⟨A*C,mul_nonneg hA hC, (Finset.range (n+1)).sup N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hL Q hQ ρ m lam J i h x hx u
  apply hbound _ (inheritedCircleSymbol_contDiff S b k Q hQ ρ m N lam sig J i h x)
    C (sourceSymbolScale N sig L) hC (sourceSymbolScale_one_le N hsig.le L) _ u
  intro j hj θ
  have hjmem : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hNj : N₀ j ≤ N := (Finset.le_sup hjmem).trans hN
  apply (h₀ j N hNj S b k hcard hK L hL Q hQ ρ m lam J i h x hx θ).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sourceSymbolScale_pos _ _ _).le _)
  exact Finset.single_le_sum (fun l _ => hCj l) hjmem
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryRemainderScale
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
 theorem stationary_remainder_factor (n : ℕ) (Λ A C D : ℝ) :
    ((Real.pi^2/(Λ/2))^(n+1)/(n.factorial:ℝ))*(A*C*D^(2*(n+1)+2)) =
      (((2*Real.pi^2)^(n+1)/(n.factorial:ℝ))*A)*C*D^2*(D^2/Λ)^(n+1) := by
  have he : Real.pi^2/(Λ/2) = (2*Real.pi^2)/Λ := by ring
  rw [he,div_pow,div_pow,pow_add D (2*(n+1)) 2,pow_mul D 2 (n+1)]
  ring
 theorem localized_stationary_ratio_remainder (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f →
    ∀ {Λ C D : ℝ}, 0 < Λ → 0 ≤ C → 1 ≤ D →
    (∀ k ≤ 2*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖localizedCircleIntegral Λ f - Complex.exp (Complex.I*(Λ:ℂ)) *
      (fresnelCoefficient (Λ/2) * stationaryDerivativeExpansion f n Λ)‖ ≤
    (Real.pi/(Λ/2))^(1/2:ℝ) * (A*C*D^2*(D^2/Λ)^(n+1)) := by
  obtain ⟨A,hA,hh⟩ := localized_stationary_uniform_remainder n
  refine ⟨((2*Real.pi^2)^(n+1)/(n.factorial:ℝ))*A,by positivity,?_⟩
  intro f hf Λ C D hΛ hC hD hb
  have h := hh hf hΛ hC hD hb
  rw [mul_assoc,stationary_remainder_factor] at h
  exact h
 theorem stationary_slack_power {R D Λ c sig : ℝ} (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hΛ : 0 < Λ) (hupper : D ≤ R^(1+sig))
    (hratio : D^2/Λ ≤ R^(-c*sig)) (J : ℕ) :
    D^2*(D^2/Λ)^J ≤ R^(2+2*sig-c*sig*(J:ℝ)) := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  calc
    _ ≤ (R^(1+sig))^2*(R^(-c*sig))^J :=
      mul_le_mul (pow_le_pow_left₀ hD hupper 2)
        (pow_le_pow_left₀ (by positivity) hratio J) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hRp.le,← Real.rpow_mul_natCast hRp.le,← Real.rpow_add hRp]
      congr 1
      push_cast
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryPowerRate
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
 theorem sourceSymbolScale_upper (N : ℕ) {sig : ℝ} (hsig : 0 ≤ sig) {L : ℕ} (hL : L ≤ N) :
    sourceSymbolScale N sig L ≤ ((2:ℝ)^N)^(1+sig) := by
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hRpos : 0 < (2:ℝ)^N := by positivity
  have hm : max 1 ((2:ℝ)^L*((2:ℝ)^N)^(-50*sig)) ≤ (2:ℝ)^N := by
    apply max_le hR
    calc
      _ ≤ (2:ℝ)^N * 1 :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hL)
          (Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)) (by positivity) (by positivity)
      _ = _ := mul_one _
  calc
    _ ≤ ((2:ℝ)^N)^sig * (2:ℝ)^N := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by
      conv_lhs => arg 2; rw [← Real.rpow_one ((2:ℝ)^N)]
      rw [← Real.rpow_add hRpos]
      congr 1
      ring
 theorem localized_stationary_power_rate {c sig T : ℝ} (hc : 0 < c) (hsig : 0 < sig) :
    ∃ n : ℕ, ∀ C : ℝ, 0 ≤ C → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → ∀ {D Λ : ℝ}, 1 ≤ D → 0 < Λ →
    D ≤ ((2:ℝ)^N)^(1+sig) → D^2/Λ ≤ ((2:ℝ)^N)^(-c*sig) →
    (∀ k ≤ 2*(n+1)+2, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖localizedCircleIntegral Λ f - Complex.exp (Complex.I*(Λ:ℂ)) *
      (fresnelCoefficient (Λ/2) * stationaryDerivativeExpansion f n Λ)‖ ≤
    (Real.pi/(Λ/2))^(1/2:ℝ) * ((2:ℝ)^N)^(-T) := by
  have hcs : 0 < c*sig := mul_pos hc hsig
  obtain ⟨n,hn⟩ := exists_nat_gt ((T+3+2*sig)/(c*sig))
  have hn' : T+3+2*sig < (n:ℝ)*(c*sig) := (div_lt_iff₀ hcs).mp hn
  have hexp : 2+2*sig-c*sig*((n+1:ℕ):ℝ) ≤ -T-1 := by
    push_cast
    nlinarith
  obtain ⟨A,hA,hbound⟩ := localized_stationary_ratio_remainder n
  refine ⟨n,?_⟩
  intro C hC
  obtain ⟨N₀,hN₀⟩ := fixed_constant_absorbed (by norm_num : (0:ℝ) < 1) (A*C)
  refine ⟨N₀,?_⟩
  intro N hN f hf D Λ hD hΛ hupper hratio hb
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hRp : 0 < (2:ℝ)^N := by positivity
  have hs := stationary_slack_power hR (zero_le_one.trans hD) hΛ hupper hratio (n+1)
  have hpow : D^2*(D^2/Λ)^(n+1) ≤ ((2:ℝ)^N)^(-T-1) :=
    hs.trans (Real.rpow_le_rpow_of_exponent_le hR hexp)
  have hAC : A*C ≤ (2:ℝ)^N := by simpa using hN₀ N hN
  apply (hbound hf hΛ hC hD hb).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = (A*C)*(D^2*(D^2/Λ)^(n+1)) := by ring
    _ ≤ (2:ℝ)^N * ((2:ℝ)^N)^(-T-1) :=
      mul_le_mul hAC hpow (by positivity) hRp.le
    _ = _ := by
      conv_lhs => arg 1; rw [← Real.rpow_one ((2:ℝ)^N)]
      rw [← Real.rpow_add hRp]
      congr 1
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularNonstationaryPower
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
 theorem angular_even_decay_factor (D Λ : ℝ) (J : ℕ) :
    D^(2*J)/Λ^(2*J) = (D^2/Λ)^J * (Λ^J)⁻¹ := by
  have hΛ : Λ^(2*J) = (Λ^J)^2 := by rw [← pow_mul]; congr 1; omega
  rw [pow_mul D 2 J,hΛ,div_pow]
  ring
 theorem angular_even_decay_half {Λ : ℝ} (hΛ : 1 ≤ Λ) {J : ℕ} (hJ : 1 ≤ J) :
    (Λ^J)⁻¹ ≤ Λ^(-1/2:ℝ) := by
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  rw [← Real.rpow_natCast,← Real.rpow_neg hΛp.le]
  apply Real.rpow_le_rpow_of_exponent_le hΛ
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  linarith
 theorem angular_nonstationary_power_rate {η a b c sig T : ℝ}
    (hη : 0 < η) (hab : a ≤ b) (hc : 0 < c) (hsig : 0 < sig) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ C : ℝ, 0 ≤ C → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → tsupport f ⊆ Icc a b →
    (∀ x ∈ tsupport f, η ≤ |Real.sin x|) → ∀ {D Λ : ℝ}, 1 ≤ D →
    ((2:ℝ)^N)^(c*sig) ≤ Λ → D^2/Λ ≤ ((2:ℝ)^N)^(-c*sig) →
    (∀ k ≤ 2*J, ∀ x, ‖iteratedDeriv k f x‖ ≤ C*D^k) →
    ‖∫ x : ℝ, cosineOscillator Λ x * f x‖ ≤ Λ^(-1/2:ℝ) * ((2:ℝ)^N)^(-T) := by
  have hcs : 0 < c*sig := mul_pos hc hsig
  obtain ⟨j,hj⟩ := exists_nat_gt ((T+1)/(c*sig))
  have hj' : T+1 < (j:ℝ)*(c*sig) := (div_lt_iff₀ hcs).mp hj
  have hexp : -c*sig*((j+1:ℕ):ℝ) ≤ -T-1 := by push_cast; nlinarith
  obtain ⟨A,hA,hbound⟩ := angular_nonstationary_uniform hη hab (2*(j+1))
  refine ⟨j+1,by omega,?_⟩
  intro C hC
  obtain ⟨N₀,hN₀⟩ := fixed_constant_absorbed (by norm_num : (0:ℝ)<1) (A*C)
  refine ⟨N₀,?_⟩
  intro N hN f hf hs haway D Λ hD hlower hratio hb
  have hR : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  have hRp : 0 < (2:ℝ)^N := by positivity
  have hΛ : 1 ≤ Λ := (Real.one_le_rpow hR hcs.le).trans hlower
  have hΛp : 0 < Λ := zero_lt_one.trans_le hΛ
  have hpow : (D^2/Λ)^(j+1) ≤ ((2:ℝ)^N)^(-T-1) := by
    calc
      _ ≤ (((2:ℝ)^N)^(-c*sig))^(j+1) := pow_le_pow_left₀ (by positivity) hratio _
      _ = ((2:ℝ)^N)^(-c*sig*((j+1:ℕ):ℝ)) := (Real.rpow_mul_natCast hRp.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR hexp
  have hAC : A*C ≤ (2:ℝ)^N := by simpa using hN₀ N hN
  apply (hbound hf hs haway hC hD hΛp hb).trans
  calc
    _ = (A*C)*((D^2/Λ)^(j+1)*(Λ^(j+1))⁻¹) := by
      rw [← angular_even_decay_factor]
      ring
    _ ≤ (2:ℝ)^N * (((2:ℝ)^N)^(-T-1)*Λ^(-1/2:ℝ)) := by
      apply mul_le_mul hAC
        (mul_le_mul hpow (angular_even_decay_half hΛ (by omega)) (by positivity) (by positivity))
        (by positivity) hRp.le
    _ = _ := by
      rw [← mul_assoc]
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one ((2:ℝ)^N)]
      rw [← Real.rpow_add hRp]
      have he : (1:ℝ)+(-T-1) = -T := by ring
      rw [he,mul_comm]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CircleDirectCoefficients
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff
 theorem fresnelCoefficient_half {Λ : ℝ} (hΛ : 0 < Λ) :
    fresnelCoefficient (Λ/2) = ((Λ^(-1/2:ℝ):ℝ):ℂ) *
      ((Real.sqrt (2*Real.pi):ℂ)*Complex.exp (-(Real.pi:ℂ)/4*Complex.I)) := by
  have he : Real.pi/(Λ/2) = (2*Real.pi)/Λ := by ring
  have hp : (Real.pi/(Λ/2))^(1/2:ℝ) = Λ^(-1/2:ℝ)*Real.sqrt (2*Real.pi) := by
    rw [he,Real.div_rpow (by positivity) hΛ.le,Real.sqrt_eq_rpow]
    rw [show (-1/2:ℝ) = -(1/2:ℝ) by ring,Real.rpow_neg hΛ.le]
    ring
  simp only [fresnelCoefficient,hp,Complex.ofReal_mul]
  ring
 theorem quadratic_coefficient_normalization (k : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) (d : ℂ) :
    ((((k.factorial:ℝ)⁻¹*(Real.pi^2/(Λ/2))^k):ℝ):ℂ)*Complex.I^k *
      (((-2*(Real.pi:ℂ)*Complex.I)^(2*k))⁻¹*d) =
    ((Λ⁻¹:ℝ):ℂ)^k * (((k.factorial:ℝ)⁻¹:ℝ):ℂ) * (-Complex.I/2)^k*d := by
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hΛ' : (Λ:ℂ) ≠ 0 := by exact_mod_cast hΛ.ne'
  have he : (((Real.pi^2/(Λ/2):ℝ):ℂ)*Complex.I*((-2*(Real.pi:ℂ)*Complex.I)^2)⁻¹) =
      ((Λ⁻¹:ℝ):ℂ)*(-Complex.I/2) := by
    push_cast
    field_simp
    simp [Complex.I_sq]
  calc
    _ = (((k.factorial:ℝ)⁻¹:ℝ):ℂ) *
        ((((Real.pi^2/(Λ/2):ℝ):ℂ)*Complex.I*((-2*(Real.pi:ℂ)*Complex.I)^2)⁻¹)^k) * d := by
      simp only [Complex.ofReal_mul,Complex.ofReal_pow,mul_pow,inv_pow,pow_mul]
      ring
    _ = _ := by rw [he,mul_pow]; ring
 theorem stationary_expansion_direct_operators {Λ : ℝ} (hΛ : 0 < Λ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    fresnelCoefficient (Λ/2) * stationaryDerivativeExpansion f n Λ =
      ((Λ^(-1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1),
        ((Λ⁻¹:ℝ):ℂ)^j * directStationaryOperator j f 0 := by
  rw [fresnelCoefficient_half hΛ,stationaryDerivativeExpansion,mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [quadratic_coefficient_normalization j hΛ,stationaryAmplitude_jet (2*j) hf]
  simp only [directStationaryOperator,add_zero]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CompactCircleResidual
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff Topology
 theorem contDiff_interval_zero_extension {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ ∞ f)
    (ha : f =ᶠ[𝓝 a] (fun _ => 0)) (hb : f =ᶠ[𝓝 b] (fun _ => 0)) :
    ContDiff ℝ ∞ ((Ioo a b).indicator f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ioo a b
  · apply hf.contDiffAt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact indicator_of_mem hy f
  · have he : (Ioo a b).indicator f =ᶠ[𝓝 x] (fun _ => 0) := by
      by_cases hc : x ∈ Icc a b
      · have hab : x = a ∨ x = b := by
          simp only [mem_Ioo,not_and_or,not_lt] at hx
          rcases hx with hx | hx
          · exact Or.inl (le_antisymm hx hc.1)
          · exact Or.inr (le_antisymm hc.2 hx)
        have hh : f =ᶠ[𝓝 x] (fun _ => 0) := by rcases hab with rfl | rfl; exact ha; exact hb
        filter_upwards [hh] with y hy
        by_cases hy' : y ∈ Ioo a b <;> simp [hy',hy]
      · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hc] with y hy
        have hy' : y ∉ Ioo a b := fun hh => hy (Ioo_subset_Icc_self hh)
        exact indicator_of_notMem hy' f
    exact contDiffAt_const.congr_of_eventuallyEq he
public noncomputable def compactCircleResidual : ℝ → ℝ :=
  (Ioo (-Real.pi) Real.pi).indicator circleStationaryResidual
 theorem compactCircleResidual_contDiff : ContDiff ℝ ∞ compactCircleResidual := by
  apply contDiff_interval_zero_extension circleStationaryResidual_contDiff
  · apply circleStationaryResidual_eventually_zero
    rw [neg_div,Real.cos_neg,Real.cos_pi_div_two]
  · exact circleStationaryResidual_eventually_zero Real.cos_pi_div_two
 theorem compactCircleResidual_tsupport :
    tsupport compactCircleResidual ⊆ Icc (-Real.pi) Real.pi := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hn
  have hx' : x ∉ Ioo (-Real.pi) Real.pi := fun hh => hn (Ioo_subset_Icc_self hh)
  exact hx (indicator_of_notMem hx' _)
 theorem compactCircleResidual_sine_support :
    tsupport compactCircleResidual ⊆ {θ : ℝ | (1:ℝ)/8 ≤ |Real.sin θ|} := by
  apply Subset.trans _ circleStationaryResidual_support
  apply closure_mono
  intro x hx hh
  have he : compactCircleResidual x = 0 := by
    unfold compactCircleResidual
    by_cases hx' : x ∈ Ioo (-Real.pi) Real.pi <;> simp [hx',hh]
  exact hx he
public noncomputable def circleResidualAmplitude (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  (compactCircleResidual θ : ℂ)*f θ
 theorem circleResidualAmplitude_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (circleResidualAmplitude f) :=
  (Complex.ofRealCLM.contDiff.comp compactCircleResidual_contDiff).mul hf
 theorem circleResidualAmplitude_support (f : ℝ → ℂ) :
    tsupport (circleResidualAmplitude f) ⊆ tsupport compactCircleResidual := by
  apply closure_mono
  intro x hx hh
  exact hx (by simp [circleResidualAmplitude,hh])
end PlanarFalconer
end OAI
end


namespace OAI.Falconer
public def _falcMilestone_2 : Prop := ∀ (k : ℕ), 2 ≤ k + 2
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1

def H1 : Prop := OAI.Falconer._falcMilestone_2

def H2 : Prop := OAI.Falconer._falcMilestone_2 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3_H2_R2.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1
