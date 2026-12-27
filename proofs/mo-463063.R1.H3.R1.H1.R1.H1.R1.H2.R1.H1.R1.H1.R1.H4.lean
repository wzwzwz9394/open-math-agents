import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @bigdegenenergy
/-! A bound on the radial error of independent Gaussian velocities.
The squared norm is a sum of independent coordinate squares. Its variance
grows linearly with dimension. Factoring the difference of squares transfers
this bound to the speed. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open WithLp

private noncomputable abbrev g := gaussianReal 0 1

private lemma g_sq_mem : MemLp (fun x : ℝ => x ^ 2) 2 g := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (4 : ℝ≥0)).norm_rpow_div 2
  norm_num [id, Real.norm_eq_abs, sq_abs, Real.rpow_natCast] at h
  have he : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) * 2 by norm_num]
    exact ENNReal.mul_div_cancel_right (by norm_num) (by simp)
  rwa [he] at h

private lemma g_sq_int : (∫ x : ℝ, x ^ 2 ∂g) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (show AEMeasurable (fun x : ℝ => x) g from measurable_id.aemeasurable)] at h
  simpa [integral_id_gaussianReal] using h

private lemma rms_bound (m : ℕ) (hm : 0 < m) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin m × Fin 2))
    let R := Real.sqrt (2 * (m : ℝ))
    Integrable (fun v => |‖v‖ / R - 1|) μ ∧
      (∫ v, |‖v‖ / R - 1| ∂μ) ≤
        Real.sqrt (variance (fun x : ℝ => x ^ 2) g + 1) / Real.sqrt (m : ℝ) := by
  dsimp only
  let ι := Fin m × Fin 2
  let p := Measure.pi (fun _ : ι => g)
  let S (x : ι → ℝ) := ∑ i, x i ^ 2
  let D : ℝ := (Fintype.card ι : ℝ)
  let V := variance (fun x : ℝ => x ^ 2) g
  let t := Real.sqrt D * Real.sqrt (V + 1)
  have hD : D = 2 * (m : ℝ) := by simp [D, ι]; ring
  have hDp : 0 < D := by rw [hD]; positivity
  have hV : 0 ≤ V := variance_nonneg _ _
  have ht : 0 < t := by
    apply mul_pos (Real.sqrt_pos.mpr hDp)
    exact Real.sqrt_pos.mpr (by linarith)
  have hSm : MemLp S 2 p := by
    unfold S
    simpa only [Function.comp_def] using
      (memLp_finsetSum (Finset.univ : Finset ι) fun i _ =>
        g_sq_mem.comp_measurePreserving (measurePreserving_eval (fun _ : ι => g) i))
  have hSmean : (∫ x, S x ∂p) = D := by
    unfold S
    have hi (i : ι) : Integrable (fun x : ι → ℝ => x i ^ 2) p :=
      (measurePreserving_eval (fun _ : ι => g) i).integrable_comp_of_integrable
        (g_sq_mem.integrable (by norm_num))
    rw [integral_finsetSum _ (fun i _ => hi i)]
    have hcoord : ∀ i : ι, (∫ x : ι → ℝ, x i ^ 2 ∂p) = 1 := by
      intro i
      have hp : MeasurePreserving (fun x : ι → ℝ => x i) p g := measurePreserving_eval _ i
      rw [← g_sq_int, ← hp.map_eq]
      exact (integral_map hp.measurable.aemeasurable
        ((show Measurable (fun x : ℝ => x ^ 2) by fun_prop).aestronglyMeasurable)).symm
    simp [hcoord, D]
  have hSvariance : variance S p = D * V := by
    have hv := variance_sum_pi (ι := ι) (μ := fun _ => g)
      (X := fun _ x => x ^ 2) (fun _ => g_sq_mem)
    have hsum : (∑ i : ι, fun x : ι → ℝ => x i ^ 2) = S := by
      funext x
      simp [S, Finset.sum_apply]
    rw [hsum] at hv
    simpa [p, D, V] using hv
  let E (x : ι → ℝ) := S x - D
  have hE : MemLp E 2 p := hSm.sub (memLp_const _)
  have hE2 : Integrable (fun x => (E x) ^ 2) p := by
    simpa [Real.norm_eq_abs, sq_abs] using hE.integrable_norm_pow (p := 2) (by decide)
  have hEi : Integrable (fun x => |E x|) p := (hE.integrable (by norm_num)).abs
  have hE2_int : (∫ x, E x ^ 2 ∂p) = D * V := by
    rw [variance_eq_integral hSm.aemeasurable, hSmean] at hSvariance
    exact hSvariance
  have htail : (∫ x, |E x| ∂p) ≤ t := by
    calc
      _ ≤ ∫ x, E x ^ 2 / (2 * t) + t / 2 ∂p := by
        apply integral_mono hEi ((hE2.div_const _).add (integrable_const _))
        intro x
        change |E x| ≤ E x ^ 2 / (2 * t) + t / 2
        have hs := sq_nonneg (|E x| - t)
        rw [show E x ^ 2 / (2 * t) + t / 2 = (E x ^ 2 + t ^ 2) / (2 * t) by field_simp]
        apply (le_div_iff₀ (by positivity : 0 < 2 * t)).mpr
        nlinarith [sq_abs (E x)]
      _ = D * V / (2 * t) + t / 2 := by
        rw [integral_add (hE2.div_const _) (integrable_const _), integral_div, hE2_int]
        simp
      _ ≤ t := by
        have ht2 : t ^ 2 = D * (V + 1) := by
          dsimp only [t]
          rw [mul_pow, Real.sq_sqrt hDp.le, Real.sq_sqrt (by linarith)]
        have hle : D * V / (2 * t) ≤ t / 2 := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * t)]
          nlinarith
        linarith
  let f (v : EuclideanSpace ℝ ι) := |‖v‖ / Real.sqrt D - 1|
  have hf : Measurable f := by dsimp [f]; fun_prop
  let e := toLp 2 (V := ι → ℝ)
  have he : MeasurePreserving e p (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have he_bound (x : ι → ℝ) : f (e x) ≤ |E x| / D := by
    have he_sq : ‖e x‖ ^ 2 = S x := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [S, e, Real.norm_eq_abs, sq_abs]
    have hh : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDp
    have hR : 0 ≤ ‖e x‖ / Real.sqrt D := div_nonneg (norm_nonneg _) hh.le
    change |‖e x‖ / Real.sqrt D - 1| ≤ |E x| / D
    have hfactor : (‖e x‖ / Real.sqrt D - 1) * (‖e x‖ / Real.sqrt D + 1) = E x / D := by
      dsimp only [E]
      rw [← he_sq]
      field_simp
      calc
        (‖e x‖ - Real.sqrt D) * (‖e x‖ + Real.sqrt D) * D =
          (‖e x‖ ^ 2 - (Real.sqrt D) ^ 2) * D := by ring
        _ = _ := by rw [Real.sq_sqrt hDp.le, mul_comm]
    calc
      _ ≤ |‖e x‖ / Real.sqrt D - 1| * (‖e x‖ / Real.sqrt D + 1) := by
        simpa using mul_le_mul_of_nonneg_left (show 1 ≤ ‖e x‖ / Real.sqrt D + 1 by linarith)
          (abs_nonneg _)
      _ = _ := by rw [← abs_of_nonneg (show 0 ≤ ‖e x‖ / Real.sqrt D + 1 by positivity),
                       ← abs_mul, hfactor, abs_div, abs_of_pos hDp]
  have hfi : Integrable (fun x => f (e x)) p := by
    refine (hEi.div_const D).mono' (hf.comp he.measurable).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simpa only [Real.norm_eq_abs, abs_abs, f] using he_bound x
  have hresult : (∫ x, f (e x) ∂p) ≤ Real.sqrt (V + 1) / Real.sqrt (m : ℝ) := by
    calc
      _ ≤ ∫ x, |E x| / D ∂p := integral_mono hfi (hEi.div_const D) he_bound
      _ ≤ t / D := by rw [integral_div]; exact div_le_div_of_nonneg_right htail hDp.le
      _ = Real.sqrt (V + 1) / Real.sqrt D := by
        unfold t
        field_simp
        rw [Real.sq_sqrt hDp.le]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
        apply Real.sqrt_le_sqrt
        rw [hD]
        linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [← hD]
  change Integrable f (stdGaussian (EuclideanSpace ℝ ι)) ∧
    (∫ v, f v ∂stdGaussian (EuclideanSpace ℝ ι)) ≤ _
  refine ⟨(he.integrable_comp hf.aestronglyMeasurable).mp hfi, ?_⟩
  rw [← he.map_eq]
  rwa [integral_map he.measurable.aemeasurable hf.aestronglyMeasurable]

private lemma normalized_finite {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsFiniteMeasure ((μ univ)⁻¹ • μ) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  rcases eq_or_ne (μ univ) 0 with h₀ | h₀
  · simp [h₀]
  rcases eq_or_ne (μ univ) ⊤ with htop | htop
  · simp [htop]
  rw [ENNReal.inv_mul_cancel h₀ htop]
  exact ENNReal.one_lt_top

private lemma normalized_mass {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (((μ univ)⁻¹ • μ).real univ) ≤ 1 := by
  rw [measureReal_def, Measure.smul_apply, smul_eq_mul]
  rcases eq_or_ne (μ univ) 0 with h₀ | h₀
  · simp [h₀]
  rcases eq_or_ne (μ univ) ⊤ with htop | htop
  · simp [htop]
  rw [ENNReal.inv_mul_cancel h₀ htop, ENNReal.toReal_one]

private theorem radial_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (μ₀ : Measure (EuclideanSpace ℝ (Fin m × Fin 2))), 0 < m →
      let μ := ((μ₀ univ)⁻¹ • μ₀).prod (stdGaussian (EuclideanSpace ℝ (Fin m × Fin 2)))
      let f := fun z : EuclideanSpace ℝ (Fin m × Fin 2) × EuclideanSpace ℝ (Fin m × Fin 2) =>
        |‖z.2‖ / Real.sqrt (2 * (m : ℝ)) - 1|
      Integrable f μ ∧ (∫ z, f z ∂μ) ≤ C / Real.sqrt (m : ℝ) := by
  refine ⟨Real.sqrt (variance (fun x : ℝ => x ^ 2) g + 1),
    Real.sqrt_pos.mpr (by linarith [variance_nonneg (fun x : ℝ => x ^ 2) g]), ?_⟩
  intro m μ₀ hm
  haveI := normalized_finite μ₀
  have h := rms_bound m hm
  dsimp only
  refine ⟨h.1.comp_snd _, ?_⟩
  rw [integral_fun_snd (fun v : EuclideanSpace ℝ (Fin m × Fin 2) =>
    |‖v‖ / Real.sqrt (2 * (m : ℝ)) - 1|), smul_eq_mul]
  exact (mul_le_of_le_one_left (integral_nonneg fun _ => abs_nonneg _) (normalized_mass μ₀)).trans h.2

theorem OMA.solution : OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  obtain ⟨C, hC, h⟩ := radial_bound
  refine ⟨C, hC, fun m R ε hm => ?_⟩
  exact h m (volume.restrict {x | OMA.S_mo_463063.Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε}) hm
