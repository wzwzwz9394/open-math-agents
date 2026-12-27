import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2
open Set MeasureTheory
open scoped Interval InnerProductSpace

open private IsKinetic from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
open private collisionMode from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
open private weakMode from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def e (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

private lemma e_continuous : Continuous e := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

private lemma e_self (θ : ℝ) : ⟪e θ, e θ⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [e]

private lemma e_shift (θ : ℝ) : e (θ + Real.pi) = -e θ := by
  ext i
  fin_cases i <;> simp [e, Real.cos_add_pi, Real.sin_add_pi]

/-- The exchange of the normal components of two velocities. -/
private noncomputable def S (θ : ℝ) : Plane × Plane →ₗ[ℝ] Plane × Plane where
  toFun p := (p.1 - ⟪p.1 - p.2, e θ⟫_ℝ • e θ, p.2 + ⟪p.1 - p.2, e θ⟫_ℝ • e θ)
  map_add' p q := by
    ext1
    · simp only [Prod.fst_add, Prod.snd_add, inner_sub_left, inner_add_left]
      module
    · simp only [Prod.fst_add, Prod.snd_add, inner_sub_left, inner_add_left]
      module
  map_smul' c p := by
    ext1
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_sub_left, real_inner_smul_left,
        RingHom.id_apply]
      module
    · simp only [Prod.smul_fst, Prod.smul_snd, inner_sub_left, real_inner_smul_left,
        RingHom.id_apply]
      module

private lemma S_fst (θ : ℝ) (p : Plane × Plane) :
    (S θ p).1 = p.1 - ⟪p.1 - p.2, e θ⟫_ℝ • e θ := rfl

private lemma S_snd (θ : ℝ) (p : Plane × Plane) :
    (S θ p).2 = p.2 + ⟪p.1 - p.2, e θ⟫_ℝ • e θ := rfl

private lemma S_inner (θ : ℝ) (p : Plane × Plane) :
    ⟪(S θ p).1 - (S θ p).2, e θ⟫_ℝ = -⟪p.1 - p.2, e θ⟫_ℝ := by
  simp only [S_fst, S_snd, inner_sub_left, inner_add_left, real_inner_smul_left, e_self]
  ring

private lemma S_S (θ : ℝ) : Function.Involutive (S θ) := by
  intro p
  ext1
  · rw [S_fst, S_inner, S_fst]
    module
  · rw [S_snd, S_inner, S_snd]
    module

private lemma S_shift (θ : ℝ) (p : Plane × Plane) : S (θ + Real.pi) p = S θ p := by
  ext1
  · simp only [S_fst, e_shift, inner_neg_right]
    module
  · simp only [S_snd, e_shift, inner_neg_right]
    module

private lemma involution_preserving {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (L : E →ₗ[ℝ] E) (h : Function.Involutive L) :
    MeasurePreserving L μ μ := by
  have hL : L ∘ₗ L = LinearMap.id := LinearMap.ext h
  have hdet : LinearMap.det L * LinearMap.det L = 1 := by
    rw [← LinearMap.det_comp, hL, LinearMap.det_id]
  have h0 : LinearMap.det L ≠ 0 := fun h0 => by simp [h0] at hdet
  have habs : |(LinearMap.det L)⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.mp hdet with h1 | h1 <;> simp [h1]
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ h0, habs]
  simp

private lemma S_energy (θ : ℝ) (p : Plane × Plane) :
    ‖(S θ p).1‖ ^ 2 + ‖(S θ p).2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  have h := e_self θ
  simp only [← real_inner_self_eq_norm_sq, S_fst, S_snd, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h,
    real_inner_comm (e θ)]
  ring

private noncomputable def B (θ : ℝ) (p : Plane × Plane) : ℝ := max ⟪p.1 - p.2, e θ⟫_ℝ 0

private lemma S_continuous : Continuous fun q : (Plane × Plane) × ℝ => S q.2 q.1 := by
  have he := e_continuous
  simp only [S, LinearMap.coe_mk, AddHom.coe_mk]
  fun_prop

private lemma B_continuous : Continuous fun q : (Plane × Plane) × ℝ => B q.2 q.1 := by
  have he := e_continuous
  unfold B
  fun_prop

private lemma B_nonneg (θ : ℝ) (p : Plane × Plane) : 0 ≤ B θ p := le_max_right _ _

private lemma e_norm (θ : ℝ) : ‖e θ‖ = 1 := by
  have h := e_self θ
  rw [real_inner_self_eq_norm_sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

private lemma speed_le {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    x ≤ (1 + 1 / β) * Real.exp (β / 2 * x ^ 2) := by
  have h := Real.add_one_le_exp (β / 2 * x ^ 2)
  have h2 : x ≤ (1 + 1 / β) * (β / 2 * x ^ 2 + 1) := by
    have : (1 + 1 / β) * (β / 2 * x ^ 2 + 1) - x =
        (x - 1) ^ 2 / 2 + β / 2 * x ^ 2 + 1 / 2 + 1 / β := by
      field_simp
      ring
    have h3 : 0 < 1 / β := by positivity
    nlinarith [sq_nonneg (x - 1), mul_nonneg hβ.le (sq_nonneg x)]
  exact h2.trans (mul_le_mul_of_nonneg_left h (by positivity))

private noncomputable def γ (β : ℝ) (v : Plane) : ℝ := Real.exp (-(β / 2) * ‖v‖ ^ 2)

private noncomputable def K (A β : ℝ) : ℝ := 2 * (1 + 1 / β) * A ^ 2

private lemma B_bound {β : ℝ} (hβ : 0 < β) (θ : ℝ) (p : Plane × Plane) :
    B θ p * Real.exp (-β * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) ≤
      2 * (1 + 1 / β) * (γ β p.1 * γ β p.2) := by
  have hB : B θ p ≤ ‖p.1‖ + ‖p.2‖ := by
    refine max_le ?_ (by positivity)
    refine (real_inner_le_norm _ _).trans ?_
    rw [e_norm, mul_one]
    exact norm_sub_le _ _
  have h1 := speed_le hβ ‖p.1‖
  have h2 := speed_le hβ ‖p.2‖
  have g1 : 1 ≤ Real.exp (β / 2 * ‖p.1‖ ^ 2) := Real.one_le_exp (by positivity)
  have g2 : 1 ≤ Real.exp (β / 2 * ‖p.2‖ ^ 2) := Real.one_le_exp (by positivity)
  have hD : 0 < 1 + 1 / β := by positivity
  have h3 : ‖p.1‖ + ‖p.2‖ ≤ 2 * (1 + 1 / β) *
      (Real.exp (β / 2 * ‖p.1‖ ^ 2) * Real.exp (β / 2 * ‖p.2‖ ^ 2)) := by
    have h4 := mul_le_mul_of_nonneg_left g2 (Real.exp_pos (β / 2 * ‖p.1‖ ^ 2)).le
    have h5 := mul_le_mul_of_nonneg_right g1 (Real.exp_pos (β / 2 * ‖p.2‖ ^ 2)).le
    nlinarith [mul_le_mul_of_nonneg_left h4 hD.le, mul_le_mul_of_nonneg_left h5 hD.le]
  refine (mul_le_mul_of_nonneg_right (hB.trans h3) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, γ, γ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private lemma γ_integrable {β : ℝ} (hβ : 0 < β) : Integrable (γ β) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := ((β / 2 : ℝ) : ℂ)) (by simpa using hβ) 0 (0 : Plane)).norm
  convert h using 1
  ext v
  simp [γ, Complex.norm_exp, Complex.mul_re, ← Complex.ofReal_pow]

/-- Admissible velocity profiles. -/
private def Prof (A β : ℝ) (f : Plane → ℝ) : Prop :=
  Measurable f ∧ ∀ v, 0 ≤ f v ∧ f v ≤ A * Real.exp (-β * ‖v‖ ^ 2)

private lemma pair_bound {A β : ℝ} (hβ : 0 < β) {f : Plane → ℝ} (hf : Prof A β f) (θ : ℝ)
    (p q : Plane × Plane) (h : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :
    0 ≤ B θ p * (f q.1 * f q.2) ∧ B θ p * (f q.1 * f q.2) ≤ K A β * (γ β p.1 * γ β p.2) := by
  have h1 := hf.2 q.1
  have h2 := hf.2 q.2
  refine ⟨mul_nonneg (B_nonneg _ _) (mul_nonneg h1.1 h2.1), ?_⟩
  have h3 : f q.1 * f q.2 ≤ A ^ 2 * Real.exp (-β * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) := by
    refine (mul_le_mul h1.2 h2.2 h2.1 (h1.1.trans h1.2)).trans_eq ?_
    rw [← h, mul_add, Real.exp_add]
    ring
  refine (mul_le_mul_of_nonneg_left h3 (B_nonneg _ _)).trans ?_
  have h4 := mul_le_mul_of_nonneg_left (B_bound hβ θ p) (sq_nonneg A)
  unfold K
  linarith

private noncomputable def ν : Measure ((Plane × Plane) × ℝ) :=
  (volume : Measure (Plane × Plane)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))

private lemma dom_integrable {β : ℝ} (hβ : 0 < β) (C : ℝ) :
    Integrable (fun q : (Plane × Plane) × ℝ => C * (γ β q.1.1 * γ β q.1.2)) ν := by
  have h : Integrable (fun p : Plane × Plane => γ β p.1 * γ β p.2) volume := by
    rw [Measure.volume_eq_prod]
    exact (γ_integrable hβ).mul_prod (γ_integrable hβ)
  exact (h.comp_fst _).const_mul C

private lemma joint_integrable {A β : ℝ} (hβ : 0 < β) {f φ : Plane → ℝ} (hf : Prof A β f)
    (hφ : Measurable φ) (hφ1 : ∀ v, |φ v| ≤ 1) {P Q : (Plane × Plane) × ℝ → Plane × Plane}
    (hP : Measurable P) (hQ : Measurable Q)
    (hE : ∀ q, ‖(Q q).1‖ ^ 2 + ‖(Q q).2‖ ^ 2 = ‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2) :
    Integrable (fun q => φ (P q).1 * (B q.2 q.1 * (f (Q q).1 * f (Q q).2))) ν := by
  refine (dom_integrable hβ (K A β)).mono' ?_ (ae_of_all _ fun q => ?_)
  · exact ((hφ.comp hP.fst).mul (B_continuous.measurable.mul
      ((hf.1.comp hQ.fst).mul (hf.1.comp hQ.snd)))).aestronglyMeasurable
  · have h := pair_bound hβ hf q.2 q.1 (Q q) (hE q)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h.1]
    exact (mul_le_of_le_one_left h.1 (hφ1 _)).trans h.2

private noncomputable def coll (f : Plane → ℝ) (v : Plane) : ℝ :=
  ∫ w : Plane, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
    max ⟪v - w, e θ⟫_ℝ 0 *
      (f (v - ⟪v - w, e θ⟫_ℝ • e θ) * f (w + ⟪v - w, e θ⟫_ℝ • e θ) - f v * f w)

private lemma iterated {G : (Plane × Plane) × ℝ → ℝ} (hG : Integrable G ν) :
    ∫ q, G q ∂ν = ∫ v : Plane, ∫ w : Plane, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), G ((v, w), θ) := by
  unfold ν at hG ⊢
  rw [integral_prod _ hG, Measure.volume_eq_prod]
  exact integral_prod _ hG.integral_prod_left

/-- The weak form of the collision operator at one point of space. -/
private lemma velocity_weak {A β : ℝ} (hβ : 0 < β) {f φ : Plane → ℝ} (hf : Prof A β f)
    (hφ : Measurable φ) (hφ1 : ∀ v, |φ v| ≤ 1) :
    ∫ v, φ v * coll f v = ∫ v : Plane, ∫ w : Plane, ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
      max ⟪v - w, e θ⟫_ℝ 0 * (f v * f w) * (φ (v - ⟪v - w, e θ⟫_ℝ • e θ) - φ v) := by
  have hSm : Measurable fun q : (Plane × Plane) × ℝ => S q.2 q.1 := S_continuous.measurable
  have hGa := joint_integrable hβ hf hφ hφ1 measurable_fst hSm (fun q => S_energy q.2 q.1)
  have hLo := joint_integrable hβ hf hφ hφ1 measurable_fst measurable_fst (fun _ => rfl)
  have hGb := joint_integrable hβ hf hφ hφ1 hSm measurable_fst (fun _ => rfl)
  have hswap : (∫ q, φ q.1.1 * (B q.2 q.1 * (f (S q.2 q.1).1 * f (S q.2 q.1).2)) ∂ν) =
      ∫ q, φ (S q.2 q.1).1 * (B q.2 q.1 * (f q.1.1 * f q.1.2)) ∂ν := by
    unfold ν at hGa hGb ⊢
    rw [integral_prod_symm _ hGa, integral_prod_symm _ hGb]
    let h (θ : ℝ) : ℝ := ∫ p : Plane × Plane, φ (S θ p).1 * (B θ p * (f p.1 * f p.2))
    have hstep (θ : ℝ) : (∫ p : Plane × Plane,
        φ p.1 * (B θ p * (f (S θ p).1 * f (S θ p).2))) = h (θ + Real.pi) := by
      have hm : Measurable (S θ) := (S θ).continuous_of_finiteDimensional.measurable
      have hhaar : (volume : Measure (Plane × Plane)).IsAddHaarMeasure := by
        rw [Measure.volume_eq_prod]
        infer_instance
      have hmp : MeasurePreserving (S θ) volume volume :=
        involution_preserving volume (S θ) (S_S θ)
      rw [← hmp.integral_comp (MeasurableEquiv.ofInvolutive (S θ) (S_S θ) hm).measurableEmbedding]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only
      rw [S_S θ p, S_shift]
      congr 2
      unfold B
      rw [S_inner, e_shift, inner_neg_right]
    have hper : Function.Periodic h (2 * Real.pi) := by
      intro θ
      have h1 (p : Plane × Plane) : S (θ + 2 * Real.pi) p = S θ p := by
        rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, S_shift, S_shift]
      have h2 : e (θ + 2 * Real.pi) = e θ := by
        rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, e_shift, e_shift, neg_neg]
      simp only [h, h1, B, h2]
    simp_rw [hstep]
    change (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), h (θ + Real.pi)) =
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), h θ
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [← intervalIntegral.integral_of_le h2pi, ← intervalIntegral.integral_of_le h2pi,
      intervalIntegral.integral_comp_add_right h Real.pi, zero_add, add_comm (2 * Real.pi)]
    have hq := hper.intervalIntegral_add_eq Real.pi 0
    rwa [zero_add] at hq
  have hL := iterated (hGa.sub hLo)
  have hR := iterated (hGb.sub hLo)
  have hmid := (integral_sub hGa hLo).trans
    ((congrArg (· - _) hswap).trans (integral_sub hGb hLo).symm)
  refine Eq.trans ?_ ((hL.symm.trans hmid).trans hR |>.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    unfold coll
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [Pi.sub_apply, B, S_fst, S_snd]
    ring
  · refine integral_congr_ae (ae_of_all _ fun v => integral_congr_ae (ae_of_all _ fun w =>
      integral_congr_ae (ae_of_all _ fun θ => ?_)))
    simp only [Pi.sub_apply, B, S_fst]
    ring

/-! ### Shift along the free flight in the unfolded box -/

private lemma half_period {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {b : ℝ}
    {σ : X → X} (hσ : MeasurePreserving σ μ μ) (hσe : MeasurableEmbedding σ)
    {h : ℝ → X → ℝ} (hh : Measurable fun p : ℝ × X => h p.1 p.2) {U : X → ℝ}
    (hU : Integrable U μ) (hb : ∀ y x, |h y x| ≤ U x)
    (hr : ∀ y x, h (2 * b - y) (σ x) = h y x) :
    ∫ x, (∫ y in (-b)..(3 * b), h y x) ∂μ = 2 * ∫ x, (∫ y in (-b)..b, h y x) ∂μ := by
  have hint (g : ℝ → ℝ) (hg : Measurable g) (x : X) (hgb : ∀ y, |g y| ≤ U x) (S T : ℝ) :
      IntervalIntegrable g volume S T := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (C := U x) (by simp [uIoc])).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun y => (Real.norm_eq_abs _).trans_le (hgb y))
  have hslice (x : X) : Measurable fun y => h y x := hh.comp (measurable_id.prodMk measurable_const)
  have hI (g : ℝ → X → ℝ) (hg : Measurable fun p : ℝ × X => g p.1 p.2)
      (hgb : ∀ y x, |g y x| ≤ U x) : Integrable (fun x => ∫ y in (-b)..b, g y x) μ := by
    refine (hU.mul_const |b - -b|).mono' ?_ (ae_of_all _ fun x => ?_)
    · simp only [intervalIntegral]
      have hm : Measurable fun p : X × ℝ => g p.2 p.1 := hg.comp measurable_swap
      exact (hm.stronglyMeasurable.integral_prod_right'.sub
        hm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · exact intervalIntegral.norm_integral_le_of_norm_le_const fun y _ =>
        (Real.norm_eq_abs _).trans_le (hgb y x)
  have hsplit (x : X) : (∫ y in (-b)..(3 * b), h y x) =
      (∫ y in (-b)..b, h y x) + ∫ y in (-b)..b, h (2 * b - y) x := by
    rw [intervalIntegral.integral_comp_sub_left (fun y => h y x) (2 * b),
      show 2 * b - b = b by ring, show 2 * b - -b = 3 * b by ring]
    exact (intervalIntegral.integral_add_adjacent_intervals (hint _ (hslice x) x (hb · x) _ _)
      (hint _ (hslice x) x (hb · x) _ _)).symm
  have hh' : Measurable fun p : ℝ × X => h (2 * b - p.1) p.2 :=
    hh.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hrefl : ∫ x, (∫ y in (-b)..b, h (2 * b - y) x) ∂μ = ∫ x, (∫ y in (-b)..b, h y x) ∂μ := by
    rw [← hσ.integral_comp hσe]
    simp_rw [hr]
  simp_rw [hsplit]
  rw [integral_add (hI h hh hb) (hI (fun y x => h (2 * b - y) x) hh' fun y x => hb _ _), hrefl]
  ring

private lemma shift_one {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {b : ℝ}
    {σ : X → X} (hσ : MeasurePreserving σ μ μ) (hσe : MeasurableEmbedding σ)
    {s : X → ℝ} (hs : Measurable s) (hsσ : ∀ x, s (σ x) = -s x)
    {g : ℝ → X → ℝ} (hg : Measurable fun p : ℝ × X => g p.1 p.2) {U : X → ℝ}
    (hU : Integrable U μ) (hb : ∀ y x, |g y x| ≤ U x)
    (hr : ∀ y x, g (2 * b - y) (σ x) = g y x) (hp : ∀ y x, g (y + 4 * b) x = g y x) :
    ∫ x, (∫ y in (-b)..b, g (y + s x) x) ∂μ = ∫ x, (∫ y in (-b)..b, g y x) ∂μ := by
  have h₁ := half_period (b := b) hσ hσe (h := fun y x => g (y + s x) x)
    (hg.comp ((measurable_fst.add (hs.comp measurable_snd)).prodMk measurable_snd)) hU
    (fun y x => hb _ _) (fun y x => by
      rw [hsσ, show 2 * b - y + -s x = 2 * b - (y + s x) by ring, hr])
  have h₂ := half_period (b := b) hσ hσe hg hU hb hr
  have h₃ (x : X) : (∫ y in (-b)..(3 * b), g (y + s x) x) = ∫ y in (-b)..(3 * b), g y x := by
    have hper : Function.Periodic (fun y => g y x) (4 * b) := fun y => hp y x
    rw [intervalIntegral.integral_comp_add_right (fun y => g y x) (s x)]
    have h := hper.intervalIntegral_add_eq (-b + s x) (-b)
    rw [show -b + s x + 4 * b = 3 * b + s x by ring, show -b + 4 * b = 3 * b by ring] at h
    exact h
  simp_rw [h₃] at h₁
  linarith

private noncomputable def reflectPos (d : Fin 2) (a : ℝ) (x : Plane) : Plane :=
  x + (2 * (a - x d)) • EuclideanSpace.single d (1 : ℝ)

private noncomputable def reflectVel (d : Fin 2) (v : Plane) : Plane :=
  v - (2 * v d) • EuclideanSpace.single d (1 : ℝ)

private noncomputable def velMap (d : Fin 2) : Plane →ₗ[ℝ] Plane where
  toFun := reflectVel d
  map_add' v w := by
    simp only [reflectVel, PiLp.add_apply]
    module
  map_smul' c v := by
    simp only [reflectVel, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    module

private lemma vel_same (d : Fin 2) (v : Plane) : reflectVel d v d = -v d := by
  simp [reflectVel]; ring

private lemma vel_ne {d i : Fin 2} (h : i ≠ d) (v : Plane) : reflectVel d v i = v i := by
  simp [reflectVel, h]

private lemma vel_inv (d : Fin 2) : Function.Involutive (reflectVel d) := by
  intro v
  ext i
  by_cases h : i = d
  · subst h; rw [vel_same, vel_same, neg_neg]
  · rw [vel_ne h, vel_ne h]

private lemma vel_continuous (d : Fin 2) : Continuous (reflectVel d) :=
  (velMap d).continuous_of_finiteDimensional

private lemma vel_preserving (d : Fin 2) : MeasurePreserving (reflectVel d) :=
  involution_preserving volume (velMap d) (vel_inv d)

private lemma vel_embedding (d : Fin 2) : MeasurableEmbedding (reflectVel d) :=
  (MeasurableEquiv.ofInvolutive _ (vel_inv d) (vel_continuous d).measurable).measurableEmbedding

private lemma vel_norm (d : Fin 2) (v : Plane) : ‖reflectVel d v‖ = ‖v‖ := by
  have h : ‖reflectVel d v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    fin_cases d
    · simp [vel_same, vel_ne]
    · simp [vel_same, vel_ne]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private noncomputable def pt (a b : ℝ) : Plane := !₂[a, b]

private lemma pt_measurable : Measurable fun z : ℝ × ℝ => pt z.1 z.2 := by
  refine ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)).measurable
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private noncomputable def coords : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma coords_preserving : MeasurePreserving coords :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

private lemma coords_apply (v : Plane) : coords v = (v 0, v 1) := rfl

private lemma pt_coords (x : Plane) : pt (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> rfl

private noncomputable def seg (b : ℝ) : Measure ℝ := volume.restrict (Ioc (-b) b)

private lemma seg_finite (b : ℝ) : IsFiniteMeasure (seg b) :=
  ⟨by simp [seg]⟩

private lemma rect_integral (r : ℝ) (h : Plane → ℝ) :
    ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, h x =
      ∫ z, h (pt z.1 z.2) ∂((seg 1).prod (seg r)) := by
  have hrect : {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r} =
      coords ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc (-r) r) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, coords_apply, mem_prod, mem_Icc, abs_le]
  rw [hrect]
  have h1 : (∫ x in coords ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc (-r) r), h x) =
      ∫ x in coords ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ Icc (-r) r), h (pt (coords x).1 (coords x).2) := by
    simp only [coords_apply, pt_coords]
  rw [h1, coords_preserving.setIntegral_preimage_emb coords.measurableEmbedding
    (fun z => h (pt z.1 z.2)), Measure.volume_eq_prod, ← Measure.prod_restrict]
  unfold seg
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := (-1 : ℝ)) (b := 1)),
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := -r) (b := r))]

section Box

variable {r : ℝ} {Φ : Plane → Plane → ℝ} {W : Plane → ℝ}

private lemma slab_integrable {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) [IsFiniteMeasure ρ]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {U : X → ℝ} (hU : Integrable U μ)
    {G : Y × X → ℝ} (hG : Measurable G) (hb : ∀ p, |G p| ≤ U p.2) : Integrable G (ρ.prod μ) :=
  (hU.comp_snd ρ).mono' hG.aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hb p))

private lemma box_first (hr : 0 < r) (hΦ : Measurable fun p : Plane × Plane => Φ p.1 p.2)
    (hW : Integrable W) (hb : ∀ x v, |Φ x v| ≤ W v) :
    ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v, Φ x v =
      ∫ q : ℝ × Plane, (∫ y in (-1 : ℝ)..1, Φ (pt y q.1) q.2) ∂((seg r).prod volume) := by
  have := seg_finite 1
  have := seg_finite r
  have hj : Integrable (fun p : (ℝ × ℝ) × Plane => Φ (pt p.1.1 p.1.2) p.2)
      (((seg 1).prod (seg r)).prod volume) :=
    slab_integrable _ hW (hΦ.comp ((pt_measurable.comp measurable_fst).prodMk measurable_snd))
      fun p => hb _ _
  have hk : Integrable (fun p : ℝ × ℝ × Plane => Φ (pt p.1 p.2.1) p.2.2)
      ((seg 1).prod ((seg r).prod volume)) :=
    slab_integrable _ (hW.comp_snd (seg r)) (hΦ.comp ((pt_measurable.comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)) fun p => hb _ _
  rw [rect_integral, integral_prod_symm _ hj.integral_prod_left]
  simp_rw [intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
  change _ = ∫ q : ℝ × Plane, (∫ y, Φ (pt y q.1) q.2 ∂(seg 1)) ∂((seg r).prod volume)
  rw [integral_prod _ hk.integral_prod_right]
  refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
  exact integral_integral_swap (slab_integrable (seg 1) hW
    (hΦ.comp ((pt_measurable.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd))
    fun p => hb _ _)

private lemma box_second (hr : 0 < r) (hΦ : Measurable fun p : Plane × Plane => Φ p.1 p.2)
    (hW : Integrable W) (hb : ∀ x v, |Φ x v| ≤ W v) :
    ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v, Φ x v =
      ∫ q : ℝ × Plane, (∫ y in (-r)..r, Φ (pt q.1 y) q.2) ∂((seg 1).prod volume) := by
  have := seg_finite 1
  have := seg_finite r
  have hj : Integrable (fun p : (ℝ × ℝ) × Plane => Φ (pt p.1.1 p.1.2) p.2)
      (((seg 1).prod (seg r)).prod volume) :=
    slab_integrable _ hW (hΦ.comp ((pt_measurable.comp measurable_fst).prodMk measurable_snd))
      fun p => hb _ _
  have hk : Integrable (fun p : ℝ × ℝ × Plane => Φ (pt p.2.1 p.1) p.2.2)
      ((seg r).prod ((seg 1).prod volume)) :=
    slab_integrable _ (hW.comp_snd (seg 1)) (hΦ.comp ((pt_measurable.comp
      (measurable_snd.fst.prodMk measurable_fst)).prodMk measurable_snd.snd)) fun p => hb _ _
  rw [rect_integral, integral_prod _ hj.integral_prod_left]
  simp_rw [intervalIntegral.integral_of_le (show -r ≤ r by linarith)]
  change _ = ∫ q : ℝ × Plane, (∫ y, Φ (pt q.1 y) q.2 ∂(seg r)) ∂((seg 1).prod volume)
  rw [integral_prod _ hk.integral_prod_right]
  refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
  exact integral_integral_swap (slab_integrable (seg r) hW
    (hΦ.comp ((pt_measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
    fun p => hb _ _)

private lemma refl_pt_zero (a y x₁ : ℝ) : reflectPos 0 a (pt y x₁) = pt (2 * a - y) x₁ := by
  ext i
  fin_cases i
  · simp [reflectPos, pt]; ring
  · simp [reflectPos, pt]

private lemma refl_pt_one (a y x₀ : ℝ) : reflectPos 1 a (pt x₀ y) = pt x₀ (2 * a - y) := by
  ext i
  fin_cases i
  · simp [reflectPos, pt]
  · simp [reflectPos, pt]; ring

private lemma vel_prod (b : ℝ) (d : Fin 2) :
    MeasurePreserving (fun q : ℝ × Plane => (q.1, reflectVel d q.2)) ((seg b).prod volume)
      ((seg b).prod volume) ∧
      MeasurableEmbedding (fun q : ℝ × Plane => (q.1, reflectVel d q.2)) := by
  have := seg_finite b
  exact ⟨(MeasurePreserving.id (seg b)).prod (vel_preserving d),
    MeasurableEmbedding.id.prodMap (vel_embedding d)⟩

/-- Free flight preserves the integral of a specular function over the box. -/
private lemma box_shift (hr : 0 < r) (hΦ : Measurable fun p : Plane × Plane => Φ p.1 p.2)
    (hW : Integrable W) (hb : ∀ x v, |Φ x v| ≤ W v)
    (hs : ∀ x v, ∀ d : Fin 2, ∀ a : ℝ, |a| = (if d = 0 then 1 else r) →
      Φ (reflectPos d a x) (reflectVel d v) = Φ x v) (τ : ℝ) :
    ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v, Φ (x + τ • v) v =
      ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v, Φ x v := by
  have := seg_finite 1
  have := seg_finite r
  have hc (i : Fin 2) : Measurable fun v : Plane => v i :=
    (EuclideanSpace.proj i).continuous.measurable
  have hs0 (y x₁ : ℝ) (v : Plane) : Φ (pt (2 * 1 - y) x₁) (reflectVel 0 v) = Φ (pt y x₁) v := by
    rw [← refl_pt_zero]; exact hs _ _ 0 1 (by simp)
  have hs0' (y x₁ : ℝ) (v : Plane) : Φ (pt (2 * -1 - y) x₁) (reflectVel 0 v) = Φ (pt y x₁) v := by
    rw [← refl_pt_zero]; exact hs _ _ 0 (-1) (by simp)
  have hs1 (y x₀ : ℝ) (v : Plane) : Φ (pt x₀ (2 * r - y)) (reflectVel 1 v) = Φ (pt x₀ y) v := by
    rw [← refl_pt_one]; exact hs _ _ 1 r (by simp [abs_of_pos hr])
  have hs1' (y x₀ : ℝ) (v : Plane) : Φ (pt x₀ (2 * -r - y)) (reflectVel 1 v) = Φ (pt x₀ y) v := by
    rw [← refl_pt_one]; exact hs _ _ 1 (-r) (by simp [abs_of_pos hr])
  have hm₁ : Measurable fun p : Plane × Plane => Φ (p.1 + τ • p.2) p.2 :=
    hΦ.comp ((measurable_fst.add (measurable_snd.const_smul τ)).prodMk measurable_snd)
  have hm₂ : Measurable fun p : Plane × Plane => Φ (pt (p.1 0) (p.1 1 + τ * p.2 1)) p.2 :=
    hΦ.comp ((pt_measurable.comp (((hc 0).comp measurable_fst).prodMk
      (((hc 1).comp measurable_fst).add (((hc 1).comp measurable_snd).const_mul τ)))).prodMk
        measurable_snd)
  have hadd (x v : Plane) : x + τ • v = pt (x 0 + τ * v 0) (x 1 + τ * v 1) := by
    ext i
    fin_cases i <;> simp [pt]
  calc
    _ = ∫ q : ℝ × Plane, (∫ y in (-1 : ℝ)..1, Φ (pt y q.1 + τ • q.2) q.2)
        ∂((seg r).prod volume) :=
      box_first (Φ := fun x v => Φ (x + τ • v) v) hr hm₁ hW fun x v => hb _ _
    _ = ∫ q : ℝ × Plane, (∫ y in (-1 : ℝ)..1, Φ (pt y (q.1 + τ * q.2 1)) q.2)
        ∂((seg r).prod volume) := by
      have h := shift_one (b := 1) (vel_prod r 0).1 (vel_prod r 0).2
        (s := fun q : ℝ × Plane => τ * q.2 0) (((hc 0).comp measurable_snd).const_mul τ)
        (fun q => by dsimp only; rw [vel_same]; ring)
        (g := fun y q => Φ (pt y (q.1 + τ * q.2 1)) q.2)
        (hΦ.comp ((pt_measurable.comp (measurable_fst.prodMk (measurable_snd.fst.add
          (((hc 1).comp measurable_snd.snd).const_mul τ)))).prodMk measurable_snd.snd))
        (hW.comp_snd (seg r)) (fun y q => hb _ _)
        (fun y q => by dsimp only; rw [vel_ne (by decide), hs0])
        (fun y q => by
          dsimp only
          rw [← hs0' y, ← hs0 (2 * -1 - y), vel_inv]
          congr 2
          ring)
      rw [← h]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only [hadd]
      rfl
    _ = ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v, Φ (pt (x 0) (x 1 + τ * v 1)) v :=
      (box_first (Φ := fun x v => Φ (pt (x 0) (x 1 + τ * v 1)) v) hr hm₂ hW
        fun x v => hb _ _).symm
    _ = ∫ q : ℝ × Plane, (∫ y in (-r)..r, Φ (pt q.1 (y + τ * q.2 1)) q.2)
        ∂((seg 1).prod volume) :=
      box_second (Φ := fun x v => Φ (pt (x 0) (x 1 + τ * v 1)) v) hr hm₂ hW fun x v => hb _ _
    _ = ∫ q : ℝ × Plane, (∫ y in (-r)..r, Φ (pt q.1 y) q.2) ∂((seg 1).prod volume) :=
      shift_one (b := r) (vel_prod 1 1).1 (vel_prod 1 1).2
        (s := fun q : ℝ × Plane => τ * q.2 1) (((hc 1).comp measurable_snd).const_mul τ)
        (fun q => by dsimp only; rw [vel_same]; ring)
        (g := fun y q => Φ (pt q.1 y) q.2)
        (hΦ.comp ((pt_measurable.comp (measurable_snd.fst.prodMk measurable_fst)).prodMk
          measurable_snd.snd))
        (hW.comp_snd (seg 1)) (fun y q => hb _ _) (fun y q => hs1 _ _ _)
        (fun y q => by
          rw [← hs1' y, ← hs1 (2 * -r - y), vel_inv]
          congr 2
          ring)
    _ = _ := (box_second hr hΦ hW hb).symm

end Box
/-! ### The collision operator under reflections, and its size -/

private lemma vel_e (d : Fin 2) : ∃ κ : ℝ, ∀ θ, reflectVel d (e θ) = e (κ - θ) := by
  fin_cases d
  · refine ⟨Real.pi, fun θ => ?_⟩
    ext i
    fin_cases i
    · simp [reflectVel, e, Real.cos_pi_sub]; ring
    · simp [reflectVel, e, Real.sin_pi_sub]
  · refine ⟨0, fun θ => ?_⟩
    ext i
    fin_cases i
    · simp [reflectVel, e]
    · simp [reflectVel, e]; ring

private lemma vel_inner (d : Fin 2) (v w : Plane) :
    ⟪reflectVel d v, reflectVel d w⟫_ℝ = ⟪v, w⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  fin_cases d
  · simp [vel_same, vel_ne]
  · simp [vel_same, vel_ne]

private lemma coll_reflect {f f' : Plane → ℝ} (d : Fin 2) (h : ∀ u, f' (reflectVel d u) = f u)
    (v : Plane) : coll f' (reflectVel d v) = coll f v := by
  obtain ⟨κ, hκ⟩ := vel_e d
  have hsub (a b : Plane) : reflectVel d a - reflectVel d b = reflectVel d (a - b) :=
    ((velMap d).map_sub a b).symm
  have hadd (a b : Plane) : reflectVel d a + reflectVel d b = reflectVel d (a + b) :=
    ((velMap d).map_add a b).symm
  have hsmul (c : ℝ) (a : Plane) : c • reflectVel d a = reflectVel d (c • a) :=
    ((velMap d).map_smul c a).symm
  have he (θ : ℝ) : e θ = reflectVel d (e (κ - θ)) := by
    rw [hκ, sub_sub_cancel]
  unfold coll
  rw [← (vel_preserving d).integral_comp (vel_embedding d)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  let H (θ : ℝ) : ℝ := max ⟪v - w, e θ⟫_ℝ 0 *
      (f (v - ⟪v - w, e θ⟫_ℝ • e θ) * f (w + ⟪v - w, e θ⟫_ℝ • e θ) - f v * f w)
  have hH (θ : ℝ) : max ⟪reflectVel d v - reflectVel d w, e θ⟫_ℝ 0 *
      (f' (reflectVel d v - ⟪reflectVel d v - reflectVel d w, e θ⟫_ℝ • e θ) *
        f' (reflectVel d w + ⟪reflectVel d v - reflectVel d w, e θ⟫_ℝ • e θ) -
        f' (reflectVel d v) * f' (reflectVel d w)) = H (κ - θ) := by
    rw [he θ, hsub, vel_inner, hsmul, hsub, hadd, h, h, h, h]
  simp_rw [hH]
  change _ = ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), H θ
  have hper : Function.Periodic H (2 * Real.pi) := by
    intro θ
    have h2 : e (θ + 2 * Real.pi) = e θ := by
      rw [show θ + 2 * Real.pi = θ + Real.pi + Real.pi by ring, e_shift, e_shift, neg_neg]
    simp only [H, h2]
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [← intervalIntegral.integral_of_le h2pi, ← intervalIntegral.integral_of_le h2pi,
    intervalIntegral.integral_comp_sub_left H κ, sub_zero]
  have hq := hper.intervalIntegral_add_eq (κ - 2 * Real.pi) 0
  rwa [zero_add, sub_add_cancel] at hq

private noncomputable def Cc (A β : ℝ) : ℝ := K A β * (∫ w, γ β w) * (2 * Real.pi)

private lemma coll_bound {A β : ℝ} (hβ : 0 < β) {f : Plane → ℝ} (hf : Prof A β f) (v : Plane) :
    |coll f v| ≤ Cc A β * γ β v := by
  have hin (w : Plane) : ‖∫ θ in Ioc (0 : ℝ) (2 * Real.pi), max ⟪v - w, e θ⟫_ℝ 0 *
      (f (v - ⟪v - w, e θ⟫_ℝ • e θ) * f (w + ⟪v - w, e θ⟫_ℝ • e θ) - f v * f w)‖ ≤
      K A β * (γ β v * γ β w) * (2 * Real.pi) := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (s := Ioc (0 : ℝ) (2 * Real.pi)) (C := K A β * (γ β v * γ β w))
      (f := fun θ => max ⟪v - w, e θ⟫_ℝ 0 *
        (f (v - ⟪v - w, e θ⟫_ℝ • e θ) * f (w + ⟪v - w, e θ⟫_ℝ • e θ) - f v * f w))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) (fun θ _ => by
        have h1 := pair_bound hβ hf θ (v, w) (S θ (v, w)) (S_energy θ (v, w))
        have h2 := pair_bound hβ hf θ (v, w) (v, w) rfl
        simp only [B, S_fst, S_snd] at h1 h2
        rw [Real.norm_eq_abs, mul_sub, abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    refine h.trans_eq ?_
    rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  unfold coll
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (((γ_integrable hβ).const_mul (K A β * γ β v)).mul_const (2 * Real.pi))
    (ae_of_all _ fun w => (hin w).trans_eq (by ring))).trans_eq ?_
  rw [integral_mul_const, integral_const_mul]
  unfold Cc
  ring

private lemma coll_measurable {Y : Type*} [MeasurableSpace Y] {G : Y → Plane → ℝ}
    (hG : Measurable fun p : Y × Plane => G p.1 p.2) :
    Measurable fun p : Y × Plane => coll (G p.1) p.2 := by
  have he := e_continuous.measurable
  let α (q : ((Y × Plane) × Plane) × ℝ) : ℝ := ⟪q.1.1.2 - q.1.2, e q.2⟫_ℝ
  have hv : Measurable fun q : ((Y × Plane) × Plane) × ℝ => q.1.1.2 := measurable_fst.fst.snd
  have hw : Measurable fun q : ((Y × Plane) × Plane) × ℝ => q.1.2 := measurable_fst.snd
  have hy : Measurable fun q : ((Y × Plane) × Plane) × ℝ => q.1.1.1 := measurable_fst.fst.fst
  have hα : Measurable α := (hv.sub hw).inner (he.comp measurable_snd)
  have hαe : Measurable fun q => α q • e q.2 := hα.smul (he.comp measurable_snd)
  have h : Measurable fun q : ((Y × Plane) × Plane) × ℝ => max (α q) 0 *
      (G q.1.1.1 (q.1.1.2 - α q • e q.2) * G q.1.1.1 (q.1.2 + α q • e q.2) -
        G q.1.1.1 q.1.1.2 * G q.1.1.1 q.1.2) :=
    (hα.max measurable_const).mul (((hG.comp (hy.prodMk (hv.sub hαe))).mul
      (hG.comp (hy.prodMk (hw.add hαe)))).sub ((hG.comp (hy.prodMk hv)).mul
        (hG.comp (hy.prodMk hw))))
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))).integral_prod_right'.measurable

private lemma wave_reflect (k : ℕ) {a : ℝ} (ha : |a| = 1) (y : ℝ) :
    Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * (2 * a - y)) =
      Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * y) := by
  have h1 (y : ℝ) : Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * (2 - y)) =
      Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * y) := by
    have h : (2 * (k : ℝ) + 1) * (Real.pi / 2) * (2 - y) =
        ((2 * k + 1 : ℕ) : ℝ) * Real.pi - (2 * (k : ℝ) + 1) * (Real.pi / 2) * y := by
      push_cast
      ring
    rw [h, Real.sin_nat_mul_pi_sub, pow_add, pow_mul]
    simp
  rcases (abs_eq zero_le_one).mp ha with h | h
  · rw [h, mul_one, h1]
  · rw [h, show (2 * (k : ℝ) + 1) * (Real.pi / 2) * (2 * -1 - y) =
      -((2 * (k : ℝ) + 1) * (Real.pi / 2) * (2 - -y)) by ring, Real.sin_neg, h1, mul_neg,
      Real.sin_neg, neg_neg]

private lemma rect_finite (r : ℝ) :
    IsFiniteMeasure (volume.restrict {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  refine (measure_mono ?_).trans_lt
    (measure_closedBall_lt_top (μ := volume) (x := (0 : Plane)) (r := 1 + |r|))
  intro x hx
  have hx1 : |x 1| ≤ |r| := hx.2.trans (le_abs_self r)
  have hs : ‖x‖ ^ 2 = |x 0| ^ 2 + |x 1| ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
  have h : ‖x‖ ≤ 1 + |r| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [abs_nonneg r, abs_nonneg (x 0), abs_nonneg (x 1), hx.1]
  simpa [Metric.mem_closedBall, dist_zero_right] using h

private lemma fubini_mode {Q : ℝ → Plane → Plane → ℝ} {W : Plane → ℝ} (hW : Integrable W)
    (hQ : Measurable fun p : (ℝ × Plane) × Plane => Q p.1.1 p.1.2 p.2)
    (hQb : ∀ s x v, |Q s x v| ≤ W v) (r a t : ℝ) :
    (∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane,
      Real.sin (a * x 0) * ∫ s in Ioc 0 t, Q s (x - (t - s) • v) v) =
    ∫ s in Ioc 0 t, ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane,
      Real.sin (a * x 0) * Q s (x - (t - s) • v) v := by
  let ρ : Measure Plane := volume.restrict {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}
  let σ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hρ : IsFiniteMeasure ρ := rect_finite r
  have hσ : IsFiniteMeasure σ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hc (i : Fin 2) : Measurable fun v : Plane => v i :=
    (EuclideanSpace.proj i).continuous.measurable
  let N (q : (Plane × Plane) × ℝ) : ℝ :=
    Real.sin (a * q.1.1 0) * Q q.2 (q.1.1 - (t - q.2) • q.1.2) q.1.2
  have hNb (q : (Plane × Plane) × ℝ) : |N q| ≤ W q.1.2 := by
    dsimp only [N]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hQb _ _ _)
  have hNm : Measurable N := by
    have h1 : Measurable fun q : (Plane × Plane) × ℝ => Real.sin (a * q.1.1 0) :=
      Real.measurable_sin.comp (((hc 0).comp measurable_fst.fst).const_mul a)
    have h2 : Measurable fun q : (Plane × Plane) × ℝ =>
        ((q.2, q.1.1 - (t - q.2) • q.1.2), q.1.2) :=
      (measurable_snd.prodMk (measurable_fst.fst.sub
        ((measurable_const.sub measurable_snd).smul measurable_fst.snd))).prodMk measurable_fst.snd
    exact h1.mul (hQ.comp h2)
  have hN : Integrable N ((ρ.prod volume).prod σ) := by
    have hd : Integrable (fun q : (Plane × Plane) × ℝ => W q.1.2) ((ρ.prod volume).prod σ) :=
      Integrable.comp_fst (hW.comp_snd ρ) σ
    exact hd.mono' hNm.aestronglyMeasurable
      (ae_of_all _ fun q => (Real.norm_eq_abs (N q)).trans_le (hNb q))
  have h₁ : (∫ q, N q ∂((ρ.prod volume).prod σ)) =
      ∫ x, (∫ v : Plane, (∫ s, N ((x, v), s) ∂σ)) ∂ρ := by
    rw [integral_prod _ hN, integral_prod _ hN.integral_prod_left]
  have hslice (s : ℝ) : Integrable (fun p : Plane × Plane => N (p, s)) (ρ.prod volume) :=
    slab_integrable ρ hW (hNm.comp (measurable_id.prodMk measurable_const)) fun p => hNb (p, s)
  have h₂ : (∫ q, N q ∂((ρ.prod volume).prod σ)) =
      ∫ s, (∫ x, (∫ v : Plane, N ((x, v), s)) ∂ρ) ∂σ := by
    rw [integral_prod_symm _ hN]
    exact integral_congr_ae (ae_of_all _ fun s => integral_prod _ (hslice s))
  refine Eq.trans ?_ (h₁.symm.trans h₂)
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun v => ?_))
  exact (integral_const_mul _ _).symm

private lemma shift_mode {r : ℝ} (hr : 0 < r) {q : Plane → Plane → ℝ} {W : Plane → ℝ}
    (hW : Integrable W) (hq : Measurable fun p : Plane × Plane => q p.1 p.2)
    (hqb : ∀ x v, |q x v| ≤ W v)
    (hs : ∀ x v, ∀ d : Fin 2, ∀ b : ℝ, |b| = (if d = 0 then 1 else r) →
      q (reflectPos d b x) (reflectVel d v) = q x v) (k : ℕ) (τ : ℝ) :
    (∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane,
      Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * x 0) * q (x - τ • v) v) =
    ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane,
      Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * (x 0 + τ * v 0)) * q x v := by
  let a : ℝ := (2 * (k : ℝ) + 1) * (Real.pi / 2)
  have hc (i : Fin 2) : Measurable fun v : Plane => v i :=
    (EuclideanSpace.proj i).continuous.measurable
  let Φ (x v : Plane) : ℝ := Real.sin (a * (x 0 + τ * v 0)) * q x v
  have hΦ : Measurable fun p : Plane × Plane => Φ p.1 p.2 := by
    have h1 : Measurable fun p : Plane × Plane => Real.sin (a * (p.1 0 + τ * p.2 0)) :=
      Real.measurable_sin.comp ((((hc 0).comp measurable_fst).add
        (((hc 0).comp measurable_snd).const_mul τ)).const_mul a)
    exact h1.mul hq
  have hΦb (x v : Plane) : |Φ x v| ≤ W v := by
    dsimp only [Φ]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hqb _ _)
  have hinv : ∀ x v, ∀ d : Fin 2, ∀ b : ℝ, |b| = (if d = 0 then 1 else r) →
      Φ (reflectPos d b x) (reflectVel d v) = Φ x v := by
    intro x v d b hb
    dsimp only [Φ]
    rw [hs x v d b hb]
    congr 1
    by_cases hd : d = 0
    · subst hd
      have hb1 : |b| = 1 := by simpa using hb
      have hp : reflectPos 0 b x 0 = 2 * b - x 0 := by simp [reflectPos]; ring
      rw [hp, vel_same, show 2 * b - x 0 + τ * -v 0 = 2 * b - (x 0 + τ * v 0) by ring]
      exact wave_reflect k hb1 _
    · have hp : reflectPos d b x 0 = x 0 := by simp [reflectPos, Ne.symm hd]
      rw [hp, vel_ne (Ne.symm hd)]
  refine Eq.trans ?_ (box_shift hr hΦ hW hΦb hinv (-τ))
  refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun v => ?_))
  dsimp only [Φ]
  have h1 : x + -τ • v = x - τ • v := by module
  have h2 : (x + -τ • v) 0 + τ * v 0 = x 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h2, h1]

private lemma weak_all {r c A β t : ℝ} (hr : 0 < r) (hβ : 0 < β) (k : ℕ)
    {F : ℝ → Plane → Plane → ℝ}
    (hm : Measurable fun p : ℝ × Plane × Plane => F p.1 p.2.1 p.2.2)
    (hF : ∀ s x v, 0 ≤ F s x v ∧ F s x v ≤ A * Real.exp (-β * ‖v‖ ^ 2))
    (hs : ∀ s x v, ∀ d : Fin 2, ∀ a : ℝ, |a| = (if d = 0 then 1 else r) →
      F s (reflectPos d a x) (reflectVel d v) = F s x v) :
    (∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane,
      Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * x 0) *
        ∫ s in Ioc 0 t, c * coll (F s (x - (t - s) • v)) v) =
    ∫ s in Ioc 0 t, ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane, ∫ w : Plane,
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
        c * (max ⟪v - w, e θ⟫_ℝ 0 * (F s x v * F s x w)) *
          (Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) *
              (x 0 + (t - s) * (v - ⟪v - w, e θ⟫_ℝ • e θ) 0)) -
            Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * (x 0 + (t - s) * v 0))) := by
  let W (v : Plane) : ℝ := |c| * (Cc A β * γ β v)
  have hW : Integrable W := ((γ_integrable hβ).const_mul _).const_mul _
  have hc (i : Fin 2) : Measurable fun v : Plane => v i :=
    (EuclideanSpace.proj i).continuous.measurable
  have hprof (s : ℝ) (x : Plane) : Prof A β (F s x) :=
    ⟨hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)), hF s x⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ → Plane → Plane → ℝ, ∀ s x v, Q s x v = c * coll (F s x) v :=
    ⟨fun s x v => c * coll (F s x) v, fun _ _ _ => rfl⟩
  have hQm : Measurable fun p : (ℝ × Plane) × Plane => Q p.1.1 p.1.2 p.2 := by
    simp only [hQdef]
    exact (coll_measurable (G := fun y : ℝ × Plane => F y.1 y.2)
      (hm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).const_mul c
  have hQb (s : ℝ) (x v : Plane) : |Q s x v| ≤ W v := by
    rw [hQdef, abs_mul]
    exact mul_le_mul_of_nonneg_left (coll_bound hβ (hprof s x) v) (abs_nonneg c)
  have hQs (s : ℝ) : ∀ x v, ∀ d : Fin 2, ∀ b : ℝ, |b| = (if d = 0 then 1 else r) →
      Q s (reflectPos d b x) (reflectVel d v) = Q s x v := by
    intro x v d b hb
    rw [hQdef, hQdef, coll_reflect d (fun u => hs s x u d b hb)]
  have hQsm (s : ℝ) : Measurable fun p : Plane × Plane => Q s p.1 p.2 := by
    have h2 : Measurable fun p : Plane × Plane => ((s, p.1), p.2) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact hQm.comp h2
  simp only [← hQdef]
  rw [fubini_mode hW hQm hQb]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [shift_mode hr hW (hQsm s) (hQb s) (hQs s) k (t - s)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have hφ : Measurable fun v : Plane =>
      Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * (x 0 + (t - s) * v 0)) :=
    Real.measurable_sin.comp ((((hc 0).const_mul (t - s)).const_add (x 0)).const_mul _)
  have hv := velocity_weak hβ (hprof s x) hφ (fun v => Real.abs_sin_le_one _)
  have hcomm (v : Plane) :
      Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * (x 0 + (t - s) * v 0)) * Q s x v =
      c * (Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * (x 0 + (t - s) * v 0)) *
        coll (F s x) v) := by
    rw [hQdef]
    ring
  simp_rw [hcomm]
  rw [integral_const_mul, hv]
  simp_rw [← integral_const_mul, ← mul_assoc]

theorem weak_form : OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro r c A β hr hβ k F hF t ht
  let G (s : ℝ) : Plane → Plane → ℝ := F (max s 0)
  have hG (s : ℝ) (hs : s ∈ Ioc 0 t) : G s = F s := by
    dsimp only [G]
    rw [max_eq_left hs.1.le]
  have hpos (s : ℝ) : 0 ≤ max s 0 := le_max_right _ _
  have h := weak_all (c := c) (t := t) (F := G) hr hβ k
    (hF.1.comp ((measurable_fst.max measurable_const).prodMk measurable_snd))
    (fun s x v => ⟨hF.2.1 _ (hpos s) x v, hF.2.2.1 _ (hpos s) x v⟩)
    (fun s x v d a ha => hF.2.2.2.1 _ (hpos s) x v d a ha)
  have hl : collisionMode r c k F t =
      ∫ x in {x : Plane | |x 0| ≤ 1 ∧ |x 1| ≤ r}, ∫ v : Plane,
        Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2) * x 0) *
          ∫ s in Ioc 0 t, c * coll (G s (x - (t - s) • v)) v := by
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun v => ?_))
    change Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 * x 0)) *
      (∫ s in (0 : ℝ)..t, c * coll (F s (x - (t - s) • v)) v) = _
    rw [intervalIntegral.integral_of_le ht, ← mul_assoc]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [hG s hs]
  rw [hl, h]
  unfold weakMode
  rw [intervalIntegral.integral_of_le ht]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  dsimp only
  rw [hG s hs]
  rfl

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 :=
  OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2.weak_form
