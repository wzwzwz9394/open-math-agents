import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Narrow step: anisotropic dilation of one cell of the tree (dir_facts, cell), few cells through
-- each point by stickiness, and summation over the cells with a large shaded mass.

namespace OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3

open MeasureTheory Metric Module
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1 (mem_tube sum_volume_le)
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1 (tube_vol count inner3 small_pow)
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1 (fin_facts mass_real)

/-- Anisotropic dilation: expansion by `1 / (8 r)` across `v₀`, contraction by `1 / 8` along `v₀`. -/
noncomputable def D (v₀ : (EuclideanSpace ℝ (Fin 3))) (r : ℝ) (x : (EuclideanSpace ℝ (Fin 3))) : (EuclideanSpace ℝ (Fin 3)) :=
  (1 / 8 : ℝ) • (r⁻¹ • x + ((1 - r⁻¹) * inner ℝ v₀ x) • v₀)

/-- The inverse dilation, as a linear map. -/
noncomputable def G (v₀ : (EuclideanSpace ℝ (Fin 3))) (r : ℝ) : (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)) where
  toFun y := (8 : ℝ) • (r • y + ((1 - r) * inner ℝ v₀ y) • v₀)
  map_add' x y := by rw [inner_add_right]; module
  map_smul' t x := by rw [real_inner_smul_right, RingHom.id_apply]; module

theorem G_apply (v₀ : (EuclideanSpace ℝ (Fin 3))) (r : ℝ) (y : (EuclideanSpace ℝ (Fin 3))) :
    G v₀ r y = (8 : ℝ) • (r • y + ((1 - r) * inner ℝ v₀ y) • v₀) := rfl

theorem D_add (v₀ : (EuclideanSpace ℝ (Fin 3))) (r : ℝ) (x y : (EuclideanSpace ℝ (Fin 3))) : D v₀ r (x + y) = D v₀ r x + D v₀ r y := by
  simp only [D]; rw [inner_add_right]; module

theorem D_smul (v₀ : (EuclideanSpace ℝ (Fin 3))) (r t : ℝ) (x : (EuclideanSpace ℝ (Fin 3))) : D v₀ r (t • x) = t • D v₀ r x := by
  simp only [D]; rw [real_inner_smul_right]; module

theorem D_sub (v₀ : (EuclideanSpace ℝ (Fin 3))) (r : ℝ) (x y : (EuclideanSpace ℝ (Fin 3))) : D v₀ r (x - y) = D v₀ r x - D v₀ r y := by
  simp only [D]; rw [inner_sub_right]; module

theorem inner_self_one {v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) : inner ℝ v₀ v₀ = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, h0, one_pow]

theorem D_G {v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) {r : ℝ} (hr : 0 < r) (y : (EuclideanSpace ℝ (Fin 3))) : D v₀ r (G v₀ r y) = y := by
  rw [G_apply, D_smul, D_add, D_smul, D_smul]
  simp only [D]
  rw [inner_self_one h0]
  match_scalars <;> field_simp <;> ring

theorem G_D {v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) {r : ℝ} (hr : 0 < r) (x : (EuclideanSpace ℝ (Fin 3))) : G v₀ r (D v₀ r x) = x := by
  rw [G_apply]
  simp only [D]
  rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_self_one h0]
  match_scalars <;> field_simp <;> ring

theorem G_det {v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) (r : ℝ) : LinearMap.det (G v₀ r) = 512 * r ^ 2 := by
  have hs : v₀ 0 * v₀ 0 + v₀ 1 * v₀ 1 + v₀ 2 * v₀ 2 = 1 := by
    rw [← inner3, inner_self_one h0]
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (G v₀ r) =
      Matrix.of fun i j => 8 * (r * (if i = j then 1 else 0) + (1 - r) * v₀ j * v₀ i) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [G_apply, EuclideanSpace.inner_single_right, PiLp.single_apply]
    split_ifs <;> ring
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, hM, Matrix.det_fin_three]
  simp
  linear_combination (512 * r ^ 2 * (1 - r)) * hs

theorem D_norm {v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (x : (EuclideanSpace ℝ (Fin 3))) :
    ‖D v₀ r x‖ ≤ ‖x‖ / (8 * r) ∧
      ‖x‖ ^ 2 - inner ℝ v₀ x ^ 2 ≤ (8 * r * ‖D v₀ r x‖) ^ 2 := by
  have e : D v₀ r x = (1 / (8 * r)) • (x - ((1 - r) * inner ℝ v₀ x) • v₀) := by
    simp only [D]
    match_scalars <;> field_simp
    ring
  have h1 : ‖x - ((1 - r) * inner ℝ v₀ x) • v₀‖ ^ 2 = ‖x‖ ^ 2 - (1 - r ^ 2) * inner ℝ v₀ x ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, h0, real_inner_smul_right, real_inner_comm, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have h2 : ‖D v₀ r x‖ = ‖x - ((1 - r) * inner ℝ v₀ x) • v₀‖ / (8 * r) := by
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  have hq := sq_nonneg (inner ℝ v₀ x)
  constructor
  · rw [h2]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h1]
    nlinarith [mul_nonneg (show 0 ≤ 1 - r ^ 2 by nlinarith) hq]
  · rw [h2, mul_div_cancel₀ _ (by positivity), h1]
    nlinarith [mul_nonneg (sq_nonneg r) hq]

/-- Normalisation. -/
noncomputable def nz (e : (EuclideanSpace ℝ (Fin 3))) : (EuclideanSpace ℝ (Fin 3)) := ‖e‖⁻¹ • e

theorem nz_norm {e : (EuclideanSpace ℝ (Fin 3))} (h : 0 < ‖e‖) : ‖nz e‖ = 1 := by
  rw [nz, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']

theorem nz_smul {t : ℝ} (ht : 0 < t) (e : (EuclideanSpace ℝ (Fin 3))) : nz (t • e) = nz e := by
  rw [nz, nz, norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul]
  congr 1
  field_simp

theorem nz_unit {e : (EuclideanSpace ℝ (Fin 3))} (h : ‖e‖ = 1) : nz e = e := by
  rw [nz, h, inv_one, one_smul]

theorem nz_near {e v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) (he : ‖e - v₀‖ ≤ 1 / 32) : ‖nz e - v₀‖ ≤ 1 / 10 := by
  have h1 : |‖e‖ - 1| ≤ 1 / 32 := by
    have := (abs_norm_sub_norm_le e v₀).trans he; rwa [h0] at this
  have hp : 0 < ‖e‖ := by linarith [(abs_le.mp h1).1]
  have h2 : ‖nz e - e‖ ≤ 1 / 32 := by
    have : nz e - e = (‖e‖⁻¹ - 1) • e := by rw [nz]; module
    rw [this, norm_smul, Real.norm_eq_abs, ← abs_of_pos hp, ← abs_mul, abs_of_pos hp, sub_mul,
      inv_mul_cancel₀ hp.ne', one_mul, abs_sub_comm]
    exact h1
  have := norm_sub_le_norm_sub_add_norm_sub (nz e) e v₀
  linarith

theorem nz_upper {e f v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) (he : ‖e - v₀‖ ≤ 1 / 32) (hf : ‖f - v₀‖ ≤ 1 / 32) :
    ‖nz e - nz f‖ ≤ 3 * ‖e - f‖ := by
  have h1 : |‖e‖ - 1| ≤ 1 / 32 := by
    have := (abs_norm_sub_norm_le e v₀).trans he; rwa [h0] at this
  have h2 : |‖f‖ - 1| ≤ 1 / 32 := by
    have := (abs_norm_sub_norm_le f v₀).trans hf; rwa [h0] at this
  have hp : 0 < ‖e‖ := by linarith [(abs_le.mp h1).1]
  have hq : 0 < ‖f‖ := by linarith [(abs_le.mp h2).1]
  have h3 : ‖e‖ • (nz e - nz f) = (e - f) + ((‖f‖ - ‖e‖) * ‖f‖⁻¹) • f := by
    simp only [nz]
    match_scalars <;> field_simp
    ring
  have h4 : ‖e‖ * ‖nz e - nz f‖ ≤ 2 * ‖e - f‖ := by
    have h5 := congrArg norm h3
    rw [norm_smul, norm_norm] at h5
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc, inv_mul_cancel₀ hq.ne', mul_one,
      Real.norm_eq_abs, abs_sub_comm]
    linarith [abs_norm_sub_norm_le e f]
  nlinarith [(abs_le.mp h1).1, norm_nonneg (nz e - nz f), norm_nonneg (e - f)]

theorem nz_lower {e f v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) (he : ‖e - v₀‖ ≤ 1 / 32) (hf : ‖f - v₀‖ ≤ 1 / 32)
    (hq : |inner ℝ v₀ (e - f)| ≤ ‖e - f‖ / 16) : ‖e - f‖ / 2 ≤ ‖nz e - nz f‖ := by
  have h1 : |‖e‖ - 1| ≤ 1 / 32 := by
    have := (abs_norm_sub_norm_le e v₀).trans he; rwa [h0] at this
  have h2 : |‖f‖ - 1| ≤ 1 / 32 := by
    have := (abs_norm_sub_norm_le f v₀).trans hf; rwa [h0] at this
  rw [abs_le] at h1 h2
  have hp : 0 < ‖e‖ := by linarith
  have hq' : 0 < ‖f‖ := by linarith
  have k1 : (‖e‖ - ‖f‖) * (‖e‖ + ‖f‖) = inner ℝ (e + f) (e - f) := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm e f]
    ring
  have k2 : inner ℝ (e + f) (e - f) = 2 * inner ℝ v₀ (e - f) +
      inner ℝ ((e - v₀) + (f - v₀)) (e - f) := by
    rw [← real_inner_smul_left, ← inner_add_left]
    congr 1
    module
  have k3 : |inner ℝ (e + f) (e - f)| ≤ 3 / 16 * ‖e - f‖ := by
    rw [k2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := abs_real_inner_le_norm ((e - v₀) + (f - v₀)) (e - f)
    have h3 := norm_add_le (e - v₀) (f - v₀)
    nlinarith [norm_nonneg (e - f)]
  rw [← k1, abs_mul, abs_of_pos (by linarith : 0 < ‖e‖ + ‖f‖)] at k3
  have k4 : |‖e‖ - ‖f‖| ≤ ‖e - f‖ / 8 := by
    nlinarith [abs_nonneg (‖e‖ - ‖f‖), norm_nonneg (e - f)]
  have h3 : e - f = ‖e‖ • (nz e - nz f) + ((‖e‖ - ‖f‖) * ‖f‖⁻¹) • f := by
    simp only [nz]
    match_scalars <;> field_simp
    ring
  have h5 : ‖e - f‖ ≤ ‖e‖ * ‖nz e - nz f‖ + |‖e‖ - ‖f‖| := by
    conv_lhs => rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_norm, norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc,
      inv_mul_cancel₀ hq'.ne', mul_one, Real.norm_eq_abs]
  nlinarith [norm_nonneg (nz e - nz f)]

/-- The direction map of the rescaling and its properties in a small cap. -/
theorem dir_facts {v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (∀ v : (EuclideanSpace ℝ (Fin 3)), ‖v‖ = 1 → ‖v - v₀‖ ≤ r / 32 →
      0 < ‖D v₀ r v‖ ∧ ‖D v₀ r v‖ ≤ 1 ∧ ‖nz (D v₀ r v) - v₀‖ ≤ 1 / 10 ∧
        nz (G v₀ r (nz (D v₀ r v))) = v) ∧
    ∀ v w : (EuclideanSpace ℝ (Fin 3)), ‖v‖ = 1 → ‖w‖ = 1 → ‖v - v₀‖ ≤ r / 32 → ‖w - v₀‖ ≤ r / 32 →
      ‖nz (D v₀ r v) - nz (D v₀ r w)‖ ≤ 3 * (‖v - w‖ / r) ∧
      ‖v - w‖ / (8 * r) ≤ ‖nz (D v₀ r v) - nz (D v₀ r w)‖ := by
  have hD0 : (8 : ℝ) • D v₀ r v₀ = v₀ := by
    simp only [D]
    rw [inner_self_one h0]
    match_scalars
    field_simp
    ring
  have hn : ∀ v : (EuclideanSpace ℝ (Fin 3)), nz ((8 : ℝ) • D v₀ r v) = nz (D v₀ r v) := fun v => nz_smul (by norm_num) _
  have hsub : ∀ v w : (EuclideanSpace ℝ (Fin 3)), ‖(8 : ℝ) • D v₀ r v - (8 : ℝ) • D v₀ r w‖ = 8 * ‖D v₀ r (v - w)‖ := by
    intro v w
    rw [← smul_sub, ← D_sub, norm_smul]
    norm_num
  have hnear : ∀ v : (EuclideanSpace ℝ (Fin 3)), ‖v - v₀‖ ≤ r / 32 → ‖(8 : ℝ) • D v₀ r v - v₀‖ ≤ 1 / 32 := by
    intro v hv
    have h1 := hsub v v₀
    rw [hD0] at h1
    rw [h1]
    have h2 := (D_norm h0 hr hr1 (v - v₀)).1
    have h3 : ‖v - v₀‖ / (8 * r) ≤ (r / 32) / (8 * r) := by gcongr
    have h4 : (r / 32) / (8 * r) = 1 / 256 := by field_simp; norm_num
    linarith
  constructor
  · intro v hv hvv
    have h1 := hnear v hvv
    have h2 : |‖(8 : ℝ) • D v₀ r v‖ - 1| ≤ 1 / 32 := by
      have := (abs_norm_sub_norm_le _ _).trans h1; rwa [h0] at this
    rw [norm_smul, abs_le] at h2
    norm_num at h2
    have hp : 0 < ‖D v₀ r v‖ := by linarith
    refine ⟨hp, by linarith, ?_, ?_⟩
    · rw [← hn]; exact nz_near h0 h1
    · rw [show nz (D v₀ r v) = ‖D v₀ r v‖⁻¹ • D v₀ r v from rfl, map_smul, G_D h0 hr,
        nz_smul (inv_pos.mpr hp), nz_unit hv]
  · intro v w hv hw hvv hww
    have h1 := hnear v hvv
    have h2 := hnear w hww
    obtain ⟨h3, h4⟩ := D_norm h0 hr hr1 (v - w)
    have hq : |inner ℝ v₀ (v - w)| ≤ ‖v - w‖ / 32 := by
      have hz : inner ℝ (v + w) (v - w) = (0 : ℝ) := by
        rw [real_inner_add_sub_eq_zero_iff, hv, hw]
      have hin : inner ℝ v₀ (v - w) = -(1 / 2) * inner ℝ ((v - v₀) + (w - v₀)) (v - w) := by
        have : (v - v₀) + (w - v₀) = (v + w) - (2 : ℝ) • v₀ := by module
        rw [this, inner_sub_left, hz, real_inner_smul_left]
        ring
      rw [hin, abs_mul]
      have k1 := abs_real_inner_le_norm ((v - v₀) + (w - v₀)) (v - w)
      have k2 := norm_add_le (v - v₀) (w - v₀)
      have k3 : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
      rw [k3]
      nlinarith [norm_nonneg (v - w)]
    have hinn : inner ℝ v₀ ((8 : ℝ) • D v₀ r v - (8 : ℝ) • D v₀ r w) = inner ℝ v₀ (v - w) := by
      rw [← smul_sub, ← D_sub]
      simp only [D]
      rw [smul_smul, real_inner_smul_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, inner_self_one h0]
      ring
    have hlow : ‖v - w‖ / (2 * r) ≤ 8 * ‖D v₀ r (v - w)‖ := by
      rw [div_le_iff₀ (by positivity)]
      refine le_of_sq_le_sq ?_ (by positivity)
      have k1 : inner ℝ v₀ (v - w) ^ 2 ≤ (‖v - w‖ / 32) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq 2
      nlinarith [sq_nonneg ‖v - w‖]
    have hlow1 : ‖v - w‖ / 2 ≤ 8 * ‖D v₀ r (v - w)‖ := by
      refine le_trans ?_ hlow
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by linarith)
    rw [← hn v, ← hn w]
    constructor
    · refine (nz_upper h0 h1 h2).trans ?_
      rw [hsub]
      have : ‖v - w‖ / (8 * r) = ‖v - w‖ / r / 8 := by field_simp
      linarith
    · refine le_trans ?_ (nz_lower h0 h1 h2 ?_)
      · rw [hsub]
        have e1 : ‖v - w‖ / (8 * r) = ‖v - w‖ / (2 * r) / 4 := by field_simp; ring
        have : 0 ≤ ‖v - w‖ / (2 * r) := by positivity
        rw [e1]
        linarith
      · rw [hinn, hsub]
        linarith


theorem preim_vol {v₀ : (EuclideanSpace ℝ (Fin 3))} (h0 : ‖v₀‖ = 1) {r : ℝ} (hr : 0 < r) (p : (EuclideanSpace ℝ (Fin 3))) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    volume.real {x | p + G v₀ r x ∈ S} = volume.real S / (512 * r ^ 2) := by
  have hdet : LinearMap.det (G v₀ r) ≠ 0 := by rw [G_det h0]; positivity
  have e : {x | p + G v₀ r x ∈ S} = (G v₀ r) ⁻¹' ((fun x => p + x) ⁻¹' S) := rfl
  rw [Measure.real, e, Measure.addHaar_preimage_linearMap volume hdet, measure_preimage_add, G_det h0,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity), Measure.real]
  field_simp

set_option maxHeartbeats 1000000 in
/-- The estimate for one cell of the tree, by anisotropic dilation. `d` is the scale of the family,
`δ` is the scale after the dilation. -/
theorem cell {ε ζ' η' δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (HQ : ∀ (u : (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)))
      (c : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ))),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η' * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w) →
      (∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w →
        ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j) →
      (∀ j : ℕ, ∀ v ∈ V, δ ^ ζ' * ((1 / 2) ^ j / δ) ^ 2 ≤
        ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ)) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))
    {d r z : ℝ} {M : ℕ} (hd : 0 < d) (hr : r = 32 * (1 / 2) ^ M) (hr1 : r ≤ 1)
    (hδd : δ = d / (8 * r)) (V : Finset (EuclideanSpace ℝ (Fin 3))) (a : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))) (Y : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3))) (c : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ)))
    (hV : ∀ v ∈ V, ‖v‖ = 1) (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → d ≤ ‖v - w‖)
    (hY : ∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ Metric.thickening d (affineSegment ℝ (a v) (a v + v)))
    (t1 : ∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + 1) v = c (j + 1) w → c j v = c j w)
    (t2 : ∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c j v = c j w →
        ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j)
    (t3 : ∀ j : ℕ, ∀ v ∈ V, d ^ z * ((1 / 2) ^ j / d) ^ 2 ≤
        ({w | w ∈ V ∧ c j w = c j v}.ncard : ℝ))
    (hz : δ ^ ζ' * 65536 ≤ d ^ z) (v₀ : (EuclideanSpace ℝ (Fin 3))) (hv₀ : v₀ ∈ V) (T : Finset (EuclideanSpace ℝ (Fin 3)))
    (hT : ∀ w, w ∈ T ↔ w ∈ V ∧ c M w = c M v₀)
    (hmass : 8 * δ ^ η' * (T.card : ℝ) * d ^ 2 ≤ ∑ v ∈ T, volume.real (Y v)) :
    8 * δ ^ ε * (T.card : ℝ) * d ^ 2 ≤ volume.real (⋃ v ∈ T, Y v) := by
  classical
  have hs : (0 : ℝ) < (1 / 2) ^ M := by positivity
  have hr0 : 0 < r := by rw [hr]; positivity
  have hsr : (1 / 2 : ℝ) ^ M = r / 32 := by rw [hr]; ring
  have hdδ : d = 8 * r * δ := by rw [hδd]; field_simp
  have h0 := hV v₀ hv₀
  obtain ⟨F1, F2⟩ := dir_facts h0 hr0 hr1
  have hTV : ∀ v ∈ T, v ∈ V := fun v hv => ((hT v).mp hv).1
  have hTn : ∀ v ∈ T, ‖v - v₀‖ ≤ r / 32 ∧ ‖a v - a v₀‖ ≤ r / 32 := by
    intro v hv
    have := t2 M v₀ hv₀ v (hTV v hv) ((hT v).mp hv).2.symm
    rwa [hsr] at this
  have hnest : ∀ j : ℕ, ∀ v ∈ V, ∀ w ∈ V, c (j + M) v = c (j + M) w → c M v = c M w := by
    intro j
    induction j with
    | zero => intro v _ w _ h; simpa using h
    | succ j ih =>
      intro v hv w hw h
      rw [Nat.add_right_comm] at h
      exact ih v hv w hw (t1 _ v hv w hw h)
  obtain ⟨φ, hφ⟩ : ∃ φ : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), ∀ v, φ v = nz (D v₀ r v) := ⟨_, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)), ∀ v, ψ v = nz (G v₀ r v) := ⟨_, fun _ => rfl⟩
  have hinv : ∀ v ∈ T, ψ (φ v) = v := by
    intro v hv
    rw [hψ, hφ]
    exact (F1 v (hV v (hTV v hv)) (hTn v hv).1).2.2.2
  have hinj : Set.InjOn φ T := fun v hv w hw h => by
    rw [← hinv v hv, ← hinv w hw, h]
  have hup : ∀ v ∈ T, ∀ w ∈ T, ‖φ v - φ w‖ ≤ 3 * (‖v - w‖ / r) ∧
      ‖v - w‖ / (8 * r) ≤ ‖φ v - φ w‖ := by
    intro v hv w hw
    rw [hφ, hφ]
    exact F2 v w (hV v (hTV v hv)) (hV w (hTV w hw)) (hTn v hv).1 (hTn w hw).1
  let V' : Finset (EuclideanSpace ℝ (Fin 3)) := T.image φ
  let a' : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)) := fun y => D v₀ r (a (ψ y) - a v₀)
  let Y' : (EuclideanSpace ℝ (Fin 3)) → Set (EuclideanSpace ℝ (Fin 3)) := fun y => {x | a v₀ + G v₀ r x ∈ Y (ψ y)}
  let c' : ℕ → (EuclideanSpace ℝ (Fin 3)) → ((Fin 3 → ℤ) × (Fin 3 → ℤ)) := fun j y => c (j + M) (ψ y)
  have ea : ∀ v ∈ T, a' (φ v) = D v₀ r (a v - a v₀) := fun v hv => by simp only [a', hinv v hv]
  have eY : ∀ v ∈ T, Y' (φ v) = {x | a v₀ + G v₀ r x ∈ Y v} := fun v hv => by
    simp only [Y', hinv v hv]
  have ec : ∀ j, ∀ v ∈ T, c' j (φ v) = c (j + M) v := fun j v hv => by simp only [c', hinv v hv]
  have hcard : (V'.card : ℝ) = T.card := by
    exact_mod_cast Finset.card_image_of_injOn hinj
  have hV' : ∀ y ∈ V', ‖y‖ = 1 ∧ y ∈ closedBall v₀ (1 / 10 : ℝ) := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨f1, _, f3, _⟩ := F1 v (hV v (hTV v hv)) (hTn v hv).1
    rw [hφ, mem_closedBall, dist_eq_norm]
    exact ⟨nz_norm f1, f3⟩
  have hY' : ∀ y ∈ V', MeasurableSet (Y' y) ∧
      Y' y ⊆ thickening δ (affineSegment ℝ (a' y) (a' y + y)) := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨f1, f2, _, _⟩ := F1 v (hV v (hTV v hv)) (hTn v hv).1
    obtain ⟨g1, g2⟩ := hY v (hTV v hv)
    rw [eY v hv, ea v hv]
    constructor
    · exact ((G v₀ r).continuous_of_finiteDimensional.measurable.const_add (a v₀)) g1
    · intro x hx
      obtain ⟨t, k0, k1, k2⟩ := mem_tube.mp (g2 hx)
      refine mem_tube.mpr ⟨t * ‖D v₀ r v‖, by positivity, ?_, ?_⟩
      · calc t * ‖D v₀ r v‖ ≤ 1 * 1 := by gcongr
          _ = 1 := one_mul 1
      · have e1 : (t * ‖D v₀ r v‖) • φ v = t • D v₀ r v := by
          rw [hφ, nz, smul_smul, mul_assoc, mul_inv_cancel₀ f1.ne', mul_one]
        have e2 : x - (D v₀ r (a v - a v₀) + (t * ‖D v₀ r v‖) • φ v) =
            D v₀ r (a v₀ + G v₀ r x - (a v + t • v)) := by
          rw [e1]
          have e3 : a v₀ + G v₀ r x - (a v + t • v) = G v₀ r x - (a v - a v₀) - t • v := by abel
          rw [e3, D_sub v₀ r (G v₀ r x - (a v - a v₀)), D_sub v₀ r (G v₀ r x), D_G h0 hr0, D_smul]
          abel
        rw [e2, hδd]
        refine (D_norm h0 hr0 hr1 _).1.trans_lt ?_
        exact div_lt_div_of_pos_right k2 (by positivity)
  obtain ⟨hf', hU'⟩ := fin_facts hδ hδ1 (fun y hy => (hV' y hy).1) hY'
  have key := HQ v₀ V' a' Y' c' h0 hV'
    (by
      intro y hy y₁ hy₁ hne
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy₁
      have hvw : v ≠ w := fun h => hne (by rw [h])
      refine le_trans ?_ (hup v hv w hw).2
      rw [hδd]
      exact div_le_div_of_nonneg_right (hsep v (hTV v hv) w (hTV w hw) hvw) (by positivity))
    (by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      rw [ea v hv, mem_closedBall_zero_iff]
      refine (D_norm h0 hr0 hr1 _).1.trans ?_
      rw [div_le_iff₀ (by positivity)]
      linarith [(hTn v hv).2]) hY'
    (by
      rw [mass_real hf', Finset.sum_image hinj]
      have e1 : ∑ v ∈ T, volume.real (Y' (φ v)) = (∑ v ∈ T, volume.real (Y v)) / (512 * r ^ 2) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [eY v hv, preim_vol h0 hr0]
      rw [e1, le_div_iff₀ (by positivity), hcard]
      refine le_trans (le_of_eq ?_) hmass
      rw [hdδ]
      ring)
    (by
      intro j y hy y₁ hy₁ h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy₁
      rw [ec _ v hv, ec _ w hw] at h ⊢
      rw [Nat.add_right_comm] at h
      exact t1 _ v (hTV v hv) w (hTV w hw) h)
    (by
      intro j y hy y₁ hy₁ h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy₁
      rw [ec _ v hv, ec _ w hw] at h
      obtain ⟨k1, k2⟩ := t2 _ v (hTV v hv) w (hTV w hw) h
      rw [pow_add, hsr] at k1 k2
      have hj : (0 : ℝ) < (1 / 2) ^ j := by positivity
      constructor
      · refine (hup w hw v hv).1.trans ?_
        have : ‖w - v‖ / r ≤ (1 / 2) ^ j / 32 := by
          rw [div_le_iff₀ hr0]; linarith
        linarith
      · rw [ea v hv, ea w hw, ← D_sub]
        refine (D_norm h0 hr0 hr1 _).1.trans ?_
        have e : a w - a v₀ - (a v - a v₀) = a w - a v := by abel
        rw [e, div_le_iff₀ (by positivity)]
        have : 0 < (1 / 2 : ℝ) ^ j * r := by positivity
        linarith)
    (by
      intro j y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have h1 := t3 (j + M) v (hTV v hv)
      have h2 : ({w | w ∈ V ∧ c (j + M) w = c (j + M) v}.ncard : ℝ) ≤
          ({w | w ∈ V' ∧ c' j w = c' j (φ v)}.ncard : ℝ) := by
        refine Nat.cast_le.mpr ?_
        have hmem : ∀ w ∈ {w | w ∈ V ∧ c (j + M) w = c (j + M) v}, w ∈ T := fun w hw =>
          (hT w).mpr ⟨hw.1, (hnest j w hw.1 v (hTV v hv) hw.2).trans ((hT v).mp hv).2⟩
        refine Set.ncard_le_ncard_of_injOn φ ?_ (fun w hw w₁ hw₁ h => hinj (hmem w hw) (hmem w₁ hw₁) h)
          (V'.finite_toSet.subset fun z hz => hz.1)
        intro w hw
        refine ⟨Finset.mem_image_of_mem _ (hmem w hw), ?_⟩
        rw [ec _ w (hmem w hw), ec _ v hv]
        exact hw.2
      refine le_trans ?_ (h1.trans h2)
      have e : ((1 / 2 : ℝ) ^ j / δ) ^ 2 = 65536 * ((1 / 2) ^ (j + M) / d) ^ 2 := by
        rw [pow_add, hsr, hdδ]
        field_simp
        norm_num
      rw [e, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hz (by positivity))
  have eU : (⋃ y ∈ V', Y' y) = {x | a v₀ + G v₀ r x ∈ ⋃ v ∈ T, Y v} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨y, hy, hx⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      rw [eY v hv] at hx
      exact ⟨v, hv, hx⟩
    · rintro ⟨v, hv, hx⟩
      exact ⟨φ v, Finset.mem_image_of_mem _ hv, by rw [eY v hv]; exact hx⟩
  have key2 : δ ^ ε * (V'.card : ℝ) * δ ^ 2 ≤ volume.real (⋃ y ∈ V', Y' y) :=
    (ENNReal.ofReal_le_iff_le_toReal hU').mp key
  rw [eU, preim_vol h0 hr0, le_div_iff₀ (by positivity), hcard] at key2
  refine le_trans (le_of_eq ?_) key2
  rw [hdδ]
  ring

end OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3

open MeasureTheory Metric in
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1 (sum_volume_le) in
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1 (tube_vol count small_pow) in
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1 (fin_facts mass_real) in
open OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  classical
  intro ε hε hQ ε₁ hε₁
  obtain ⟨ζ', hζ', η', hη', d', hd', HQ⟩ := hQ
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ε₁ - ε / 2 := ⟨_, rfl⟩
  have hg0 : 0 < g := by linarith
  obtain ⟨d₁, hd₁, G1⟩ := small_pow (c := ζ' / 4) (K := 65536) (by linarith) (by norm_num)
  obtain ⟨d₂, hd₂, G2⟩ := small_pow (c := η' / 4) (K := 16) (by linarith) (by norm_num)
  obtain ⟨d₃, hd₃, G3⟩ := small_pow (c := g / 2) (K := 8000 * 512 ^ ε) (by linarith) (by positivity)
  obtain ⟨d₄, hd₄, G4⟩ := small_pow (c := 1 / 2) (K := 64) (by norm_num) (by norm_num)
  obtain ⟨d₅, hd₅, G5⟩ := small_pow (c := 1 / 2) (K := 1 / d') (by norm_num) (by positivity)
  obtain ⟨ζ, hζd⟩ : ∃ ζ : ℝ, ζ = min (ζ' / 4) (g / 4) := ⟨_, rfl⟩
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = min (η' / 4) (g / 4) := ⟨_, rfl⟩
  have hζ : 0 < ζ := by rw [hζd]; exact lt_min (by linarith) (by linarith)
  have hη : 0 < η := by rw [hηd]; exact lt_min (by linarith) (by linarith)
  have hζa : ζ ≤ ζ' / 4 := by rw [hζd]; exact min_le_left _ _
  have hζb : ζ ≤ g / 4 := by rw [hζd]; exact min_le_right _ _
  have hηa : η ≤ η' / 4 := by rw [hηd]; exact min_le_left _ _
  have hηb : η ≤ g / 4 := by rw [hηd]; exact min_le_right _ _
  clear hζd hηd
  refine ⟨ζ, hζ, η, hη, min (min 1 d₁) (min (min d₂ d₃) (min d₄ d₅)),
    lt_min (lt_min one_pos hd₁) (lt_min (lt_min hd₂ hd₃) (lt_min hd₄ hd₅)), ?_⟩
  intro d hd hlt u V a Y c hu hV hsep ha hY hM t1 t2 t3 hnar
  have hnar := hnar trivial
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl0, hl1⟩, ⟨hl2, hl3⟩, hl4, hl5⟩ := hlt
  have hd1 : d ≤ 1 := hl0.le
  obtain ⟨hf, hUf⟩ := fin_facts hd hd1 (fun v hv => (hV v hv).1) hY
  rw [mass_real hf] at hM
  refine (ENNReal.ofReal_le_iff_le_toReal hUf).mpr ?_
  change _ ≤ volume.real (⋃ v ∈ V, Y v)
  -- the scales
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = d ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact Real.rpow_pos_of_pos hd _
  have hqq : q * q = d := by
    rw [hq, ← Real.rpow_add hd]; norm_num
  have h64 : q * 64 ≤ 1 := by rw [hq]; exact G4 d hd hl4
  have hqd' : q ≤ d' := by
    have := G5 d hd hl5
    rw [← hq, mul_one_div, div_le_one hd'] at this
    exact this
  have hqpow : ∀ x : ℝ, q ^ x = d ^ (x / 2) := by
    intro x
    rw [hq, ← Real.rpow_mul hd.le]; congr 1; ring
  obtain ⟨M, hM1, hM2⟩ := exists_nat_pow_near_of_lt_one hq0 (by linarith : q ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (1 / 2 : ℝ) ^ M := ⟨_, rfl⟩
  have hs2 : s < 2 * q := by rw [hs]; rw [pow_succ] at hM1; linarith
  rw [← hs] at hM2
  have hs0 : 0 < s := by linarith
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = d / (8 * (32 * s)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδd]; positivity
  have hδu : δ ≤ q / 256 := by
    rw [hδd, div_le_iff₀ (by positivity), ← hqq]
    nlinarith
  have hδl : q / 512 ≤ δ := by
    rw [hδd, le_div_iff₀ (by positivity), ← hqq]
    nlinarith
  have hz : δ ^ ζ' * 65536 ≤ d ^ ζ := by
    have k1 : δ ^ ζ' ≤ q ^ ζ' := Real.rpow_le_rpow hδ0.le (by linarith) hζ'.le
    have k2 : q ^ ζ' = d ^ (ζ' / 4) * d ^ (ζ' / 4) := by
      rw [hqpow, ← Real.rpow_add hd]; congr 1; ring
    have k3 := G1 d hd hl1
    have k4 : d ^ (ζ' / 4) ≤ d ^ ζ := Real.rpow_le_rpow_of_exponent_ge hd hd1 hζa
    have k5 : 0 < d ^ (ζ' / 4) := Real.rpow_pos_of_pos hd _
    rw [k2] at k1
    nlinarith
  have hm : 8 * δ ^ η' ≤ d ^ η / 2 := by
    have k1 : δ ^ η' ≤ q ^ η' := Real.rpow_le_rpow hδ0.le (by linarith) hη'.le
    have k2 : q ^ η' = d ^ (η' / 4) * d ^ (η' / 4) := by
      rw [hqpow, ← Real.rpow_add hd]; congr 1; ring
    have k3 := G2 d hd hl2
    have k4 : d ^ (η' / 4) ≤ d ^ η := Real.rpow_le_rpow_of_exponent_ge hd hd1 hηa
    have k5 : 0 < d ^ (η' / 4) := Real.rpow_pos_of_pos hd _
    rw [k2] at k1
    nlinarith
  -- the cells
  let T : ((Fin 3 → ℤ) × (Fin 3 → ℤ)) → Finset (EuclideanSpace ℝ (Fin 3)) := fun k => V.filter fun w => c M w = k
  let K : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) := V.image (c M)
  let good : ((Fin 3 → ℤ) × (Fin 3 → ℤ)) → Prop := fun k =>
    d ^ η / 2 * ((T k).card : ℝ) * d ^ 2 ≤ ∑ v ∈ T k, volume.real (Y v)
  have hTV : ∀ k, ∀ v ∈ T k, v ∈ V := fun k v hv => (Finset.mem_filter.mp hv).1
  have hcell : ∀ k ∈ K.filter good, 8 * δ ^ ε * ((T k).card : ℝ) * d ^ 2 ≤
      volume.real (⋃ v ∈ T k, Y v) := by
    intro k hk
    obtain ⟨hkK, hkg⟩ := Finset.mem_filter.mp hk
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hkK
    refine cell (η' := η') (ζ' := ζ') hδ0 (by linarith)
      (fun u V a Y c e1 e2 e3 e4 e5 e6 e7 e8 e9 =>
        HQ δ hδ0 (by linarith) u V a Y c e1 e2 e3 e4 e5 e6 e7 e8 e9 (fun h => h.elim))
      hd (r := 32 * s) (M := M) (by rw [hs]) (by linarith) hδd V a Y c (fun v hv => (hV v hv).1) hsep hY
      t1 t2 t3 hz v₀ hv₀ _ (fun w => Finset.mem_filter) (le_trans ?_ hkg)
    gcongr
  have hsumT : ∀ f : (EuclideanSpace ℝ (Fin 3)) → ℝ, ∑ k ∈ K, ∑ v ∈ T k, f v = ∑ v ∈ V, f v := fun f =>
    Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem _ hv) f
  have hcardT : ∑ k ∈ K, ((T k).card : ℝ) = V.card := by
    have := hsumT fun _ => 1
    simpa using this
  have hN : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  have hd2 : 0 < d ^ 2 := by positivity
  have hE : 0 < d ^ η := Real.rpow_pos_of_pos hd _
  -- the good cells hold many tubes
  have hgoodN : d ^ η * V.card ≤ 160 * ∑ k ∈ K.filter good, ((T k).card : ℝ) := by
    have k1 : ∀ k ∈ K, ∑ v ∈ T k, volume.real (Y v) ≤
        (if good k then 80 * d ^ 2 * ((T k).card : ℝ) else 0) + d ^ η / 2 * ((T k).card : ℝ) * d ^ 2 := by
      intro k _
      have h0 : 0 ≤ d ^ η / 2 * ((T k).card : ℝ) * d ^ 2 := by positivity
      by_cases h : good k
      · rw [if_pos h]
        have : ∑ v ∈ T k, volume.real (Y v) ≤ ∑ _v ∈ T k, 80 * d ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
          exact (measure_mono (hY v (hTV k v hv)).2).trans
            (tube_vol (a v) v (hV v (hTV k v hv)).1 hd hd1)
        rw [Finset.sum_const, nsmul_eq_mul] at this
        linarith
      · rw [if_neg h, zero_add]
        exact (not_le.mp h).le
    have k2 := Finset.sum_le_sum k1
    rw [hsumT, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum, hcardT] at k2
    have k3 : (d ^ η * V.card) * d ^ 2 ≤ (160 * ∑ k ∈ K.filter good, ((T k).card : ℝ)) * d ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right k3 hd2
  -- few cells through each point
  have hZ : 0 < d ^ ζ := Real.rpow_pos_of_pos hd _
  have hdq : d ≤ q := by nlinarith
  let Fx : (EuclideanSpace ℝ (Fin 3)) → Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) := fun x => K.filter fun k => ∃ v ∈ T k, x ∈ Y v
  have hFx : ∀ x, ((Fx x).card : ℝ) ≤ 400 / d ^ ζ := by
    intro x
    rcases (Fx x).eq_empty_or_nonempty with h | ⟨k₀, hk₀⟩
    · rw [h, Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨_, v, hv, hxv⟩ := Finset.mem_filter.mp hk₀
    have hvV := hTV _ v hv
    have c1 := count u V hu hd hV hsep v (4 * s) (by linarith)
    have hdisj : Set.PairwiseDisjoint (↑(Fx x)) T := by
      intro k _ k' _ hne
      refine Finset.disjoint_left.mpr fun w hw hw' => hne ?_
      exact (Finset.mem_filter.mp hw).2.symm.trans (Finset.mem_filter.mp hw').2
    have c2 : (Fx x).biUnion T ⊆ V.filter fun w => ‖v - w‖ < 4 * s := by
      intro w hw
      obtain ⟨k, hk, hwk⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨_, v', hv', hxv'⟩ := Finset.mem_filter.mp hk
      have e1 := hnar x v hvV v' (hTV _ _ hv') hxv hxv'
      have e2 := (t2 M w (hTV _ _ hwk) v' (hTV _ _ hv')
        ((Finset.mem_filter.mp hwk).2.trans (Finset.mem_filter.mp hv').2.symm)).1
      rw [← hs] at e2
      rw [← hq] at e1
      refine Finset.mem_filter.mpr ⟨hTV _ _ hwk, ?_⟩
      have := norm_sub_le_norm_sub_add_norm_sub v v' w
      linarith
    have c3 : ∀ k ∈ Fx x, d ^ ζ * (s / d) ^ 2 ≤ ((T k).card : ℝ) := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hk).1
      have := t3 M w hw
      rw [← hs] at this
      refine this.trans (le_of_eq ?_)
      rw [← Set.ncard_coe_finset]
      congr 2
      ext z
      simp [T]
    have c4 := Finset.card_le_card c2
    rw [Finset.card_biUnion hdisj] at c4
    have c5 : ((Fx x).card : ℝ) * (d ^ ζ * (s / d) ^ 2) ≤ 25 * (4 * s / d) ^ 2 := by
      refine le_trans ?_ c1
      refine le_trans ?_ (Nat.cast_le.mpr c4)
      push_cast
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum c3
    rw [le_div_iff₀ hZ]
    have c6 : 0 < (s / d) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ c6
    calc _ = ((Fx x).card : ℝ) * (d ^ ζ * (s / d) ^ 2) := by ring
      _ ≤ _ := c5
      _ = _ := by ring
  have hover := sum_volume_le (K.filter good) (fun k => ⋃ v ∈ T k, Y v)
    (fun k _ => Finset.measurableSet_biUnion _ fun v hv => (hY v (hTV k v hv)).1) Fx ⌊400 / d ^ ζ⌋₊
    (fun x => Nat.le_floor (hFx x))
    (by
      intro k hk x hx
      obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, v, hv, hxv⟩)
  have hsubU : (⋃ k ∈ K.filter good, ⋃ v ∈ T k, Y v) ⊆ ⋃ v ∈ V, Y v := by
    intro x hx
    obtain ⟨k, _, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨v, hv, hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨v, hTV k v hv, hx⟩
  have hfT : ∀ k ∈ K.filter good, volume (⋃ v ∈ T k, Y v) ≠ ⊤ := fun k _ =>
    measure_ne_top_of_subset (Set.biUnion_subset_biUnion_left fun v hv => hTV k v hv) hUf
  have hover2 : ∑ k ∈ K.filter good, volume.real (⋃ v ∈ T k, Y v) ≤
      400 / d ^ ζ * volume.real (⋃ v ∈ V, Y v) := by
    have o1 := hover.trans (mul_le_mul_right (measure_mono hsubU) _)
    have o2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hUf) o1
    rw [ENNReal.toReal_sum hfT, ENNReal.toReal_mul, ENNReal.toReal_natCast] at o2
    refine o2.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) ENNReal.toReal_nonneg)
  have hall := (Finset.sum_le_sum hcell).trans hover2
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hall
  -- arithmetic
  generalize ∑ k ∈ K.filter good, ((T k).card : ℝ) = N at hgoodN hall
  generalize volume.real (⋃ v ∈ V, Y v) = U at hall ⊢
  have a1 : d ^ (ε / 2) ≤ 512 ^ ε * δ ^ ε := by
    rw [← hqpow, ← Real.mul_rpow (by norm_num) hδ0.le]
    exact Real.rpow_le_rpow hq0.le (by linarith) hε.le
  have hA : 0 < d ^ (ε / 2) := Real.rpow_pos_of_pos hd _
  have hB : (0 : ℝ) < 512 ^ ε := by positivity
  have hC : 0 < δ ^ ε := Real.rpow_pos_of_pos hδ0 _
  have a2 : δ ^ ε * N * d ^ 2 * d ^ ζ ≤ 50 * U := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hZ] at hall
    linarith
  have a3 : d ^ (ε / 2) * (d ^ η * V.card) * d ^ 2 * d ^ ζ ≤ 8000 * 512 ^ ε * U := by
    calc _ ≤ (512 ^ ε * δ ^ ε) * (160 * N) * d ^ 2 * d ^ ζ := by gcongr
      _ = 160 * 512 ^ ε * (δ ^ ε * N * d ^ 2 * d ^ ζ) := by ring
      _ ≤ 160 * 512 ^ ε * (50 * U) := by gcongr
      _ = _ := by ring
  have a4 : d ^ ε₁ ≤ d ^ (ε / 2) * d ^ η * d ^ ζ * d ^ (g / 2) := by
    rw [← Real.rpow_add hd, ← Real.rpow_add hd, ← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
  have a5 := G3 d hd hl3
  have hH : 0 < d ^ (g / 2) := Real.rpow_pos_of_pos hd _
  have hU0 : 0 ≤ U := by
    have : 0 ≤ d ^ (ε / 2) * (d ^ η * V.card) * d ^ 2 * d ^ ζ := by positivity
    have h2 := this.trans a3
    exact nonneg_of_mul_nonneg_right h2 (by positivity)
  calc d ^ ε₁ * (V.card : ℝ) * d ^ 2 ≤ (d ^ (ε / 2) * d ^ η * d ^ ζ * d ^ (g / 2)) * V.card * d ^ 2 := by
        gcongr
    _ = d ^ (g / 2) * (d ^ (ε / 2) * (d ^ η * V.card) * d ^ 2 * d ^ ζ) := by ring
    _ ≤ d ^ (g / 2) * (8000 * 512 ^ ε * U) := by gcongr
    _ = (d ^ (g / 2) * (8000 * 512 ^ ε)) * U := by ring
    _ ≤ 1 * U := by gcongr
    _ = U := one_mul U

