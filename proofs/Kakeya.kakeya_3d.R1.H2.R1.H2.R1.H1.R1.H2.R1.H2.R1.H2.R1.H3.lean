import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Unconditional narrow self-improvement at scale d ^ sigma without stickiness:
-- align basepoints to the hyperplane orthogonal to u (align), partition into (q/2)-cells with
-- constant O(1) overlap at every point (cell_overlap), and apply anisotropic dilation (cell).

namespace OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3

open MeasureTheory Metric Module
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1 (mem_tube sum_volume_le)
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
  (tube_vol inner3 small_pow fin_facts mass_real)

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Anisotropic dilation: expansion by `1 / (8 r)` across `v₀`, contraction by `1 / 8` along `v₀`. -/
noncomputable def D (v₀ : E3) (r : ℝ) (x : E3) : E3 :=
  (1 / 8 : ℝ) • (r⁻¹ • x + ((1 - r⁻¹) * inner ℝ v₀ x) • v₀)

/-- The inverse dilation, as a linear map. -/
noncomputable def G (v₀ : E3) (r : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun y := (8 : ℝ) • (r • y + ((1 - r) * inner ℝ v₀ y) • v₀)
  map_add' x y := by rw [inner_add_right]; module
  map_smul' t x := by rw [real_inner_smul_right, RingHom.id_apply]; module

theorem G_apply (v₀ : E3) (r : ℝ) (y : E3) :
    G v₀ r y = (8 : ℝ) • (r • y + ((1 - r) * inner ℝ v₀ y) • v₀) := rfl

theorem D_add (v₀ : E3) (r : ℝ) (x y : E3) : D v₀ r (x + y) = D v₀ r x + D v₀ r y := by
  simp only [D]; rw [inner_add_right]; module

theorem D_smul (v₀ : E3) (r t : ℝ) (x : E3) : D v₀ r (t • x) = t • D v₀ r x := by
  simp only [D]; rw [real_inner_smul_right]; module

theorem D_sub (v₀ : E3) (r : ℝ) (x y : E3) : D v₀ r (x - y) = D v₀ r x - D v₀ r y := by
  simp only [D]; rw [inner_sub_right]; module

theorem inner_self_one {v₀ : E3} (h0 : ‖v₀‖ = 1) : inner ℝ v₀ v₀ = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, h0, one_pow]

theorem D_G {v₀ : E3} (h0 : ‖v₀‖ = 1) {r : ℝ} (hr : 0 < r) (y : E3) : D v₀ r (G v₀ r y) = y := by
  rw [G_apply, D_smul, D_add, D_smul, D_smul]
  simp only [D]
  rw [inner_self_one h0]
  match_scalars <;> field_simp <;> ring

theorem G_D {v₀ : E3} (h0 : ‖v₀‖ = 1) {r : ℝ} (hr : 0 < r) (x : E3) : G v₀ r (D v₀ r x) = x := by
  rw [G_apply]
  simp only [D]
  rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_self_one h0]
  match_scalars <;> field_simp <;> ring

theorem G_det {v₀ : E3} (h0 : ‖v₀‖ = 1) (r : ℝ) : LinearMap.det (G v₀ r) = 512 * r ^ 2 := by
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

theorem D_norm {v₀ : E3} (h0 : ‖v₀‖ = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (x : E3) :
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

noncomputable def nz (e : E3) : E3 := ‖e‖⁻¹ • e

theorem nz_norm {e : E3} (h : 0 < ‖e‖) : ‖nz e‖ = 1 := by
  rw [nz, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']

theorem nz_smul {t : ℝ} (ht : 0 < t) (e : E3) : nz (t • e) = nz e := by
  rw [nz, nz, norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul]
  congr 1; field_simp

theorem nz_unit {e : E3} (h : ‖e‖ = 1) : nz e = e := by
  rw [nz, h, inv_one, one_smul]

theorem nz_near {e v₀ : E3} (h0 : ‖v₀‖ = 1) (he : ‖e - v₀‖ ≤ 1 / 32) : ‖nz e - v₀‖ ≤ 1 / 10 := by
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

theorem nz_lower {e f v₀ : E3} (h0 : ‖v₀‖ = 1) (he : ‖e - v₀‖ ≤ 1 / 32) (hf : ‖f - v₀‖ ≤ 1 / 32)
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
    congr 1; module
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
    simp only [nz]; match_scalars <;> field_simp; ring
  have h5 : ‖e - f‖ ≤ ‖e‖ * ‖nz e - nz f‖ + |‖e‖ - ‖f‖| := by
    conv_lhs => rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_norm, norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc,
      inv_mul_cancel₀ hq'.ne', mul_one, Real.norm_eq_abs]
  nlinarith [norm_nonneg (nz e - nz f)]

theorem dir_facts {v₀ : E3} (h0 : ‖v₀‖ = 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (∀ v : E3, ‖v‖ = 1 → ‖v - v₀‖ ≤ r / 32 →
      0 < ‖D v₀ r v‖ ∧ ‖D v₀ r v‖ ≤ 1 ∧ ‖nz (D v₀ r v) - v₀‖ ≤ 1 / 10 ∧
        nz (G v₀ r (nz (D v₀ r v))) = v) ∧
    ∀ v w : E3, ‖v‖ = 1 → ‖w‖ = 1 → ‖v - v₀‖ ≤ r / 32 → ‖w - v₀‖ ≤ r / 32 →
      ‖v - w‖ / (8 * r) ≤ ‖nz (D v₀ r v) - nz (D v₀ r w)‖ := by
  have hD0 : (8 : ℝ) • D v₀ r v₀ = v₀ := by
    simp only [D]; rw [inner_self_one h0]; match_scalars; field_simp; ring
  have hn : ∀ v : E3, nz ((8 : ℝ) • D v₀ r v) = nz (D v₀ r v) := fun v => nz_smul (by norm_num) _
  have hsub : ∀ v w : E3, ‖(8 : ℝ) • D v₀ r v - (8 : ℝ) • D v₀ r w‖ = 8 * ‖D v₀ r (v - w)‖ := by
    intro v w; rw [← smul_sub, ← D_sub, norm_smul]; norm_num
  have hnear : ∀ v : E3, ‖v - v₀‖ ≤ r / 32 → ‖(8 : ℝ) • D v₀ r v - v₀‖ ≤ 1 / 32 := by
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
    obtain ⟨_, h4⟩ := D_norm h0 hr hr1 (v - w)
    have hq : |inner ℝ v₀ (v - w)| ≤ ‖v - w‖ / 32 := by
      have hz : inner ℝ (v + w) (v - w) = (0 : ℝ) := by
        rw [real_inner_add_sub_eq_zero_iff, hv, hw]
      have hin : inner ℝ v₀ (v - w) = -(1 / 2) * inner ℝ ((v - v₀) + (w - v₀)) (v - w) := by
        have : (v - v₀) + (w - v₀) = (v + w) - (2 : ℝ) • v₀ := by module
        rw [this, inner_sub_left, hz, real_inner_smul_left]; ring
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
    refine le_trans ?_ (nz_lower h0 h1 h2 ?_)
    · rw [hsub]
      have e1 : ‖v - w‖ / (8 * r) = ‖v - w‖ / (2 * r) / 4 := by field_simp; ring
      have : 0 ≤ ‖v - w‖ / (2 * r) := by positivity
      rw [e1]; linarith
    · rw [hinn, hsub]; linarith

theorem preim_vol {v₀ : E3} (h0 : ‖v₀‖ = 1) {r : ℝ} (hr : 0 < r) (p : E3) (S : Set E3) :
    volume.real {x | p + G v₀ r x ∈ S} = volume.real S / (512 * r ^ 2) := by
  have hdet : LinearMap.det (G v₀ r) ≠ 0 := by rw [G_det h0]; positivity
  have e : {x | p + G v₀ r x ∈ S} = (G v₀ r) ⁻¹' ((fun x => p + x) ⁻¹' S) := rfl
  rw [Measure.real, e, Measure.addHaar_preimage_linearMap volume hdet, measure_preimage_add, G_det h0,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity), Measure.real]
  field_simp

/-- Rescaled estimate for a single cell `T` of diameter `r / 32` in direction and position. -/
theorem cell {ε η' δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (HQ : ∀ (u : E3) (V : Finset E3) (a : E3 → E3) (Y : E3 → Set E3),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ closedBall (0 : E3) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η' * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))
    {d r : ℝ} (hd : 0 < d) (hr0 : 0 < r) (hr1 : r ≤ 1) (hδd : δ = d / (8 * r))
    (T : Finset E3) (a : E3 → E3) (Y : E3 → Set E3)
    (hV : ∀ v ∈ T, ‖v‖ = 1) (hsep : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → d ≤ ‖v - w‖)
    (hY : ∀ v ∈ T, MeasurableSet (Y v) ∧ Y v ⊆ thickening d (affineSegment ℝ (a v) (a v + v)))
    (v₀ : E3) (hv₀ : v₀ ∈ T)
    (hTn : ∀ v ∈ T, ‖v - v₀‖ ≤ r / 32 ∧ ‖a v - a v₀‖ ≤ r / 32)
    (hmass : 8 * δ ^ η' * (T.card : ℝ) * d ^ 2 ≤ ∑ v ∈ T, volume.real (Y v)) :
    8 * δ ^ ε * (T.card : ℝ) * d ^ 2 ≤ volume.real (⋃ v ∈ T, Y v) := by
  classical
  have hdδ : d = 8 * r * δ := by rw [hδd]; field_simp
  have h0 := hV v₀ hv₀
  obtain ⟨F1, F2⟩ := dir_facts h0 hr0 hr1
  obtain ⟨φ, hφ⟩ : ∃ φ : E3 → E3, ∀ v, φ v = nz (D v₀ r v) := ⟨_, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : E3 → E3, ∀ v, ψ v = nz (G v₀ r v) := ⟨_, fun _ => rfl⟩
  have hinv : ∀ v ∈ T, ψ (φ v) = v := by
    intro v hv; rw [hψ, hφ]; exact (F1 v (hV v hv) (hTn v hv).1).2.2.2
  have hinj : Set.InjOn φ T := fun v hv w hw h => by
    rw [← hinv v hv, ← hinv w hw, h]
  let V' : Finset E3 := T.image φ
  let a' : E3 → E3 := fun y => D v₀ r (a (ψ y) - a v₀)
  let Y' : E3 → Set E3 := fun y => {x | a v₀ + G v₀ r x ∈ Y (ψ y)}
  have ea : ∀ v ∈ T, a' (φ v) = D v₀ r (a v - a v₀) := fun v hv => by simp only [a', hinv v hv]
  have eY : ∀ v ∈ T, Y' (φ v) = {x | a v₀ + G v₀ r x ∈ Y v} := fun v hv => by
    simp only [Y', hinv v hv]
  have hcard : (V'.card : ℝ) = T.card := by
    exact_mod_cast Finset.card_image_of_injOn hinj
  have hV' : ∀ y ∈ V', ‖y‖ = 1 ∧ y ∈ closedBall v₀ (1 / 10 : ℝ) := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨f1, _, f3, _⟩ := F1 v (hV v hv) (hTn v hv).1
    rw [hφ, mem_closedBall, dist_eq_norm]
    exact ⟨nz_norm f1, f3⟩
  have hY' : ∀ y ∈ V', MeasurableSet (Y' y) ∧
      Y' y ⊆ thickening δ (affineSegment ℝ (a' y) (a' y + y)) := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨f1, f2, _, _⟩ := F1 v (hV v hv) (hTn v hv).1
    obtain ⟨g1, g2⟩ := hY v hv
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
  have key := HQ v₀ V' a' Y' h0 hV'
    (by
      intro y hy y₁ hy₁ hne
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy₁
      have hvw : v ≠ w := fun h => hne (by rw [h])
      rw [hφ, hφ, hδd]
      exact (div_le_div_of_nonneg_right (hsep v hv w hw hvw) (by positivity)).trans
        (F2 v w (hV v hv) (hV w hw) (hTn v hv).1 (hTn w hw).1))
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
      rw [hdδ]; ring)
  have eU : (⋃ y ∈ V', Y' y) = {x | a v₀ + G v₀ r x ∈ ⋃ v ∈ T, Y v} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨y, hy, hx⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      rw [eY v hv] at hx; exact ⟨v, hv, hx⟩
    · rintro ⟨v, hv, hx⟩
      exact ⟨φ v, Finset.mem_image_of_mem _ hv, by rw [eY v hv]; exact hx⟩
  have key2 : δ ^ ε * (V'.card : ℝ) * δ ^ 2 ≤ volume.real (⋃ y ∈ V', Y' y) :=
    (ENNReal.ofReal_le_iff_le_toReal hU').mp key
  rw [eU, preim_vol h0 hr0, le_div_iff₀ (by positivity), hcard] at key2
  refine le_trans (le_of_eq ?_) key2
  rw [hdδ]; ring

theorem near_of_floor_half {x y : E3} {h : ℝ} (hh : 0 < h)
    (heq : ∀ i : Fin 3, ⌊x i / h⌋ = ⌊y i / h⌋) : ‖x - y‖ ≤ 2 * h := by
  have hc : ∀ i : Fin 3, |x i - y i| ≤ h := by
    intro i
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (heq i)
    rw [← sub_div, abs_div, abs_of_pos hh, div_lt_one hh] at h1
    exact h1.le
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [ ← real_inner_self_eq_norm_sq, inner3]
  simp only [PiLp.sub_apply]
  have b0 : (x 0 - y 0) ^ 2 ≤ h ^ 2 := by rw [← sq_abs (x 0 - y 0)]; exact pow_le_pow_left₀ (abs_nonneg _) (hc 0) 2
  have b1 : (x 1 - y 1) ^ 2 ≤ h ^ 2 := by rw [← sq_abs (x 1 - y 1)]; exact pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2
  have b2 : (x 2 - y 2) ^ 2 ≤ h ^ 2 := by rw [← sq_abs (x 2 - y 2)]; exact pow_le_pow_left₀ (abs_nonneg _) (hc 2) 2
  nlinarith

theorem floor_mem_Icc {x y h : ℝ} {M : ℤ} (hh : 0 < h) (hxy : |x - y| ≤ (M : ℝ) * h) :
    ⌊x / h⌋ ∈ Finset.Icc (⌊y / h⌋ - M) (⌊y / h⌋ + M) := by
  have h1 : |x / h - y / h| ≤ (M : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    exact hxy
  rw [abs_le] at h1
  rw [Finset.mem_Icc]
  constructor
  · exact Int.le_floor.mpr (by push_cast; linarith [Int.floor_le (y / h)])
  · exact Int.le_of_lt_add_one (Int.floor_lt.mpr (by push_cast; linarith [Int.lt_floor_add_one (y / h)]))

/-- Aligning basepoints along each tube to the hyperplane orthogonal to `u`, losing at most `1 / 8`
of the total shaded mass while guaranteeing `|inner ℝ u (a₁ v - a₁ w)| ≤ 4 * ‖v - w‖`. -/
theorem align {u : E3} (hu : ‖u‖ = 1) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (V : Finset E3) (a : E3 → E3) (Y : E3 → Set E3)
    (hV : ∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ))
    (ha : ∀ v ∈ V, a v ∈ closedBall (0 : E3) 2)
    (hY : ∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening d (affineSegment ℝ (a v) (a v + v))) :
    ∃ (a₁ : E3 → E3) (Z : E3 → Set E3) (p₀ : E3),
      (∀ v ∈ V, 1 / 2 ≤ inner ℝ u v) ∧
      (∀ v ∈ V, ∀ w ∈ V, |inner ℝ u (a₁ v - a₁ w)| ≤ 4 * ‖v - w‖) ∧
      (∀ v ∈ V, MeasurableSet (Z v) ∧ Z v ⊆ thickening d (affineSegment ℝ (a₁ v) (a₁ v + v))) ∧
      (∀ v ∈ V, ∀ x ∈ Z v, x + p₀ ∈ Y v) ∧
      (∑ v ∈ V, volume.real (Y v)) / 8 ≤ ∑ v ∈ V, volume.real (Z v) ∧
      volume (⋃ v ∈ V, Z v) ≤ volume (⋃ v ∈ V, Y v) := by
  classical
  have huv : ∀ v ∈ V, 9 / 10 ≤ inner ℝ u v := by
    intro v hv
    have hvu : ‖v - u‖ ≤ 1 / 10 := by simpa [dist_eq_norm] using (hV v hv).2
    have hsq := norm_sub_sq_real v u
    rw [(hV v hv).1, hu, real_inner_comm] at hsq
    have hvu2 : ‖v - u‖ ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvu 2
    linarith
  let s : E3 → ℝ := fun v => inner ℝ u (a v) / inner ℝ u v
  let b : E3 → E3 := fun v => a v - s v • v
  have hb0 : ∀ v ∈ V, inner ℝ u (b v) = 0 := by
    intro v hv
    have hpos : 0 < inner ℝ u v := lt_of_lt_of_le (by norm_num) (huv v hv)
    simp only [b, s, inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hpos.ne', sub_self]
  have hs3 : ∀ v ∈ V, |s v| ≤ 3 := by
    intro v hv
    have hpos : 0 < inner ℝ u v := lt_of_lt_of_le (by norm_num) (huv v hv)
    have hav : ‖a v‖ ≤ 2 := by simpa [mem_closedBall_zero_iff] using ha v hv
    have hin : |inner ℝ u (a v)| ≤ 2 := by
      refine (abs_real_inner_le_norm u (a v)).trans ?_
      rw [hu, one_mul]; exact hav
    rw [show s v = inner ℝ u (a v) / inner ℝ u v from rfl, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    linarith [huv v hv]
  let I : Finset ℤ := Finset.Icc (-3) 4
  have hIcard : I.card = 8 := by simp [I]
  let Ym : ℤ → E3 → Set E3 := fun m v =>
    Y v ∩ thickening d (affineSegment ℝ (b v + (m : ℝ) • v) (b v + (m : ℝ) • v + v))
  have hYm_meas : ∀ m v, v ∈ V → MeasurableSet (Ym m v) := fun m v hv =>
    (hY v hv).1.inter isOpen_thickening.measurableSet
  obtain ⟨hf, _⟩ := fin_facts hd hd1 (fun v hv => (hV v hv).1) hY
  have hYm_fin : ∀ m, ∀ v ∈ V, volume (Ym m v) ≠ ⊤ := fun m v hv =>
    measure_ne_top_of_subset Set.inter_subset_left (hf v hv)
  have hcov : ∀ v ∈ V, Y v ⊆ ⋃ m ∈ I, Ym m v := by
    intro v hv x hx
    obtain ⟨t, ht0, ht1, hxt⟩ := mem_tube.mp ((hY v hv).2 hx)
    have hsb := abs_le.mp (hs3 v hv)
    let m : ℤ := ⌊s v + t⌋
    have hmI : m ∈ I := by
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · exact Int.le_floor.mpr (by push_cast; linarith)
      · exact Int.le_of_lt_add_one (Int.floor_lt.mpr (by push_cast; linarith))
    refine Set.mem_iUnion₂.mpr ⟨m, hmI, hx, mem_tube.mpr ⟨s v + t - (m : ℝ), ?_, ?_, ?_⟩⟩
    · linarith [Int.floor_le (s v + t)]
    · linarith [Int.lt_floor_add_one (s v + t)]
    · have e : b v + (m : ℝ) • v + (s v + t - (m : ℝ)) • v = a v + t • v := by
        simp only [b]; module
      rwa [e]
  have hsum_v : ∀ v ∈ V, volume.real (Y v) ≤ ∑ m ∈ I, volume.real (Ym m v) := by
    intro v hv
    have h1 : volume (Y v) ≤ ∑ m ∈ I, volume (Ym m v) :=
      (measure_mono (hcov v hv)).trans (measure_biUnion_finset_le I (fun m => Ym m v))
    have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun m _ => hYm_fin m v hv) h1
    rwa [ENNReal.toReal_sum (fun m _ => hYm_fin m v hv)] at h2
  have htot := (Finset.sum_le_sum hsum_v).trans_eq (Finset.sum_comm)
  obtain ⟨m₀, hm₀I, hm₀⟩ : ∃ m₀ ∈ I, (∑ v ∈ V, volume.real (Y v)) / 8 ≤ ∑ v ∈ V, volume.real (Ym m₀ v) := by
    refine Finset.exists_le_of_sum_le ⟨0, by simp [I]⟩ ?_
    rw [Finset.sum_const, hIcard, nsmul_eq_mul]
    linarith
  have hm₀_abs : |(m₀ : ℝ)| ≤ 4 := by
    obtain ⟨l1, l2⟩ := Finset.mem_Icc.mp hm₀I
    have l1' : (-3 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast l1
    have l2' : (m₀ : ℝ) ≤ (4 : ℝ) := by exact_mod_cast l2
    exact abs_le.mpr ⟨by linarith, l2'⟩
  let p₀ : E3 := (m₀ : ℝ) • u
  let a₁ : E3 → E3 := fun v => b v + (m₀ : ℝ) • (v - u)
  let Z : E3 → Set E3 := fun v => (fun x => x + p₀) ⁻¹' Ym m₀ v
  refine ⟨a₁, Z, p₀, fun v hv => by linarith [huv v hv], ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv w hw
    have e : a₁ v - a₁ w = (b v - b w) + (m₀ : ℝ) • (v - w) := by simp only [a₁]; module
    rw [e, inner_add_right, inner_sub_right, hb0 v hv, hb0 w hw, sub_self, zero_add,
      real_inner_smul_right, abs_mul]
    have h1 : |inner ℝ u (v - w)| ≤ ‖v - w‖ := by
      simpa [hu] using abs_real_inner_le_norm u (v - w)
    exact mul_le_mul hm₀_abs h1 (abs_nonneg _) (by norm_num)
  · intro v hv
    refine ⟨(measurable_add_const p₀) (hYm_meas m₀ v hv), ?_⟩
    intro x hx
    obtain ⟨_, hxt⟩ := hx
    obtain ⟨t, ht0, ht1, hd_lt⟩ := mem_tube.mp hxt
    refine mem_tube.mpr ⟨t, ht0, ht1, ?_⟩
    have e : x - (a₁ v + t • v) = (x + p₀) - (b v + (m₀ : ℝ) • v + t • v) := by
      simp only [a₁, p₀]; module
    rwa [e]
  · intro v _ x hx; exact hx.1
  · refine hm₀.trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
    simp only [Z, Measure.real, measure_preimage_add_right]
  · have e : (⋃ v ∈ V, Z v) = (fun x => x + p₀) ⁻¹' (⋃ v ∈ V, Ym m₀ v) := by
      simp only [Z, Set.preimage_iUnion]
    rw [e, measure_preimage_add_right]
    exact measure_mono (Set.iUnion₂_mono fun v _ => Set.inter_subset_left)

end OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3

open MeasureTheory Metric in
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1 (mem_tube sum_volume_le) in
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
  (tube_vol small_pow fin_facts mass_real) in
open OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro ε hε hQ σ hσ hσ1 ε₁ hε₁
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 - σ := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by linarith
  rw [← hτ] at hε₁
  obtain ⟨η', hη', d', hd', HQ⟩ := hQ
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = ε₁ - τ * ε := ⟨_, rfl⟩
  have hg0 : 0 < g := by linarith
  obtain ⟨d₂, hd₂, G2⟩ := small_pow (c := τ * η' / 2) (K := 128) (by positivity) (by norm_num)
  obtain ⟨d₃, hd₃, G3⟩ := small_pow (c := g / 2) (K := (160 * (9 ^ 3 * 113 ^ 3) : ℝ) * 256 ^ ε)
    (by linarith) (by positivity)
  obtain ⟨d₄, hd₄, G4⟩ := small_pow (c := σ) (K := 64) hσ (by norm_num)
  obtain ⟨d₅, hd₅, G5⟩ := small_pow (c := τ) (K := 1 / d') hτ0 (by positivity)
  obtain ⟨d₆, hd₆, G6⟩ := small_pow (c := τ) (K := 64) hτ0 (by norm_num)
  obtain ⟨η, hηd⟩ : ∃ η : ℝ, η = min (τ * η' / 2) (g / 4) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; exact lt_min (by positivity) (by linarith)
  have hηa : η ≤ τ * η' / 2 := by rw [hηd]; exact min_le_left _ _
  have hηb : η ≤ g / 4 := by rw [hηd]; exact min_le_right _ _
  clear hηd
  refine ⟨η, hη, min 1 (min (min d₂ d₃) (min d₄ (min d₅ d₆))),
    lt_min one_pos (lt_min (lt_min hd₂ hd₃) (lt_min hd₄ (lt_min hd₅ hd₆))), ?_⟩
  intro d hd hlt u V a Y hu hV hsep ha hY hM hnar
  simp only [lt_min_iff] at hlt
  obtain ⟨hl0, ⟨hl2, hl3⟩, hl4, hl5, hl6⟩ := hlt
  have hd1 : d ≤ 1 := hl0.le
  obtain ⟨hf, hUf⟩ := fin_facts hd hd1 (fun v hv => (hV v hv).1) hY
  rw [mass_real hf] at hM
  obtain ⟨a₁, Z, p₀, huv_half, ha₁_align, hZ, hZY_shift, hZmass, hZU⟩ :=
    align hu hd hd1 V a Y hV ha hY
  obtain ⟨hfZ, hUZf⟩ := fin_facts hd hd1 (fun v hv => (hV v hv).1) hZ
  refine le_trans ?_ hZU
  refine (ENNReal.ofReal_le_iff_le_toReal hUZf).mpr ?_
  change _ ≤ volume.real (⋃ v ∈ V, Z v)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = d ^ σ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = d ^ τ := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; exact Real.rpow_pos_of_pos hd _
  have hq0 : 0 < q := by rw [hq]; exact Real.rpow_pos_of_pos hd _
  have hqq : q * p = d := by
    rw [hq, hp, ← Real.rpow_add hd, hτ, add_sub_cancel, Real.rpow_one]
  have hp64 : p * 64 ≤ 1 := by rw [hp]; exact G6 d hd hl6
  have hq64 : q * 64 ≤ 1 := by rw [hq]; exact G4 d hd hl4
  have hqd' : p ≤ d' := by
    have := G5 d hd hl5
    rwa [← hp, mul_one_div, div_le_one hd'] at this
  have hqpow : ∀ x : ℝ, p ^ x = d ^ (τ * x) := fun x => by rw [hp, ← Real.rpow_mul hd.le]
  have hdq : d ≤ q := by nlinarith
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = 32 * q := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hrd]; positivity
  have hr1 : r ≤ 1 := by rw [hrd]; linarith
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = d / (8 * r) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδd]; positivity
  have hδp : δ = p / 256 := by
    rw [hδd, hrd, ← hqq]; field_simp; ring
  have hδ_lt_d' : δ < d' := by rw [hδp]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδp]; linarith
  have hm : 8 * δ ^ η' ≤ d ^ η / 16 := by
    have k1 : δ ^ η' ≤ p ^ η' := Real.rpow_le_rpow hδ0.le (by rw [hδp]; linarith) hη'.le
    have k2 : p ^ η' = d ^ (τ * η' / 2) * d ^ (τ * η' / 2) := by
      rw [hqpow, ← Real.rpow_add hd]; congr 1; ring
    have k3 := G2 d hd hl2
    have k4 : d ^ (τ * η' / 2) ≤ d ^ η := Real.rpow_le_rpow_of_exponent_ge hd hd1 hηa
    have k5 : 0 < d ^ (τ * η' / 2) := Real.rpow_pos_of_pos hd _
    rw [k2] at k1
    nlinarith
  let γ : E3 → (Fin 3 → ℤ) × (Fin 3 → ℤ) := fun v =>
    (fun i => ⌊v i / (q / 2)⌋, fun i => ⌊a₁ v i / (q / 2)⌋)
  let T : ((Fin 3 → ℤ) × (Fin 3 → ℤ)) → Finset E3 := fun k => V.filter fun w => γ w = k
  let K : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) := V.image γ
  let good : ((Fin 3 → ℤ) × (Fin 3 → ℤ)) → Prop := fun k =>
    d ^ η / 16 * ((T k).card : ℝ) * d ^ 2 ≤ ∑ v ∈ T k, volume.real (Z v)
  have hTV : ∀ k, ∀ v ∈ T k, v ∈ V := fun k v hv => (Finset.mem_filter.mp hv).1
  have hcell : ∀ k ∈ K.filter good, 8 * δ ^ ε * ((T k).card : ℝ) * d ^ 2 ≤
      volume.real (⋃ v ∈ T k, Z v) := by
    intro k hk
    obtain ⟨hkK, hkg⟩ := Finset.mem_filter.mp hk
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hkK
    have hv₀T : v₀ ∈ T (γ v₀) := Finset.mem_filter.mpr ⟨hv₀, rfl⟩
    refine cell (η' := η') hδ0 hδ1
      (fun u' V' a' Y' e1 e2 e3 e4 e5 e6 => HQ δ hδ0 hδ_lt_d' u' V' a' Y' e1 e2 e3 e4 e5 e6 trivial)
      hd hr0 hr1 hδd (T (γ v₀)) a₁ Z
      (fun v hv => (hV v (hTV _ v hv)).1)
      (fun v hv w hw => hsep v (hTV _ v hv) w (hTV _ w hw))
      (fun v hv => hZ v (hTV _ v hv)) v₀ hv₀T
      (fun v hv => by
        have hγ : γ v = γ v₀ := (Finset.mem_filter.mp hv).2
        have h1 := near_of_floor_half (half_pos hq0) (fun i => congrFun (congrArg Prod.fst hγ) i)
        have h2 := near_of_floor_half (half_pos hq0) (fun i => congrFun (congrArg Prod.snd hγ) i)
        have e : 2 * (q / 2) = r / 32 := by rw [hrd]; ring
        rw [e] at h1 h2
        exact ⟨h1, h2⟩)
      (le_trans (by gcongr) hkg)
  have hsumT : ∀ f : E3 → ℝ, ∑ k ∈ K, ∑ v ∈ T k, f v = ∑ v ∈ V, f v := fun f =>
    Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem _ hv) f
  have hcardT : ∑ k ∈ K, ((T k).card : ℝ) = V.card := by
    simpa using hsumT fun _ => 1
  have hd2 : 0 < d ^ 2 := by positivity
  have hgoodN : d ^ η * V.card ≤ 1280 * ∑ k ∈ K.filter good, ((T k).card : ℝ) := by
    have k1 : ∀ k ∈ K, ∑ v ∈ T k, volume.real (Z v) ≤
        (if good k then 80 * d ^ 2 * ((T k).card : ℝ) else 0) + d ^ η / 16 * ((T k).card : ℝ) * d ^ 2 := by
      intro k _
      by_cases h : good k
      · rw [if_pos h]
        have : ∑ v ∈ T k, volume.real (Z v) ≤ ∑ _v ∈ T k, 80 * d ^ 2 := by
          refine Finset.sum_le_sum fun v hv => ?_
          refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
          exact (measure_mono (hZ v (hTV k v hv)).2).trans
            (tube_vol (a₁ v) v (hV v (hTV k v hv)).1 hd hd1)
        rw [Finset.sum_const, nsmul_eq_mul] at this
        have : 0 ≤ d ^ η / 16 * ((T k).card : ℝ) * d ^ 2 := by positivity
        linarith
      · rw [if_neg h, zero_add]
        exact (not_le.mp h).le
    have k2 := Finset.sum_le_sum k1
    rw [hsumT, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum, hcardT] at k2
    have k3 : (d ^ η * V.card) * d ^ 2 ≤ (1280 * ∑ k ∈ K.filter good, ((T k).card : ℝ)) * d ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right k3 hd2
  let Fx : E3 → Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) := fun x => K.filter fun k => ∃ v ∈ T k, x ∈ Z v
  have hFx : ∀ x, (Fx x).card ≤ 9 ^ 3 * 113 ^ 3 := by
    intro x
    rcases (Fx x).eq_empty_or_nonempty with h | ⟨k₀, hk₀⟩
    · rw [h, Finset.card_empty]; norm_num
    obtain ⟨_, v₀, hv₀, hxv₀⟩ := Finset.mem_filter.mp hk₀
    have hv₀V := hTV k₀ v₀ hv₀
    let Box : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
      (Fintype.piFinset fun i : Fin 3 => Finset.Icc (⌊v₀ i / (q / 2)⌋ - 4) (⌊v₀ i / (q / 2)⌋ + 4)) ×ˢ
      (Fintype.piFinset fun i : Fin 3 => Finset.Icc (⌊a₁ v₀ i / (q / 2)⌋ - 56) (⌊a₁ v₀ i / (q / 2)⌋ + 56))
    have hBox : Box.card = 9 ^ 3 * 113 ^ 3 := by
      have c9 : ∀ z : ℤ, (Finset.Icc (z - 4) (z + 4)).card = 9 := fun z => by rw [Int.card_Icc]; omega
      have c113 : ∀ z : ℤ, (Finset.Icc (z - 56) (z + 56)).card = 113 := fun z => by rw [Int.card_Icc]; omega
      simp [Box, Finset.card_product, Fintype.card_piFinset, c9, c113]
    rw [← hBox]
    refine Finset.card_le_card fun k hk => ?_
    obtain ⟨_, v, hv, hxv⟩ := Finset.mem_filter.mp hk
    have hvV := hTV k v hv
    have hk_eq : k = γ v := (Finset.mem_filter.mp hv).2.symm
    rw [hk_eq]
    have hvw : ‖v - v₀‖ ≤ 2 * q := by
      rw [hq]; exact hnar (x + p₀) v hvV v₀ hv₀V (hZY_shift v hvV x hxv) (hZY_shift v₀ hv₀V x hxv₀)
    obtain ⟨t, ht0, ht1, hxt⟩ := mem_tube.mp ((hZ v hvV).2 hxv)
    obtain ⟨t₀, ht₀0, ht₀1, hxt₀⟩ := mem_tube.mp ((hZ v₀ hv₀V).2 hxv₀)
    set Δ : E3 := (a₁ v - a₁ v₀) + (t - t₀) • v₀
    have eΔ : Δ = (x - (a₁ v₀ + t₀ • v₀)) - (x - (a₁ v + t • v)) - t • (v - v₀) := by
      simp only [Δ]; module
    have hΔ : ‖Δ‖ ≤ 4 * q := by
      rw [eΔ]
      have n1 := norm_sub_le ((x - (a₁ v₀ + t₀ • v₀)) - (x - (a₁ v + t • v))) (t • (v - v₀))
      have n2 := norm_sub_le (x - (a₁ v₀ + t₀ • v₀)) (x - (a₁ v + t • v))
      have n3 : ‖t • (v - v₀)‖ ≤ 2 * q := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        calc t * ‖v - v₀‖ ≤ 1 * (2 * q) := mul_le_mul ht1 hvw (norm_nonneg _) zero_le_one
          _ = 2 * q := one_mul _
      linarith
    have hinΔ : |inner ℝ u Δ| ≤ 4 * q := by
      refine (abs_real_inner_le_norm u Δ).trans ?_
      rw [hu, one_mul]; exact hΔ
    have hal : |inner ℝ u (a₁ v - a₁ v₀)| ≤ 8 * q :=
      (ha₁_align v hvV v₀ hv₀V).trans (by linarith)
    have htt : |t - t₀| ≤ 24 * q := by
      have e : (t - t₀) * inner ℝ u v₀ = inner ℝ u Δ - inner ℝ u (a₁ v - a₁ v₀) := by
        simp only [Δ, inner_add_right, real_inner_smul_right]; ring
      have h1 : |(t - t₀) * inner ℝ u v₀| ≤ 12 * q := by
        rw [e]; exact (abs_sub _ _).trans (by linarith)
      have hpos : 0 < inner ℝ u v₀ := lt_of_lt_of_le (by norm_num) (huv_half v₀ hv₀V)
      rw [abs_mul, abs_of_pos hpos] at h1
      have h2 := mul_le_mul_of_nonneg_left (huv_half v₀ hv₀V) (abs_nonneg (t - t₀))
      linarith
    have ha_diff : ‖a₁ v - a₁ v₀‖ ≤ 28 * q := by
      have e : a₁ v - a₁ v₀ = Δ - (t - t₀) • v₀ := by simp only [Δ]; abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, (hV v₀ hv₀V).1, mul_one, Real.norm_eq_abs]
      linarith
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
      Fintype.mem_piFinset.mpr fun i => ?_⟩
    · refine floor_mem_Icc (M := 4) (half_pos hq0) ?_
      have hi : |v i - v₀ i| ≤ ‖v - v₀‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (v - v₀) i
      linarith
    · refine floor_mem_Icc (M := 56) (half_pos hq0) ?_
      have hi : |a₁ v i - a₁ v₀ i| ≤ ‖a₁ v - a₁ v₀‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (a₁ v - a₁ v₀) i
      linarith
  have hover := sum_volume_le (K.filter good) (fun k => ⋃ v ∈ T k, Z v)
    (fun k _ => Finset.measurableSet_biUnion _ fun v hv => (hZ v (hTV k v hv)).1) Fx (9 ^ 3 * 113 ^ 3)
    hFx
    (by
      intro k hk x hx
      obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, v, hv, hxv⟩)
  have hsubU : (⋃ k ∈ K.filter good, ⋃ v ∈ T k, Z v) ⊆ ⋃ v ∈ V, Z v := by
    intro x hx
    obtain ⟨k, _, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨v, hv, hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨v, hTV k v hv, hx⟩
  have hfT : ∀ k ∈ K.filter good, volume (⋃ v ∈ T k, Z v) ≠ ⊤ := fun k _ =>
    measure_ne_top_of_subset (Set.biUnion_subset_biUnion_left fun v hv => hTV k v hv) hUZf
  have hover2 : ∑ k ∈ K.filter good, volume.real (⋃ v ∈ T k, Z v) ≤
      ((9 ^ 3 * 113 ^ 3 : ℕ) : ℝ) * volume.real (⋃ v ∈ V, Z v) := by
    have o1 := hover.trans (mul_le_mul_right (measure_mono hsubU) _)
    have o2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hUZf) o1
    rwa [ENNReal.toReal_sum hfT, ENNReal.toReal_mul, ENNReal.toReal_natCast] at o2
  have hall := (Finset.sum_le_sum hcell).trans hover2
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hall
  generalize ∑ k ∈ K.filter good, ((T k).card : ℝ) = N at hgoodN hall
  generalize volume.real (⋃ v ∈ V, Z v) = U at hall ⊢
  have a1 : d ^ (τ * ε) = 256 ^ ε * δ ^ ε := by
    rw [← hqpow, hδp, Real.div_rpow hp0.le (by norm_num)]
    field_simp
  have a2 : 8 * δ ^ ε * N * d ^ 2 ≤ (9 ^ 3 * 113 ^ 3 : ℝ) * U := by
    push_cast at hall; linarith
  have a3 : d ^ (τ * ε) * (d ^ η * V.card) * d ^ 2 ≤ ((160 * (9 ^ 3 * 113 ^ 3) : ℝ) * 256 ^ ε) * U := by
    have hB : (0 : ℝ) < 256 ^ ε := by positivity
    have hC : 0 < δ ^ ε := Real.rpow_pos_of_pos hδ0 _
    calc d ^ (τ * ε) * (d ^ η * V.card) * d ^ 2
        ≤ (256 ^ ε * δ ^ ε) * (1280 * N) * d ^ 2 := by rw [a1]; gcongr
      _ = 160 * 256 ^ ε * (8 * δ ^ ε * N * d ^ 2) := by ring
      _ ≤ 160 * 256 ^ ε * ((9 ^ 3 * 113 ^ 3 : ℝ) * U) := by gcongr
      _ = _ := by ring
  have a4 : d ^ ε₁ ≤ d ^ (τ * ε) * d ^ η * d ^ (g / 2) := by
    rw [← Real.rpow_add hd, ← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
  have a5 := G3 d hd hl3
  have hH : 0 < d ^ (g / 2) := Real.rpow_pos_of_pos hd _
  have hU0 : 0 ≤ U := by
    have h0 : 0 ≤ d ^ (τ * ε) * (d ^ η * V.card) * d ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_right (h0.trans a3) (by positivity)
  calc d ^ ε₁ * (V.card : ℝ) * d ^ 2
      ≤ (d ^ (τ * ε) * d ^ η * d ^ (g / 2)) * V.card * d ^ 2 := by gcongr
    _ = d ^ (g / 2) * (d ^ (τ * ε) * (d ^ η * V.card) * d ^ 2) := by ring
    _ ≤ d ^ (g / 2) * (((160 * (9 ^ 3 * 113 ^ 3) : ℝ) * 256 ^ ε) * U) := by gcongr
    _ = (d ^ (g / 2) * ((160 * (9 ^ 3 * 113 ^ 3) : ℝ) * 256 ^ ε)) * U := by ring
    _ ≤ 1 * U := by gcongr
    _ = U := one_mul U
