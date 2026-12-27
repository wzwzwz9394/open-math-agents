import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Topology
open Filter Metric OMA.S_mo_496032 OMA.R_mo_496032_R1_H1_R1_H1_R1 Set

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1.H2 := by
  intro g t z hder hcont hinj
  let secant (f : E2 → E3) (x y : E2) := f x - f y
  change ∃ r > 0, ∀ᶠ u in 𝓝 t, ∀ a ∈ ball z r, ∀ b ∈ ball z r,
    ‖secant (g u) a b - secant (g t) a b‖ ≤ (1 / 2 : ℝ) * ‖secant (g t) a b‖
  let A := fderiv ℝ (g t) z
  have hinj' : Function.Injective A.toLinearMap := hinj
  obtain ⟨K, hK, hanti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hinj'
  let m : ℝ := (K : ℝ)⁻¹
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  have hm : 0 < m := inv_pos.mpr hK'
  have hlow (a b : E2) : m * ‖a - b‖ ≤ ‖A a - A b‖ := by
    have h := hanti.le_mul_dist a b
    change dist a b ≤ (K : ℝ) * dist (A a) (A b) at h
    rw [dist_eq_norm, dist_eq_norm] at h
    have hd : ‖a - b‖ / (K : ℝ) ≤ ‖A a - A b‖ :=
      (div_le_iff₀ hK').2 (by simpa only [mul_comm (K : ℝ)] using h)
    simpa only [m, div_eq_inv_mul] using hd
  have hnear : ∀ᶠ p : unitInterval × E2 in 𝓝 (t, z),
      DifferentiableAt ℝ (g p.1) p.2 ∧ ‖fderiv ℝ (g p.1) p.2 - A‖ ≤ m / 8 := by
    have hnorm : ContinuousAt (fun p : unitInterval × E2 => ‖fderiv ℝ (g p.1) p.2 - A‖) (t,z) :=
      (hcont.sub continuousAt_const).norm
    have hpos : 0 < m / 8 := by positivity
    have he := hnorm.eventually_lt continuousAt_const (show ‖fderiv ℝ (g t) z - A‖ < m / 8 by
      simpa [A] using hpos)
    exact hder.and (he.mono fun _ hp => hp.le)
  obtain ⟨U, hU, V, hV, hnear⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r, hr, ?_⟩
  have ht := mem_of_mem_nhds hU
  have approx (u) (hu : u ∈ U) (a b) (ha : a ∈ ball z r) (hb : b ∈ ball z r) :
      ‖secant (g u) a b - (A a - A b)‖ ≤ (m / 8) * ‖a - b‖ := by
    have hmean := (convex_ball z r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (f := fun c => g u c - A c) (f' := fun c => fderiv ℝ (g u) c - A)
      (fun c hc => (((hnear (show (u, c) ∈ U ×ˢ V from ⟨hu, hball hc⟩)).1.hasFDerivAt).sub
        A.hasFDerivAt).hasFDerivWithinAt)
      (fun c hc => (hnear (show (u, c) ∈ U ×ˢ V from ⟨hu, hball hc⟩)).2) hb ha
    have he : (g u a - A a) - (g u b - A b) = secant (g u) a b - (A a - A b) := by
      unfold secant
      abel
    rw [he] at hmean
    exact hmean
  filter_upwards [hU] with u hu a ha b hb
  have h₀ := approx t ht a b ha hb
  have h₁ := approx u hu a b ha hb
  have h₂ := norm_sub_le (secant (g u) a b - (A a - A b))
    (secant (g t) a b - (A a - A b))
  have h₄ := norm_le_norm_add_norm_sub (secant (g t) a b) (A a - A b)
  rw [sub_sub_sub_cancel_right] at h₂
  nlinarith [hlow a b, mul_nonneg hm.le (norm_nonneg (a - b))]
