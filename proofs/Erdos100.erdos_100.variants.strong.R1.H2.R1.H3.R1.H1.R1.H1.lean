import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H1_R1

/-! A strip of width zero is a line. Project onto its unit tangent, then
use the half-open unit intervals starting from the leftmost point. -/

-- Step Erdos100.erdos_100.variants.strong.R1.H2.R1.H3.R1.H1.R1.H1
-- Credit: @qwe75983 with OpenAI Codex

open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H1_R1.H1 := by
  classical
  intro w hw
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rintro A hc sep ⟨a,b,hu,strip⟩
  let f := fun x : ℝ² => a * x 1 - b * x 0
  have iso (x : ℝ²) (hx : x ∈ A) (y : ℝ²) (hy : y ∈ A) : dist x y = |f x - f y| := by
    have hz := abs_nonpos_iff.mp ((strip x hx y hy).trans hw)
    have hs : (x 0 - y 0)^2 + (x 1 - y 1)^2 = (f x - f y)^2 := by
      unfold f
      linear_combination (a * (x 0 - y 0) + b * (x 1 - y 1)) * hz -
        ((x 0 - y 0)^2 + (x 1 - y 1)^2) * hu
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs, hs, Real.sqrt_sq_eq_abs]
  obtain ⟨z, hz, hmin⟩ := A.exists_min_image f (Finset.card_pos.mp (by omega))
  let idx := fun x => ⌊f x - f z⌋₊
  have hinj : Set.InjOn idx (A : Set ℝ²) := by
    intro x hx y hy he
    by_contra hxy
    have h := sep x y z z hx hy hz hz (by rw [dist_self]; exact dist_ne_zero.mpr hxy)
    rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg, iso x hx y hy] at h
    have lx : (idx x : ℝ) ≤ f x - f z := Nat.floor_le (sub_nonneg.mpr (hmin x hx))
    have ly : (idx y : ℝ) ≤ f y - f z := Nat.floor_le (sub_nonneg.mpr (hmin y hy))
    have ux : f x - f z < (idx x : ℝ) + 1 := Nat.lt_floor_add_one _
    have uy : f y - f z < (idx y : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [he] at lx ux
    exact h.not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)
  let D := Metric.diam (A : Set ℝ²)
  have hsub : A.image idx ⊆ Finset.range (⌊D⌋₊ + 1) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    apply (le_abs_self _).trans
    rw [← iso x hx z hz]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hz
  have hc' := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, hc, Finset.card_range] at hc'
  have hcast : (n : ℝ) ≤ (⌊D⌋₊ : ℝ) + 1 := by exact_mod_cast hc'
  have hfloor : (⌊D⌋₊ : ℝ) ≤ D := Nat.floor_le Metric.diam_nonneg
  change (n : ℝ) - 1 ≤ D
  linarith
