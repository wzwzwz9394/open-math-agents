-- Credit: @longvvy
import OMAReductions.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H2_R2

open scoped ComplexConjugate

private lemma disc_maximizer {B : ℝ} (hB : 0 ≤ B) (z : ℂ) :
    ∃ w : ℂ, ‖w‖ ≤ B ∧ (z * w).re = B * ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨0, by simpa using hB, by simp [hz]⟩
  have hn := norm_ne_zero_iff.mpr hz
  refine ⟨(B / ‖z‖) • conj z, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hB (norm_nonneg z)),
      Complex.norm_conj, div_mul_cancel₀ _ hn]
  · rw [mul_smul_comm, Complex.mul_conj, Complex.smul_re, Complex.ofReal_re,
      smul_eq_mul, ← Complex.norm_mul_self_eq_normSq, ← mul_assoc, div_mul_cancel₀ _ hn]

theorem OMA.solution :
    OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H2_R2.H2 := by
  classical
  intro I S B hB test t
  let R : (I → ℂ) →ₗ[ℝ] (t → ℂ) :=
    { toFun := fun f i => f i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  by_contra bad
  have disj : Disjoint (Metric.ball (0 : t → ℂ) (B + 1)) (R '' convexHull ℝ S) := by
    rw [Set.disjoint_left]
    rintro _ hv ⟨f, hf, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hv
    exact bad ⟨f, hf, fun i hi => (norm_le_pi_norm (R f) ⟨i, hi⟩).trans hv.le⟩
  obtain ⟨L, u, hball, hhull⟩ := RCLike.geometric_hahn_banach_open (𝕜 := ℂ)
    (convex_ball _ _) Metric.isOpen_ball ((convex_convexHull ℝ S).linear_image R) disj
  -- Index the coordinate vectors by I so that the dual test uses the original finset.
  let e : I → t → ℂ := fun i j => if i = j.val then 1 else 0
  let a : I → ℂ := fun i => L (e i)
  have eval (f : I → ℂ) : L (R f) = ∑ i ∈ t, a i * f i := by
    have decomp : R f = ∑ i ∈ t, f i • e i := by
      funext j
      simp [Finset.sum_apply, e, R, j.property]
    rw [decomp, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨f, hf, htest⟩ := test t a
  choose w hw hmax using fun i => disc_maximizer hB (a i)
  have hwball : R w ∈ Metric.ball (0 : t → ℂ) (B + 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ?_ (lt_add_one B)
    rw [pi_norm_le_iff_of_nonneg hB]
    exact fun i => hw i.val
  exact lt_irrefl u <| calc
    u ≤ (L (R f)).re := hhull _ ⟨f, subset_convexHull ℝ S hf, rfl⟩
    _ = (∑ i ∈ t, a i * f i).re := by rw [eval]
    _ ≤ B * ∑ i ∈ t, ‖a i‖ := htest
    _ = (L (R w)).re := by
      rw [eval, Complex.re_sum, Finset.mul_sum]
      simp_rw [hmax]
    _ < u := hball _ hwball
