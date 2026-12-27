import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology NNReal
open Set Filter OMA.S_mo_496032

set_option maxHeartbeats 1200000 in
private theorem local_normal_offset (S : Type) [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓘(ℝ, E2)) ∞ S] (f ν : S → E3)
    (hf : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x))
    (hν : Continuous ν)
    (hn : ∀ x, ‖ν x‖ = 1 ∧ ∀ v : E2, inner ℝ (ν x)
      (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x v) = 0)
    (a : S) : ∀ᶠ p : ℝ × (S × S) in 𝓝 (0, (a, a)),
      p.1 ≠ 0 → f p.2.1 + p.1 • ν p.2.1 ≠ f p.2.2 := by
  let c := chartAt E2 a
  have ha : a ∈ c.source := mem_chart_source E2 a
  have hca : c a ∈ c.target := c.map_source ha
  let g (z : E2) := f (c.symm z)
  let D : E2 →L[ℝ] E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f a
  have hD : HasFDerivAt g D (c a) := by
    have h := (hf.mdifferentiable (by simp) a).hasMFDerivAt.2
    change HasFDerivWithinAt
      (writtenInExtChartAt (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) a f) D (range (𝓘(ℝ, E2))) (c a) at h
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ,
      writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, Function.id_comp] at h
    exact h
  have hg : ContDiffAt ℝ ∞ g (c a) := by
    have hc : ContMDiffOn (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) ∞ c.symm c.target := contMDiffOn_chart_symm
    exact ((hf.contMDiffAt.comp (c a) (hc.contMDiffAt (c.open_target.mem_nhds hca))).contDiffAt)
  let T := D.coprod (ContinuousLinearMap.toSpanSingleton ℝ (ν a))
  have hTi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro p hp
    change D p.1 + p.2 • ν a = 0 at hp
    have horth : inner ℝ (ν a) (D p.1) = 0 := (hn a).2 p.1
    have hp2 : inner ℝ (ν a) (D p.1 + p.2 • ν a) = inner ℝ (ν a) 0 :=
      congrArg (inner ℝ (ν a)) hp
    rw [inner_add_right, horth, inner_smul_right,
      real_inner_self_eq_norm_sq, (hn a).1, one_pow, mul_one, zero_add, inner_zero_right] at hp2
    have hp1 : p.1 = 0 := by
      rw [hp2, zero_smul, add_zero] at hp
      exact hi a (hp.trans (map_zero D).symm)
    exact Prod.ext hp1 hp2
  have hdim : Module.finrank ℝ (E2 × ℝ) = Module.finrank ℝ E3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
      finrank_euclideanSpace_fin]
  let L := (T.toLinearMap.linearEquivOfInjective hTi hdim).toContinuousLinearEquiv
  let G (p : E2 × ℝ) := g p.1 + p.2 • ν a
  have hG : HasStrictFDerivAt G (L : (E2 × ℝ) →L[ℝ] E3) (c a, 0) :=
    ((hg.hasStrictFDerivAt' hD (by simp)).comp (c a, 0)
        (ContinuousLinearMap.fst ℝ E2 ℝ).hasStrictFDerivAt).add
      (((ContinuousLinearMap.toSpanSingleton ℝ (ν a)).comp
        (ContinuousLinearMap.snd ℝ E2 ℝ)).hasStrictFDerivAt)
  obtain ⟨U, hU, hUopen, happrox⟩ := hG.approximates_deriv_on_open_nhds
  let N : ℝ≥0 := ‖(L.symm : E3 →L[ℝ] E2 × ℝ)‖₊⁻¹
  have hN : 0 < N := inv_pos.mpr L.nnnorm_symm_pos
  let K : ℝ≥0 := (N - N / 2)⁻¹
  have hql : AntilipschitzWith K (U.domRestrict G) :=
    happrox.antilipschitz (Or.inr (by exact NNReal.half_lt_self hN.ne'))
  let δ : ℝ := 1 / (2 * ((K : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hKδ : (K : ℝ) * δ < 1 := by
    dsimp [δ]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith [show 0 ≤ (K : ℝ) from K.coe_nonneg]
  let q0 : ℝ × (S × S) := (0, (a, a))
  have hx : ContinuousAt (fun q : ℝ × (S × S) => c q.2.1) q0 :=
    (c.continuousAt ha).comp continuous_snd.fst.continuousAt
  have hy : ContinuousAt (fun q : ℝ × (S × S) => c q.2.2) q0 :=
    (c.continuousAt ha).comp continuous_snd.snd.continuousAt
  have hU₁ : ∀ᶠ q in 𝓝 q0, (c q.2.1, q.1) ∈ U :=
    (hx.prodMk continuous_fst.continuousAt).eventually_mem (hUopen.mem_nhds hU)
  have hU₂ : ∀ᶠ q in 𝓝 q0, (c q.2.2, (0 : ℝ)) ∈ U :=
    (hy.prodMk continuous_const.continuousAt).eventually_mem (hUopen.mem_nhds hU)
  have hsource₁ : ∀ᶠ q : ℝ × (S × S) in 𝓝 q0, q.2.1 ∈ c.source :=
    continuous_snd.fst.continuousAt.eventually_mem (c.open_source.mem_nhds ha)
  have hsource₂ : ∀ᶠ q : ℝ × (S × S) in 𝓝 q0, q.2.2 ∈ c.source :=
    continuous_snd.snd.continuousAt.eventually_mem (c.open_source.mem_nhds ha)
  have hclose : ∀ᶠ q : ℝ × (S × S) in 𝓝 q0, ‖ν q.2.1 - ν a‖ < δ := by
    have hc : Continuous (fun q : ℝ × (S × S) => ‖ν q.2.1 - ν a‖) :=
      ((hν.comp continuous_snd.fst).sub continuous_const).norm
    exact hc.continuousAt.eventually_mem (isOpen_Iio.mem_nhds (by simpa [q0] using hδ))
  change ∀ᶠ q in 𝓝 q0, _
  filter_upwards [hU₁, hU₂, hsource₁, hsource₂, hclose] with q hq₁ hq₂ hx' hy' hsmall
  intro hq0 heq
  have hle := hql.le_mul_dist ⟨(c q.2.1, q.1), hq₁⟩ ⟨(c q.2.2, 0), hq₂⟩
  change dist (c q.2.1, q.1) (c q.2.2, (0 : ℝ)) ≤
    (K : ℝ) * dist (G (c q.2.1, q.1)) (G (c q.2.2, 0)) at hle
  have hdist : |q.1| ≤ dist (c q.2.1, q.1) (c q.2.2, (0 : ℝ)) := by
    rw [Prod.dist_eq]
    have h := le_max_right (dist (c q.2.1) (c q.2.2)) (dist q.1 (0 : ℝ))
    simpa only [Real.dist_eq, sub_zero] using h
  have hdiff : G (c q.2.1, q.1) - G (c q.2.2, 0) = q.1 • (ν a - ν q.2.1) := by
    dsimp [G, g]
    rw [c.left_inv hx', c.left_inv hy', zero_smul, add_zero, ← heq]
    module
  rw [dist_eq_norm (G _) (G _), hdiff, norm_smul, Real.norm_eq_abs, norm_sub_rev] at hle
  have hup : (K : ℝ) * (|q.1| * ‖ν q.2.1 - ν a‖) ≤ (K : ℝ) * (|q.1| * δ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall.le (abs_nonneg _)) K.coe_nonneg
  have hh := hdist.trans (hle.trans hup)
  rw [mul_left_comm (K : ℝ) |q.1| δ] at hh
  have hlt : |q.1| * ((K : ℝ) * δ) < |q.1| := calc
    _ < |q.1| * 1 := mul_lt_mul_of_pos_left hKδ (abs_pos.mpr hq0)
    _ = _ := mul_one _
  exact hlt.not_ge hh

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro S _ _ _ f ν hf hν hn a
  exact local_normal_offset S f ν hf.1 hf.2 hν hn a
