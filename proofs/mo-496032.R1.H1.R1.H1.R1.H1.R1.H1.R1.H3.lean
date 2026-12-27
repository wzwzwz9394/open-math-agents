import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped ContDiff Manifold Topology
open Filter Metric OMA.S_mo_496032 Set
open OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1

namespace OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

private theorem local_bound {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    [IsManifold (𝓘(ℝ, E2)) ∞ S] {f d : S → E3} (hf : IsImmersion f)
    (hd : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ d) (x : S) :
    ∃ C > 0, ∃ V : Set S, IsOpen V ∧ x ∈ V ∧
      ∀ a ∈ V, ∀ b ∈ V, ‖d a - d b‖ ≤ C * ‖f a - f b‖ := by
  let c := chartAt E2 x
  let z := c x
  let k (a : E2) := f (c.symm a)
  let l (a : E2) := d (c.symm a)
  have hx : x ∈ c.source := mem_chart_source E2 x
  have hz : z ∈ c.target := c.map_source hx
  have hs : ContMDiffOn (𝓘(ℝ, E2)) (𝓘(ℝ, E2)) ∞ c.symm c.target :=
    contMDiffOn_chart_symm
  have hk (a : E2) (ha : a ∈ c.target) : ContDiffAt ℝ ∞ k a :=
    ((hf.1.contMDiffAt.comp _ (hs.contMDiffAt (c.open_target.mem_nhds ha))).contDiffAt)
  have hl (a : E2) (ha : a ∈ c.target) : ContDiffAt ℝ ∞ l a :=
    ((hd.contMDiffAt.comp _ (hs.contMDiffAt (c.open_target.mem_nhds ha))).contDiffAt)
  let A := fderiv ℝ k z
  have hA : A = mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x := by
    have hdif : MDifferentiableAt (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x :=
      hf.1.contMDiffAt.mdifferentiableAt (by simp)
    simp [A, z, mfderiv, hdif, k, c, mfld_simps, chartAt_self_eq, Function.comp_def]
  have hinj : Function.Injective A.toLinearMap := by
    change Function.Injective A
    rw [hA]
    exact hf.2 x
  obtain ⟨K, hK, hanti⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hinj
  let m : ℝ := (K : ℝ)⁻¹
  have hK' : 0 < (K : ℝ) := by exact_mod_cast hK
  have hm : 0 < m := inv_pos.mpr hK'
  have hlow (a b : E2) : m * ‖a - b‖ ≤ ‖A a - A b‖ := by
    have h := hanti.le_mul_dist a b
    change dist a b ≤ (K : ℝ) * dist (A a) (A b) at h
    rw [dist_eq_norm, dist_eq_norm] at h
    have h' := (div_le_iff₀ hK').2 (by simpa only [mul_comm (K : ℝ)] using h)
    simpa only [m, div_eq_inv_mul] using h'
  let L := ‖fderiv ℝ l z‖ + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hnear : ∀ᶠ a in 𝓝 z, a ∈ c.target ∧
      ‖fderiv ℝ k a - A‖ ≤ m / 2 ∧ ‖fderiv ℝ l a‖ ≤ L := by
    have hcK := ((hk z hz).continuousAt_fderiv (by simp)).sub
      (show ContinuousAt (fun _ : E2 => A) z from continuousAt_const)
    have hcL := (hl z hz).continuousAt_fderiv (by simp)
    have nearK := hcK.norm.eventually_lt continuousAt_const
      (show ‖fderiv ℝ k z - A‖ < m / 2 by simpa [A] using half_pos hm)
    have nearL := hcL.norm.eventually_lt continuousAt_const
      (show ‖fderiv ℝ l z‖ < L by dsimp [L]; linarith)
    filter_upwards [c.open_target.mem_nhds hz, nearK, nearL] with a ha hak hal
    exact ⟨ha, hak.le, hal.le⟩
  obtain ⟨r, hr, hrball⟩ := Metric.mem_nhds_iff.mp hnear
  let V := c.source ∩ c ⁻¹' ball z r
  refine ⟨L / (m / 2), div_pos hL (half_pos hm), V,
    c.isOpen_inter_preimage isOpen_ball, ⟨hx, mem_ball_self hr⟩, ?_⟩
  intro a ha b hb
  have hsmall := (convex_ball z r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ) (f := fun w => k w - A w) (f' := fun w => fderiv ℝ k w - A)
    (fun w hw => ((((hk w (hrball hw).1).differentiableAt (by simp)).hasFDerivAt).sub
      A.hasFDerivAt).hasFDerivWithinAt)
    (fun w hw => (hrball hw).2.1) hb.2 ha.2
  have hlarge := (convex_ball z r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ) (f := l) (f' := fun w => fderiv ℝ l w)
    (fun w hw => (((hl w (hrball hw).1).differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt)
    (fun w hw => (hrball hw).2.2) hb.2 ha.2
  have hlower : (m / 2) * ‖c a - c b‖ ≤ ‖k (c a) - k (c b)‖ := by
    have hdiff : k (c a) - A (c a) - (k (c b) - A (c b)) =
        k (c a) - k (c b) - (A (c a) - A (c b)) := by abel
    rw [hdiff] at hsmall
    have htriangle := norm_le_norm_add_norm_sub (k (c a) - k (c b)) (A (c a) - A (c b))
    linarith [hlow (c a) (c b)]
  have hcompare : ‖l (c a) - l (c b)‖ ≤ (L / (m / 2)) * ‖k (c a) - k (c b)‖ := by
    apply hlarge.trans
    calc
      _ = (L / (m / 2)) * ((m / 2) * ‖c a - c b‖) := by
        rw [← mul_assoc, div_mul_cancel₀ L (ne_of_gt (half_pos hm))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower (div_nonneg hL.le (half_pos hm).le)
  simpa only [k, l, c.left_inv ha.1, c.left_inv hb.1] using hcompare

set_option maxHeartbeats 1200000 in
theorem secant_bound : H3 := by
  intro S _ _ _ _ f d hf hd
  classical
  let D (p : S × S) := ‖d p.1 - d p.2‖
  let F (p : S × S) := ‖f p.1 - f p.2‖
  have hD : Continuous D :=
    ((hd.continuous.comp continuous_fst).sub (hd.continuous.comp continuous_snd)).norm
  have hF : Continuous F :=
    ((hf.1.1.continuous.comp continuous_fst).sub (hf.1.1.continuous.comp continuous_snd)).norm
  have pointwise (p : S × S) : ∃ C > 0, ∃ V : Set (S × S), IsOpen V ∧ p ∈ V ∧
      ∀ q ∈ V, D q ≤ C * F q := by
    obtain ⟨x, y⟩ := p
    by_cases hxy : x = y
    · subst y
      obtain ⟨C, hC, V, hV, hx, hbound⟩ := local_bound hf.1 hd x
      exact ⟨C, hC, V ×ˢ V, hV.prod hV, ⟨hx, hx⟩, fun q hq => hbound _ hq.1 _ hq.2⟩
    · have hpos : 0 < F (x, y) := norm_pos_iff.mpr (sub_ne_zero.mpr (hf.2.ne hxy))
      let C := D (x, y) / F (x, y) + 1
      have hposC : 0 < C := by dsimp [C, D]; positivity
      refine ⟨C, hposC, {q | D q < C * F q}, isOpen_lt hD (continuous_const.mul hF), ?_, ?_⟩
      · change D (x, y) < C * F (x, y)
        dsimp only [C]
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hpos), one_mul]
        exact lt_add_of_pos_right _ hpos
      · exact fun _ hq => hq.le
  choose C hC V hV hp hbound using pointwise
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun p _ => mem_iUnion.mpr ⟨p, hp p⟩)
  have hsum : 0 ≤ ∑ p ∈ s, C p := Finset.sum_nonneg fun p _ => (hC p).le
  refine ⟨1 + ∑ p ∈ s, C p, by linarith, fun x y => ?_⟩
  obtain ⟨p, hp⟩ := mem_iUnion.mp (hs (mem_univ (x, y)))
  obtain ⟨hps, hxy⟩ := mem_iUnion.mp hp
  have hle : C p ≤ ∑ q ∈ s, C q := Finset.single_le_sum (fun q _ => (hC q).le) hps
  have hle' : C p ≤ 1 + ∑ q ∈ s, C q := by linarith
  exact (hbound p (x, y) hxy).trans (mul_le_mul_of_nonneg_right hle' (norm_nonneg _))

end OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 :=
  OMA.P_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.secant_bound
