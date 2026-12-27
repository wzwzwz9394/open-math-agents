import OMAReductions.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1

/-!
# Vitushkin: a finite dual test and a common Cauchy transform

The geometric question H1 is about finite collections of poles outside K.
Can their real potentials be uniformly large on K at arbitrarily small
total coefficient cost? No analytic function or measure is quantified there.

H2 is finite-dimensional separation, phrased for a finite set of
coordinates in a product. Separate the projected convex hull from the
open polydisc of radius B + 1. The dual norm is the sum of coefficient
moduli. The unit slack avoids a closedness requirement on the image.

H3 concerns pointwise limits of convex combinations of Cauchy kernels.
These are locally uniformly bounded off K by inverse distance, and the
Laurent coefficient at infinity is fixed by total mass one. This is the
analytic step, independent of projections. Compare the positive measure
formulation in Tolsa, arXiv:math/0204027.

Below we prove the compactness step in the full product topology.
The finite tests need not pick consistent convex combinations. We also
normalize the resulting witness to the exact capacity convention.
-/

namespace OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H2_R2

open Filter MeasureTheory Set OMA.S_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0
open scoped ENNReal Topology Classical

private theorem compact_hull {I : Type} (S : Set (I → ℂ))
    (hb : ∀ i, ∃ R : ℝ, ∀ f ∈ S, ‖f i‖ ≤ R) :
    IsCompact (closure (convexHull ℝ S)) := by
  choose R hR using hb
  let D := fun i => Metric.closedBall (0 : ℂ) (R i)
  have hD : IsCompact {f : I → ℂ | ∀ i, f i ∈ D i} :=
    isCompact_pi_infinite (s := D) (fun i => isCompact_closedBall _ _)
  refine hD.of_isClosed_subset isClosed_closure (closure_minimal ?_ hD.isClosed)
  intro f hf i
  have sub : S ⊆ {g : I → ℂ | g i ∈ D i} := by
    intro g hg
    change g i ∈ Metric.closedBall (0 : ℂ) (R i)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR i g hg
  have cv : Convex ℝ {g : I → ℂ | g i ∈ D i} := by
    intro g hg h hh a b ha hb' hab
    change g i ∈ Metric.closedBall (0 : ℂ) (R i) at hg
    change h i ∈ Metric.closedBall (0 : ℂ) (R i) at hh
    exact convex_closedBall (0 : ℂ) (R i) hg hh ha hb' hab
  exact convexHull_min sub cv hf

private theorem simultaneous {I : Type} (S : Set (I → ℂ)) (C : ℝ)
    (hb : ∀ i, ∃ R : ℝ, ∀ f ∈ S, ‖f i‖ ≤ R)
    (test : ∀ t : Finset I, ∃ f ∈ convexHull ℝ S, ∀ i ∈ t, ‖f i‖ ≤ C) :
    ∃ f ∈ closure (convexHull ℝ S), ∀ i, ‖f i‖ ≤ C := by
  let F : I → Set (I → ℂ) := fun i => {f | ‖f i‖ ≤ C}
  have closed (i : I) : IsClosed (F i) :=
    isClosed_le (continuous_apply i : Continuous (fun f : I → ℂ => f i)).norm continuous_const
  have finite (t : Finset I) :
      (closure (convexHull ℝ S) ∩ ⋂ i ∈ t, F i).Nonempty := by
    obtain ⟨f, hf, h⟩ := test t
    refine ⟨f, subset_closure hf, ?_⟩
    exact mem_iInter.mpr fun i => mem_iInter.mpr fun hi => h i hi
  obtain ⟨f, hf, h⟩ := (compact_hull S hb).inter_iInter_nonempty F closed finite
  exact ⟨f, hf, fun i => mem_iInter.mp h i⟩

def H1 : Prop :=
  ∀ K : Set ℂ, IsCompact K → interior K = ∅ → ¬ K.Countable →
    favardLength K < ⊤ → μH[1] K = ⊤ → 0 < favardLength K →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : Finset ↥(Kᶜ : Set ℂ)) (a : ↥(Kᶜ : Set ℂ) → ℂ),
      ∃ w ∈ K, (∑ z ∈ t, a z * ((z : ℂ) - w)⁻¹).re ≤ B * ∑ z ∈ t, ‖a z‖

def H2 : Prop :=
  ∀ (I : Type) (S : Set (I → ℂ)) (B : ℝ), 0 ≤ B →
    (∀ (t : Finset I) (a : I → ℂ),
      ∃ f ∈ S, (∑ i ∈ t, a i * f i).re ≤ B * ∑ i ∈ t, ‖a i‖) →
    ∀ t : Finset I, ∃ f ∈ convexHull ℝ S, ∀ i ∈ t, ‖f i‖ ≤ B + 1

def H3 : Prop :=
  ∀ K : Set ℂ, IsCompact K → ∀ F : ↥(Kᶜ : Set ℂ) → ℂ,
    F ∈ closure (convexHull ℝ
      ((fun (w : ℂ) (z : ↥(Kᶜ : Set ℂ)) => ((z : ℂ) - w)⁻¹) '' K)) →
    ∃ f : ℂ → ℂ, (∀ z : ↥(Kᶜ : Set ℂ), f z = F z) ∧ AnalyticOnNhd ℂ f Kᶜ ∧
      Tendsto f (cocompact ℂ) (𝓝 0) ∧
      Tendsto (fun z => z * f z) (cocompact ℂ) (𝓝 1)

theorem main : H1 → H2 → H3 → OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1.H2 := by
  intro geometry separate analytic K hK zero empty uncount finite infinite
  by_contra bad
  obtain ⟨B, hB, probes⟩ := geometry K hK empty uncount finite infinite (pos_iff_ne_zero.mpr bad)
  let kernel := fun (w : ℂ) (z : ↥(Kᶜ : Set ℂ)) => ((z : ℂ) - w)⁻¹
  let S := kernel '' K
  have bounded : ∀ z : ↥(Kᶜ : Set ℂ), ∃ R : ℝ, ∀ g ∈ S, ‖g z‖ ≤ R := by
    intro z
    have cont : ContinuousOn (fun w : ℂ => ((z : ℂ) - w)⁻¹) K := by
      have hc : Continuous (fun w : ℂ => (z : ℂ) - w) := continuous_const.sub continuous_id
      apply hc.continuousOn.inv₀
      intro w hw he
      have eq : (z : ℂ) = w := sub_eq_zero.mp he
      exact z.property (eq.symm ▸ hw : (z : ℂ) ∈ K)
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn cont
    refine ⟨R, ?_⟩
    rintro g ⟨w, hw, rfl⟩
    exact hR w hw
  have dual : ∀ (t : Finset ↥(Kᶜ : Set ℂ)) (a : ↥(Kᶜ : Set ℂ) → ℂ),
      ∃ g ∈ S, (∑ i ∈ t, a i * g i).re ≤ B * ∑ i ∈ t, ‖a i‖ := by
    intro t a
    obtain ⟨w, hw, h⟩ := probes t a
    exact ⟨kernel w, ⟨w, hw, rfl⟩, h⟩
  obtain ⟨F, hF, normF⟩ :=
    simultaneous S (B + 1) bounded (separate _ S B hB dual)
  obtain ⟨f, agree, hol, small, coeff⟩ := analytic K hK F hF
  let c : ℂ := ((B + 1 : ℝ) : ℂ)
  have pos : 0 < B + 1 := by linarith
  have cnorm : ‖c‖ = B + 1 := by
    unfold c
    rw [Complex.norm_real, Real.norm_of_nonneg pos.le]
  have cn : c ≠ 0 := norm_pos_iff.mp (by rw [cnorm]; exact pos)
  have an : AnalyticOnNhd ℂ (fun z => f z / c) Kᶜ := by
    intro z hz
    exact (hol z hz).div analyticAt_const cn
  have bound : ∀ z ∉ K, ‖f z / c‖ ≤ 1 := by
    intro z hz
    have eq : f z = F ⟨z, hz⟩ := agree ⟨z, hz⟩
    rw [norm_div, cnorm, eq]
    exact (div_le_one pos).mpr (normF ⟨z, hz⟩)
  have vanish : Tendsto (fun z => f z / c) (cocompact ℂ) (𝓝 0) := by
    simpa only [zero_div] using small.div_const c
  have lim0 := zero (fun z => f z / c) an bound vanish
  have lim1 : Tendsto (fun z => z * (f z / c)) (cocompact ℂ) (𝓝 (1 / c)) := by
    simpa only [mul_div_assoc] using coeff.div_const c
  exact (div_ne_zero one_ne_zero cn) (tendsto_nhds_unique lim1 lim0)

end OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R1_H2_R2
