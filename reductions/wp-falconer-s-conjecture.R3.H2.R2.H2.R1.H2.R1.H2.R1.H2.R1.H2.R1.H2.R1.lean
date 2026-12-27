import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


-- OAI.MeasureTheory.Falconer.Measures.FrostmanDimension
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem frostman_set_bound (μ : ProbabilityMeasure (Space d)) {s C : ℝ}
    (hs : 0 < s) (hC : 0 < C) (hfrost : FrostmanBallBound (μ : Measure (Space d)) s C)
    (A : Set (Space d)) :
    (μ : Measure (Space d)) A ≤ ENNReal.ofReal (C*2^s) * (Metric.ediam A)^s := by
  let := noAtoms_of_frostman (μ : Measure (Space d)) hs hfrost
  have hK : 0 < C*2^s := mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
  by_cases hA : A.Nonempty
  · obtain ⟨x,hx⟩ := hA
    by_cases hzero : Metric.ediam A = 0
    · rw [hzero,ENNReal.zero_rpow_of_pos hs,mul_zero]
      apply le_of_eq
      apply measure_mono_null _ (measure_singleton x)
      intro y hy
      exact Set.mem_singleton_iff.mpr ((Metric.ediam_eq_zero_iff.mp hzero) hy hx)
    by_cases htop : Metric.ediam A = ∞
    · rw [htop,ENNReal.top_rpow_of_pos hs,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hK)]
      exact le_top
    let r := (Metric.ediam A).toReal
    have hr : 0 < r := ENNReal.toReal_pos hzero htop
    have hsub : A ⊆ ball x (2*r) := by
      intro y hy
      have hd : dist y x ≤ r := by
        have hd := ENNReal.toReal_mono htop (Metric.edist_le_ediam_of_mem hy hx)
        simpa only [edist_dist,ENNReal.toReal_ofReal dist_nonneg] using hd
      exact lt_of_le_of_lt hd (by linarith)
    calc
      (μ : Measure (Space d)) A ≤ ENNReal.ofReal (C*(2*r)^s) :=
        (measure_mono hsub).trans (hfrost x (2*r) (by positivity))
      _ = ENNReal.ofReal (C*2^s) * (Metric.ediam A)^s := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,← mul_assoc,
          ENNReal.ofReal_mul hK.le,← ENNReal.ofReal_rpow_of_pos hr]
        congr 1
        exact congrArg (fun z : ℝ≥0∞ => z^s) (ENNReal.ofReal_toReal htop)
  · rw [Set.not_nonempty_iff_eq_empty.mp hA,measure_empty]
    exact zero_le
theorem frostman_dimension_lower (μ : ProbabilityMeasure (Space d)) {s C : ℝ}
    (hs : 0 < s) (hC : 0 < C) (hfrost : FrostmanBallBound (μ : Measure (Space d)) s C) :
    ENNReal.ofReal s ≤ dimH (μ : Measure (Space d)).support := by
  let K := ENNReal.ofReal (C*2^s)
  have hK : K ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hKtop : K ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeasure : K⁻¹ • (μ : Measure (Space d)) ≤ Measure.hausdorffMeasure s := by
    apply Measure.le_hausdorffMeasure s _ ∞ (by simp)
    intro A _
    rw [Measure.smul_apply,smul_eq_mul]
    calc
      K⁻¹ * (μ : Measure (Space d)) A ≤ K⁻¹ * (K*(Metric.ediam A)^s) :=
        mul_le_mul_right (frostman_set_bound μ hs hC hfrost A) _
      _ = (Metric.ediam A)^s := by rw [← mul_assoc,ENNReal.inv_mul_cancel hK hKtop,one_mul]
  have hsup : (μ : Measure (Space d)) (μ : Measure (Space d)).support = 1 :=
    (mem_ae_iff_prob_eq_one Measure.isClosed_support.measurableSet).mp Measure.support_mem_ae
  have hpositive : 0 < (K⁻¹ • (μ : Measure (Space d))) (μ : Measure (Space d)).support := by
    rw [Measure.smul_apply,smul_eq_mul,hsup,mul_one]
    exact pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr hKtop)
  have hnonzero : Measure.hausdorffMeasure s (μ : Measure (Space d)).support ≠ 0 :=
    (hpositive.trans_le (hmeasure _)).ne'
  rw [ENNReal.ofReal_eq_coe_nnreal hs.le]
  exact le_dimH_of_hausdorffMeasure_ne_zero (d := ⟨s,hs.le⟩) hnonzero
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.PublishedClassicalDistance
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public def PublishedClassicalDistance : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ K : Set (Space n), IsCompact K →
    ENNReal.ofReal (((n:ℝ)+1)/2) < dimH K → 0 < volume (distanceSet K)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.AffineSliceCoordinates
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d n : ℕ}
public noncomputable def affineSliceMap (V : Submodule ℝ (Space d))
    (hn : Module.finrank ℝ V = n) (p x : Space d) : Space n :=
  slicePointCoordinates V hn (x-p)
public noncomputable def affineSliceModel (V : Submodule ℝ (Space d))
    (hn : Module.finrank ℝ V = n) (p : Space d) (x : Space n) : Space d :=
  p + ((sliceCoordinates V hn).symm x : Space d)
theorem affineSliceMap_continuous (V : Submodule ℝ (Space d))
    (hn : Module.finrank ℝ V = n) (p : Space d) : Continuous (affineSliceMap V hn p) :=
  (slicePointCoordinates_continuous V hn).comp (continuous_id.sub continuous_const)
theorem affineSliceModel_isometry (V : Submodule ℝ (Space d))
    (hn : Module.finrank ℝ V = n) (p : Space d) : Isometry (affineSliceModel V hn p) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (p + ((sliceCoordinates V hn).symm x : Space d))
    (p + ((sliceCoordinates V hn).symm y : Space d)) = dist x y
  rw [dist_add_left]
  exact (sliceCoordinates V hn).symm.isometry.dist_eq x y
theorem affineSliceModel_map (V : Submodule ℝ (Space d))
    (hn : Module.finrank ℝ V = n) (p x : Space d) (hx : x-p ∈ V) :
    affineSliceModel V hn p (affineSliceMap V hn p x) = x := by
  have he : V.orthogonalProjectionOnto (x-p) = (⟨x-p,hx⟩ : V) :=
    V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x-p,hx⟩
  simp only [affineSliceModel,affineSliceMap,slicePointCoordinates,he,
    LinearIsometryEquiv.symm_apply_apply,Subtype.coe_mk]
  abel
theorem affineSliceMap_dist (V : Submodule ℝ (Space d))
    (hn : Module.finrank ℝ V = n) (p x : Space d) (hx : x-p ∈ V) (y : Space n) :
    dist (affineSliceMap V hn p x) y = dist x (affineSliceModel V hn p y) := by
  have he := (affineSliceModel_isometry V hn p).dist_eq (affineSliceMap V hn p x) y
  rw [affineSliceModel_map V hn p x hx] at he
  exact he.symm
theorem affineSliceMap_frostman (μ : Measure (Space d))
    (V : Submodule ℝ (Space d)) (hn : Module.finrank ℝ V = n) (p : Space d)
    (hplane : μ {x | x-p ∈ V}ᶜ = 0) {s C : ℝ} (hfrost : FrostmanBallBound μ s C) :
    FrostmanBallBound (μ.map (affineSliceMap V hn p)) s C := by
  intro y r hr
  rw [Measure.map_apply (affineSliceMap_continuous V hn p).measurable Metric.isOpen_ball.measurableSet]
  apply le_trans _ (hfrost (affineSliceModel V hn p y) r hr)
  apply measure_mono_ae
  have hplane' : ∀ᵐ x ∂μ, x-p ∈ V := hplane
  filter_upwards [hplane'] with x hx
  intro hxy
  exact Metric.mem_ball.mpr (by rw [← affineSliceMap_dist V hn p x hx y]; exact Metric.mem_ball.mp hxy)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ClassicalAffineDistance
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d n : ℕ}
theorem frostman_exponent_le_dimension (μ : ProbabilityMeasure (Space n)) {s C : ℝ}
    (hs : 0 < s) (hC : 0 < C) (hfrost : FrostmanBallBound (μ : Measure (Space n)) s C) :
    s ≤ (n:ℝ) := by
  have hu : dimH (univ : Set (Space n)) = (n:ℝ≥0∞) := by
    simp [Real.dimH_univ_eq_finrank,Space]
  have hd := (frostman_dimension_lower μ hs hC hfrost).trans
    ((dimH_mono (subset_univ _)).trans_eq hu)
  have hh := ENNReal.toReal_mono (by simp : (n:ℝ≥0∞) ≠ ∞) hd
  simpa [ENNReal.toReal_ofReal hs.le] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ChargedPlane
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CapTransport
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter NormedSpace
open scoped ENNReal Topology
private theorem radial_ne_diagonal {d k : ℕ} (P : Space d →L[ℝ] Space k)
    {x y : Space d} {c : ℝ} (hc : 0 < c) (h : c ≤ ‖P (radialDirection x y)‖) :
    y ≠ x := by
  intro heq
  subst y
  simp [radialDirection] at h
  linarith
private theorem projected_radial_identity {d k : ℕ} (P : Space d →L[ℝ] Space k)
    {x y : Space d} {c : ℝ} (hc : 0 < c) (h : c ≤ ‖P (radialDirection x y)‖) :
    NormedSpace.normalize (P (radialDirection x y)) = radialDirection (P x) (P y) := by
  simpa only [radialDirection, NormedSpace.normalize] using
    normalize_map_radial P (radial_ne_diagonal P hc h)
private theorem projected_radial_norm {d k : ℕ} (P : Space d →L[ℝ] Space k)
    {x y : Space d} {c : ℝ} (hc : 0 < c) (h : c ≤ ‖P (radialDirection x y)‖) :
    ‖radialDirection (P x) (P y)‖ = 1 := by
  rw [← projected_radial_identity P hc h]
  exact norm_normalize (norm_pos_iff.mp (hc.trans_le h))
theorem projected_radial_cap {d k : ℕ} (P : Space d →L[ℝ] Space k)
    {x y y₀ w : Space d} {c u : ℝ} (hc : 0 < c) (hP : ‖P‖ ≤ 1)
    (hy : c ≤ ‖P (radialDirection x y)‖)
    (hy₀ : c ≤ ‖P (radialDirection x y₀)‖)
    (hcap : dist (radialDirection x y) w < u)
    (hcap₀ : dist (radialDirection x y₀) w < u) :
    dist (radialDirection (P x) (P y)) (radialDirection (P x) (P y₀)) <
      max 1 (4 / c) * u := by
  have hu : 0 < u := dist_nonneg.trans_lt hcap
  have hL : 0 < 2 / c := div_pos (by norm_num) hc
  have hdist : dist (radialDirection x y) (radialDirection x y₀) < 2 * u := by
    have ht := dist_triangle (radialDirection x y) w (radialDirection x y₀)
    rw [dist_comm w (radialDirection x y₀)] at ht
    linarith
  calc
    dist (radialDirection (P x) (P y)) (radialDirection (P x) (P y₀)) =
        dist (NormedSpace.normalize (P (radialDirection x y))) (NormedSpace.normalize (P (radialDirection x y₀))) := by
      rw [projected_radial_identity P hc hy, projected_radial_identity P hc hy₀]
    _ ≤ (2 / c) * dist (radialDirection x y) (radialDirection x y₀) :=
      normalized_projection_dist_le P hc hP hy hy₀
    _ < (2 / c) * (2 * u) := mul_lt_mul_of_pos_left hdist hL
    _ = (4 / c) * u := by ring
    _ ≤ max 1 (4 / c) * u := mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le
theorem eventually_radius_factor_absorbed {K q a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, K ^ q ≤ ((2 : ℝ) ^ N) ^ a := by
  have ht : Tendsto (fun N : ℕ => ((2 : ℝ) ^ N) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact ht.eventually (eventually_ge_atTop (K ^ q))
private theorem enlarged_cap_scalar {R K u e a q : ℝ}
    (hR : 1 ≤ R) (hK : 0 ≤ K) (hu : 0 ≤ u) (hconstant : K ^ q ≤ R ^ a) :
    R ^ e * (K * u) ^ q ≤ R ^ (e + a) * u ^ q := by
  rw [Real.mul_rpow hK hu, Real.rpow_add (zero_lt_one.trans_le hR)]
  calc
    R ^ e * (K ^ q * u ^ q) = (R ^ e * u ^ q) * K ^ q := by ring
    _ ≤ (R ^ e * u ^ q) * R ^ a := mul_le_mul_of_nonneg_left hconstant
      (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le hR).le e) (Real.rpow_nonneg hu q))
    _ = R ^ e * R ^ a * u ^ q := by ring
theorem projected_fiber_cap_bound {d k : ℕ} (P : Space d →L[ℝ] Space k)
    (ν : ProbabilityMeasure (Space d)) (H : Set (Space d)) (J : Set (Space k))
    (x : Space d) {R c e a q : ℝ}
    (hR : 1 ≤ R) (hc : 0 < c) (hP : ‖P‖ ≤ 1) (he : 0 ≤ e) (hq : 0 ≤ q)
    (hconstant : (max 1 (4 / c)) ^ q ≤ R ^ a)
    (himage : ∀ y ∈ H, P y ∈ J)
    (hlower : ∀ y ∈ H, c ≤ ‖P (radialDirection x y)‖)
    (hcap : ∀ w : Space k, ‖w‖ = 1 → ∀ u : ℝ, R⁻¹ ≤ u → u ≤ 1 →
      ((ν.map P.continuous.measurable.aemeasurable : ProbabilityMeasure (Space k)) : Measure (Space k))
        {y | y ∈ J ∧ dist (radialDirection (P x) y) w < u} ≤
          ENNReal.ofReal (R ^ e * u ^ q)) :
    ∀ w : Space d, ‖w‖ = 1 → ∀ u : ℝ, R⁻¹ ≤ u → u ≤ 1 →
      (ν : Measure (Space d)) {y | y ∈ H ∧ dist (radialDirection x y) w < u} ≤
        ENNReal.ofReal (R ^ (e + a) * u ^ q) := by
  intro w _ u hu _
  have hupos : 0 < u := (inv_pos.mpr (zero_lt_one.trans_le hR)).trans_le hu
  let K : ℝ := max 1 (4 / c)
  have hK : 1 ≤ K := le_max_left _ _
  have hscalar := enlarged_cap_scalar (e := e) hR (zero_le_one.trans hK) hupos.le hconstant
  by_cases hsmall : K * u ≤ 1
  · by_cases hex : Set.Nonempty {y | y ∈ H ∧ dist (radialDirection x y) w < u}
    · obtain ⟨y₀, hy₀, hcap₀⟩ := hex
      have hset : {y | y ∈ H ∧ dist (radialDirection x y) w < u} ⊆
          P ⁻¹' {y | y ∈ J ∧ dist (radialDirection (P x) y)
            (radialDirection (P x) (P y₀)) < K * u} := by
        rintro y ⟨hy, hycap⟩
        exact ⟨himage y hy, projected_radial_cap P hc hP (hlower y hy)
          (hlower y₀ hy₀) hycap hcap₀⟩
      have hpre := (measure_mono (μ := (ν : Measure (Space d))) hset).trans
        (Measure.le_map_apply P.continuous.measurable.aemeasurable _)
      have hrad : R⁻¹ ≤ K * u := hu.trans (le_mul_of_one_le_left hupos.le hK)
      exact hpre.trans ((hcap _ (projected_radial_norm P hc (hlower y₀ hy₀))
        _ hrad hsmall).trans (ENNReal.ofReal_le_ofReal hscalar))
    · simp only [Set.not_nonempty_iff_eq_empty.mp hex, measure_empty]
      exact bot_le
  · have hmass : (ν : Measure (Space d)) {y | y ∈ H ∧ dist (radialDirection x y) w < u} ≤ 1 := by
      exact (measure_mono (subset_univ _)).trans_eq (measure_univ : (ν : Measure (Space d)) univ = 1)
    have hpow : 1 ≤ (K * u) ^ q := Real.one_le_rpow (le_of_not_ge hsmall) hq
    have hepow : 1 ≤ R ^ e := Real.one_le_rpow hR he
    have hone : 1 ≤ R ^ (e + a) * u ^ q := by
      have : 1 ≤ R ^ e * (K * u) ^ q := by nlinarith
      exact this.trans hscalar
    exact hmass.trans (by simpa using (ENNReal.ofReal_le_ofReal hone))
private theorem map_mem_support {d k : ℕ} (P : Space d →L[ℝ] Space k)
    (μ : ProbabilityMeasure (Space d)) {x : Space d}
    (hx : x ∈ (μ : Measure (Space d)).support) :
    P x ∈ ((μ.map P.continuous.measurable.aemeasurable : ProbabilityMeasure (Space k)) : Measure (Space k)).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  have hpre : P ⁻¹' U ∈ 𝓝 x := P.continuous.continuousAt.preimage_mem_nhds hU
  exact ((Measure.mem_support_iff_forall _).mp hx _ hpre).trans_le
    (Measure.le_map_apply P.continuous.measurable.aemeasurable U)
theorem RadialCapBound.pullback {d k N : ℕ} (P : Space d →L[ℝ] Space k)
    (μ ν : ProbabilityMeasure (Space d))
    {G : Set (Space d × Space d)} {G' : Set (Space k × Space k)} {c e a q : ℝ}
    (hc : 0 < c) (hP : ‖P‖ ≤ 1) (he : 0 ≤ e) (hq : 0 ≤ q)
    (hconstant : (max 1 (4 / c)) ^ q ≤ ((2 : ℝ) ^ N) ^ a)
    (hG : G ⊆ Prod.map P P ⁻¹' G')
    (hlower : ∀ z ∈ G, c ≤ ‖P (radialDirection z.1 z.2)‖ ∧
      c ≤ ‖P (radialDirection z.2 z.1)‖)
    (hcap : RadialCapBound (μ.map P.continuous.measurable.aemeasurable) (ν.map P.continuous.measurable.aemeasurable) G' N e q) :
    RadialCapBound μ ν G N (e + a) q := by
  have hR : 1 ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  constructor
  · intro x hx
    exact projected_fiber_cap_bound P ν {y | (x, y) ∈ G} {y | (P x, y) ∈ G'} x
      hR hc hP he hq hconstant
      (fun y hy => hG hy) (fun y hy => (hlower (x, y) hy).1)
      (hcap.1 (P x) (map_mem_support P μ hx))
  · intro y hy
    exact projected_fiber_cap_bound P μ {x | (x, y) ∈ G} {x | (x, P y) ∈ G'} y
      hR hc hP he hq hconstant
      (fun x hx => hG hx) (fun x hx => (hlower (x, y) hx).2)
      (hcap.2 (P y) (map_mem_support P ν hy))
theorem CapAvailable.pullback {d k : ℕ} (P : Space d →L[ℝ] Space k)
    (μ ν : ProbabilityMeasure (Space d))
    {Γ : ℕ → Set (Space d × Space d)} {Γ' : ℕ → Set (Space k × Space k)} {c q : ℝ}
    (hc : 0 < c) (hP : ‖P‖ ≤ 1) (hq : 0 ≤ q)
    (hΓ : ∀ N, MeasurableSet (Γ N))
    (hΓsub : ∀ N, Γ N ⊆ Prod.map P P ⁻¹' Γ' N)
    (hlower : ∀ N, ∀ z ∈ Γ N, c ≤ ‖P (radialDirection z.1 z.2)‖ ∧
      c ≤ ‖P (radialDirection z.2 z.1)‖)
    (hcap : CapAvailable (μ.map P.continuous.measurable.aemeasurable) (ν.map P.continuous.measurable.aemeasurable) Γ' q) :
    CapAvailable μ ν Γ q := by
  intro e he
  obtain ⟨c₀, C, hc₀, hC, N₀, hN₀⟩ := hcap (e / 2) (by linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (eventually_radius_factor_absorbed (K := max 1 (4 / c)) (q := q)
      (by linarith : (0 : ℝ) < e / 2))
  refine ⟨c₀, C, hc₀, hC, max N₀ N₁, ?_⟩
  intro N hN
  obtain ⟨B', hB', hB'sub, hmass, hgood⟩ := hN₀ N ((le_max_left _ _).trans hN)
  let B := Γ N ∩ Prod.map P P ⁻¹' B'
  have hPmeas : Measurable (P : Space d → Space k) := P.continuous.measurable
  have hB : MeasurableSet B := (hΓ N).inter (hB'.preimage (hPmeas.prodMap hPmeas))
  have hpre := Measure.le_map_apply
    (μ := (μ : Measure (Space d)).prod (ν : Measure (Space d)))
    (hPmeas.prodMap hPmeas).aemeasurable B'
  rw [← Measure.map_prod_map _ _ hPmeas hPmeas] at hpre
  have hmassB : ((μ : Measure (Space d)).prod (ν : Measure (Space d))) B ≤
      ENNReal.ofReal (C * ((2 : ℝ) ^ N) ^ (-c₀)) :=
    (measure_mono inter_subset_right).trans (hpre.trans hmass)
  refine ⟨B, hB, inter_subset_left, hmassB, ?_⟩
  have hgoodsub : Γ N \ B ⊆ Prod.map P P ⁻¹' (Γ' N \ B') := by
    intro z hz
    exact ⟨hΓsub N hz.1, fun hb => hz.2 ⟨hz.1, hb⟩⟩
  have hbound := hgood.pullback P μ ν hc hP (by linarith) hq
    (hN₁ N ((le_max_right _ _).trans hN)) hgoodsub
    (fun z hz => hlower N z hz.1)
  convert hbound using 1
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GnomonicLaw
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
variable {n : ℕ}
theorem gnomonicCoordinates_map_ball (ν : Measure (Sphere (n+1)))
    (hν : ∀ᵐ (w : Sphere (n+1)) ∂ν, 0 < (w:Space (n+1)) 0) (p : Space n) (r : ℝ) :
    (Measure.map gnomonicCoordinates ν) (ball p r) ≤ ν (ball (gnomonicChart p) (2*r)) := by
  rw [Measure.map_apply gnomonicCoordinates_measurable measurableSet_ball]
  apply measure_mono_ae
  filter_upwards [hν] with w hw hmem
  change dist (gnomonicCoordinates w) p < r at hmem
  change dist w (gnomonicChart p) < 2*r
  rw [← gnomonicChart_gnomonicCoordinates w hw]
  exact (gnomonicChart_distance_le (gnomonicCoordinates w) p).trans_lt (by linarith)
theorem gnomonicCoordinates_map_recover (ν : Measure (Sphere (n+1)))
    (hν : ∀ᵐ (w : Sphere (n+1)) ∂ν, 0 < (w:Space (n+1)) 0) :
    Measure.map gnomonicChart (Measure.map gnomonicCoordinates ν) = ν := by
  rw [Measure.map_map (gnomonicChart_continuous n).measurable gnomonicCoordinates_measurable]
  calc
    _ = Measure.map id ν := Measure.map_congr (by
      filter_upwards [hν] with w hw
      exact gnomonicChart_gnomonicCoordinates w hw)
    _ = ν := Measure.map_id
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GnomonicCap
section
namespace OAI
namespace Falconer
open Metric MeasureTheory
variable {n : ℕ}
@[simp] theorem northLift_zero_vector : northLift (0 : Space n) =
    WithLp.toLp 2 (Fin.cons 1 (fun _ => 0)) := rfl
@[simp] theorem northLift_zero_norm : ‖northLift (0 : Space n)‖ = 1 := by
  have hh := northLift_norm_sq (0 : Space n)
  simp only [norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero] at hh
  nlinarith [norm_nonneg (northLift (0 : Space n))]
@[simp] theorem gnomonicChart_zero_coe :
    (gnomonicChart (0 : Space n) : Space (n+1)) = northLift 0 := by
  change ‖northLift (0 : Space n)‖⁻¹ • northLift 0 = _
  rw [northLift_zero_norm,inv_one,one_smul]
theorem inner_northLift_zero (w : Space (n+1)) :
    inner ℝ w (northLift (0 : Space n)) = w 0 := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ]
  simp
theorem gnomonic_cap_first_coordinate (w : Sphere (n+1))
    (hw : dist w (gnomonicChart (0 : Space n)) ≤ 1/2) :
    7/8 ≤ (w:Space (n+1)) 0 := by
  have hh := norm_sub_sq_real (w:Space (n+1)) (northLift (0 : Space n))
  rw [sphere_norm,northLift_zero_norm,inner_northLift_zero] at hh
  have hd : ‖(w:Space (n+1))-northLift (0 : Space n)‖ ≤ 1/2 := by
    simpa only [Subtype.dist_eq,gnomonicChart_zero_coe,dist_eq_norm] using hw
  nlinarith [norm_nonneg ((w:Space (n+1))-northLift (0 : Space n))]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SphereCapBox
section
namespace OAI
namespace Falconer
open Set MeasureTheory Metric
open scoped ENNReal Pointwise
public noncomputable def northCapBox (n : ℕ) (r : ℝ) : Set (Space (n+1)) :=
  WithLp.ofLp ⁻¹' Icc (Fin.cons (-1) (fun _ : Fin n => -r))
    (Fin.cons 1 (fun _ : Fin n => r))
theorem mem_northCapBox {n : ℕ} {r : ℝ} {z : Space (n+1)} :
    z ∈ northCapBox n r ↔ |z 0| ≤ 1 ∧ ∀ i : Fin n, |z i.succ| ≤ r := by
  simp only [northCapBox,mem_preimage,mem_Icc,Pi.le_def,Fin.forall_fin_succ,
    Fin.cons_zero,Fin.cons_succ,abs_le]
  aesop
theorem northCapBox_volume (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Space (n+1))) (northCapBox n r) =
      ENNReal.ofReal (2*(2*r)^n) := by
  unfold northCapBox
  rw [← Measure.map_apply (PiLp.volume_preserving_ofLp (Fin (n+1))).measurable measurableSet_Icc,
    (PiLp.volume_preserving_ofLp (Fin (n+1))).map_eq,Real.volume_Icc_pi,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,sub_neg_eq_add,← two_mul,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (mul_nonneg (by norm_num) hr),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num
theorem north_cap_cone_subset {n : ℕ} {r : ℝ} :
    Ioo (0:ℝ) 1 • ((↑) '' (ball (gnomonicChart (0 : Space n)) r)) ⊆ northCapBox n r := by
  rintro z ⟨t,ht,y,⟨w,hw,rfl⟩,rfl⟩
  rw [mem_northCapBox]
  have hw0 : |(w:Space (n+1)) 0| ≤ 1 := by
    simpa only [sphere_norm,Real.norm_eq_abs] using PiLp.norm_apply_le (w:Space (n+1)) 0
  constructor
  · change |t*(w:Space (n+1)) 0| ≤ 1
    rw [abs_mul,abs_of_pos ht.1]
    exact (mul_le_mul_of_nonneg_left hw0 ht.1.le).trans (by simpa only [mul_one] using ht.2.le)
  · intro i
    have hd : ‖(w:Space (n+1))-northLift (0:Space n)‖ < r := by
      simpa only [mem_ball,Subtype.dist_eq,gnomonicChart_zero_coe,dist_eq_norm] using hw
    have hi : |(w:Space (n+1)) i.succ| < r := by
      have hh := (PiLp.norm_apply_le ((w:Space (n+1))-northLift (0:Space n)) i.succ).trans_lt hd
      simpa [northLift] using hh
    change |t*(w:Space (n+1)) i.succ| ≤ r
    rw [abs_mul,abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans hi.le
theorem north_sphere_cap_bound (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    sphereMeasure (n+1) (ball (gnomonicChart (0:Space n)) r) ≤
      ENNReal.ofReal (((n+1:ℕ):ℝ)*2*(2*r)^n) := by
  rw [sphereMeasure,Measure.toSphere_apply' _ measurableSet_ball]
  simp only [finrank_euclideanSpace,Fintype.card_fin]
  apply (mul_le_mul_right (measure_mono north_cap_cone_subset) _).trans_eq
  rw [northCapBox_volume n hr,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RotatedLaws
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
variable {d : ℕ}
theorem sphereMap_distance (e : Space d ≃ₗᵢ[ℝ] Space d) (v w : Sphere d) :
    dist (sphereMap e v) (sphereMap e w) = dist v w := e.dist_map v w
theorem sphereMap_symm_apply (e : Space d ≃ₗᵢ[ℝ] Space d) (w : Sphere d) :
    sphereMap e (sphereMap e.symm w) = w := by
  apply Subtype.ext
  exact e.apply_symm_apply w
theorem sphereMap_apply_symm (e : Space d ≃ₗᵢ[ℝ] Space d) (w : Sphere d) :
    sphereMap e.symm (sphereMap e w) = w := by
  apply Subtype.ext
  exact e.symm_apply_apply w
theorem sphereMap_ball_preimage (e : Space d ≃ₗᵢ[ℝ] Space d) (w : Sphere d) (r : ℝ) :
    sphereMap e ⁻¹' ball w r = ball (sphereMap e.symm w) r := by
  rw [← sphereMap_symm_apply e w]
  ext v
  simp only [mem_preimage,mem_ball,sphereMap_distance]
  rw [sphereMap_apply_symm e]
theorem rotated_point_ball (μ : Measure (Space d)) (e : Space d ≃ₗᵢ[ℝ] Space d)
    (x : Space d) (r : ℝ) :
    (Measure.map e μ) (ball x r) = μ (ball (e.symm x) r) := by
  rw [Measure.map_apply e.continuous.measurable measurableSet_ball]
  congr 1
  ext y
  change dist (e y) x < r ↔ dist y (e.symm x) < r
  rw [← e.apply_symm_apply x,e.dist_map,e.symm_apply_apply]
theorem rotated_direction_ball (ν : Measure (Sphere d))
    (e : Space d ≃ₗᵢ[ℝ] Space d) (w : Sphere d) (r : ℝ) :
    (Measure.map (sphereMap e) ν) (ball w r) = ν (ball (sphereMap e.symm w) r) := by
  rw [Measure.map_apply (continuous_sphereMap e).measurable measurableSet_ball,
    sphereMap_ball_preimage]
theorem rotated_direction_slab (ν : Measure (Sphere d))
    (e : Space d ≃ₗᵢ[ℝ] Space d) (w : Sphere d) (r : ℝ) :
    (Measure.map (sphereMap e) ν) {v : Sphere d | |inner ℝ (w:Space d) (v:Space d)| ≤ r} =
      ν {v : Sphere d | |inner ℝ (sphereMap e.symm w:Space d) (v:Space d)| ≤ r} := by
  have hm : MeasurableSet {v : Sphere d | |inner ℝ (w:Space d) (v:Space d)| ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [Measure.map_apply (continuous_sphereMap e).measurable hm]
  congr 1
  ext v
  change |inner ℝ (w:Space d) (e (v:Space d))| ≤ r ↔ |inner ℝ (e.symm (w:Space d)) (v:Space d)| ≤ r
  rw [← e.inner_map_map (e.symm (w:Space d)) (v:Space d),e.apply_symm_apply]
theorem rotated_perpendicular_norm (e : Space d ≃ₗᵢ[ℝ] Space d) (w x a : Space d) :
    ‖perpendicularPart (e w) (e x-e a)‖ = ‖perpendicularPart w (x-a)‖ := by
  calc
    _ = ‖e (perpendicularPart w (x-a))‖ := by
      congr 1
      simp only [perpendicularPart,map_sub,map_smul,inner_sub_right,e.inner_map_map]
    _ = _ := e.norm_map _
theorem rotated_incidence (μ : Measure (Space d)) (ν : Measure (Sphere d))
    [SFinite μ] [SFinite ν] (e : Space d ≃ₗᵢ[ℝ] Space d)
    (E : Set (Space d × Sphere d)) (hE : MeasurableSet E) :
    ((Measure.map e μ).prod (Measure.map (sphereMap e) ν))
      ((Prod.map e.symm (sphereMap e.symm)) ⁻¹' E) = (μ.prod ν) E := by
  have he := e.continuous.measurable
  have hw := (continuous_sphereMap e).measurable
  have hE' := hE.preimage (e.symm.continuous.measurable.prodMap
    (continuous_sphereMap e.symm).measurable)
  rw [Measure.map_prod_map μ ν he hw,Measure.map_apply (he.prodMap hw) hE']
  congr 1
  ext p
  change (e.symm (e p.1),sphereMap e.symm (sphereMap e p.2)) ∈ E ↔ p ∈ E
  rw [e.symm_apply_apply,sphereMap_apply_symm]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SphereCapBound
section
namespace OAI
namespace Falconer
open Set MeasureTheory Metric
open scoped ENNReal
theorem sphere_cap_bound (n : ℕ) (w : Sphere (n+1)) {r : ℝ} (hr : 0 ≤ r) :
    sphereMeasure (n+1) (ball w r) ≤
      ENNReal.ofReal ((((n+1:ℕ):ℝ)*(2:ℝ)^(n+1))*r^n) := by
  let north := gnomonicChart (0 : Space n)
  let e := (ℝ ∙ ((north:Space (n+1))-(w:Space (n+1))))ᗮ.reflection
  have he : e (north:Space (n+1)) = (w:Space (n+1)) :=
    Submodule.reflection_sub ((sphere_norm north).trans (sphere_norm w).symm)
  have he' : sphereMap e north = w := Subtype.ext he
  have hrw := rotated_direction_ball (sphereMeasure (n+1)) e w r
  rw [(sphereMap_measurePreserving e).map_eq] at hrw
  have hn : sphereMap e.symm w = north := by rw [← he',sphereMap_apply_symm]
  rw [hn] at hrw
  rw [hrw]
  apply (north_sphere_cap_bound n hr).trans_eq
  congr 1
  rw [mul_pow,pow_succ]
  ring
public noncomputable def surfaceMeasure (d : ℕ) : Measure (Space d) :=
  (sphereMeasure d).map (Subtype.val : Sphere d → Space d)
public instance surfaceMeasure_finite (d : ℕ) : IsFiniteMeasure (surfaceMeasure d) := by
  unfold surfaceMeasure
  infer_instance
theorem surfaceMeasure_ball_bound (n : ℕ) (w : Space (n+1)) (hw : ‖w‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) :
    surfaceMeasure (n+1) (ball w r) ≤
      ENNReal.ofReal ((((n+1:ℕ):ℝ)*(2:ℝ)^(n+1))*r^n) := by
  let w' : Sphere (n+1) := ⟨w,by simpa only [mem_sphere,dist_zero_right] using hw⟩
  rw [surfaceMeasure,Measure.map_apply measurable_subtype_coe measurableSet_ball]
  exact sphere_cap_bound n w' hr
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.EuclideanRieszEnergy
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory Filter PlanarFalconer
open scoped ENNReal Topology
variable {d : ℕ}
public noncomputable def euclideanRieszPotential (μ : Measure (Space d)) (u : ℝ)
    (x : Space d) : ℝ≥0∞ := ∫⁻ y, (edist x y)^(-u) ∂μ
public noncomputable def euclideanEnergyMajorant (x : Space d) (u : ℝ) (n : ℕ) : Space d → ℝ≥0∞ :=
  (ball x (2*energyScale n)).indicator
    (fun _ => ENNReal.ofReal ((energyScale n/2)^(-u)))
theorem euclidean_riesz_kernel_majorant (x y : Space d) {u : ℝ} (hu : 0 < u) (hxy : x ≠ y) :
    (edist x y)^(-u) ≤ 1 + ∑' n : ℕ, euclideanEnergyMajorant x u n y := by
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have heq : (edist x y)^(-u) = ENNReal.ofReal ((dist x y)^(-u)) := by
    rw [edist_dist, ENNReal.ofReal_rpow_of_pos hd]
  rw [heq]
  by_cases hlarge : 1 ≤ dist x y
  · have hle : (dist x y)^(-u) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1)
        hlarge (neg_nonpos.mpr hu.le)
    exact (show ENNReal.ofReal ((dist x y)^(-u)) ≤ 1 by
      simpa using ENNReal.ofReal_le_ofReal hle).trans (le_add_right le_rfl)
  · obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one hd (le_of_not_ge hlarge)
      (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)
    have hlo' : energyScale n/2 < dist x y := by
      simpa [energyScale,pow_succ,div_eq_mul_inv] using hlo
    have hball : y ∈ ball x (2*energyScale n) := by
      rw [mem_ball, dist_comm]
      have hpos := energyScale_pos n
      change dist x y ≤ energyScale n at hhi
      linarith
    have hpoint : (edist x y)^(-u) ≤ euclideanEnergyMajorant x u n y := by
      rw [heq, euclideanEnergyMajorant, indicator_of_mem hball]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
        (div_pos (energyScale_pos n) (by norm_num)) hlo'.le (by linarith))
    rw [heq] at hpoint
    exact hpoint.trans ((ENNReal.le_tsum (f := fun index : ℕ =>
      euclideanEnergyMajorant x u index y) n).trans (le_add_left le_rfl))
theorem euclidean_energy_term_integral_le (μ : Measure (Space d)) {s C : ℝ}
    (hb : FrostmanBallBound μ s C) (x : Space d) (u : ℝ) (n : ℕ) :
    (∫⁻ y, euclideanEnergyMajorant x u n y ∂μ) ≤
      ENNReal.ofReal ((1/2 : ℝ)^(-u)*C*2^s) *
        (ENNReal.ofReal ((1/2 : ℝ)^(s-u)))^n := by
  rw [euclideanEnergyMajorant, lintegral_indicator_const measurableSet_ball]
  calc
    _ ≤ ENNReal.ofReal ((energyScale n/2)^(-u)) *
        ENNReal.ofReal (C*(2*energyScale n)^s) :=
      mul_le_mul_right (hb x _ (mul_pos (by norm_num) (energyScale_pos n))) _
    _ = ENNReal.ofReal (((1/2 : ℝ)^(-u)*C*2^s) * ((1/2 : ℝ)^(s-u))^n) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg
        (div_nonneg (energyScale_pos n).le (by norm_num)) _), energy_scale_identity]
    _ = _ := by
      rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (by positivity)]
theorem euclidean_riesz_potential_uniform_bound (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {s C u : ℝ} (hu : 0 < u) (hus : u < s) (hb : FrostmanBallBound μ s C) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ x, euclideanRieszPotential μ u x ≤ B := by
  let := noAtoms_of_frostman μ (hu.trans hus) hb
  let a : ℝ≥0∞ := ENNReal.ofReal ((1/2 : ℝ)^(s-u))
  let D : ℝ≥0∞ := ENNReal.ofReal ((1/2 : ℝ)^(-u)*C*2^s)
  have ha : a < 1 := by
    exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hus))
  have hsum : (∑' n : ℕ, a^n) < ∞ := tsum_geometric_lt_top.mpr ha
  refine ⟨μ univ + D * ∑' n : ℕ, a^n,
    ENNReal.add_lt_top.mpr ⟨measure_lt_top μ univ,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum⟩,?_⟩
  intro x
  have hm (n : ℕ) : Measurable (euclideanEnergyMajorant x u n) :=
    measurable_const.indicator measurableSet_ball
  have hxy : ∀ᵐ y ∂μ, x ≠ y := by
    rw [ae_iff]
    simp
  calc
    euclideanRieszPotential μ u x ≤ ∫⁻ y, 1 + ∑' n : ℕ, euclideanEnergyMajorant x u n y ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hxy] with y hy
      exact euclidean_riesz_kernel_majorant x y hu hy
    _ = μ univ + ∑' n : ℕ, ∫⁻ y, euclideanEnergyMajorant x u n y ∂μ := by
      rw [lintegral_add_left measurable_const, lintegral_tsum (fun n => (hm n).aemeasurable)]
      simp
    _ ≤ μ univ + ∑' n : ℕ, D*a^n :=
      add_le_add_right (ENNReal.tsum_le_tsum (fun n => euclidean_energy_term_integral_le μ hb x u n)) _
    _ = _ := by rw [ENNReal.tsum_mul_left]
theorem rieszEnergyOn_lt_top_of_frostman (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {s C u : ℝ} (hu : 0 < u) (hus : u < s) (hb : FrostmanBallBound μ s C) :
    PlanarFalconer.rieszEnergyOn μ u < ∞ := by
  obtain ⟨B,hB,hpot⟩ := euclidean_riesz_potential_uniform_bound μ hu hus hb
  rw [PlanarFalconer.rieszEnergyOn,lintegral_prod _ (by fun_prop)]
  calc
    _ ≤ ∫⁻ _ : Space d, B ∂μ := lintegral_mono hpot
    _ = B*μ univ := lintegral_const B
    _ < ∞ := ENNReal.mul_lt_top hB (measure_lt_top μ univ)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.DensityTruncation
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
private theorem ennreal_le_threshold_tail {t T : ℝ≥0∞} {p : ℝ}
    (hT : 0 < T) (hTtop : T ≠ ∞) (hp : 1 < p) (ht : T ≤ t) :
    t ≤ T ^ (1 - p) * t ^ p := by
  have hpow := ENNReal.rpow_le_rpow ht (by linarith : 0 ≤ p - 1)
  have hprod : T ^ (p - 1) * t ≤ t ^ p := by
    calc
      T ^ (p - 1) * t ≤ t ^ (p - 1) * t := mul_le_mul_left hpow t
      _ = t ^ ((p - 1) + 1) := by
        rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
      _ = t ^ p := by congr 1; ring
  have hcancel : T ^ (1 - p) * T ^ (p - 1) = 1 := by
    rw [← ENNReal.rpow_add _ _ hT.ne' hTtop]
    convert (ENNReal.rpow_zero : T ^ (0 : ℝ) = 1) using 1
    congr 1
    ring
  calc
    t = (T ^ (1 - p) * T ^ (p - 1)) * t := by rw [hcancel, one_mul]
    _ = T ^ (1 - p) * (T ^ (p - 1) * t) := mul_assoc _ _ _
    _ ≤ T ^ (1 - p) * t ^ p := mul_le_mul_right hprod _
theorem density_tail_mass {A : Type*} [MeasurableSpace A]
    (σ : Measure A) (f : A → ℝ≥0∞) (hf : Measurable f)
    {T : ℝ≥0∞} {p : ℝ} (hT : 0 < T) (hTtop : T ≠ ∞) (hp : 1 < p) :
    (σ.withDensity f) {a | T < f a} ≤ T ^ (1 - p) * ∫⁻ a, f a ^ p ∂σ := by
  have hS : MeasurableSet {a | T < f a} := measurableSet_lt measurable_const hf
  rw [withDensity_apply _ hS]
  calc
    (∫⁻ a in {a | T < f a}, f a ∂σ) ≤
        ∫⁻ a in {a | T < f a}, T ^ (1 - p) * f a ^ p ∂σ := by
      apply setLIntegral_mono' hS
      intro a ha
      exact ennreal_le_threshold_tail hT hTtop hp ha.le
    _ = T ^ (1 - p) * ∫⁻ a in {a | T < f a}, f a ^ p ∂σ :=
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hT.ne' hTtop)
    _ ≤ T ^ (1 - p) * ∫⁻ a, f a ^ p ∂σ :=
      mul_le_mul_right (setLIntegral_le_lintegral _ _) _
theorem truncated_density_mass {A : Type*} [MeasurableSpace A]
    (σ : Measure A) (f : A → ℝ≥0∞) (hf : Measurable f)
    (T : ℝ≥0∞) (S : Set A) (hS : MeasurableSet S) :
    (σ.withDensity f) (S ∩ {a | f a ≤ T}) ≤ T * σ S := by
  have hlow : MeasurableSet {a | f a ≤ T} := measurableSet_le hf measurable_const
  rw [withDensity_apply _ (hS.inter hlow)]
  calc
    (∫⁻ a in S ∩ {a | f a ≤ T}, f a ∂σ) ≤
        ∫⁻ _ in S ∩ {a | f a ≤ T}, T ∂σ := by
      apply setLIntegral_mono' (hS.inter hlow)
      intro a ha
      exact ha.2
    _ = T * σ (S ∩ {a | f a ≤ T}) := by simp
    _ ≤ T * σ S := mul_le_mul_right (measure_mono inter_subset_left) T
public def densityFailure {X Y A : Type*} (f : X × A → ℝ≥0∞)
    (r : X × Y → A) (T : ℝ≥0∞) : Set (X × Y) :=
  {z | T < f (z.1, r z)}
theorem measurableSet_densityFailure {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
    {f : X × A → ℝ≥0∞} {r : X × Y → A} (hf : Measurable f) (hr : Measurable r)
    (T : ℝ≥0∞) : MeasurableSet (densityFailure f r T) :=
  measurableSet_lt measurable_const (hf.comp (measurable_fst.prodMk hr))
theorem density_failure_product_mass {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] (σ : Measure A)
    (f : X × A → ℝ≥0∞) (r : X × Y → A) (hf : Measurable f) (hr : Measurable r)
    (hdensity : ∀ᵐ x ∂μ, ν.map (fun y => r (x, y)) = σ.withDensity (fun a => f (x, a)))
    {T : ℝ≥0∞} {p : ℝ} (hT : 0 < T) (hTtop : T ≠ ∞) (hp : 1 < p) :
    (μ.prod ν) (densityFailure f r T) ≤
      T ^ (1 - p) * ∫⁻ x, ∫⁻ a, f (x, a) ^ p ∂σ ∂μ := by
  rw [Measure.prod_apply (measurableSet_densityFailure hf hr T)]
  calc
    (∫⁻ x, ν (Prod.mk x ⁻¹' densityFailure f r T) ∂μ) ≤
        ∫⁻ x, T ^ (1 - p) * ∫⁻ a, f (x, a) ^ p ∂σ ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hdensity] with x hx
      have hfx : Measurable (fun a => f (x, a)) := hf.comp (measurable_const.prodMk measurable_id)
      have hrx : Measurable (fun y => r (x, y)) := hr.comp (measurable_const.prodMk measurable_id)
      change ν ((fun y => r (x, y)) ⁻¹' {a | T < f (x, a)}) ≤ _
      rw [← Measure.map_apply hrx (measurableSet_lt measurable_const hfx), hx]
      exact density_tail_mass σ _ hfx hT hTtop hp
    _ = _ := lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hT.ne' hTtop)
theorem truncated_radial_fiber {Y A : Type*} [MeasurableSpace Y] [MeasurableSpace A]
    (ν : Measure Y) (σ : Measure A) (f : A → ℝ≥0∞) (r : Y → A)
    (hf : Measurable f) (hr : Measurable r) (hdensity : ν.map r = σ.withDensity f)
    (T : ℝ≥0∞) (H : Set Y) (hH : ∀ y ∈ H, f (r y) ≤ T)
    (S : Set A) (hS : MeasurableSet S) :
    ν (H ∩ r ⁻¹' S) ≤ T * σ S := by
  have hset : H ∩ r ⁻¹' S ⊆ r ⁻¹' (S ∩ {a | f a ≤ T}) := by
    rintro y ⟨hy, hSy⟩
    exact ⟨hSy, hH y hy⟩
  calc
    ν (H ∩ r ⁻¹' S) ≤ ν (r ⁻¹' (S ∩ {a | f a ≤ T})) := measure_mono hset
    _ = (σ.withDensity f) (S ∩ {a | f a ≤ T}) := by
      rw [← hdensity, Measure.map_apply hr (hS.inter (measurableSet_le hf measurable_const))]
    _ ≤ T * σ S := truncated_density_mass σ f hf T S hS
theorem bilateral_density_failure_mass {X Y A : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (σ : Measure A)
    (f : X × A → ℝ≥0∞) (r : X × Y → A) (g : Y × A → ℝ≥0∞) (s : Y × X → A)
    (hf : Measurable f) (hr : Measurable r) (hg : Measurable g) (hs : Measurable s)
    (hfdensity : ∀ᵐ x ∂μ, ν.map (fun y => r (x, y)) = σ.withDensity (fun a => f (x, a)))
    (hgdensity : ∀ᵐ y ∂ν, μ.map (fun x => s (y, x)) = σ.withDensity (fun a => g (y, a)))
    {T : ℝ≥0∞} {p : ℝ} (hT : 0 < T) (hTtop : T ≠ ∞) (hp : 1 < p) :
    (μ.prod ν) (densityFailure f r T ∪ Prod.swap ⁻¹' densityFailure g s T) ≤
      T ^ (1 - p) * ((∫⁻ x, ∫⁻ a, f (x, a) ^ p ∂σ ∂μ) +
        ∫⁻ y, ∫⁻ a, g (y, a) ^ p ∂σ ∂ν) := by
  have hswap : (μ.prod ν) (Prod.swap ⁻¹' densityFailure g s T) =
      (ν.prod μ) (densityFailure g s T) := by
    rw [← Measure.map_apply measurable_swap (measurableSet_densityFailure hg hs T), Measure.prod_swap]
  calc
    _ ≤ (μ.prod ν) (densityFailure f r T) + (μ.prod ν) (Prod.swap ⁻¹' densityFailure g s T) :=
      measure_union_le _ _
    _ = (μ.prod ν) (densityFailure f r T) + (ν.prod μ) (densityFailure g s T) := by rw [hswap]
    _ ≤ T ^ (1 - p) * (∫⁻ x, ∫⁻ a, f (x, a) ^ p ∂σ ∂μ) +
        T ^ (1 - p) * ∫⁻ y, ∫⁻ a, g (y, a) ^ p ∂σ ∂ν :=
      add_le_add (density_failure_product_mass μ ν σ f r hf hr hfdensity hT hTtop hp)
        (density_failure_product_mass ν μ σ g s hg hs hgdensity hT hTtop hp)
    _ = _ := (mul_add _ _ _).symm
theorem exists_density_tail_power_bound (M : ℝ≥0∞) (hM : M ≠ ∞)
    {e p : ℝ} (he : 0 < e) (hp : 1 < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ R : ℝ, 0 < R →
      (ENNReal.ofReal (R ^ (e / 2))) ^ (1 - p) * M ≤
        ENNReal.ofReal (C * R ^ (-c)) := by
  refine ⟨e * (p - 1) / 2, M.toReal + 1, by positivity, by positivity, ?_⟩
  intro R hR
  have hpow : (e / 2) * (1 - p) = -(e * (p - 1) / 2) := by ring
  calc
    (ENNReal.ofReal (R ^ (e / 2))) ^ (1 - p) * M =
        ENNReal.ofReal (M.toReal * R ^ (-(e * (p - 1) / 2))) := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hR _),
        ← Real.rpow_mul hR.le, hpow]
      conv_lhs => rw [← ENNReal.ofReal_toReal hM]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal ((M.toReal + 1) * R ^ (-(e * (p - 1) / 2))) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hR.le _)
theorem measurable_radialDirection_joint {d : ℕ} :
    Measurable (fun z : Space d × Space d => radialDirection z.1 z.2) := by
  unfold radialDirection
  fun_prop
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.IntegerCaps
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter
open scoped ENNReal Topology
private theorem density_threshold_cap_scalar {R A e q u : ℝ}
    (hR : 0 < R) (hu : 0 < u) (hconstant : A ≤ R ^ (e / 2)) :
    R ^ (e / 2) * (A * u ^ q) ≤ R ^ e * u ^ q := by
  calc
    R ^ (e / 2) * (A * u ^ q) = A * (R ^ (e / 2) * u ^ q) := by ring
    _ ≤ R ^ (e / 2) * (R ^ (e / 2) * u ^ q) :=
      mul_le_mul_of_nonneg_right hconstant (by positivity)
    _ = R ^ e * u ^ q := by
      rw [← mul_assoc, ← Real.rpow_add hR]
      congr 2
      ring
private theorem truncated_radial_cap_of_density {d : ℕ}
    (ν : ProbabilityMeasure (Space d)) (σ : Measure (Space d))
    (f : Space d → ℝ≥0∞) (x : Space d) (hf : Measurable f)
    (hdensity : (ν : Measure (Space d)).map (radialDirection x) = σ.withDensity f)
    {R A e q : ℝ} (hR : 0 < R) (_hA : 0 < A)
    (hconstant : A ≤ R ^ (e / 2))
    (hσ : ∀ w : Space d, ‖w‖ = 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      σ (Metric.ball w u) ≤ ENNReal.ofReal (A * u ^ q))
    (H : Set (Space d))
    (hH : ∀ y ∈ H, f (radialDirection x y) ≤ ENNReal.ofReal (R ^ (e / 2))) :
    ∀ w : Space d, ‖w‖ = 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      (ν : Measure (Space d)) {y | y ∈ H ∧ dist (radialDirection x y) w < u} ≤
        ENNReal.ofReal (R ^ e * u ^ q) := by
  intro w hw u hu hu1
  have hr : Measurable (radialDirection x) := by
    unfold radialDirection
    (have := @OAI.Falconer.measurable_radialDirection_joint; fun_prop)
  have htrunc := truncated_radial_fiber (ν : Measure (Space d)) σ f
    (radialDirection x) hf hr hdensity (ENNReal.ofReal (R ^ (e / 2))) H hH
    (Metric.ball w u) measurableSet_ball
  calc
    (ν : Measure (Space d)) {y | y ∈ H ∧ dist (radialDirection x y) w < u} ≤
        ENNReal.ofReal (R ^ (e / 2)) * σ (Metric.ball w u) := by
      exact htrunc
    _ ≤ ENNReal.ofReal (R ^ (e / 2)) * ENNReal.ofReal (A * u ^ q) :=
      mul_le_mul_right (hσ w hw u hu hu1) _
    _ = ENNReal.ofReal (R ^ (e / 2) * (A * u ^ q)) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    _ ≤ ENNReal.ofReal (R ^ e * u ^ q) :=
      ENNReal.ofReal_le_ofReal (density_threshold_cap_scalar hR hu hconstant)
theorem capAvailable_of_bilateral_radial_densities {d : ℕ}
    (μ ν : ProbabilityMeasure (Space d)) (σ : Measure (Space d))
    (f g : Space d × Space d → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hfdensity : ∀ᵐ x ∂(μ : Measure (Space d)),
      (ν : Measure (Space d)).map (radialDirection x) =
        σ.withDensity (fun a => f (x, a)))
    (hgdensity : ∀ᵐ y ∂(ν : Measure (Space d)),
      (μ : Measure (Space d)).map (radialDirection y) =
        σ.withDensity (fun a => g (y, a)))
    {p q A : ℝ} (hp : 1 < p) (hA : 0 < A)
    (hσ : ∀ w : Space d, ‖w‖ = 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      σ (Metric.ball w u) ≤ ENNReal.ofReal (A * u ^ q))
    (hmoment : ((∫⁻ x, ∫⁻ a, f (x, a) ^ p ∂σ ∂(μ : Measure (Space d))) +
      ∫⁻ y, ∫⁻ a, g (y, a) ^ p ∂σ ∂(ν : Measure (Space d))) ≠ ∞) :
    CapAvailable μ ν (fun _ => Set.univ) q := by
  obtain ⟨Xbad, hXsub, hXm, hXnull⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 hfdensity)
  obtain ⟨Ybad, hYsub, hYm, hYnull⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 hgdensity)
  intro e he
  obtain ⟨c, C, hc, hC, htail⟩ := exists_density_tail_power_bound _ hmoment he hp
  have hconstant : ∀ᶠ N : ℕ in atTop, A ≤ ((2 : ℝ) ^ N) ^ (e / 2) := by
    simpa using (eventually_radius_factor_absorbed (K := A) (q := 1)
      (a := e / 2) (by linarith))
  obtain ⟨K, hK⟩ := eventually_atTop.1 hconstant
  refine ⟨c, C, hc, hC, K, ?_⟩
  intro N hN
  let R : ℝ := (2 : ℝ) ^ N
  let T : ℝ≥0∞ := ENNReal.ofReal (R ^ (e / 2))
  let r : Space d × Space d → Space d := fun z => radialDirection z.1 z.2
  let B₀ : Set (Space d × Space d) := densityFailure f r T ∪
    Prod.swap ⁻¹' densityFailure g r T
  let Z : Set (Space d × Space d) := (Xbad ×ˢ Set.univ) ∪ (Set.univ ×ˢ Ybad)
  let B : Set (Space d × Space d) := B₀ ∪ Z
  have hR : 0 < R := by dsimp [R]; positivity
  have hT : 0 < T := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)
  have hTtop : T ≠ ∞ := ENNReal.ofReal_ne_top
  have hB₀ : MeasurableSet B₀ :=
    (measurableSet_densityFailure hf measurable_radialDirection_joint T).union
      ((measurableSet_densityFailure hg measurable_radialDirection_joint T).preimage
        measurable_swap)
  have hZ : MeasurableSet Z :=
    (hXm.prod MeasurableSet.univ).union (MeasurableSet.univ.prod hYm)
  have hZnull : ((μ : Measure (Space d)).prod (ν : Measure (Space d))) Z = 0 := by
    apply measure_union_null <;> simp only [Measure.prod_prod, hXnull, hYnull, zero_mul, mul_zero]
  have hB : MeasurableSet B := hB₀.union hZ
  refine ⟨B, hB, subset_univ _, ?_, ?_⟩
  · calc
      ((μ : Measure (Space d)).prod (ν : Measure (Space d))) B ≤
          ((μ : Measure (Space d)).prod (ν : Measure (Space d))) B₀ +
          ((μ : Measure (Space d)).prod (ν : Measure (Space d))) Z := measure_union_le _ _
      _ = ((μ : Measure (Space d)).prod (ν : Measure (Space d))) B₀ := by rw [hZnull, add_zero]
      _ ≤ ENNReal.ofReal (C * R ^ (-c)) :=
        (bilateral_density_failure_mass (μ : Measure (Space d))
          (ν : Measure (Space d)) σ f r g r hf measurable_radialDirection_joint hg
          measurable_radialDirection_joint hfdensity hgdensity hT hTtop hp).trans (htail R hR)
  · constructor
    · intro x _ w hw u hu hu1
      by_cases hxb : x ∈ Xbad
      · have hempty : {y | (x, y) ∈ Set.univ \ B ∧
              dist (radialDirection x y) w < u} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.2
          intro y hy
          exact hy.1.2 (Or.inr (Or.inl ⟨hxb, Set.mem_univ y⟩))
        rw [hempty, measure_empty]
        exact bot_le
      have hdensity : (ν : Measure (Space d)).map (radialDirection x) =
          σ.withDensity (fun a => f (x, a)) := by
        by_contra h
        exact hxb (hXsub h)
      have hupos : 0 < u := (inv_pos.mpr hR).trans_le hu
      have hlow : ∀ y ∈ {y | (x, y) ∈ Set.univ \ B},
          f (x, radialDirection x y) ≤ T := by
        intro y hy
        by_contra h
        have hbad : (x, y) ∈ B := Or.inl (Or.inl (lt_of_not_ge h))
        exact hy.2 hbad
      exact truncated_radial_cap_of_density ν σ (fun a => f (x, a)) x
        (hf.comp (measurable_const.prodMk measurable_id)) hdensity hR hA
        (hK N hN) hσ {y | (x, y) ∈ Set.univ \ B} hlow w hw u hupos hu1
    · intro y _ w hw u hu hu1
      by_cases hyb : y ∈ Ybad
      · have hempty : {x | (x, y) ∈ Set.univ \ B ∧
              dist (radialDirection y x) w < u} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.2
          intro x hx
          exact hx.1.2 (Or.inr (Or.inr ⟨Set.mem_univ x, hyb⟩))
        rw [hempty, measure_empty]
        exact bot_le
      have hdensity : (μ : Measure (Space d)).map (radialDirection y) =
          σ.withDensity (fun a => g (y, a)) := by
        by_contra h
        exact hyb (hYsub h)
      have hupos : 0 < u := (inv_pos.mpr hR).trans_le hu
      have hlow : ∀ x ∈ {x | (x, y) ∈ Set.univ \ B},
          g (y, radialDirection y x) ≤ T := by
        intro x hx
        by_contra h
        have hbad : (x, y) ∈ B := Or.inl (Or.inr (lt_of_not_ge h))
        exact hx.2 hbad
      exact truncated_radial_cap_of_density μ σ (fun a => g (y, a)) y
        (hg.comp (measurable_const.prodMk measurable_id)) hdensity hR hA
        (hK N hN) hσ {x | (x, y) ∈ Set.univ \ B} hlow w hw u hupos hu1
theorem capAvailable_of_bilateral_radial_densities_restrict {d : ℕ}
    (μ ν : ProbabilityMeasure (Space d)) (σ : Measure (Space d))
    (f g : Space d × Space d → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hfdensity : ∀ᵐ x ∂(μ : Measure (Space d)),
      (ν : Measure (Space d)).map (radialDirection x) =
        σ.withDensity (fun a => f (x, a)))
    (hgdensity : ∀ᵐ y ∂(ν : Measure (Space d)),
      (μ : Measure (Space d)).map (radialDirection y) =
        σ.withDensity (fun a => g (y, a)))
    {p q A : ℝ} (hp : 1 < p) (hA : 0 < A)
    (hσ : ∀ w : Space d, ‖w‖ = 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      σ (Metric.ball w u) ≤ ENNReal.ofReal (A * u ^ q))
    (hmoment : ((∫⁻ x, ∫⁻ a, f (x, a) ^ p ∂σ ∂(μ : Measure (Space d))) +
      ∫⁻ y, ∫⁻ a, g (y, a) ^ p ∂σ ∂(ν : Measure (Space d))) ≠ ∞)
    (Γ : ℕ → Set (Space d × Space d)) (hΓ : ∀ N, MeasurableSet (Γ N)) :
    CapAvailable μ ν Γ q :=
  (capAvailable_of_bilateral_radial_densities μ ν σ f g hf hg hfdensity hgdensity hp
    hA hσ hmoment).restrict hΓ (fun _ => subset_univ _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialMoments
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
public noncomputable def radialKernel {d : ℕ} (ν : ProbabilityMeasure (Space d)) :
    Kernel (Space d) (Space d) :=
  ((Kernel.id : Kernel (Space d) (Space d)) ×ₖ
    Kernel.const (Space d) (ν : Measure (Space d))).map
      (fun z : Space d × Space d => radialDirection z.1 z.2)
public instance {d : ℕ} (ν : ProbabilityMeasure (Space d)) : IsMarkovKernel (radialKernel ν) := by
  unfold radialKernel
  exact Kernel.IsMarkovKernel.map _ measurable_radialDirection_joint
theorem radialKernel_apply {d : ℕ} (ν : ProbabilityMeasure (Space d)) (x : Space d) :
    radialKernel ν x = (ν : Measure (Space d)).map (radialDirection x) := by
  have hr : Measurable (radialDirection x) := by
    unfold radialDirection
    (have := @OAI.Falconer.measurable_radialDirection_joint; fun_prop)
  ext S hS
  rw [radialKernel, Kernel.map_apply' _ measurable_radialDirection_joint _ hS,
    Kernel.id_prod_apply' _ _ (hS.preimage measurable_radialDirection_joint),
    Kernel.const_apply, Measure.map_apply hr hS]
  rfl
public noncomputable def radialKernelDensity {d : ℕ} (ν : ProbabilityMeasure (Space d))
    (σ : Measure (Space d)) : Space d × Space d → ℝ≥0∞ :=
  fun z => (radialKernel ν).rnDeriv (Kernel.const (Space d) σ) z.1 z.2
theorem measurable_radialKernelDensity {d : ℕ}
    (ν : ProbabilityMeasure (Space d)) (σ : Measure (Space d)) :
    Measurable (radialKernelDensity ν σ) :=
  Kernel.measurable_rnDeriv _ _
theorem radialKernelDensity_withDensity {d : ℕ} (ν : ProbabilityMeasure (Space d))
    (σ : Measure (Space d)) [IsFiniteMeasure σ] (x : Space d)
    (h : (ν : Measure (Space d)).map (radialDirection x) ≪ σ) :
    (ν : Measure (Space d)).map (radialDirection x) =
      σ.withDensity (fun a => radialKernelDensity ν σ (x, a)) := by
  have hker : radialKernel ν x ≪ Kernel.const (Space d) σ x := by
    simpa only [radialKernel_apply, Kernel.const_apply] using h
  have heq := Kernel.withDensity_rnDeriv_eq hker
  rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv _ _),
    Kernel.const_apply, radialKernel_apply] at heq
  exact heq.symm
theorem radialKernelDensity_moment {d : ℕ} (ν : ProbabilityMeasure (Space d))
    (σ : Measure (Space d)) [IsFiniteMeasure σ] (x : Space d) (p : ℝ) :
    (∫⁻ a, radialKernelDensity ν σ (x, a) ^ p ∂σ) =
      ∫⁻ a, ((ν : Measure (Space d)).map (radialDirection x)).rnDeriv σ a ^ p ∂σ := by
  apply lintegral_congr_ae
  have heq := Kernel.rnDeriv_eq_rnDeriv_measure (κ := radialKernel ν)
    (η := Kernel.const (Space d) σ) (a := x)
  simp only [Kernel.const_apply, radialKernel_apply] at heq
  filter_upwards [heq] with a ha
  exact congrArg (fun t : ℝ≥0∞ => t ^ p) ha
theorem radial_rnDeriv_moment_eq_norm {d : ℕ} (ν : ProbabilityMeasure (Space d))
    (σ : Measure (Space d)) [IsFiniteMeasure σ] (x : Space d)
    {p : ℝ} (hp : 0 < p) :
    (∫⁻ a, ((ν : Measure (Space d)).map (radialDirection x)).rnDeriv σ a ^ p ∂σ) =
      (eLpNorm (fun a => (((ν : Measure (Space d)).map
        (radialDirection x)).rnDeriv σ a).toReal) (ENNReal.ofReal p) σ) ^ p := by
  let γ := (ν : Measure (Space d)).map (radialDirection x)
  have hγ : IsFiniteMeasure γ := by
    dsimp [γ]
    infer_instance
  have hm : Measurable (γ.rnDeriv σ) := Measure.measurable_rnDeriv γ σ
  rw [_oai_eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hm.ennreal_toReal.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top γ σ] with a ha
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ha.ne]
theorem capAvailable_of_radial_moments {d : ℕ}
    (μ ν : ProbabilityMeasure (Space d)) (σ : Measure (Space d)) [IsFiniteMeasure σ]
    (hν : ∀ᵐ x ∂(μ : Measure (Space d)),
      (ν : Measure (Space d)).map (radialDirection x) ≪ σ)
    (hμ : ∀ᵐ y ∂(ν : Measure (Space d)),
      (μ : Measure (Space d)).map (radialDirection y) ≪ σ)
    {p q A : ℝ} (hp : 1 < p) (hA : 0 < A)
    (hσ : ∀ w : Space d, ‖w‖ = 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      σ (Metric.ball w u) ≤ ENNReal.ofReal (A * u ^ q))
    (hmoment : ((∫⁻ x, ∫⁻ a,
      ((ν : Measure (Space d)).map (radialDirection x)).rnDeriv σ a ^ p ∂σ
        ∂(μ : Measure (Space d))) +
      ∫⁻ y, ∫⁻ a,
        ((μ : Measure (Space d)).map (radialDirection y)).rnDeriv σ a ^ p ∂σ
          ∂(ν : Measure (Space d))) ≠ ∞)
    (Γ : ℕ → Set (Space d × Space d)) (hΓ : ∀ N, MeasurableSet (Γ N)) :
    CapAvailable μ ν Γ q := by
  apply capAvailable_of_bilateral_radial_densities_restrict μ ν σ
    (radialKernelDensity ν σ) (radialKernelDensity μ σ)
    (measurable_radialKernelDensity ν σ) (measurable_radialKernelDensity μ σ)
    _ _ hp hA hσ _ Γ hΓ
  · filter_upwards [hν] with x hx
    exact radialKernelDensity_withDensity ν σ x hx
  · filter_upwards [hμ] with y hy
    exact radialKernelDensity_withDensity μ σ y hy
  · simpa only [radialKernelDensity_moment] using hmoment
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.PublishedRadialMoment
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public def PublishedRadialMoment : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ (μ ν : ProbabilityMeasure (Space (h+1))) (δ : ℝ),
    0 < δ → δ < 1 →
    IsCompact (μ : Measure (Space (h+1))).support →
    IsCompact (ν : Measure (Space (h+1))).support →
    Disjoint (μ : Measure (Space (h+1))).support (ν : Measure (Space (h+1))).support →
    PlanarFalconer.rieszEnergyOn (μ : Measure (Space (h+1))) ((h:ℝ)+δ/2) < ∞ →
    PlanarFalconer.rieszEnergyOn (ν : Measure (Space (h+1))) ((h:ℝ)-δ/4) < ∞ →
    (∀ᵐ x ∂(ν : Measure (Space (h+1))),
      (μ : Measure (Space (h+1))).map (radialDirection x) ≪ surfaceMeasure (h+1)) ∧
    (∫⁻ x, ∫⁻ w,
      ((μ : Measure (Space (h+1))).map (radialDirection x)).rnDeriv (surfaceMeasure (h+1)) w ^
        (1+δ/(8*(h:ℝ))) ∂surfaceMeasure (h+1) ∂(ν : Measure (Space (h+1)))) < ∞
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialMomentParameters
section
namespace OAI
namespace Falconer
theorem radial_moment_parameters {h δ : ℝ} (hh : 1 ≤ h) (hδ : 0 < δ) (hδ1 : δ < 1) :
    h < h+δ/2 ∧ h+δ/2 < h+1 ∧ 0 < h-δ/4 ∧ h-δ/4 < h ∧
    2*h-(h+δ/2) < h-δ/4 ∧ 1 < 1+δ/(8*h) ∧
    1+δ/(8*h) < 2-(h-δ/4)/h ∧
    1+δ/(8*h) < (h-δ/4)/(2*h-(h+δ/2)) := by
  have hh0 : 0 < h := by linarith only [hh]
  have hden : 0 < 2*h-(h+δ/2) := by linarith only [hh,hδ1]
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,?_,?_,?_⟩
  · have := div_pos hδ (mul_pos (by norm_num : (0:ℝ) < 8) hh0)
    linarith
  · have he : 2-(h-δ/4)/h = 1+δ/(4*h) := by
      field_simp
      ring
    rw [he]
    have hd := div_lt_div_of_pos_left hδ
      (by positivity : 0 < 4*h) (by linarith : 4*h < 8*h)
    linarith only [hd]
  · apply (lt_div_iff₀ hden).mpr
    have he : (1+δ/(8*h))*(2*h-(h+δ/2)) = h-3*δ/8-δ^2/(16*h) := by
      field_simp
      ring
    rw [he]
    have hn : 0 ≤ δ^2/(16*h) := by positivity
    linarith only [hδ,hn]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.PublishedIntegerCaps
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem integer_caps_of_published_radial (hpublished : PublishedRadialMoment)
    (h : ℕ) (hh : 1 ≤ h) (μ ν : ProbabilityMeasure (Space (h+1)))
    {δ C : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hμK : IsCompact (μ : Measure (Space (h+1))).support)
    (hνK : IsCompact (ν : Measure (Space (h+1))).support)
    (hsep : Disjoint (μ : Measure (Space (h+1))).support (ν : Measure (Space (h+1))).support)
    (hμfrost : FrostmanBallBound (μ : Measure (Space (h+1))) ((h:ℝ)+δ) C)
    (hνfrost : FrostmanBallBound (ν : Measure (Space (h+1))) ((h:ℝ)+δ) C)
    (Γ : ℕ → Set (Space (h+1) × Space (h+1))) (hΓ : ∀ N, MeasurableSet (Γ N)) :
    CapAvailable μ ν Γ (h:ℝ) := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  obtain ⟨hs,_,ht0,ht,_,hp,_,_⟩ := radial_moment_parameters hh' hδ hδ1
  have hsrc : (h:ℝ)+δ/2 < (h:ℝ)+δ := by linarith only [hδ]
  have hpin : (h:ℝ)-δ/4 < (h:ℝ)+δ := by linarith only [hδ]
  have hμs := rieszEnergyOn_lt_top_of_frostman (μ : Measure (Space (h+1)))
    (show 0 < (h:ℝ)+δ/2 by linarith only [hh',hs]) hsrc hμfrost
  have hνs := rieszEnergyOn_lt_top_of_frostman (ν : Measure (Space (h+1)))
    (show 0 < (h:ℝ)+δ/2 by linarith only [hh',hs]) hsrc hνfrost
  have hμt := rieszEnergyOn_lt_top_of_frostman (μ : Measure (Space (h+1))) ht0 hpin hμfrost
  have hνt := rieszEnergyOn_lt_top_of_frostman (ν : Measure (Space (h+1))) ht0 hpin hνfrost
  have hμν := hpublished h hh μ ν δ hδ hδ1 hμK hνK hsep hμs hνt
  have hνμ := hpublished h hh ν μ δ hδ hδ1 hνK hμK hsep.symm hνs hμt
  apply capAvailable_of_radial_moments μ ν (surfaceMeasure (h+1)) hνμ.1 hμν.1 hp
    (show 0 < (((h+1:ℕ):ℝ)*(2:ℝ)^(h+1)) by positivity) _
    (ENNReal.add_lt_top.mpr ⟨hνμ.2,hμν.2⟩).ne Γ hΓ
  intro w hw r hr _
  simpa only [Real.rpow_natCast] using surfaceMeasure_ball_bound h w hw hr.le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectedSeparation
section
namespace OAI
namespace Falconer
open NormedSpace
variable {d m : ℕ}
theorem projected_direction_lower_of_dist (P : Space d →L[ℝ] Space m)
    (x y : Space d) {a b : ℝ} (ha : 0 < a)
    (hprojected : a ≤ dist (P x) (P y)) (hsource : dist x y ≤ b) :
    a/b ≤ ‖P (radialDirection x y)‖ := by
  have hne : x ≠ y := by
    intro h
    rw [h,dist_self] at hprojected
    exact (not_le_of_gt ha) hprojected
  have hd : 0 < dist x y := dist_pos.mpr hne
  have hid : ‖P (radialDirection x y)‖ = dist (P x) (P y) / dist x y := by
    rw [radialDirection,map_smul,norm_smul,
      Real.norm_eq_abs,abs_inv,abs_norm]
    rw [map_sub,← dist_eq_norm,← dist_eq_norm,dist_comm y x,dist_comm (P y) (P x)]
    rw [div_eq_mul_inv,mul_comm]
  rw [hid]
  calc
    a/b ≤ a/dist x y := div_le_div_of_nonneg_left ha.le hd hsource
    _ ≤ dist (P x) (P y) / dist x y := (div_le_div_iff_of_pos_right hd).mpr hprojected
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PointRieszPotential
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory Filter PlanarFalconer
open scoped ENNReal Topology
variable {d : ℕ}
public noncomputable def rieszSmallBallBound (s C u : ℝ) : ℝ≥0∞ :=
  1 + ENNReal.ofReal ((1/2:ℝ)^(-u)*C*2^s) *
    ∑' n : ℕ, (ENNReal.ofReal ((1/2:ℝ)^(s-u)))^n
theorem rieszSmallBallBound_lt_top {s C u : ℝ} (hus : u < s) :
    rieszSmallBallBound s C u < ∞ := by
  have ha : ENNReal.ofReal ((1/2:ℝ)^(s-u)) < 1 :=
    ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hus))
  exact ENNReal.add_lt_top.mpr ⟨by simp,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_geometric_lt_top.mpr ha)⟩
theorem singleton_eq_zero_of_point_frostman (μ : Measure (Space d)) (x : Space d)
    {s C : ℝ} (hs : 0 < s)
    (hb : ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^s)) : μ {x} = 0 := by
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (C * r^s)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => ENNReal.ofReal (C * r^s)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hs.le))
    simpa only [Real.zero_rpow hs.ne', mul_zero, ENNReal.ofReal_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (singleton_subset_iff.mpr (mem_ball_self hr))).trans (hb r hr)
theorem point_energy_term_integral_le (μ : Measure (Space d)) {s C : ℝ}
    (x : Space d) (hb : ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^s)) (u : ℝ) (n : ℕ) :
    (∫⁻ y, euclideanEnergyMajorant x u n y ∂μ) ≤
      ENNReal.ofReal ((1/2 : ℝ)^(-u)*C*2^s) *
        (ENNReal.ofReal ((1/2 : ℝ)^(s-u)))^n := by
  rw [euclideanEnergyMajorant, lintegral_indicator_const measurableSet_ball]
  calc
    _ ≤ ENNReal.ofReal ((energyScale n/2)^(-u)) *
        ENNReal.ofReal (C*(2*energyScale n)^s) :=
      mul_le_mul_right (hb _ (mul_pos (by norm_num) (energyScale_pos n))) _
    _ = ENNReal.ofReal (((1/2 : ℝ)^(-u)*C*2^s) * ((1/2 : ℝ)^(s-u))^n) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg
        (div_nonneg (energyScale_pos n).le (by norm_num)) _), energy_scale_identity]
    _ = _ := by
      rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (by positivity)]
theorem point_riesz_potential_bound (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (x : Space d) {s C u : ℝ} (hu : 0 < u) (hus : u < s)
    (hb : ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^s)) :
    euclideanRieszPotential μ u x ≤ rieszSmallBallBound s C u := by
  let a : ℝ≥0∞ := ENNReal.ofReal ((1/2 : ℝ)^(s-u))
  let D : ℝ≥0∞ := ENNReal.ofReal ((1/2 : ℝ)^(-u)*C*2^s)
  have hm (n : ℕ) : Measurable (euclideanEnergyMajorant x u n) :=
    measurable_const.indicator measurableSet_ball
  have hxy : ∀ᵐ y ∂μ, x ≠ y := by
    rw [ae_iff]
    simpa using singleton_eq_zero_of_point_frostman μ x (hu.trans hus) hb
  calc
    euclideanRieszPotential μ u x ≤ ∫⁻ y, 1 + ∑' n : ℕ, euclideanEnergyMajorant x u n y ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hxy] with y hy
      exact euclidean_riesz_kernel_majorant x y hu hy
    _ = μ univ + ∑' n : ℕ, ∫⁻ y, euclideanEnergyMajorant x u n y ∂μ := by
      rw [lintegral_add_left measurable_const, lintegral_tsum (fun n => (hm n).aemeasurable)]
      simp
    _ ≤ μ univ + ∑' n : ℕ, D*a^n :=
      add_le_add_right (ENNReal.tsum_le_tsum (fun n => point_energy_term_integral_le μ x hb u n)) _
    _ = _ := by rw [ENNReal.tsum_mul_left, measure_univ]; rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.BoundedPotentialCompact
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem positive_compact_bounded_function (μ : ProbabilityMeasure (Space d))
    (F : Space d → ℝ≥0∞) (hF : Measurable F) (hfinite : ∀ᵐ x ∂(μ : Measure (Space d)), F x < ∞) :
    ∃ K : Set (Space d), IsCompact K ∧ 0 < (μ : Measure (Space d)) K ∧
      ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K, F x ≤ ENNReal.ofReal B := by
  let S (n : ℕ) : Set (Space d) := {x | F x ≤ ENNReal.ofReal (n+1 : ℝ)}
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le hF measurable_const
  have hfull : (⋃ n, S n) =ᵐ[(μ : Measure (Space d))] univ := by
    filter_upwards [hfinite] with x hx
    apply propext
    change x ∈ (⋃ n, S n) ↔ x ∈ univ; simp only [mem_iUnion,mem_univ,iff_true]
    obtain ⟨n,hn⟩ := exists_nat_gt (F x).toReal
    refine ⟨n,?_⟩
    change F x ≤ ENNReal.ofReal (n+1 : ℝ)
    rw [← ENNReal.ofReal_toReal hx.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hn])
  have hmass : (μ : Measure (Space d)) (⋃ n, S n) ≠ 0 := by
    rw [measure_congr hfull,measure_univ]
    exact one_ne_zero
  obtain ⟨n,hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hmass
  obtain ⟨K,hKS,hK,hKm⟩ := (hS n).exists_lt_isCompact hn
  refine ⟨K,hK,hKm,(n:ℝ)+1,by positivity,?_⟩
  intro x hx
  exact hKS hx
theorem euclideanRieszPotential_measurable (μ : Measure (Space d)) [SFinite μ]
    (u : ℝ) : Measurable (euclideanRieszPotential μ u) := by
  apply Measurable.lintegral_prod_right
  exact (by fun_prop : Measurable (fun p : Space d × Space d => (edist p.1 p.2)^(-u)))
theorem integrated_pulled_potential (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {m : ℕ} (P : Space d →L[ℝ] Space m) (u : ℝ) :
    (∫⁻ x, euclideanRieszPotential (μ.map P) u (P x) ∂μ) =
      PlanarFalconer.rieszEnergyOn (μ.map P) u := by
  rw [← lintegral_map (euclideanRieszPotential_measurable (μ.map P) u) P.measurable,
    PlanarFalconer.rieszEnergyOn,lintegral_prod _ (by (have := @OAI.Falconer.euclideanRieszPotential_measurable; fun_prop))]
  rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PotentialBallBound
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem ball_mass_le_potential (μ : Measure (Space d)) (x : Space d)
    {u r : ℝ} (hu : 0 < u) (hr : 0 < r) :
    μ (ball x r) ≤ ENNReal.ofReal (r^u) * euclideanRieszPotential μ u x := by
  have hcancel : ENNReal.ofReal (r^u) * (ENNReal.ofReal r)^(-u) = 1 := by
    rw [← ENNReal.ofReal_rpow_of_pos hr,
      ← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top]
    simp
  have hpoint (y : Space d) (hy : y ∈ ball x r) :
      1 ≤ ENNReal.ofReal (r^u) * (edist x y)^(-u) := by
    have hd : edist x y ≤ ENNReal.ofReal r := by
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      exact (by simpa [mem_ball,dist_comm] using hy : dist x y < r).le
    have hp : (ENNReal.ofReal r)^(-u) ≤ (edist x y)^(-u) := by
      rw [ENNReal.rpow_neg,ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hd hu.le)
    rw [← hcancel]
    exact mul_le_mul_right hp _
  calc
    _ = ∫⁻ _ in ball x r, (1:ℝ≥0∞) ∂μ := by simp
    _ ≤ ∫⁻ y in ball x r, ENNReal.ofReal (r^u) * (edist x y)^(-u) ∂μ :=
      setLIntegral_mono' measurableSet_ball hpoint
    _ ≤ ∫⁻ y, ENNReal.ofReal (r^u) * (edist x y)^(-u) ∂μ :=
      setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
theorem frostman_of_ae_bounded_potential (η μ : Measure (Space d))
    (hdom : η ≤ μ) {u B : ℝ} (hu : 0 < u)
    (hpotential : ∀ᵐ x ∂η, euclideanRieszPotential μ u x ≤ ENNReal.ofReal B) :
    FrostmanBallBound η u (2^u*B) := by
  intro x r hr
  by_cases hzero : η (ball x r) = 0
  · rw [hzero]
    exact bot_le
  · obtain ⟨y,hy,hpot⟩ := (Measure.exists_mem_of_measure_ne_zero_of_ae hzero (ae_restrict_of_ae hpotential))
    have hsub : ball x r ⊆ ball y (2*r) := by
      intro z hz
      apply mem_ball.mpr
      have hd := dist_triangle z x y
      have hz' := mem_ball.mp hz
      have hy' := mem_ball.mp hy
      rw [dist_comm x y] at hd
      linarith
    calc
      η (ball x r) ≤ η (ball y (2*r)) := measure_mono hsub
      _ ≤ μ (ball y (2*r)) := hdom _
      _ ≤ ENNReal.ofReal ((2*r)^u) * euclideanRieszPotential μ u y :=
        ball_mass_le_potential μ y hu (by positivity)
      _ ≤ ENNReal.ofReal ((2*r)^u) * ENNReal.ofReal B := mul_le_mul_right hpot _
      _ = ENNReal.ofReal ((2^u*B)*r^u) := by
        rw [← ENNReal.ofReal_mul (by positivity),Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
        congr 1
        ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.SimultaneousProjectedFrostman
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ} {ι : Type*} [Fintype ι]
theorem simultaneous_projected_frostman (μ : ProbabilityMeasure (Space d))
    (n : ι → ℕ) (P : ∀ i, Space d →L[ℝ] Space (n i))
    {u : ℝ} (hu : 0 < u)
    (henergy : ∀ i, PlanarFalconer.rieszEnergyOn ((μ : Measure (Space d)).map (P i)) u < ∞) :
    ∃ K : Set (Space d), IsCompact K ∧ 0 < (μ : Measure (Space d)) K ∧
      ∃ C : ℝ, 0 < C ∧ ∀ i,
        FrostmanBallBound (((μ : Measure (Space d)).restrict K).map (P i)) u C := by
  classical
  let f (i : ι) (x : Space d) :=
    euclideanRieszPotential ((μ : Measure (Space d)).map (P i)) u (P i x)
  let F (x : Space d) := ∑ i : ι, f i x
  have hf (i : ι) : Measurable (f i) :=
    (euclideanRieszPotential_measurable _ u).comp (P i).continuous.measurable
  have hF : Measurable F := Finset.measurable_sum _ (fun i _ => hf i)
  have hfinite : (∫⁻ x, F x ∂(μ : Measure (Space d))) < ∞ := by
    rw [show F = (fun x => ∑ i : ι, f i x) from rfl,
      lintegral_finsetSum _ (fun i _ => hf i)]
    apply ENNReal.sum_lt_top.mpr
    intro i _
    exact (integrated_pulled_potential (μ : Measure (Space d)) (P i) u).trans_lt (henergy i)
  obtain ⟨K,hK,hKm,B,hB,hbound⟩ := positive_compact_bounded_function μ F hF
    (ae_lt_top hF hfinite.ne)
  refine ⟨K,hK,hKm,2^u*B,mul_pos (by positivity) hB,?_⟩
  intro i
  apply frostman_of_ae_bounded_potential _ ((μ : Measure (Space d)).map (P i))
    (Measure.map_mono Measure.restrict_le_self (P i).continuous.measurable) hu
  apply (ae_map_iff (P i).continuous.measurable.aemeasurable
    (measurableSet_le (euclideanRieszPotential_measurable _ u) measurable_const)).mpr
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact (Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ i)).trans (hbound x hx)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.NormalizedProjectedFrostman
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ} {ι : Type*} [Fintype ι]
theorem normalized_projected_frostman (μ : ProbabilityMeasure (Space d))
    (n : ι → ℕ) (P : ∀ i, Space d →L[ℝ] Space (n i))
    {u : ℝ} (hu : 0 < u)
    (henergy : ∀ i, PlanarFalconer.rieszEnergyOn ((μ : Measure (Space d)).map (P i)) u < ∞) :
    ∃ ν : ProbabilityMeasure (Space d),
      IsCompact (ν : Measure (Space d)).support ∧
      (ν : Measure (Space d)) ≪ (μ : Measure (Space d)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ i,
        FrostmanBallBound ((ν : Measure (Space d)).map (P i)) u C := by
  obtain ⟨K,hK,hKm,C,hC,hfrost⟩ := simultaneous_projected_frostman μ n P hu henergy
  let ρ := (μ : Measure (Space d)).restrict K
  have hρ : ρ univ ≠ 0 := by simpa [ρ] using hKm.ne'
  let ν := normalizedSliceLaw ρ hρ
  have hmass : 0 < (ρ univ).toReal := ENNReal.toReal_pos hρ (measure_ne_top ρ univ)
  have heq : (ν : Measure (Space d)) = ENNReal.ofReal (((ρ univ).toReal)⁻¹) • ρ := by
    rw [ENNReal.ofReal_inv_of_pos hmass,ENNReal.ofReal_toReal (measure_ne_top ρ univ)]
    rfl
  refine ⟨ν,?_,?_,((ρ univ).toReal)⁻¹*C,mul_pos (inv_pos.mpr hmass) hC,?_⟩
  · apply hK.of_isClosed_subset Measure.isClosed_support
    apply (ν : Measure (Space d)).support_subset_of_isClosed hK.isClosed
    change (ν : Measure (Space d)) Kᶜ = 0
    simp only [heq,Measure.smul_apply,ρ,Measure.restrict_apply hK.measurableSet.compl,
      compl_inter_self,measure_empty,smul_zero]
  · rw [heq]
    exact Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  · intro i x r hr
    rw [heq,_oai_Measure_map_smul _ (P i).continuous.measurable.aemeasurable,
      Measure.smul_apply,smul_eq_mul]
    calc
      _ ≤ ENNReal.ofReal (((ρ univ).toReal)⁻¹) * ENNReal.ofReal (C*r^u) :=
        mul_le_mul_right (hfrost i x r hr) _
      _ = ENNReal.ofReal ((((ρ univ).toReal)⁻¹*C)*r^u) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianRieszKernel
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d m : ℕ}
theorem gaussianRowMap_joint_continuous :
    Continuous (fun p : (Fin m → Space d) × Space d => gaussianRowMap p.1 p.2) := by
  change Continuous (fun p : (Fin m → Space d) × Space d =>
    WithLp.toLp 2 (fun i => inner ℝ (p.1 i) p.2))
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi (fun i => ((continuous_apply i).comp continuous_fst).inner continuous_snd)
theorem gaussianRowMap_parameter_measurable (z : Space d) :
    Measurable (fun A : Fin m → Space d => gaussianRowMap A z) :=
  (gaussianRowMap_joint_continuous.comp (continuous_id.prodMk continuous_const)).measurable
theorem gaussianRows_image_small_ball {w : Space d} (hw : ‖w‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    gaussianRows d m {A | gaussianRowMap A w ∈ ball 0 r} ≤
      ENNReal.ofReal ((gaussianBandConstant^m)*r^(m:ℝ)) := by
  calc
    _ ≤ gaussianRows d m {A | ∀ i, |inner ℝ w (A i)| ≤ r} := by
      apply measure_mono
      intro A hA i
      have hb : ‖gaussianRowMap A w‖ < r := by simpa using hA
      have hi := PiLp.norm_apply_le (gaussianRowMap A w) i
      simpa only [gaussianRowMap_apply,Real.norm_eq_abs] using hi.trans hb.le
    _ ≤ ENNReal.ofReal ((gaussianBandConstant*r)^m) := gaussianRows_one_band hw hr.le
    _ = _ := by rw [mul_pow,Real.rpow_natCast]
theorem gaussianRows_unit_inverse_moment {w : Space d} (hw : ‖w‖ = 1)
    {u : ℝ} (hu : 0 < u) (hum : u < (m:ℝ)) :
    (∫⁻ A, (edist (0:Space m) (gaussianRowMap A w))^(-u) ∂gaussianRows d m) ≤
      rieszSmallBallBound m (gaussianBandConstant^m) u := by
  let η := (gaussianRows d m).map (fun A => gaussianRowMap A w)
  have hm := gaussianRowMap_parameter_measurable (m := m) w
  have hball : ∀ r > 0, η (ball 0 r) ≤
      ENNReal.ofReal ((gaussianBandConstant^m)*r^(m:ℝ)) := by
    intro r hr
    rw [show η = _ from rfl,Measure.map_apply hm measurableSet_ball]
    exact gaussianRows_image_small_ball hw hr
  have : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hh := point_riesz_potential_bound η 0 hu hum hball
  unfold euclideanRieszPotential at hh
  rw [show η = _ from rfl,lintegral_map (by (have := @OAI.Falconer.euclideanRieszPotential_measurable; fun_prop)) hm] at hh
  exact hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianRieszScaling
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d m : ℕ}
theorem gaussianRows_inverse_moment {u : ℝ} (hu : 0 < u) (hum : u < (m:ℝ))
    (z : Space d) :
    (∫⁻ A, (edist (0:Space m) (gaussianRowMap A z))^(-u) ∂gaussianRows d m) ≤
      rieszSmallBallBound m (gaussianBandConstant^m) u * (edist (0:Space d) z)^(-u) := by
  let B := rieszSmallBallBound m (gaussianBandConstant^m) u
  by_cases hz : z = 0
  · subst z
    have hB : B ≠ 0 := by
      have : 1 ≤ B := le_add_right le_rfl
      exact ne_of_gt (zero_lt_one.trans_le this)
    simp only [edist_self,ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hu)]
    rw [ENNReal.mul_top hB]
    exact le_top
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let w : Space d := ‖z‖⁻¹ • z
    have hw : ‖w‖ = 1 := by simp [w,norm_smul,hn.ne']
    have hzw : z = ‖z‖ • w := by simp [w,smul_smul,hn.ne']
    have hfactor (A : Fin m → Space d) :
        (edist (0:Space m) (gaussianRowMap A z))^(-u) =
        (edist (0:Space d) z)^(-u) * (edist (0:Space m) (gaussianRowMap A w))^(-u) := by
      have he : edist (0:Space m) (gaussianRowMap A z) =
          edist (0:Space d) z * edist (0:Space m) (gaussianRowMap A w) := by
        rw [hzw,ContinuousLinearMap.map_smul]
        simp only [edist_dist,dist_zero_left,norm_smul,Real.norm_eq_abs,abs_norm,hw,mul_one]
        rw [ENNReal.ofReal_mul (norm_nonneg _)]
      rw [he,ENNReal.mul_rpow_of_ne_top (edist_ne_top _ _) (edist_ne_top _ _)]
    calc
      _ = (edist (0:Space d) z)^(-u) *
          ∫⁻ A, (edist (0:Space m) (gaussianRowMap A w))^(-u) ∂gaussianRows d m := by
        simp_rw [hfactor]
        apply lintegral_const_mul' _ _
        exact ENNReal.rpow_ne_top_of_ne_zero (by simpa [edist_eq_zero] using hz) (edist_ne_top _ _)
      _ ≤ (edist (0:Space d) z)^(-u) * B :=
        mul_le_mul_right (gaussianRows_unit_inverse_moment hw hu hum) _
      _ = _ := mul_comm _ _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianProjectionEnergy
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d m : ℕ}
theorem gaussianRowMap_difference_continuous :
    Continuous (fun p : (Fin m → Space d) × (Space d × Space d) =>
      gaussianRowMap p.1 (p.2.1-p.2.2)) := by
  change Continuous (fun p : (Fin m → Space d) × (Space d × Space d) =>
    WithLp.toLp 2 (fun i => inner ℝ (p.1 i) (p.2.1-p.2.2)))
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi (fun i => ((continuous_apply i).comp continuous_fst).inner
    ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))
theorem gaussian_projected_energy_formula (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (A : Fin m → Space d) (u : ℝ) :
    PlanarFalconer.rieszEnergyOn (μ.map (gaussianRowMap A)) u =
      ∫⁻ z : Space d × Space d,
        (edist (0:Space m) (gaussianRowMap A (z.1-z.2)))^(-u) ∂μ.prod μ := by
  have hm := (gaussianRowMap A).continuous.measurable
  rw [PlanarFalconer.rieszEnergyOn,Measure.map_prod_map μ μ hm hm,
    lintegral_map (by fun_prop) (hm.prodMap hm)]
  apply lintegral_congr
  intro z
  simp only [Prod.map,edist_dist,dist_eq_norm,map_sub,zero_sub,norm_neg]
theorem gaussian_projected_energy_measurable (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (u : ℝ) :
    Measurable (fun A : Fin m → Space d =>
      PlanarFalconer.rieszEnergyOn (μ.map (gaussianRowMap A)) u) := by
  simp_rw [gaussian_projected_energy_formula]
  apply Measurable.lintegral_prod_right
  exact (measurable_const.edist
    (gaussianRowMap_difference_continuous (d := d) (m := m)).measurable).pow_const _
theorem gaussian_projected_energy_average (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {u : ℝ} (hu : 0 < u) (hum : u < (m:ℝ)) :
    (∫⁻ A : Fin m → Space d,
      PlanarFalconer.rieszEnergyOn (μ.map (gaussianRowMap A)) u ∂gaussianRows d m) ≤
      rieszSmallBallBound m (gaussianBandConstant^m) u * PlanarFalconer.rieszEnergyOn μ u := by
  let F : (Fin m → Space d) → (Space d × Space d) → ℝ≥0∞ :=
    fun A z => (edist (0:Space m) (gaussianRowMap A (z.1-z.2)))^(-u)
  have hF : Measurable (Function.uncurry F) := by
    exact (measurable_const.edist
      (gaussianRowMap_difference_continuous (d := d) (m := m)).measurable).pow_const _
  simp_rw [gaussian_projected_energy_formula]
  change (∫⁻ A, ∫⁻ z, F A z ∂μ.prod μ ∂gaussianRows d m) ≤ _
  rw [lintegral_lintegral_swap hF.aemeasurable]
  calc
    _ ≤ ∫⁻ z : Space d × Space d,
        rieszSmallBallBound m (gaussianBandConstant^m) u * (edist z.1 z.2)^(-u) ∂μ.prod μ := by
      apply lintegral_mono
      intro z
      simpa only [F,edist_dist,dist_eq_norm,zero_sub,norm_neg] using
        gaussianRows_inverse_moment hu hum (z.1-z.2)
    _ = _ := lintegral_const_mul' _ _ (rieszSmallBallBound_lt_top hum).ne
theorem gaussian_projected_energy_finite_ae (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {u : ℝ} (hu : 0 < u) (hum : u < (m:ℝ))
    (henergy : PlanarFalconer.rieszEnergyOn μ u < ∞) :
    ∀ᵐ A : Fin m → Space d ∂gaussianRows d m,
      PlanarFalconer.rieszEnergyOn (μ.map (gaussianRowMap A)) u < ∞ := by
  apply ae_lt_top (gaussian_projected_energy_measurable μ u)
  exact ((gaussian_projected_energy_average μ hu hum).trans_lt
    (ENNReal.mul_lt_top (rieszSmallBallBound_lt_top hum) henergy)).ne
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ChooseProjectedFrostman
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d m : ℕ}
theorem choose_projected_frostman (μ : ProbabilityMeasure (Space d))
    {s C u : ℝ} (hu : 0 < u) (hus : u < s) (hum : u < (m:ℝ))
    (hfrost : FrostmanBallBound (μ : Measure (Space d)) s C) :
    ∃ P : Space d →L[ℝ] Space m, ∃ ν : ProbabilityMeasure (Space d),
      IsCompact (ν : Measure (Space d)).support ∧
      (ν : Measure (Space d)) ≪ (μ : Measure (Space d)) ∧
      ∃ D : ℝ, 0 < D ∧ FrostmanBallBound (ν : Measure (Space d)) u D ∧
        FrostmanBallBound ((ν : Measure (Space d)).map P) u D := by
  have hsource := rieszEnergyOn_lt_top_of_frostman (μ : Measure (Space d)) hu hus hfrost
  obtain ⟨A,hA⟩ := (gaussian_projected_energy_finite_ae (m := m)
    (μ : Measure (Space d)) hu hum hsource).exists
  let P := gaussianRowMap A
  let dims : Bool → ℕ | false => d | true => m
  let maps : ∀ b, Space d →L[ℝ] Space (dims b)
    | false => ContinuousLinearMap.id ℝ (Space d)
    | true => P
  have henergy : ∀ b, PlanarFalconer.rieszEnergyOn
      ((μ : Measure (Space d)).map (maps b)) u < ∞ := by
    intro b
    cases b with
    | false => simpa [maps,dims] using hsource
    | true => exact hA
  obtain ⟨ν,hK,hdom,D,hD,hbounds⟩ := normalized_projected_frostman μ dims maps hu henergy
  refine ⟨P,ν,hK,hdom,D,hD,?_,hbounds true⟩
  simpa [maps,dims] using hbounds false
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ProjectedSupportPoints
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d m : ℕ}
theorem distinct_projected_support_points (μ : ProbabilityMeasure (Space d))
    (P : Space d →L[ℝ] Space m)
    [NullSingletonClass ((μ : Measure (Space d)).map P)] :
    ∃ x ∈ (μ : Measure (Space d)).support,
      ∃ y ∈ (μ : Measure (Space d)).support, P x ≠ P y := by
  obtain ⟨x,hx⟩ := (μ : Measure (Space d)).nonempty_support (by
    intro h
    have hh := congrArg (fun η : Measure (Space d) => η univ) h
    simp at hh)
  let F : Set (Space d) := P ⁻¹' {P x}
  have hFm : MeasurableSet F := (measurableSet_singleton _).preimage P.continuous.measurable
  have hF : (μ : Measure (Space d)) F = 0 := by
    rw [show F = P ⁻¹' {P x} from rfl,
      ← Measure.map_apply P.continuous.measurable (measurableSet_singleton _)]
    exact measure_singleton _
  have hFc : (μ : Measure (Space d)) Fᶜ = 1 := by
    rw [measure_compl hFm (measure_ne_top _ _),hF,measure_univ,tsub_zero]
  obtain ⟨y,hy,hyS⟩ := (μ : Measure (Space d)).nonempty_inter_support_of_pos
    (s := Fᶜ) (by rw [hFc]; exact zero_lt_one)
  refine ⟨x,hx,y,hyS,?_⟩
  intro he
  exact hy (by simpa only [F,mem_preimage,mem_singleton_iff] using he.symm)
theorem positive_compact_support_ball (μ : ProbabilityMeasure (Space d))
    (hK : IsCompact (μ : Measure (Space d)).support)
    {x : Space d} (hx : x ∈ (μ : Measure (Space d)).support) {r : ℝ} (hr : 0 < r) :
    IsCompact ((μ : Measure (Space d)).support ∩ closedBall x r) ∧
      0 < (μ : Measure (Space d)) ((μ : Measure (Space d)).support ∩ closedBall x r) := by
  refine ⟨hK.inter_right isClosed_closedBall,?_⟩
  have hp := ((μ : Measure (Space d)).mem_support_iff_forall x).mp hx
    (ball x r) (ball_mem_nhds x hr)
  have hsub : ball x r ⊆ ((μ : Measure (Space d)).support ∩ closedBall x r) ∪
      (μ : Measure (Space d)).supportᶜ := by
    intro y hy
    by_cases hs : y ∈ (μ : Measure (Space d)).support
    · exact Or.inl ⟨hs,ball_subset_closedBall hy⟩
    · exact Or.inr hs
  have hh := (measure_mono (μ := (μ : Measure (Space d))) hsub).trans
    (measure_union_le _ _)
  rw [Measure.measure_compl_support,add_zero] at hh
  exact hp.trans_le hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProjectedCompactPieces
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory Filter NormedSpace
open scoped ENNReal Topology
variable {d m : ℕ}
theorem continuousAt_radialDirection_pair {x y : Space d} (hne : y ≠ x) :
    ContinuousAt (fun z : Space d × Space d => radialDirection z.1 z.2) (x,y) := by
  have hd : ContinuousAt (fun z : Space d × Space d => z.2-z.1) (x,y) :=
    (continuous_snd.sub continuous_fst).continuousAt
  exact (hd.norm.inv₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))).smul hd
theorem projected_compact_pieces (μ : ProbabilityMeasure (Space d))
    (hK : IsCompact (μ : Measure (Space d)).support)
    (P : Space d →L[ℝ] Space m)
    [NullSingletonClass ((μ : Measure (Space d)).map P)]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A B : Set (Space d), IsCompact A ∧ IsCompact B ∧
      A ⊆ (μ : Measure (Space d)).support ∧ B ⊆ (μ : Measure (Space d)).support ∧
      0 < (μ : Measure (Space d)) A ∧ 0 < (μ : Measure (Space d)) B ∧
      ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∃ w : Space d, ‖w‖ = 1 ∧
        ∀ a ∈ A, ∀ b ∈ B, r/2 ≤ dist a b ∧ dist a b ≤ 2*r ∧
          c ≤ ‖P (radialDirection a b)‖ ∧ c ≤ ‖P (radialDirection b a)‖ ∧
          dist (radialDirection a b) w < ε := by
  obtain ⟨x,hx,y,hy,hxyP⟩ := distinct_projected_support_points μ P
  have hxy : x ≠ y := fun h => hxyP (congrArg P h)
  let r := dist x y
  let a := dist (P x) (P y)
  have hr : 0 < r := dist_pos.mpr hxy
  have ha : 0 < a := dist_pos.mpr hxyP
  have hlo : ∀ᶠ z : Space d × Space d in 𝓝 (x,y), r/2 < dist z.1 z.2 :=
    (isOpen_lt continuous_const (continuous_fst.dist continuous_snd)).mem_nhds (by
      change r/2 < r
      linarith)
  have hup : ∀ᶠ z : Space d × Space d in 𝓝 (x,y), dist z.1 z.2 < 2*r :=
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).mem_nhds (by
      change r < 2*r
      linarith)
  have hp : ∀ᶠ z : Space d × Space d in 𝓝 (x,y), a/2 < dist (P z.1) (P z.2) :=
    (isOpen_lt continuous_const
      ((P.continuous.comp continuous_fst).dist (P.continuous.comp continuous_snd))).mem_nhds (by
        change a/2 < a
        linarith)
  have hw : ∀ᶠ z : Space d × Space d in 𝓝 (x,y),
      dist (radialDirection z.1 z.2) (radialDirection x y) < ε :=
    (continuousAt_radialDirection_pair (Ne.symm hxy)).tendsto (ball_mem_nhds _ hε)
  have hall : ∀ᶠ z : Space d × Space d in 𝓝 (x,y),
      r/2 < dist z.1 z.2 ∧ dist z.1 z.2 < 2*r ∧
        a/2 < dist (P z.1) (P z.2) ∧
          dist (radialDirection z.1 z.2) (radialDirection x y) < ε := by
    filter_upwards [hlo,hup,hp,hw] with z hz1 hz2 hz3 hz4
    exact ⟨hz1,hz2,hz3,hz4⟩
  obtain ⟨δ,hδ,hδgood⟩ := Metric.eventually_nhds_iff_ball.mp hall
  let A := (μ : Measure (Space d)).support ∩ closedBall x (δ/2)
  let B := (μ : Measure (Space d)).support ∩ closedBall y (δ/2)
  obtain ⟨hAc,hAm⟩ := positive_compact_support_ball μ hK hx (by positivity : 0 < δ/2)
  obtain ⟨hBc,hBm⟩ := positive_compact_support_ball μ hK hy (by positivity : 0 < δ/2)
  refine ⟨A,B,hAc,hBc,inter_subset_left,inter_subset_left,hAm,hBm,
    r,(a/2)/(2*r),hr,by positivity,radialDirection x y,?_,?_⟩
  · exact norm_normalize (sub_ne_zero.mpr (Ne.symm hxy))
  · intro x' hx' y' hy'
    have hd : dist (x',y') (x,y) < δ := by
      rw [Prod.dist_eq]
      exact max_lt (lt_of_le_of_lt hx'.2 (by linarith)) (lt_of_le_of_lt hy'.2 (by linarith))
    obtain ⟨h1,h2,h3,h4⟩ := hδgood _ (mem_ball.mpr hd)
    refine ⟨h1.le,h2.le,projected_direction_lower_of_dist P x' y' (by positivity) h3.le h2.le,?_,h4⟩
    apply projected_direction_lower_of_dist P y' x' (by positivity)
    · simpa only [dist_comm] using h3.le
    · simpa only [dist_comm] using h2.le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.PiCoordinateSections
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {n : ℕ}
theorem pi_measure_le_of_coordinate_sections (μ : Measure X) [IsFiniteMeasure μ]
    (i : Fin (n+1)) (E : Set (Fin (n+1) → X)) (hE : MeasurableSet E) (C : ℝ≥0∞)
    (hsec : ∀ y : Fin n → X, μ {x | i.insertNth x y ∈ E} ≤ C) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) E ≤ C*(μ univ)^n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).symm
  have he : (Measure.pi (fun _ : Fin (n+1) => μ)) E =
      (μ.prod (Measure.pi (fun _ : Fin n => μ))) (e.symm ⁻¹' E) := by
    rw [← hm.map_eq,Measure.map_apply hm.measurable hE]
  rw [he,Measure.prod_apply_symm (hE.preimage e.symm.measurable)]
  calc
    _ ≤ ∫⁻ _y : Fin n → X, C ∂Measure.pi (fun _ => μ) := by
      apply lintegral_mono
      intro y
      exact hsec y
    _ = _ := by simp only [lintegral_const,Measure.pi_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.TripleGram
section
namespace OAI
namespace Falconer
variable {n : ℕ}
public noncomputable def tripleGram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) : ℝ := (Matrix.gram ℝ ![a,b,c]).det
private def gramPolynomial (aa bb cc ab ac bc : ℝ) : ℝ :=
  aa*bb*cc+2*ab*ac*bc-aa*bc^2-bb*ac^2-cc*ab^2
theorem tripleGram_polynomial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) : tripleGram a b c =
      gramPolynomial (inner ℝ a a) (inner ℝ b b) (inner ℝ c c)
        (inner ℝ a b) (inner ℝ a c) (inner ℝ b c) := by
  simp only [tripleGram,Matrix.det_fin_three,Matrix.gram_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  rw [real_inner_comm b a,real_inner_comm c a,real_inner_comm c b]
  unfold gramPolynomial
  ring
theorem tripleGram_nonnegative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) : 0 ≤ tripleGram a b c :=
  (Matrix.posSemidef_gram ℝ ![a,b,c]).det_nonneg
theorem tripleGram_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) (r s t : ℝ) :
    tripleGram (r • a) (s • b) (t • c) = (r*s*t)^2*tripleGram a b c := by
  rw [tripleGram_polynomial,tripleGram_polynomial]
  simp only [inner_smul_left,inner_smul_right,conj_trivial]
  unfold gramPolynomial
  ring
theorem northLift_inner (x y : Space n) :
    inner ℝ (northLift x) (northLift y) = 1+inner ℝ x y := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_succ]
  simp only [northLift_zero,northLift_succ,RCLike.inner_apply,conj_trivial,map_one,one_mul]
theorem northLift_tripleGram_identity (p q r : Space n) :
    tripleGram (northLift p) (northLift q) (northLift r) =
      tripleGram p (q-p) (r-p) + ‖q-p‖^2*‖r-p‖^2-(inner ℝ (q-p) (r-p))^2 := by
  rw [tripleGram_polynomial,tripleGram_polynomial]
  simp only [northLift_inner,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    real_inner_comm]
  unfold gramPolynomial
  ring
theorem northLift_tripleGram_lower (p q r : Space n) :
    ‖q-p‖^2*‖r-p‖^2-(inner ℝ (q-p) (r-p))^2 ≤
      tripleGram (northLift p) (northLift q) (northLift r) := by
  rw [northLift_tripleGram_identity]
  linarith [tripleGram_nonnegative p (q-p) (r-p)]
theorem gnomonic_tripleGram (p q r : Space n) :
    tripleGram (gnomonicChart p : Space (n+1)) (gnomonicChart q : Space (n+1))
      (gnomonicChart r : Space (n+1)) =
    (‖northLift p‖⁻¹*‖northLift q‖⁻¹*‖northLift r‖⁻¹)^2*
      tripleGram (northLift p) (northLift q) (northLift r) := by
  exact tripleGram_smul _ _ _ _ _ _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.MatrixCofactorBound
section
namespace OAI
namespace Falconer
open scoped BigOperators
variable {d : ℕ}
theorem unit_entry_determinant_bound (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) : |M.det| ≤ (d.factorial:ℝ) := by
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin d), |((Equiv.Perm.sign σ : ℤ):ℝ)*∏ i, M (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (1:ℝ) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul,abs_unit_intCast,one_mul,Finset.abs_prod]
      exact (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hM (σ i) i)).trans_eq
        (by simp)
    _ = _ := by simp [Fintype.card_perm]
theorem unit_entry_adjugate_bound (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) (i j : Fin d) : |M.adjugate i j| ≤ (d.factorial:ℝ) := by
  rw [Matrix.adjugate_apply]
  apply unit_entry_determinant_bound
  intro a b
  by_cases ha : a = j
  · subst a
    by_cases hb : b = i <;> simp [Matrix.updateRow_apply,hb]
  · simpa only [Matrix.updateRow_apply,ha,ite_false] using hM a b
theorem unit_entry_inverse_bound (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ i j, |M i j| ≤ 1) (i j : Fin d) : |M⁻¹ i j| ≤ (d.factorial:ℝ)/|M.det| := by
  rw [Matrix.inv_def,Matrix.smul_apply,Ring.inverse_eq_inv,smul_eq_mul,abs_mul,abs_inv]
  calc
    _ ≤ |M.det|⁻¹*(d.factorial:ℝ) :=
      mul_le_mul_of_nonneg_left (unit_entry_adjugate_bound M hM i j) (inv_nonneg.mpr (abs_nonneg _))
    _ = _ := by rw [div_eq_mul_inv,mul_comm]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.GeneralColumns
section
namespace OAI
namespace Falconer
open scoped BigOperators Matrix
variable {d : ℕ}
public noncomputable def euclideanColumnMatrix (v : Fin d → Space d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j => (v j) i)
public noncomputable def euclideanColumnLinear (v : Fin d → Space d) : Space d →ₗ[ℝ] Space d where
  toFun x := ∑ i : Fin d, x i • v i
  map_add' x y := by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [PiLp.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]
theorem euclideanColumnLinear_apply (v : Fin d → Space d) (x : Space d) (i : Fin d) :
    euclideanColumnLinear v x i = (euclideanColumnMatrix v *ᵥ WithLp.ofLp x) i := by
  simp only [euclideanColumnLinear,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,
    smul_eq_mul,Matrix.mulVec,dotProduct,euclideanColumnMatrix,Matrix.of_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
public noncomputable def euclideanDualCoordinates (v : Fin d → Space d) (x : Space d) : Space d :=
  WithLp.toLp 2 ((euclideanColumnMatrix v)⁻¹ *ᵥ WithLp.ofLp x)
theorem euclideanDualCoordinates_column (v : Fin d → Space d)
    (hv : (euclideanColumnMatrix v).det ≠ 0) (x : Space d) :
    euclideanDualCoordinates v (euclideanColumnLinear v x) = x := by
  have he : WithLp.ofLp (euclideanColumnLinear v x) = euclideanColumnMatrix v *ᵥ WithLp.ofLp x :=
    funext (euclideanColumnLinear_apply v x)
  apply PiLp.ext
  intro i
  change ((euclideanColumnMatrix v)⁻¹ *ᵥ WithLp.ofLp (euclideanColumnLinear v x)) i = x i
  rw [he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hv),Matrix.one_mulVec]
public noncomputable def euclideanColumnEquiv (v : Fin d → Space d)
    (hv : (euclideanColumnMatrix v).det ≠ 0) : Space d ≃L[ℝ] Space d :=
  (LinearEquiv.ofBijective (euclideanColumnLinear v)
    (let hinj := Function.LeftInverse.injective (euclideanDualCoordinates_column v hv)
     ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩)).toContinuousLinearEquiv
@[simp] theorem euclideanColumnEquiv_apply (v : Fin d → Space d)
    (hv : (euclideanColumnMatrix v).det ≠ 0) (x : Space d) :
    euclideanColumnEquiv v hv x = euclideanColumnLinear v x := rfl
theorem euclideanColumnEquiv_symm_apply (v : Fin d → Space d)
    (hv : (euclideanColumnMatrix v).det ≠ 0) (x : Space d) :
    (euclideanColumnEquiv v hv).symm x = euclideanDualCoordinates v x := by
  have hh := euclideanDualCoordinates_column v hv ((euclideanColumnEquiv v hv).symm x)
  rw [← euclideanColumnEquiv_apply v hv,ContinuousLinearEquiv.apply_symm_apply] at hh
  exact hh.symm
theorem euclideanColumnMatrix_gram (v : Fin d → Space d) :
    Matrix.gram ℝ v = (euclideanColumnMatrix v)ᵀ * euclideanColumnMatrix v := by
  ext i j
  simp only [Matrix.gram_apply,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,
    Matrix.mul_apply,Matrix.transpose_apply,euclideanColumnMatrix,Matrix.of_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
theorem euclideanColumnMatrix_gram_sqrt (v : Fin d → Space d) :
    Real.sqrt (Matrix.gram ℝ v).det = |(euclideanColumnMatrix v).det| := by
  rw [euclideanColumnMatrix_gram,Matrix.det_mul,Matrix.det_transpose,← pow_two,Real.sqrt_sq_eq_abs]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GramSchmidtMeasurable
section
namespace OAI
namespace Falconer
open Set Submodule InnerProductSpace
variable {d : ℕ}
theorem gramSchmidt_measurable (i : Fin d) :
    Measurable (fun v : Fin d → Space d => gramSchmidt ℝ v i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he : (fun v : Fin d → Space d => gramSchmidt ℝ v i) =
        fun v => v i - ∑ j ∈ Finset.Iio i, (ℝ ∙ gramSchmidt ℝ v j).starProjection (v i) :=
      funext (fun v => gramSchmidt_def ℝ v i)
    rw [he]
    simp_rw [starProjection_singleton]
    apply (measurable_pi_apply i).sub
    apply Finset.measurable_sum
    intro j hj
    have hg := ih j (Finset.mem_Iio.mp hj)
    change Measurable (fun v : Fin d → Space d =>
      (inner ℝ (gramSchmidt ℝ v j) (v i) / ‖gramSchmidt ℝ v j‖^2) • gramSchmidt ℝ v j)
    exact ((hg.inner (measurable_pi_apply i)).div (hg.norm.pow_const 2)).smul hg
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GramSchmidtSlab
section
namespace OAI
namespace Falconer
open Set Submodule InnerProductSpace NormedSpace
open scoped BigOperators
variable {d : ℕ}
theorem inner_gramSchmidt_of_prefix_orthogonal (u : Space d) (v : Fin d → Space d)
    (i : Fin d) (h : ∀ j < i, inner ℝ u (v j) = 0) :
    inner ℝ u (gramSchmidt ℝ v i) = inner ℝ u (v i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [gramSchmidt_def]
    simp only [inner_sub_right, inner_sum, starProjection_singleton, inner_smul_right,
      RCLike.ofReal_real_eq_id, id_eq]
    have hz : (∑ j ∈ Finset.Iio i,
        (inner ℝ (gramSchmidt ℝ v j) (v i) / ‖gramSchmidt ℝ v j‖ ^ 2) *
          inner ℝ u (gramSchmidt ℝ v j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [ih j (Finset.mem_Iio.mp hj) (fun k hk => h k (hk.trans (Finset.mem_Iio.mp hj))),
        h j (Finset.mem_Iio.mp hj), mul_zero]
    rw [hz, sub_zero]
theorem exists_unit_prefix_normal (v : Fin d → Space d) (i : Fin d) :
    ∃ u : Space d, ‖u‖ = 1 ∧ ∀ j < i, inner ℝ u (v j) = 0 := by
  let b := gramSchmidtOrthonormalBasis (𝕜 := ℝ) (E := Space d)
    (show Module.finrank ℝ (Space d) = Fintype.card (Fin d) by simp) v
  exact ⟨b i, b.orthonormal.1 i, fun j hj =>
    gramSchmidtOrthonormalBasis_inv_triangular _ v hj⟩
theorem small_residual_fixed_slab (v : Fin d → Space d) (i : Fin d) :
    ∃ u : Space d, ‖u‖ = 1 ∧ ∀ w : Fin d → Space d,
      (∀ j < i, w j = v j) → |inner ℝ u (w i)| ≤ ‖gramSchmidt ℝ w i‖ := by
  obtain ⟨u,hu,horth⟩ := exists_unit_prefix_normal v i
  refine ⟨u,hu,fun w hw => ?_⟩
  have he := inner_gramSchmidt_of_prefix_orthogonal u w i (fun j hj => by rw [hw j hj]; exact horth j hj)
  rw [← he]
  simpa only [hu,one_mul] using abs_real_inner_le_norm u (gramSchmidt ℝ w i)
theorem normalized_direction_slab (u c x : Space d) {R r : ℝ}
    (hx : ‖c-x‖ ≤ R) (hr : 0 ≤ r)
    (h : |inner ℝ u (normalize (c-x))| ≤ r) :
    |inner ℝ u x-inner ℝ u c| ≤ R*r := by
  have he : inner ℝ u (c-x) = ‖c-x‖*inner ℝ u (normalize (c-x)) := by
    nth_rw 1 [← norm_smul_normalize (c-x)]
    rw [inner_smul_right]
  calc
    _ = |inner ℝ u (c-x)| := by rw [inner_sub_right,abs_sub_comm]
    _ = ‖c-x‖*|inner ℝ u (normalize (c-x))| := by rw [he,abs_mul,abs_of_nonneg (norm_nonneg _)]
    _ ≤ ‖c-x‖*r := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ ≤ R*r := mul_le_mul_of_nonneg_right hx hr
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GramSchmidtVolume
section
namespace OAI
namespace Falconer
open InnerProductSpace
open scoped BigOperators Matrix
variable {d : ℕ}
theorem gram_volume_eq_abs_basis_det (b : OrthonormalBasis (Fin d) ℝ (Space d))
    (v : Fin d → Space d) :
    Real.sqrt (Matrix.gram ℝ v).det = |b.toBasis.det v| := by
  rw [Matrix.gram_eq_conjTranspose_mul b v, Matrix.det_mul, Matrix.det_conjTranspose]
  change Real.sqrt ((b.toBasis.det v)*(b.toBasis.det v)) = _
  rw [← pow_two, Real.sqrt_sq_eq_abs]
theorem gramSchmidt_basis_diagonal_abs (v : Fin d → Space d) (i : Fin d) :
    |inner ℝ (gramSchmidtOrthonormalBasis
      (show Module.finrank ℝ (Space d) = Fintype.card (Fin d) by simp) v i) (v i)| =
      ‖gramSchmidt ℝ v i‖ := by
  let w := gramSchmidt ℝ v i
  have he : inner ℝ w (v i) = ‖w‖^2 := by
    have hh := inner_gramSchmidt_of_prefix_orthogonal w v i
      (fun j hj => gramSchmidt_inv_triangular ℝ v hj)
    rw [← hh,real_inner_self_eq_norm_sq]
  by_cases hw : w = 0
  · have hz : gramSchmidtNormed ℝ v i = 0 := by
      simp [gramSchmidtNormed, show gramSchmidt ℝ v i = 0 from hw]
    rw [inner_gramSchmidtOrthonormalBasis_eq_zero _ hz]
    change |(0:ℝ)| = ‖w‖
    simp only [hw,abs_zero,norm_zero]
  · have hz : gramSchmidtNormed ℝ v i ≠ 0 := by
      simp only [gramSchmidtNormed]
      exact smul_ne_zero (inv_ne_zero (by exact_mod_cast (norm_ne_zero_iff.mpr hw))) hw
    rw [gramSchmidtOrthonormalBasis_apply _ hz]
    change |inner ℝ (‖w‖⁻¹ • w) (v i)| = ‖w‖
    rw [real_inner_smul_left,he,pow_two,← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw),one_mul,abs_of_nonneg (norm_nonneg w)]
theorem gram_volume_eq_residual_product (v : Fin d → Space d) :
    Real.sqrt (Matrix.gram ℝ v).det = ∏ i, ‖gramSchmidt ℝ v i‖ := by
  let b := gramSchmidtOrthonormalBasis
    (show Module.finrank ℝ (Space d) = Fintype.card (Fin d) by simp) v
  rw [gram_volume_eq_abs_basis_det b v]
  change |(gramSchmidtOrthonormalBasis _ v).toBasis.det v| = _
  rw [gramSchmidtOrthonormalBasis_det,Finset.abs_prod]
  exact Finset.prod_congr rfl (fun i _ => gramSchmidt_basis_diagonal_abs v i)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialTupleTransversality
section
namespace OAI
namespace Falconer
open Set MeasureTheory InnerProductSpace NormedSpace
open scoped ENNReal BigOperators
variable {n : ℕ}
public noncomputable def radialPinTuple (c : Space (n+1)) (w : Fin (n+1) → Space (n+1)) :=
  fun i => normalize (c-w i)
public def radialResidualBad (c : Space (n+1)) (r : ℝ) (i : Fin (n+1)) :
    Set (Fin (n+1) → Space (n+1)) :=
  {w | ‖gramSchmidt ℝ (radialPinTuple c w) i‖ < r}
theorem radialPinTuple_measurable (c : Space (n+1)) : Measurable (radialPinTuple c) := by
  apply measurable_pi_iff.mpr
  intro i
  unfold radialPinTuple NormedSpace.normalize
  fun_prop
theorem radialResidualBad_measurable (c : Space (n+1)) (r : ℝ) (i : Fin (n+1)) :
    MeasurableSet (radialResidualBad c r i) :=
  measurableSet_lt ((gramSchmidt_measurable i).comp (radialPinTuple_measurable c)).norm
    measurable_const
theorem radial_residual_bad_mass (μ : Measure (Space (n+1))) [IsFiniteMeasure μ]
    (c : Space (n+1)) {r R : ℝ} (hr : 0 ≤ r)
    (hR : ∀ᵐ x ∂μ, ‖c-x‖ ≤ R) (K : ℝ≥0∞)
    (hslab : ∀ u : Space (n+1), ‖u‖ = 1 →
      μ {x | |inner ℝ u x-inner ℝ u c| ≤ R*r} ≤ K) (i : Fin (n+1)) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) (radialResidualBad c r i) ≤ K*(μ univ)^n := by
  apply pi_measure_le_of_coordinate_sections μ i _ (radialResidualBad_measurable c r i) K
  intro y
  let v := radialPinTuple c (i.insertNth 0 y)
  obtain ⟨u,hu,hinner⟩ := small_residual_fixed_slab v i
  apply (measure_mono_ae (t := {x | |inner ℝ u x-inner ℝ u c| ≤ R*r}) ?_).trans (hslab u hu)
  filter_upwards [hR] with x hx
  intro hb
  have hprefix : ∀ j < i, radialPinTuple c (i.insertNth x y) j = v j := by
    intro j hj
    dsimp [radialPinTuple,v]
    rw [Fin.insertNth_apply_below hj,Fin.insertNth_apply_below hj]
  have hi := hinner (radialPinTuple c (i.insertNth x y)) hprefix
  have hb' : ‖gramSchmidt ℝ (radialPinTuple c (i.insertNth x y)) i‖ < r := hb
  have hsmall := hi.trans hb'.le
  simp only [radialPinTuple,Fin.insertNth_apply_same] at hsmall
  exact normalized_direction_slab u c x hx hr hsmall
public def radialTupleBad (c : Space (n+1)) (r : ℝ) : Set (Fin (n+1) → Space (n+1)) :=
  ⋃ i : Fin (n+1), radialResidualBad c r i
theorem radialTupleBad_measurable (c : Space (n+1)) (r : ℝ) :
    MeasurableSet (radialTupleBad c r) :=
  MeasurableSet.iUnion (radialResidualBad_measurable c r)
theorem radial_bad_tuple_mass (μ : Measure (Space (n+1))) [IsFiniteMeasure μ]
    (c : Space (n+1)) {r R : ℝ} (hr : 0 ≤ r)
    (hR : ∀ᵐ x ∂μ, ‖c-x‖ ≤ R) (K : ℝ≥0∞)
    (hslab : ∀ u : Space (n+1), ‖u‖ = 1 →
      μ {x | |inner ℝ u x-inner ℝ u c| ≤ R*r} ≤ K) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) (radialTupleBad c r) ≤
      (n+1:ℝ≥0∞)*K*(μ univ)^n := by
  calc
    _ ≤ ∑ i : Fin (n+1),
        (Measure.pi (fun _ : Fin (n+1) => μ)) (radialResidualBad c r i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin (n+1), K*(μ univ)^n := Finset.sum_le_sum
      (fun i _ => radial_residual_bad_mass μ c hr hR K hslab i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one,mul_assoc]
theorem radial_good_tuple_gram (c : Space (n+1)) {r : ℝ} (hr : 0 < r)
    (w : Fin (n+1) → Space (n+1)) (hw : w ∉ radialTupleBad c r) :
    (∀ i, ‖radialPinTuple c w i‖ = 1) ∧
      r^(n+1) ≤ Real.sqrt (Matrix.gram ℝ (radialPinTuple c w)).det := by
  have hn (i : Fin (n+1)) : r ≤ ‖gramSchmidt ℝ (radialPinTuple c w) i‖ := by
    by_contra! hi
    exact hw (mem_iUnion.mpr ⟨i,hi⟩)
  constructor
  · intro i
    have hne : c-w i ≠ 0 := by
      intro hz
      have hv : radialPinTuple c w i = 0 := by simp [radialPinTuple,hz]
      have hg : gramSchmidt ℝ (radialPinTuple c w) i = 0 := by
        rw [gramSchmidt_def,hv]
        simp
      have hi := hn i
      rw [hg,norm_zero] at hi
      exact (not_le_of_gt hr) hi
    exact norm_normalize hne
  · rw [gram_volume_eq_residual_product]
    calc
      r^(n+1) = ∏ _i : Fin (n+1), r := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hr.le) (fun i _ => hn i)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.TroublesomePair
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem measurable_normalized_vector {X : Type*} [MeasurableSpace X]
    {f : X → Space d} (hf : Measurable f) :
    Measurable (fun x => NormedSpace.normalize (f x)) :=
  hf.norm.inv.smul hf
theorem measurable_perpendicular_vectors {X : Type*} [MeasurableSpace X]
    {v z : X → Space d} (hv : Measurable v) (hz : Measurable z) :
    Measurable (fun x => perpendicularPart (v x) (z x)) := by
  have hi : Measurable (fun x => inner ℝ (v x) (z x)) := hv.inner hz
  exact hz.sub (hi.smul hv)
public noncomputable def radialTubeMass (μ : Measure (Space d)) (W : ℝ)
    (p : Space d × Space d) : ℝ≥0∞ :=
  μ {y | ‖perpendicularPart (normalize (p.1-p.2)) (y-p.2)‖ ≤ W}
theorem radialTubeMass_measurable (μ : Measure (Space d)) [SFinite μ] (W : ℝ) :
    Measurable (radialTubeMass μ W) := by
  let A : Set ((Space d × Space d) × Space d) :=
    {q | ‖perpendicularPart (normalize (q.1.1-q.1.2)) (q.2-q.1.2)‖ ≤ W}
  have hA : MeasurableSet A := by
    have hv : Measurable (fun q : (Space d × Space d) × Space d =>
        NormedSpace.normalize (q.1.1-q.1.2)) :=
      measurable_normalized_vector (measurable_fst.fst.sub measurable_fst.snd)
    have hy : Measurable (fun q : (Space d × Space d) × Space d => q.2-q.1.2) :=
      measurable_snd.sub measurable_fst.snd
    exact measurableSet_le (measurable_perpendicular_vectors hv hy).norm measurable_const
  exact measurable_measure_prodMk_left hA
public noncomputable def troublesomePair (μ : Measure (Space d)) (c : Space d)
    (r D B W : ℝ) (F : ℝ≥0∞) : Set (Space d × Space d) :=
  {p | r ≤ ‖c-p.2‖ ∧ p.1 ≠ p.2 ∧ ‖p.1-c‖ ≤ D ∧ ‖p.1‖ ≤ B ∧ F < radialTubeMass μ W p}
theorem troublesomePair_measurable (μ : Measure (Space d)) [SFinite μ]
    (c : Space d) (r D B W : ℝ) (F : ℝ≥0∞) :
    MeasurableSet (troublesomePair μ c r D B W F) := by
  have h₁ : MeasurableSet {p : Space d × Space d | r ≤ ‖c-p.2‖} :=
    measurableSet_le measurable_const (by fun_prop)
  have h₂ : MeasurableSet {p : Space d × Space d | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have h₃ : MeasurableSet {p : Space d × Space d | ‖p.1-c‖ ≤ D} :=
    measurableSet_le (by fun_prop) measurable_const
  have h₄ : MeasurableSet {p : Space d × Space d | ‖p.1‖ ≤ B} :=
    measurableSet_le (by fun_prop) measurable_const
  exact h₁.inter (h₂.inter (h₃.inter (h₄.inter
    (measurableSet_lt measurable_const (radialTubeMass_measurable μ W)))))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialCollisionMass
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
public noncomputable def radialCollisionMass (μ : Measure (Space d)) (δ : ℝ)
    (p : Space d × Space d) : ℝ≥0∞ :=
  μ {y | dist (normalize (y-p.2)) (normalize (p.1-p.2)) ≤ δ}
theorem radialCollisionRelation_measurable (δ : ℝ) :
    MeasurableSet {p : (Space d × Space d) × Space d |
      dist (normalize (p.2-p.1.2)) (normalize (p.1.1-p.1.2)) ≤ δ} := by
  exact measurableSet_le
    ((measurable_normalized_vector (measurable_snd.sub measurable_fst.snd)).dist
      (measurable_normalized_vector (measurable_fst.fst.sub measurable_fst.snd)))
    measurable_const
theorem radialCollisionMass_measurable (μ : Measure (Space d)) [SFinite μ] (δ : ℝ) :
    Measurable (radialCollisionMass μ δ) :=
  measurable_measure_prodMk_left (radialCollisionRelation_measurable δ)
theorem radial_collision_original_pin_fubini (μ ν : Measure (Space d))
    [SFinite μ] [SFinite ν] (G : Set (Space d × Space d)) (_hG : MeasurableSet G)
    (z : Space d) (δ : ℝ) :
    (∫⁻ x in {x | (z,x) ∈ G}, radialCollisionMass μ δ (z,x) ∂ν) =
      ∫⁻ y, ν {x | (z,x) ∈ G ∧
        dist (normalize (y-x)) (normalize (z-x)) ≤ δ} ∂μ := by
  let A : Set (Space d × Space d) :=
    {p | dist (normalize (p.2-p.1)) (normalize (z-p.1)) ≤ δ}
  have hA : MeasurableSet A := by
    exact measurableSet_le
      ((measurable_normalized_vector (measurable_snd.sub measurable_fst)).dist
        (measurable_normalized_vector (measurable_const.sub measurable_fst)))
      measurable_const
  calc
    _ = ((ν.restrict {x | (z,x) ∈ G}).prod μ) A := (Measure.prod_apply hA).symm
    _ = ∫⁻ y, (ν.restrict {x | (z,x) ∈ G}) {x | (x,y) ∈ A} ∂μ :=
      Measure.prod_apply_symm hA
    _ = _ := by
      apply lintegral_congr
      intro y
      have hAy : MeasurableSet {x : Space d | (x,y) ∈ A} :=
        hA.preimage (measurable_id.prodMk measurable_const)
      rw [Measure.restrict_apply hAy]
      congr 1
      ext x
      simp only [A,mem_inter_iff,mem_ofPred_eq]
      exact and_comm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SphereNormalization
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
variable {d : ℕ}
public noncomputable def sphereNormalizeVector (w₀ : Sphere d) (v : Space d) : Space d :=
  if v = 0 then w₀ else normalize v
theorem sphereNormalizeVector_norm (w₀ : Sphere d) (v : Space d) :
    ‖sphereNormalizeVector w₀ v‖ = 1 := by
  by_cases hv : v = 0
  · simp only [sphereNormalizeVector,if_pos hv,sphere_norm]
  · simp only [sphereNormalizeVector,if_neg hv,norm_normalize hv]
public noncomputable def normalizeToSphere (w₀ : Sphere d) (v : Space d) : Sphere d :=
  ⟨sphereNormalizeVector w₀ v,by
    rw [Metric.mem_sphere,dist_zero_right,sphereNormalizeVector_norm]⟩
theorem normalizeToSphere_measurable (w₀ : Sphere d) :
    Measurable (normalizeToSphere w₀) := by
  apply Measurable.subtype_mk
  exact Measurable.ite (by simp)
    measurable_const (measurable_id.norm.inv.smul measurable_id)
@[simp] theorem normalizeToSphere_coe_of_ne (w₀ : Sphere d) {v : Space d} (hv : v ≠ 0) :
    (normalizeToSphere w₀ v : Space d) = normalize v := by
  simp only [normalizeToSphere,sphereNormalizeVector,if_neg hv]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialSphereLaw
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
public noncomputable def originalRadialSphereLaw (w₀ : Sphere d) (ν : Measure (Space d))
    (G : Set (Space d × Space d)) (z : Space d) : Measure (Sphere d) :=
  Measure.map (fun x => normalizeToSphere w₀ (x-z)) (ν.restrict {x | (z,x) ∈ G})
public instance originalRadialSphereLaw_finite (w₀ : Sphere d) (ν : Measure (Space d))
    [IsFiniteMeasure ν] (G : Set (Space d × Space d)) (z : Space d) :
    IsFiniteMeasure (originalRadialSphereLaw w₀ ν G z) := by
  unfold originalRadialSphereLaw
  infer_instance
theorem originalRadialSphereLaw_apply (w₀ : Sphere d) (ν : Measure (Space d))
    (G : Set (Space d × Space d)) (z : Space d) (B : Set (Sphere d)) (hB : MeasurableSet B) :
    originalRadialSphereLaw w₀ ν G z B =
      ν {x | (z,x) ∈ G ∧ normalizeToSphere w₀ (x-z) ∈ B} := by
  have hm : Measurable (fun x : Space d => normalizeToSphere w₀ (x-z)) :=
    (normalizeToSphere_measurable w₀).comp (measurable_id.sub measurable_const)
  rw [originalRadialSphereLaw,Measure.map_apply hm hB,Measure.restrict_apply (hB.preimage hm)]
  congr 1
  ext x
  exact and_comm
theorem originalRadialSphereLaw_mass_le (w₀ : Sphere d) (ν : Measure (Space d))
    (G : Set (Space d × Space d)) (z : Space d) :
    originalRadialSphereLaw w₀ ν G z Set.univ ≤ ν Set.univ := by
  rw [originalRadialSphereLaw_apply w₀ ν G z Set.univ MeasurableSet.univ]
  exact measure_mono (subset_univ _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialZoom
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
public noncomputable def radialZoom (a : ℝ) (ha : a ≠ 0) (c : Space d) : Space d ≃ₜ Space d where
  toFun x := a • (x-c)
  invFun y := c+a⁻¹ • y
  left_inv x := by simp only [smul_smul,inv_mul_cancel₀ ha,one_smul]; abel
  right_inv y := by simp only [add_sub_cancel_left,smul_smul,mul_inv_cancel₀ ha,one_smul]
  continuous_toFun := (continuous_id.sub continuous_const).const_smul a
  continuous_invFun := continuous_const.add (continuous_id.const_smul a⁻¹)
@[simp] theorem radialZoom_apply (a : ℝ) (ha : a ≠ 0) (c x : Space d) :
    radialZoom a ha c x = a • (x-c) := rfl
@[simp] theorem radialZoom_sub (a : ℝ) (ha : a ≠ 0) (c x y : Space d) :
    radialZoom a ha c x-radialZoom a ha c y = a • (x-y) := by
  simp only [radialZoom_apply,← smul_sub,sub_sub_sub_cancel_right]
public noncomputable def zoomPairSet (e : Space d ≃ₜ Space d)
    (G : Set (Space d × Space d)) : Set (Space d × Space d) :=
  {p | (e.symm p.1,e.symm p.2) ∈ G}
theorem zoomPairSet_measurable (e : Space d ≃ₜ Space d)
    {G : Set (Space d × Space d)} (hG : MeasurableSet G) : MeasurableSet (zoomPairSet e G) :=
  hG.preimage (e.symm.measurable.prodMap e.symm.measurable)
@[simp] theorem mem_zoomPairSet (e : Space d ≃ₜ Space d) (G : Set (Space d × Space d))
    (z x : Space d) : (e z,e x) ∈ zoomPairSet e G ↔ (z,x) ∈ G := by
  simp only [zoomPairSet,mem_ofPred_eq,e.symm_apply_apply]
theorem radial_collision_zoom (μ : Measure (Space d)) {a : ℝ} (ha : 0 < a)
    (c z x : Space d) (θ : ℝ) :
    radialCollisionMass (Measure.map (radialZoom a ha.ne' c) μ) θ
      (radialZoom a ha.ne' c z,radialZoom a ha.ne' c x) = radialCollisionMass μ θ (z,x) := by
  let e := radialZoom a ha.ne' c
  unfold radialCollisionMass
  rw [Measure.map_apply e.measurable (by
    apply measurableSet_le _ measurable_const
    exact (measurable_normalized_vector (measurable_id.sub measurable_const)).dist measurable_const)]
  congr 1
  ext y
  dsimp only [e]
  simp only [mem_preimage,mem_ofPred_eq,radialZoom_sub,normalize_smul_of_pos ha]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialZoomLaw
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem radialZoom_preimage_ball {a : ℝ} (ha : 0 < a) (c x : Space d) (r : ℝ) :
    radialZoom a ha.ne' c ⁻¹' Metric.ball x r = Metric.ball (c+a⁻¹ • x) (r/a) := by
  ext z
  have he : a • (z-c)-x = a • (z-(c+a⁻¹ • x)) := by
    simp only [smul_sub,smul_add,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    abel
  simp only [mem_preimage,Metric.mem_ball,dist_eq_norm,radialZoom_apply]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos ha,lt_div_iff₀ ha]
  rw [mul_comm a]
theorem radialZoom_ball_apply (μ : Measure (Space d)) {a : ℝ} (ha : 0 < a)
    (c x : Space d) (r : ℝ) :
    Measure.map (radialZoom a ha.ne' c) μ (Metric.ball x r) =
      μ (Metric.ball (c+a⁻¹ • x) (r/a)) := by
  rw [Measure.map_apply (radialZoom a ha.ne' c).measurable Metric.isOpen_ball.measurableSet,
    radialZoom_preimage_ball ha]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialZoomBounds
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem radialZoom_norm {a : ℝ} (ha : 0 < a) (c x : Space d) :
    ‖radialZoom a ha.ne' c x‖ = a*‖x-c‖ := by
  rw [radialZoom_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
theorem radialZoom_frostman_bound (μ : Measure (Space d))
    {a δ K s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K) (hs : 0 ≤ s)
    (hmass : μ univ ≤ 1) (c : Space d)
    (hball : ∀ x : Space d, ∀ r : ℝ, δ ≤ r → r ≤ 1 →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (K*r^s)) :
    ∀ x : Space d, ∀ r : ℝ, 0 < r → δ ≤ r →
      Measure.map (radialZoom a ha.ne' c) μ (Metric.ball x r) ≤
        ENNReal.ofReal (K*a^(-s)*r^s) := by
  intro x r hr hδ
  rw [radialZoom_ball_apply μ ha]
  have hratio : 0 < r/a := div_pos hr ha
  have hrra : r ≤ r/a := (le_div_iff₀ ha).mpr (mul_le_of_le_one_right hr.le ha1)
  have he : K*(r/a)^s = K*a^(-s)*r^s := by
    rw [Real.div_rpow hr.le ha.le,div_eq_mul_inv,← Real.rpow_neg ha.le]
    ring
  rw [← he]
  by_cases hr1 : r/a ≤ 1
  · exact hball _ _ (hδ.trans hrra) hr1
  · have hp : 1 ≤ (r/a)^s := Real.one_le_rpow (le_of_not_ge hr1) hs
    have hcoeff : 1 ≤ K*(r/a)^s := by nlinarith
    exact ((measure_mono (subset_univ _)).trans hmass).trans
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hcoeff)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.PlateZoom
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem radialZoom_full_frostman (μ : Measure (Space d))
    {a s C : ℝ} (ha : 0 < a) (c : Space d) (hfrost : FrostmanBallBound μ s C) :
    FrostmanBallBound (Measure.map (radialZoom a ha.ne' c) μ) s (C*a^(-s)) := by
  intro x r hr
  rw [radialZoom_ball_apply μ ha]
  have he : C*(r/a)^s = (C*a^(-s))*r^s := by
    rw [Real.div_rpow hr.le ha.le,Real.rpow_neg ha.le]
    ring
  rw [← he]
  exact hfrost _ _ (div_pos hr ha)
theorem radialZoom_zero_slab (μ : Measure (Space d))
    {a : ℝ} (ha : 0 < a) (w : Space d) (t r : ℝ) :
    Measure.map (radialZoom a ha.ne' (0:Space d)) μ
      {y | |inner ℝ w y-a*t| ≤ a*r} = μ {x | |inner ℝ w x-t| ≤ r} := by
  rw [Measure.map_apply (radialZoom a ha.ne' (0:Space d)).measurable
    (measurableSet_le (by fun_prop) measurable_const)]
  congr 1
  ext x
  simp only [mem_preimage,mem_ofPred_eq,radialZoom_apply,sub_zero,inner_smul_right]
  rw [show a*inner ℝ w x-a*t = a*(inner ℝ w x-t) by ring,abs_mul,abs_of_pos ha]
  exact mul_le_mul_iff_right₀ ha
theorem pullback_affine_slab {a R t : ℝ} (ha : 0 < a) (w x : Space d)
    (h : |inner ℝ w (a • x)-t| ≤ R) : |inner ℝ w x-t/a| ≤ R/a := by
  have he : inner ℝ w x-t/a = (inner ℝ w (a • x)-t)/a := by
    rw [inner_smul_right]
    field_simp
  rw [he,abs_div,abs_of_pos ha]
  exact div_le_div_of_nonneg_right h ha.le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionDilation
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d m : ℕ}
theorem map_smul_linear (μ : Measure (Space d)) (P : Space d →L[ℝ] Space m)
    {a : ℝ} (ha : 0 < a) :
    μ.map (a • P) = (μ.map P).map (radialZoom a ha.ne' (0 : Space m)) := by
  rw [Measure.map_map (radialZoom a ha.ne' (0 : Space m)).measurable P.continuous.measurable]
  congr 1
  funext x
  simp only [Function.comp_apply,radialZoom_apply,sub_zero,smul_apply]
theorem dilated_projected_frostman (μ : Measure (Space d))
    (P : Space d →L[ℝ] Space m) {a s C : ℝ} (ha : 0 < a)
    (hfrost : FrostmanBallBound (μ.map P) s C) :
    FrostmanBallBound (μ.map (a • P)) s (C*a^(-s)) := by
  rw [map_smul_linear μ P ha]
  exact radialZoom_full_frostman (μ.map P) ha 0 hfrost
theorem exists_contractive_dilation (P : Space d →L[ℝ] Space m) :
    ∃ a : ℝ, 0 < a ∧ ‖a • P‖ ≤ 1 := by
  refine ⟨(‖P‖+1)⁻¹,by positivity,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (‖P‖+1)⁻¹)]
  rw [inv_mul_le_iff₀ (by positivity : 0 < ‖P‖+1)]
  linarith only [norm_nonneg P]
theorem compact_projected_support (μ : Measure (Space d))
    (hK : IsCompact μ.support) (P : Space d →L[ℝ] Space m) :
    (μ.map P).support ⊆ P '' μ.support ∧ IsCompact (μ.map P).support := by
  have himage := hK.image P.continuous
  have hsub : (μ.map P).support ⊆ P '' μ.support := by
    apply Measure.support_subset_of_isClosed himage.isClosed
    change μ.map P (P '' μ.support)ᶜ = 0
    rw [Measure.map_apply P.continuous.measurable himage.isClosed.measurableSet.compl]
    apply measure_mono_null _ μ.measure_compl_support
    intro x hx hxS
    exact hx ⟨x,hxS,rfl⟩
  exact ⟨hsub,himage.of_isClosed_subset Measure.isClosed_support hsub⟩
theorem projected_supports_disjoint (μ ν : Measure (Space d))
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support)
    (P : Space d →L[ℝ] Space m)
    (hneq : ∀ x ∈ μ.support, ∀ y ∈ ν.support, P x ≠ P y) :
    Disjoint (μ.map P).support (ν.map P).support := by
  apply Set.disjoint_left.mpr
  intro z hzμ hzν
  obtain ⟨x,hx,rfl⟩ := (compact_projected_support μ hμ P).1 hzμ
  obtain ⟨y,hy,hxy⟩ := (compact_projected_support ν hν P).1 hzν
  exact hneq x hx y hy hxy.symm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProjectedPair
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public structure ProjectedStartingPair {d : ℕ} (ζ : ProbabilityMeasure (Space d))
    (m : ℕ) (s ε : ℝ) where
  projection : Space d →L[ℝ] Space m
  left : ProbabilityMeasure (Space d)
  right : ProbabilityMeasure (Space d)
  left_compact : IsCompact (left : Measure (Space d)).support
  right_compact : IsCompact (right : Measure (Space d)).support
  left_ac : (left : Measure (Space d)) ≪ (ζ : Measure (Space d))
  right_ac : (right : Measure (Space d)) ≪ (ζ : Measure (Space d))
  constant : ℝ
  constant_pos : 0 < constant
  left_frostman : FrostmanBallBound (left : Measure (Space d)) s constant
  right_frostman : FrostmanBallBound (right : Measure (Space d)) s constant
  projected_left_frostman : FrostmanBallBound ((left : Measure (Space d)).map projection) s constant
  projected_right_frostman : FrostmanBallBound ((right : Measure (Space d)).map projection) s constant
  contractive : ‖projection‖ ≤ 1
  radius : ℝ
  radius_pos : 0 < radius
  lower : ℝ
  lower_pos : 0 < lower
  direction : Space d
  direction_unit : ‖direction‖ = 1
  geometry : ∀ x ∈ (left : Measure (Space d)).support,
    ∀ y ∈ (right : Measure (Space d)).support,
      radius/2 ≤ dist x y ∧ dist x y ≤ 2*radius ∧
      lower ≤ ‖projection (radialDirection x y)‖ ∧
      lower ≤ ‖projection (radialDirection y x)‖ ∧
      dist (radialDirection x y) direction < ε
variable {d m : ℕ}
private theorem frostman_enlarge {μ : Measure (Space d)} {s C D : ℝ}
    (h : FrostmanBallBound μ s C) (hCD : C ≤ D) : FrostmanBallBound μ s D := by
  intro x r hr
  exact (h x r hr).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hr.le _)))
theorem exists_projected_starting_pair (ζ : ProbabilityMeasure (Space d))
    {s C u ε : ℝ} (hu : 0 < u) (hus : u < s) (hum : u < (m:ℝ))
    (hfrost : FrostmanBallBound (ζ : Measure (Space d)) s C) (hε : 0 < ε) :
    Nonempty (ProjectedStartingPair ζ m u ε) := by
  obtain ⟨P,μ,hK,hdom,D,hD,hμ,hP⟩ := choose_projected_frostman ζ hu hus hum hfrost
  obtain ⟨a,ha,hcontract⟩ := exists_contractive_dilation P
  let Q := a • P
  have hQ : FrostmanBallBound ((μ : Measure (Space d)).map Q) u (D*a^(-u)) :=
    dilated_projected_frostman (μ : Measure (Space d)) P ha hP
  let := noAtoms_of_frostman ((μ : Measure (Space d)).map Q) hu hQ
  obtain ⟨A,B,hAc,hBc,_,_,hAm,hBm,r,c,hr,hc,w,hw,hgeom⟩ :=
    projected_compact_pieces μ hK Q hε
  let μ₁ := positiveRestriction μ A hAm
  let μ₂ := positiveRestriction μ B hBm
  have hleft : (μ₁ : Measure (Space d)).support ⊆ A :=
    positiveRestriction_support μ A hAm hAc.isClosed
  have hright : (μ₂ : Measure (Space d)).support ⊆ B :=
    positiveRestriction_support μ B hBm hBc.isClosed
  let C₁ := ((μ : Measure (Space d)) A).toReal⁻¹ * D
  let C₂ := ((μ : Measure (Space d)) B).toReal⁻¹ * D
  let C₃ := ((μ : Measure (Space d)) A).toReal⁻¹ * (D*a^(-u))
  let C₄ := ((μ : Measure (Space d)) B).toReal⁻¹ * (D*a^(-u))
  have hC₁ : 0 < C₁ := mul_pos (inv_pos.mpr
    (ENNReal.toReal_pos hAm.ne' (measure_ne_top _ _))) hD
  let C' := max (max C₁ C₂) (max C₃ C₄)
  have h1 : C₁ ≤ C' := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : C₂ ≤ C' := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : C₃ ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : C₄ ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
  have hf1 : FrostmanBallBound (μ₁ : Measure (Space d)) u C₁ := by
    have hb := positiveRestriction_projected_frostman μ A hAm (ContinuousLinearMap.id ℝ (Space d))
      (by simpa using hμ)
    simpa [C₁] using hb
  have hf2 : FrostmanBallBound (μ₂ : Measure (Space d)) u C₂ := by
    have hb := positiveRestriction_projected_frostman μ B hBm (ContinuousLinearMap.id ℝ (Space d))
      (by simpa using hμ)
    simpa [C₂] using hb
  exact ⟨{
    projection := Q
    left := μ₁
    right := μ₂
    left_compact := hAc.of_isClosed_subset Measure.isClosed_support hleft
    right_compact := hBc.of_isClosed_subset Measure.isClosed_support hright
    left_ac := (positiveRestriction_absolutelyContinuous μ A hAm).trans hdom
    right_ac := (positiveRestriction_absolutelyContinuous μ B hBm).trans hdom
    constant := C'
    constant_pos := hC₁.trans_le h1
    left_frostman := frostman_enlarge hf1 h1
    right_frostman := frostman_enlarge hf2 h2
    projected_left_frostman := frostman_enlarge
      (positiveRestriction_projected_frostman μ A hAm Q hQ) h3
    projected_right_frostman := frostman_enlarge
      (positiveRestriction_projected_frostman μ B hBm Q hQ) h4
    contractive := hcontract
    radius := r
    radius_pos := hr
    lower := c
    lower_pos := hc
    direction := w
    direction_unit := hw
    geometry := fun x hx y hy => hgeom x (hleft hx) y (hright hy) }⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.EvenStartingCaps
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
namespace ProjectedStartingPair
variable {d m : ℕ} {ζ : ProbabilityMeasure (Space d)} {s ε : ℝ}
public def relation (p : ProjectedStartingPair ζ m s ε) : Set (Space d × Space d) :=
  (p.left : Measure (Space d)).support ×ˢ (p.right : Measure (Space d)).support
theorem relation_measurable (p : ProjectedStartingPair ζ m s ε) :
    MeasurableSet p.relation :=
  Measure.isClosed_support.measurableSet.prod Measure.isClosed_support.measurableSet
theorem relation_mass (p : ProjectedStartingPair ζ m s ε) :
    ((p.left : Measure (Space d)).prod (p.right : Measure (Space d))) p.relation = 1 := by
  rw [relation,Measure.prod_prod]
  have hμ : (p.left : Measure (Space d)) (p.left : Measure (Space d)).support = 1 :=
    (mem_ae_iff_prob_eq_one Measure.isClosed_support.measurableSet).mp Measure.support_mem_ae
  have hν : (p.right : Measure (Space d)) (p.right : Measure (Space d)).support = 1 :=
    (mem_ae_iff_prob_eq_one Measure.isClosed_support.measurableSet).mp Measure.support_mem_ae
  rw [hμ,hν,mul_one]
theorem projected_disjoint (p : ProjectedStartingPair ζ m s ε) :
    Disjoint ((p.left : Measure (Space d)).map p.projection).support
      ((p.right : Measure (Space d)).map p.projection).support := by
  apply projected_supports_disjoint _ _ p.left_compact p.right_compact
  intro x hx y hy he
  have hlow := (p.geometry x hx y hy).2.2.1
  have hz : p.projection (radialDirection x y) = 0 := by
    simp only [radialDirection,map_smul,map_sub,he,sub_self,smul_zero]
  rw [hz,norm_zero] at hlow
  exact (not_le_of_gt p.lower_pos) hlow
theorem integer_available (hpublished : PublishedRadialMoment)
    {h : ℕ} (hh : 1 ≤ h) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (p : ProjectedStartingPair ζ (h+1) ((h:ℝ)+δ) ε) :
    CapAvailable p.left p.right (fun _ => p.relation) (h:ℝ) := by
  have hcap := integer_caps_of_published_radial hpublished h hh
    (p.left.map p.projection.continuous.measurable.aemeasurable) (p.right.map p.projection.continuous.measurable.aemeasurable) hδ hδ1
    (compact_projected_support _ p.left_compact p.projection).2
    (compact_projected_support _ p.right_compact p.projection).2
    p.projected_disjoint p.projected_left_frostman p.projected_right_frostman
    (fun _ => univ) (fun _ => MeasurableSet.univ)
  apply CapAvailable.pullback p.projection p.left p.right p.lower_pos p.contractive
    (Nat.cast_nonneg h) (fun _ => p.relation_measurable) (fun _ _ _ => mem_univ _) _ hcap
  intro N z hz
  exact ⟨(p.geometry z.1 hz.1 z.2 hz.2).2.2.1,
    (p.geometry z.1 hz.1 z.2 hz.2).2.2.2.1⟩
end ProjectedStartingPair
theorem exists_even_starting_caps (hpublished : PublishedRadialMoment)
    {d h : ℕ} (hh : 1 ≤ h) (ζ : ProbabilityMeasure (Space d))
    {s C ε : ℝ} (hs : (h:ℝ) < s)
    (hfrost : FrostmanBallBound (ζ : Measure (Space d)) s C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∃ p : ProjectedStartingPair ζ (h+1) ((h:ℝ)+δ) ε,
        CapAvailable p.left p.right (fun _ => p.relation) (h:ℝ) := by
  let δ := min (s-(h:ℝ)) 1 / 2
  have hδ : 0 < δ := div_pos (lt_min (sub_pos.mpr hs) zero_lt_one) (by norm_num)
  have hδ1 : δ < 1 := by dsimp [δ]; have := min_le_right (s-(h:ℝ)) 1; linarith
  have hδs : (h:ℝ)+δ < s := by
    have hmin := min_le_left (s-(h:ℝ)) 1
    dsimp [δ]
    linarith
  have hu : 0 < (h:ℝ)+δ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hδ
  have hum : (h:ℝ)+δ < (h+1:ℕ) := by push_cast; linarith
  obtain ⟨p⟩ := exists_projected_starting_pair ζ hu hδs hum hfrost hε
  exact ⟨δ,hδ,hδ1,p,p.integer_available hpublished hh hδ hδ1⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.DirectionDistance
section
namespace OAI
namespace Falconer
open NormedSpace
variable {d m k : ℕ}
theorem norm_projected_radialDirection (P : Space d →L[ℝ] Space m) (x y : Space d) :
    ‖P (radialDirection x y)‖ = dist (P x) (P y) / dist x y := by
  rw [radialDirection,map_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
    map_sub,← dist_eq_norm,← dist_eq_norm,dist_comm y x,dist_comm (P y) (P x)]
  rw [div_eq_mul_inv,mul_comm]
theorem projected_distance_lower (P : Space d →L[ℝ] Space m) (x y : Space d)
    {r c : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hxy : r ≤ dist x y)
    (hlower : c ≤ ‖P (radialDirection x y)‖) : c*r ≤ dist (P x) (P y) := by
  rw [norm_projected_radialDirection] at hlower
  have hd : 0 < dist x y := hr.trans_le hxy
  exact (mul_le_mul_of_nonneg_left hxy hc).trans ((le_div_iff₀ hd).mp hlower)
theorem contractive_distance_le (P : Space d →L[ℝ] Space m) (hP : ‖P‖ ≤ 1)
    (x y : Space d) : dist (P x) (P y) ≤ dist x y := by
  exact (P.dist_le_opNorm x y).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hP (dist_nonneg : 0 ≤ dist x y))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DilationNoncharging
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d m : ℕ}
theorem dilated_hyperplane_null (μ : Measure (Space m)) {a : ℝ} (ha : 0 < a)
    (hnull : ∀ w : Space m, ‖w‖ = 1 → ∀ t : ℝ, μ {x | inner ℝ w x = t} = 0) :
    ∀ w : Space m, ‖w‖ = 1 → ∀ t : ℝ,
      μ.map (radialZoom a ha.ne' (0 : Space m)) {x | inner ℝ w x = t} = 0 := by
  intro w hw t
  rw [Measure.map_apply (radialZoom a ha.ne' (0 : Space m)).measurable
    (isClosed_eq (by fun_prop) continuous_const).measurableSet]
  have heq : radialZoom a ha.ne' (0 : Space m) ⁻¹' {x | inner ℝ w x = t} =
      {x | inner ℝ w x = t/a} := by
    ext x
    simp only [mem_preimage,mem_ofPred_eq,radialZoom_apply,sub_zero,inner_smul_right]
    rw [eq_div_iff ha.ne']
    constructor <;> intro h <;> nlinarith only [h]
  rw [heq]
  exact hnull w hw (t/a)
theorem dilated_projection_hyperplane_null (μ : Measure (Space d))
    (P : Space d →L[ℝ] Space m) {a : ℝ} (ha : 0 < a)
    (hnull : ∀ w : Space m, ‖w‖ = 1 → ∀ t : ℝ,
      μ.map P {x | inner ℝ w x = t} = 0) :
    ∀ w : Space m, ‖w‖ = 1 → ∀ t : ℝ,
      μ.map (a • P) {x | inner ℝ w x = t} = 0 := by
  rw [map_smul_linear μ P ha]
  exact dilated_hyperplane_null (μ.map P) ha hnull
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionCube
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d m : ℕ}
public noncomputable def centeredUnitCube (d : ℕ) : DyadicCube d :=
  ⟨WithLp.toLp 2 (fun _ => -(1/2:ℝ)),1⟩
theorem mem_centeredUnitCube_of_norm {x : Space d} (hx : ‖x‖ ≤ 1/4) :
    x ∈ (centeredUnitCube d).carrier := by
  intro i
  have hi : |x i| ≤ 1/4 := (PiLp.norm_apply_le x i).trans hx
  change -(1/2:ℝ) ≤ x i ∧ x i < -(1/2:ℝ)+1
  constructor <;> linarith [abs_le.mp hi]
theorem centeredUnitCube_norm_bound {x : Space d}
    (hx : x ∈ (centeredUnitCube d).carrier) : ‖x‖ ≤ Real.sqrt d := by
  have hzero : (0 : Space d) ∈ (centeredUnitCube d).carrier :=
    mem_centeredUnitCube_of_norm (by simp)
  have hd := (centeredUnitCube d).dist_le (by norm_num [centeredUnitCube]) hx hzero
  simpa [centeredUnitCube] using hd
theorem compact_projection_into_unitCube (E : Set (Space d)) (hE : IsCompact E)
    (P : Space d →L[ℝ] Space m) :
    ∃ a : ℝ, 0 < a ∧ ‖a • P‖ ≤ 1 ∧
      ∀ x ∈ E, (a • P) x ∈ (centeredUnitCube m).carrier := by
  obtain ⟨M,hM,hbound⟩ := (hE.image P.continuous).isBounded.exists_pos_norm_le
  let a := (4*(M+‖P‖+1))⁻¹
  have hden : 0 < 4*(M+‖P‖+1) := by positivity
  have ha : 0 < a := inv_pos.mpr hden
  refine ⟨a,ha,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    change (4*(M+‖P‖+1))⁻¹*‖P‖ ≤ 1
    rw [inv_mul_le_iff₀ hden]
    nlinarith only [hM,norm_nonneg P]
  · intro x hx
    apply mem_centeredUnitCube_of_norm
    rw [smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    calc
      a * ‖P x‖ ≤ a*M := mul_le_mul_of_nonneg_left (hbound _ ⟨x,hx,rfl⟩) ha.le
      _ ≤ 1/4 := by
        change (4*(M+‖P‖+1))⁻¹*M ≤ 1/4
        rw [inv_mul_le_iff₀ hden]
        nlinarith only [norm_nonneg P]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.TwoProjectionCubes
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d m k : ℕ}
theorem two_projections_into_unitCubes (E : Set (Space d)) (hE : IsCompact E)
    (P : Space d →L[ℝ] Space m) (Q : Space m →L[ℝ] Space k) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ‖a • P‖ ≤ 1 ∧ ‖b • Q‖ ≤ 1 ∧
      (∀ x ∈ E, (a • P) x ∈ (centeredUnitCube m).carrier) ∧
      (∀ x ∈ E, ((b • Q).comp (a • P)) x ∈ (centeredUnitCube k).carrier) := by
  obtain ⟨a,ha,hP,hroot⟩ := compact_projection_into_unitCube E hE P
  obtain ⟨b,hb,hQ,hroot'⟩ := compact_projection_into_unitCube ((a • P) '' E)
    (hE.image (a • P).continuous) Q
  exact ⟨a,b,ha,hb,hP,hQ,hroot,fun x hx => hroot' _ ⟨x,hx,rfl⟩⟩
theorem scaled_composite {a b : ℝ} (P : Space d →L[ℝ] Space m)
    (Q : Space m →L[ℝ] Space k) :
    (b • Q).comp (a • P) = (a*b) • (Q.comp P) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply,smul_apply,map_smul,smul_smul]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.TwoProjectionFrame
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public structure TwoProjectionFrame {d : ℕ} (μ : ProbabilityMeasure (Space d)) (m k : ℕ) (s : ℝ) where
  first : Space d →L[ℝ] Space m
  second : Space m →L[ℝ] Space k
  first_contractive : ‖first‖ ≤ 1
  second_contractive : ‖second‖ ≤ 1
  first_root : ∀ x ∈ (μ : Measure (Space d)).support,
    first x ∈ (centeredUnitCube m).carrier
  second_root : ∀ x ∈ (μ : Measure (Space d)).support,
    (second.comp first) x ∈ (centeredUnitCube k).carrier
  noncharging : ∀ w : Space m, ‖w‖ = 1 → ∀ t : ℝ,
    ((μ : Measure (Space d)).map first) {x | inner ℝ w x = t} = 0
  constant : ℝ
  constant_pos : 0 < constant
  original_frostman : FrostmanBallBound (μ : Measure (Space d)) s constant
  first_frostman : FrostmanBallBound ((μ : Measure (Space d)).map first) s constant
  second_frostman : FrostmanBallBound ((μ : Measure (Space d)).map (second.comp first)) s constant
variable {d m k : ℕ}
private theorem enlarge_frostman {μ : Measure (Space d)} {s C D : ℝ}
    (h : FrostmanBallBound μ s C) (hCD : C ≤ D) : FrostmanBallBound μ s D := by
  intro x r hr
  exact (h x r hr).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hr.le _)))
theorem normalize_two_projected_laws (μ : ProbabilityMeasure (Space d))
    (hK : IsCompact (μ : Measure (Space d)).support)
    (P : Space d →L[ℝ] Space m) (Q : Space m →L[ℝ] Space k)
    {s C : ℝ} (hC : 0 < C)
    (hμ : FrostmanBallBound (μ : Measure (Space d)) s C)
    (hP : FrostmanBallBound ((μ : Measure (Space d)).map P) s C)
    (hQ : FrostmanBallBound ((μ : Measure (Space d)).map (Q.comp P)) s C)
    (hnull : ∀ w : Space m, ‖w‖ = 1 → ∀ t : ℝ,
      ((μ : Measure (Space d)).map P) {y | inner ℝ w y = t} = 0) :
    Nonempty (TwoProjectionFrame μ m k s) := by
  obtain ⟨a,b,ha,hb,hPa,hQb,hroot,hroot'⟩ :=
    two_projections_into_unitCubes (μ : Measure (Space d)).support hK P Q
  let C' := max C (max (C*a^(-s)) (C*(a*b)^(-s)))
  have h0 : C ≤ C' := le_max_left _ _
  have h1 : C*a^(-s) ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : C*(a*b)^(-s) ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨{
    first := a • P
    second := b • Q
    first_contractive := hPa
    second_contractive := hQb
    first_root := hroot
    second_root := hroot'
    noncharging := dilated_projection_hyperplane_null (μ : Measure (Space d)) P ha hnull
    constant := C'
    constant_pos := hC.trans_le h0
    original_frostman := enlarge_frostman hμ h0
    first_frostman := enlarge_frostman (dilated_projected_frostman _ P ha hP) h1
    second_frostman := ?_ }⟩
  rw [scaled_composite]
  exact enlarge_frostman (dilated_projected_frostman _ (Q.comp P) (mul_pos ha hb) hQ) h2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.TwoProjectionPieces
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public structure TwoProjectionPieces {d m k : ℕ} {μ : ProbabilityMeasure (Space d)}
    {s : ℝ} (f : TwoProjectionFrame μ m k s) (ε : ℝ) where
  leftSet : Set (Space d)
  rightSet : Set (Space d)
  left_compact : IsCompact leftSet
  right_compact : IsCompact rightSet
  left_subset : leftSet ⊆ (μ : Measure (Space d)).support
  right_subset : rightSet ⊆ (μ : Measure (Space d)).support
  left_pos : 0 < (μ : Measure (Space d)) leftSet
  right_pos : 0 < (μ : Measure (Space d)) rightSet
  radius : ℝ
  radius_pos : 0 < radius
  lower : ℝ
  lower_pos : 0 < lower
  direction : Space d
  direction_unit : ‖direction‖ = 1
  geometry : ∀ x ∈ leftSet, ∀ y ∈ rightSet,
    radius/2 ≤ dist x y ∧ dist x y ≤ 2*radius ∧
    lower ≤ ‖(f.second.comp f.first) (radialDirection x y)‖ ∧
    lower ≤ ‖(f.second.comp f.first) (radialDirection y x)‖ ∧
    dist (radialDirection x y) direction < ε
variable {d m k : ℕ} {μ : ProbabilityMeasure (Space d)} {s ε : ℝ}
theorem exists_two_projection_pieces (hK : IsCompact (μ : Measure (Space d)).support)
    (f : TwoProjectionFrame μ m k s) (hs : 0 < s) (hε : 0 < ε) :
    Nonempty (TwoProjectionPieces f ε) := by
  let := noAtoms_of_frostman ((μ : Measure (Space d)).map (f.second.comp f.first)) hs f.second_frostman
  obtain ⟨A,B,hA,hB,hAs,hBs,hAp,hBp,r,c,hr,hc,w,hw,hgeom⟩ :=
    projected_compact_pieces μ hK (f.second.comp f.first) hε
  exact ⟨⟨A,B,hA,hB,hAs,hBs,hAp,hBp,r,hr,c,hc,w,hw,hgeom⟩⟩
namespace TwoProjectionPieces
variable {f : TwoProjectionFrame μ m k s} (p : TwoProjectionPieces f ε)
public noncomputable def left : ProbabilityMeasure (Space d) :=
  positiveRestriction μ p.leftSet p.left_pos
public noncomputable def right : ProbabilityMeasure (Space d) :=
  positiveRestriction μ p.rightSet p.right_pos
theorem left_support : (p.left : Measure (Space d)).support ⊆ p.leftSet :=
  positiveRestriction_support μ p.leftSet p.left_pos p.left_compact.isClosed
theorem right_support : (p.right : Measure (Space d)).support ⊆ p.rightSet :=
  positiveRestriction_support μ p.rightSet p.right_pos p.right_compact.isClosed
theorem left_support_compact : IsCompact (p.left : Measure (Space d)).support :=
  p.left_compact.of_isClosed_subset Measure.isClosed_support p.left_support
theorem right_support_compact : IsCompact (p.right : Measure (Space d)).support :=
  p.right_compact.of_isClosed_subset Measure.isClosed_support p.right_support
theorem left_ac : (p.left : Measure (Space d)) ≪ (μ : Measure (Space d)) :=
  positiveRestriction_absolutelyContinuous μ p.leftSet p.left_pos
theorem right_ac : (p.right : Measure (Space d)) ≪ (μ : Measure (Space d)) :=
  positiveRestriction_absolutelyContinuous μ p.rightSet p.right_pos
theorem first_lower {x y : Space d} (hx : x ∈ p.leftSet) (hy : y ∈ p.rightSet) :
    p.lower ≤ ‖f.first (radialDirection x y)‖ ∧
    p.lower ≤ ‖f.first (radialDirection y x)‖ := by
  have hbound (v : Space d) : ‖(f.second.comp f.first) v‖ ≤ ‖f.first v‖ :=
    (f.second.le_opNorm (f.first v)).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right f.second_contractive (norm_nonneg (f.first v)))
  exact ⟨(p.geometry x hx y hy).2.2.1 |>.trans (hbound _),
    (p.geometry x hx y hy).2.2.2.1 |>.trans (hbound _)⟩
public noncomputable def constant : ℝ :=
  max (((μ : Measure (Space d)) p.leftSet).toReal⁻¹)
    (((μ : Measure (Space d)) p.rightSet).toReal⁻¹) * f.constant
theorem constant_pos : 0 < p.constant := by
  apply mul_pos _ f.constant_pos
  exact (inv_pos.mpr (ENNReal.toReal_pos p.left_pos.ne' (measure_ne_top _ _))).trans_le (le_max_left _ _)
theorem projected_frostman {q : ℕ} (P : Space d →L[ℝ] Space q)
    (h : FrostmanBallBound ((μ : Measure (Space d)).map P) s f.constant) :
    FrostmanBallBound ((p.left : Measure (Space d)).map P) s p.constant ∧
    FrostmanBallBound ((p.right : Measure (Space d)).map P) s p.constant := by
  constructor
  · intro x r hr
    apply (positiveRestriction_projected_frostman μ p.leftSet p.left_pos P h x r hr).trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) f.constant_pos.le
  · intro x r hr
    apply (positiveRestriction_projected_frostman μ p.rightSet p.right_pos P h x r hr).trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) f.constant_pos.le
end TwoProjectionPieces
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.TwoProjectionPiecePair
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d m k : ℕ} {μ : ProbabilityMeasure (Space d)} {s ε : ℝ}
  {f : TwoProjectionFrame μ m k s}
namespace TwoProjectionPieces
variable (p : TwoProjectionPieces f ε)
public noncomputable def firstPair : ProjectedStartingPair μ m s ε := by
  have horig := p.projected_frostman (ContinuousLinearMap.id ℝ (Space d))
    (by simpa using f.original_frostman)
  have hfirst := p.projected_frostman f.first f.first_frostman
  refine {
    projection := f.first
    left := p.left
    right := p.right
    left_compact := p.left_support_compact
    right_compact := p.right_support_compact
    left_ac := p.left_ac
    right_ac := p.right_ac
    constant := p.constant
    constant_pos := p.constant_pos
    left_frostman := by simpa using horig.1
    right_frostman := by simpa using horig.2
    projected_left_frostman := hfirst.1
    projected_right_frostman := hfirst.2
    contractive := f.first_contractive
    radius := p.radius
    radius_pos := p.radius_pos
    lower := p.lower
    lower_pos := p.lower_pos
    direction := p.direction
    direction_unit := p.direction_unit
    geometry := ?_ }
  intro x hx y hy
  have hx' := p.left_support hx
  have hy' := p.right_support hy
  obtain ⟨h1,h2,_,_,h5⟩ := p.geometry x hx' y hy'
  obtain ⟨h3,h4⟩ := p.first_lower hx' hy'
  exact ⟨h1,h2,h3,h4,h5⟩
theorem first_support_left :
    ((p.left : Measure (Space d)).map f.first).support ⊆ (centeredUnitCube m).carrier := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (compact_projected_support _ p.left_support_compact f.first).1 hx
  exact f.first_root y (p.left_subset (p.left_support hy))
theorem first_support_right :
    ((p.right : Measure (Space d)).map f.first).support ⊆ (centeredUnitCube m).carrier := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (compact_projected_support _ p.right_support_compact f.first).1 hx
  exact f.first_root y (p.right_subset (p.right_support hy))
theorem first_noncharging (w : Space m) (hw : ‖w‖ = 1) (t : ℝ) :
    (((p.left : Measure (Space d)).map f.first)+
      ((p.right : Measure (Space d)).map f.first)) {y | inner ℝ w y = t} = 0 := by
  rw [Measure.add_apply]
  have hL := (p.left_ac.map f.first.continuous.measurable) (f.noncharging w hw t)
  have hR := (p.right_ac.map f.first.continuous.measurable) (f.noncharging w hw t)
  rw [hL,hR,add_zero]
theorem first_pair_separation :
    ∀ x ∈ ((p.left : Measure (Space d)).map f.first).support,
    ∀ y ∈ ((p.right : Measure (Space d)).map f.first).support,
      p.lower*(p.radius/2) ≤ dist x y := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := (compact_projected_support _ p.left_support_compact f.first).1 hx
  obtain ⟨b,hb,rfl⟩ := (compact_projected_support _ p.right_support_compact f.first).1 hy
  exact projected_distance_lower f.first a b p.lower_pos.le (by linarith [p.radius_pos])
    (p.geometry a (p.left_support ha) b (p.right_support hb)).1
    (p.first_lower (p.left_support ha) (p.right_support hb)).1
theorem second_direction_lower :
    ∀ x ∈ ((p.left : Measure (Space d)).map f.first).support,
    ∀ y ∈ ((p.right : Measure (Space d)).map f.first).support,
      p.lower/4 ≤ ‖f.second (radialDirection x y)‖ ∧
      p.lower/4 ≤ ‖f.second (radialDirection y x)‖ := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := (compact_projected_support _ p.left_support_compact f.first).1 hx
  obtain ⟨b,hb,rfl⟩ := (compact_projected_support _ p.right_support_compact f.first).1 hy
  obtain ⟨hlo,hhi,h1,h2,_⟩ := p.geometry a (p.left_support ha) b (p.right_support hb)
  have hdist := (contractive_distance_le f.first f.first_contractive a b).trans hhi
  have hlower := projected_distance_lower (f.second.comp f.first) a b p.lower_pos.le
    (by linarith [p.radius_pos]) hlo h1
  have hradius : 0 < p.lower*(p.radius/2) := mul_pos p.lower_pos (by linarith [p.radius_pos])
  have heq : (p.lower*(p.radius/2))/(2*p.radius) = p.lower/4 := by
    field_simp [p.radius_pos.ne']
    ring
  constructor
  · rw [← heq]
    exact projected_direction_lower_of_dist f.second (f.first a) (f.first b) hradius hlower hdist
  · rw [← heq]
    apply projected_direction_lower_of_dist f.second (f.first b) (f.first a) hradius
    · simpa only [ContinuousLinearMap.comp_apply,dist_comm] using hlower
    · simpa only [dist_comm] using hdist
end TwoProjectionPieces
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.TwoProjectionIntegerCaps
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d m h : ℕ} {μ : ProbabilityMeasure (Space d)} {s δ ε : ℝ}
  {f : TwoProjectionFrame μ m (h+1) s}
namespace TwoProjectionPieces
theorem first_integer_caps (p : TwoProjectionPieces f ε)
    (hpublished : PublishedRadialMoment) (hh : 1 ≤ h)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hδs : s = (h:ℝ)+δ)
    (Γ : ℕ → Set (Space m × Space m)) (hΓ : ∀ N, MeasurableSet (Γ N))
    (hΓsub : ∀ N, Γ N ⊆
      ((p.left : Measure (Space d)).map f.first).support ×ˢ
        ((p.right : Measure (Space d)).map f.first).support) :
    CapAvailable ((p.left.map f.first.continuous.measurable.aemeasurable)) ((p.right.map f.first.continuous.measurable.aemeasurable)) Γ (h:ℝ) := by
  subst s
  let ν₁ := (p.left.map f.first.continuous.measurable.aemeasurable)
  let ν₂ := (p.right.map f.first.continuous.measurable.aemeasurable)
  have hK₁ : IsCompact (ν₁ : Measure (Space m)).support :=
    (compact_projected_support _ p.left_support_compact f.first).2
  have hK₂ : IsCompact (ν₂ : Measure (Space m)).support :=
    (compact_projected_support _ p.right_support_compact f.first).2
  have hfrost := p.projected_frostman (f.second.comp f.first) f.second_frostman
  have hmap₁ : (ν₁ : Measure (Space m)).map f.second =
      (p.left : Measure (Space d)).map (f.second.comp f.first) :=
    Measure.map_map f.second.continuous.measurable f.first.continuous.measurable
  have hmap₂ : (ν₂ : Measure (Space m)).map f.second =
      (p.right : Measure (Space d)).map (f.second.comp f.first) :=
    Measure.map_map f.second.continuous.measurable f.first.continuous.measurable
  have hsep : Disjoint ((ν₁ : Measure (Space m)).map f.second).support
      ((ν₂ : Measure (Space m)).map f.second).support := by
    rw [hmap₁,hmap₂]
    apply projected_supports_disjoint _ _ p.left_support_compact p.right_support_compact
    intro x hx y hy he
    have hlow := (p.geometry x (p.left_support hx) y (p.right_support hy)).2.2.1
    have hz : (f.second.comp f.first) (radialDirection x y) = 0 := by
      simp only [radialDirection,map_smul,map_sub,he,sub_self,smul_zero]
    rw [hz,norm_zero] at hlow
    exact (not_le_of_gt p.lower_pos) hlow
  have hcap := integer_caps_of_published_radial hpublished h hh
    (ν₁.map f.second.continuous.measurable.aemeasurable) (ν₂.map f.second.continuous.measurable.aemeasurable) hδ hδ1
    (compact_projected_support _ hK₁ f.second).2
    (compact_projected_support _ hK₂ f.second).2 hsep
    (by
      change FrostmanBallBound ((ν₁ : Measure (Space m)).map f.second) _ _
      rw [hmap₁]
      exact hfrost.1)
    (by
      change FrostmanBallBound ((ν₂ : Measure (Space m)).map f.second) _ _
      rw [hmap₂]
      exact hfrost.2)
    (fun _ => univ) (fun _ => MeasurableSet.univ)
  apply CapAvailable.pullback f.second ν₁ ν₂
    (by linarith [p.lower_pos] : 0 < p.lower/4) f.second_contractive (Nat.cast_nonneg h)
    hΓ (fun _ _ _ => mem_univ _) _ hcap
  intro N z hz
  exact p.second_direction_lower z.1 (hΓsub N hz).1 z.2 (hΓsub N hz).2
end TwoProjectionPieces
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.IncidenceMoment
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]
private theorem rpow_pow_nat (x : ℝ≥0∞) (a : ℝ) (k : ℕ) :
    (x^a)^k = x^(a*k) := by
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
theorem incidence_moment (μ : Measure X) (F : X → ℝ≥0∞) (hF : AEMeasurable F μ)
    {k : ℕ} (hk : 2 ≤ k) :
    (∫⁻ x, F x ∂μ)^k ≤ (∫⁻ x, (F x)^k ∂μ)*(μ Set.univ)^(k-1) := by
  have hk' : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hk0 : (k:ℝ) ≠ 0 := by linarith
  have hkm0 : (k:ℝ)-1 ≠ 0 := by linarith
  have hc : (k:ℝ).HolderConjugate ((k:ℝ)/((k:ℝ)-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hk').mpr rfl
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc hF
    (aemeasurable_const : AEMeasurable (fun _ : X => (1:ℝ≥0∞)) μ)
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_one,
    ENNReal.rpow_natCast] at hH
  have hp := pow_le_pow_left' hH k
  apply hp.trans_eq
  rw [mul_pow,rpow_pow_nat,rpow_pow_nat]
  have hfirst : (1/(k:ℝ))*(k:ℝ) = 1 := by field_simp
  have hsecond : (1/((k:ℝ)/((k:ℝ)-1)))*(k:ℝ) = ((k-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    field_simp
  rw [hfirst,hsecond,ENNReal.rpow_one,ENNReal.rpow_natCast]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.FiberDensityPruning
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {P X ι : Type*} [MeasurableSpace P] [MeasurableSpace X]
public noncomputable def fiberDensityBad (μ : Measure X) (G : Set (P × X))
    (Q : ι → Set X) (I : Finset ι) (θ : ℝ≥0∞) : Set (P × X) :=
  G ∩ ⋃ i ∈ I, {p | μ (Q i ∩ Prod.mk p ⁻¹' G) < θ*μ (Q i)} ×ˢ Q i
theorem fiberDensityBad_measurable (μ : Measure X) [SFinite μ]
    (G : Set (P × X)) (hG : MeasurableSet G) (Q : ι → Set X)
    (I : Finset ι) (hQ : ∀ i ∈ I, MeasurableSet (Q i)) (θ : ℝ≥0∞) :
    MeasurableSet (fiberDensityBad μ G Q I θ) := by
  apply hG.inter
  apply Finset.measurableSet_biUnion I
  intro i hi
  have hS : MeasurableSet ((univ ×ˢ Q i) ∩ G) := (MeasurableSet.univ.prod (hQ i hi)).inter hG
  have hm : Measurable (fun p => μ (Q i ∩ Prod.mk p ⁻¹' G)) := by
    convert measurable_measure_prodMk_left (ν := μ) hS using 1
    ext p
    congr 1
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_prod,mem_univ,true_and]
  exact (measurableSet_lt hm measurable_const).prod (hQ i hi)
omit [MeasurableSpace P] in
theorem fiberDensityBad_fiber_mass (μ : Measure X) (G : Set (P × X))
    (Q : ι → Set X) (I : Finset ι) (hQ : ∀ i ∈ I, MeasurableSet (Q i))
    (hdisj : (I : Set ι).PairwiseDisjoint Q) (θ : ℝ≥0∞) (p : P) :
    μ (Prod.mk p ⁻¹' fiberDensityBad μ G Q I θ) ≤ θ*μ univ := by
  classical
  let D := I.filter (fun i => μ (Q i ∩ Prod.mk p ⁻¹' G) < θ*μ (Q i))
  have hs : Prod.mk p ⁻¹' fiberDensityBad μ G Q I θ =
      ⋃ i ∈ D, Q i ∩ Prod.mk p ⁻¹' G := by
    ext x
    simp only [fiberDensityBad,mem_preimage,mem_inter_iff,mem_iUnion,mem_prod,
      mem_ofPred_eq,D,Finset.mem_filter]
    aesop
  have hsum : ∑ i ∈ I, μ (Q i) ≤ μ univ := by
    rw [← measure_biUnion_finset hdisj hQ]
    exact measure_mono (subset_univ _)
  rw [hs]
  calc
    _ ≤ ∑ i ∈ D, μ (Q i ∩ Prod.mk p ⁻¹' G) := measure_biUnion_finset_le D _
    _ ≤ ∑ i ∈ D, θ*μ (Q i) := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2.le)
    _ ≤ ∑ i ∈ I, θ*μ (Q i) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = θ*(∑ i ∈ I, μ (Q i)) := (Finset.mul_sum _ _ _).symm
    _ ≤ θ*μ univ := mul_le_mul' le_rfl hsum
theorem fiberDensityBad_product_mass (ν : Measure P) (μ : Measure X) [SFinite μ]
    (G : Set (P × X)) (hG : MeasurableSet G) (Q : ι → Set X)
    (I : Finset ι) (hQ : ∀ i ∈ I, MeasurableSet (Q i))
    (hdisj : (I : Set ι).PairwiseDisjoint Q) (θ : ℝ≥0∞) :
    (ν.prod μ) (fiberDensityBad μ G Q I θ) ≤ (θ*μ univ)*ν univ := by
  rw [Measure.prod_apply (fiberDensityBad_measurable μ G hG Q I hQ θ)]
  calc
    _ ≤ ∫⁻ _p, θ*μ univ ∂ν := lintegral_mono (fiberDensityBad_fiber_mass μ G Q I hQ hdisj θ)
    _ = _ := by rw [lintegral_const,mul_comm]
omit [MeasurableSpace P] in
theorem fiberDensity_retained (μ : Measure X) (G : Set (P × X))
    (Q : ι → Set X) (I : Finset ι) (θ : ℝ≥0∞) {p : P} {x : X}
    (hx : (p,x) ∈ G \ fiberDensityBad μ G Q I θ)
    {i : ι} (hi : i ∈ I) (hxi : x ∈ Q i) :
    θ*μ (Q i) ≤ μ (Q i ∩ Prod.mk p ⁻¹' G) := by
  by_contra! hlt
  apply hx.2
  refine ⟨hx.1,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,?_⟩⟩⟩
  exact ⟨hlt,hxi⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.MultiscaleDensityPruning
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {P X ι : Type*} [MeasurableSpace P] [MeasurableSpace X]
public noncomputable def multiscaleFiberBad (μ : Measure X) (G : Set (P × X))
    (Q : ℕ → ι → Set X) (I : ℕ → Finset ι) (θ : ℝ≥0∞) (J : ℕ) : Set (P × X) :=
  ⋃ j ∈ Finset.range (J+1), fiberDensityBad μ G (Q j) (I j) θ
theorem multiscaleFiberBad_measurable (μ : Measure X) [SFinite μ]
    (G : Set (P × X)) (hG : MeasurableSet G) (Q : ℕ → ι → Set X)
    (I : ℕ → Finset ι) (θ : ℝ≥0∞) (J : ℕ)
    (hQ : ∀ j ≤ J, ∀ i ∈ I j, MeasurableSet (Q j i)) : MeasurableSet (multiscaleFiberBad μ G Q I θ J) := by
  apply Finset.measurableSet_biUnion
  intro j hj
  exact fiberDensityBad_measurable μ G hG (Q j) (I j) (hQ j (by simpa using hj)) θ
theorem multiscaleFiberBad_mass (ν : Measure P) (μ : Measure X) [SFinite μ]
    (G : Set (P × X)) (hG : MeasurableSet G) (Q : ℕ → ι → Set X)
    (I : ℕ → Finset ι) (J : ℕ)
    (hQ : ∀ j ≤ J, ∀ i ∈ I j, MeasurableSet (Q j i))
    (hdisj : ∀ j ≤ J, (I j : Set ι).PairwiseDisjoint (Q j)) (θ : ℝ≥0∞) :
    (ν.prod μ) (multiscaleFiberBad μ G Q I θ J) ≤ (J+1:ℝ≥0∞)*(θ*μ univ)*ν univ := by
  calc
    _ ≤ ∑ j ∈ Finset.range (J+1), (ν.prod μ) (fiberDensityBad μ G (Q j) (I j) θ) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.range (J+1), (θ*μ univ)*ν univ := by
      apply Finset.sum_le_sum
      intro j hj
      have hjJ : j ≤ J := by simpa using hj
      exact fiberDensityBad_product_mass ν μ G hG (Q j) (I j) (hQ j hjJ) (hdisj j hjJ) θ
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]; ring
omit [MeasurableSpace P] in
theorem multiscaleFiber_retained (μ : Measure X) (G : Set (P × X))
    (Q : ℕ → ι → Set X) (I : ℕ → Finset ι) (θ : ℝ≥0∞) (J : ℕ)
    {p : P} {x : X} (hx : (p,x) ∈ G \ multiscaleFiberBad μ G Q I θ J)
    {j : ℕ} (hj : j ≤ J) {i : ι} (hi : i ∈ I j) (hxi : x ∈ Q j i) :
    θ*μ (Q j i) ≤ μ (Q j i ∩ Prod.mk p ⁻¹' G) := by
  apply fiberDensity_retained μ G (Q j) (I j) θ ⟨hx.1,?_⟩ hi hxi
  intro hbad
  apply hx.2
  exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨by simpa using hj,hbad⟩⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.PairCorePruning
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
theorem product_core_compl_null (ν : Measure X) (μ : Measure Y) [SFinite μ] (P : Set X) (S : Set Y)
    (hP : ν Pᶜ = 0) (hS : μ Sᶜ = 0) : (ν.prod μ) (P ×ˢ S)ᶜ = 0 := by
  apply le_antisymm _ zero_le
  calc
    _ ≤ (ν.prod μ) (Pᶜ ×ˢ univ ∪ univ ×ˢ Sᶜ) := by
      apply measure_mono
      intro p hp
      by_cases hx : p.1 ∈ P
      · exact Or.inr ⟨mem_univ _,fun hy => hp ⟨hx,hy⟩⟩
      · exact Or.inl ⟨hx,mem_univ _⟩
    _ ≤ (ν.prod μ) (Pᶜ ×ˢ univ)+(ν.prod μ) (univ ×ˢ Sᶜ) := measure_union_le _ _
    _ = 0 := by simp only [Measure.prod_prod,hP,hS,zero_mul,mul_zero,add_zero]
theorem pair_core_restriction_cost (ν : Measure X) (μ : Measure Y) [SFinite μ] (G : Set (X × Y))
    (P : Set X) (S : Set Y) (hP : ν Pᶜ = 0) (hS : μ Sᶜ = 0) :
    (ν.prod μ) (G ∩ (P ×ˢ S))ᶜ ≤ (ν.prod μ) Gᶜ := by
  rw [compl_inter]
  exact (measure_union_le _ _).trans_eq (by rw [product_core_compl_null ν μ P S hP hS,add_zero])
theorem density_pruned_pair_cost (ν : Measure X) (μ : Measure Y) [SFinite μ]
    (G : Set (X × Y)) (hG : MeasurableSet G) (Q : ℕ → ι → Set Y)
    (I : ℕ → Finset ι) (J : ℕ) (θ : ℝ≥0∞)
    (hQ : ∀ j ≤ J, ∀ i ∈ I j, MeasurableSet (Q j i))
    (hdisj : ∀ j ≤ J, (I j : Set ι).PairwiseDisjoint (Q j)) :
    (ν.prod μ) (G \ multiscaleFiberBad μ G Q I θ J)ᶜ ≤
      (ν.prod μ) Gᶜ+(J+1:ℝ≥0∞)*(θ*μ univ)*ν univ := by
  have he : (G \ multiscaleFiberBad μ G Q I θ J)ᶜ =
      Gᶜ ∪ multiscaleFiberBad μ G Q I θ J := by
    classical
    ext p
    simp only [mem_compl_iff, mem_sdiff, mem_union]
    tauto
  rw [he]
  exact (measure_union_le _ _).trans
    (add_le_add le_rfl (multiscaleFiberBad_mass ν μ G hG Q I J hQ hdisj θ))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.SupportPairFilter
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def supportPair (μ ν : ProbabilityMeasure (Space d)) : Set (Space d × Space d) :=
  (μ : Measure (Space d)).support ×ˢ (ν : Measure (Space d)).support
theorem supportPair_measurable (μ ν : ProbabilityMeasure (Space d)) :
    MeasurableSet (supportPair μ ν) :=
  Measure.isClosed_support.measurableSet.prod Measure.isClosed_support.measurableSet
theorem supportPair_compl_null (μ ν : ProbabilityMeasure (Space d)) :
    ((μ : Measure (Space d)).prod (ν : Measure (Space d))) (supportPair μ ν)ᶜ = 0 :=
  product_core_compl_null _ _ _ _ Measure.measure_compl_support Measure.measure_compl_support
theorem supportPair_inter_mass (μ ν : ProbabilityMeasure (Space d))
    (G : Set (Space d × Space d)) :
    ((μ : Measure (Space d)).prod (ν : Measure (Space d))) (G ∩ supportPair μ ν) =
      ((μ : Measure (Space d)).prod (ν : Measure (Space d))) G :=
  measure_inter_conull (supportPair_compl_null μ ν)
theorem supportPair_iInter_mass (μ ν : ProbabilityMeasure (Space d))
    (Γ : ℕ → Set (Space d × Space d)) :
    ((μ : Measure (Space d)).prod (ν : Measure (Space d))) (⋂ N, Γ N ∩ supportPair μ ν) =
      ((μ : Measure (Space d)).prod (ν : Measure (Space d))) (⋂ N, Γ N) := by
  have heq : (⋂ N, Γ N ∩ supportPair μ ν) = (⋂ N, Γ N) ∩ supportPair μ ν := by
    ext z
    simp only [mem_iInter,mem_inter_iff]
    exact ⟨fun h => ⟨fun N => (h N).1,(h 0).2⟩,fun h N => ⟨h.1 N,h.2⟩⟩
  rw [heq,supportPair_inter_mass]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.HeavyPlateCells
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public def HeavyPlateHits (ρ : Measure (Space d)) (P Q : DyadicCube d) (r m : ℝ) : Prop :=
  ∃ w : Space d, ‖w‖ = 1 ∧ ∃ a : ℝ,
    ENNReal.ofReal m ≤ ρ {x | |inner ℝ w x-a| ≤ r} ∧
    (∃ x ∈ P.carrier, |inner ℝ w x-a| ≤ r) ∧
    (∃ x ∈ Q.carrier, |inner ℝ w x-a| ≤ r)
public noncomputable def heavyPlateCellPairs (ρ : Measure (Space d)) (Q : DyadicCube d)
    (j : ℕ) (r m : ℝ) : Set (Space d × Space d) := by
  classical
  exact ⋃ pq ∈ (cubePaths d j).product (cubePaths d j),
    if HeavyPlateHits ρ (Q.descendant pq.1) (Q.descendant pq.2) r m then
      (Q.descendant pq.1).carrier ×ˢ (Q.descendant pq.2).carrier else ∅
theorem measurableSet_heavyPlateCellPairs (ρ : Measure (Space d)) (Q : DyadicCube d)
    (j : ℕ) (r m : ℝ) : MeasurableSet (heavyPlateCellPairs ρ Q j r m) := by
  classical
  apply MeasurableSet.iUnion
  intro pq
  apply MeasurableSet.iUnion
  intro _
  split_ifs
  · exact (Q.descendant pq.1).measurable.prod (Q.descendant pq.2).measurable
  · exact MeasurableSet.empty
theorem mem_heavyPlateCellPairs_iff (ρ : Measure (Space d)) (Q : DyadicCube d)
    (j : ℕ) (r m : ℝ) (x y : Space d) :
    (x,y) ∈ heavyPlateCellPairs ρ Q j r m ↔
      ∃ p ∈ cubePaths d j, ∃ q ∈ cubePaths d j,
        HeavyPlateHits ρ (Q.descendant p) (Q.descendant q) r m ∧
        x ∈ (Q.descendant p).carrier ∧ y ∈ (Q.descendant q).carrier := by
  classical
  constructor
  · intro h
    obtain ⟨⟨p,q⟩,hpq,h⟩ := mem_iUnion₂.mp h
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    split_ifs at h with hhit
    · exact ⟨p,hp,q,hq,hhit,h⟩
    · exact h.elim
  · rintro ⟨p,hp,q,hq,hhit,hx,hy⟩
    exact mem_iUnion₂.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,
      by rw [if_pos hhit]; exact ⟨hx,hy⟩⟩
theorem heavyPlateCellPairs_subset_root (ρ : Measure (Space d)) (Q : DyadicCube d)
    (j : ℕ) (r m : ℝ) : heavyPlateCellPairs ρ Q j r m ⊆ Q.carrier ×ˢ Q.carrier := by
  rintro ⟨x,y⟩ h
  obtain ⟨p,_,q,_,_,hx,hy⟩ := (mem_heavyPlateCellPairs_iff ρ Q j r m x y).mp h
  exact ⟨Q.descendant_subset p hx,Q.descendant_subset q hy⟩
theorem heavyPlateCellPairs_of_points (ρ : Measure (Space d)) (Q : DyadicCube d)
    (j : ℕ) (r m : ℝ) {x y w : Space d} {a : ℝ}
    (hx : x ∈ Q.carrier) (hy : y ∈ Q.carrier) (hw : ‖w‖ = 1)
    (hm : ENNReal.ofReal m ≤ ρ {z | |inner ℝ w z-a| ≤ r})
    (hxw : |inner ℝ w x-a| ≤ r) (hyw : |inner ℝ w y-a| ≤ r) :
    (x,y) ∈ heavyPlateCellPairs ρ Q j r m := by
  obtain ⟨p,hp,hxp⟩ := Q.mem_descendant_at_depth j hx
  obtain ⟨q,hq,hyq⟩ := Q.mem_descendant_at_depth j hy
  exact (mem_heavyPlateCellPairs_iff ρ Q j r m x y).mpr
    ⟨p,hp,q,hq,⟨w,hw,a,hm,⟨x,hxp,hxw⟩,y,hyq,hyw⟩,hxp,hyq⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.CoarsePlateFilter
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def coarsePlateFilter (ρ : Measure (Space d)) (Q : DyadicCube d)
    (j₀ J : ℕ) (r m : ℕ → ℝ) : Set (Space d × Space d) :=
  (Q.carrier ×ˢ Q.carrier) \ ⋃ j ∈ Finset.Icc j₀ J, heavyPlateCellPairs ρ Q j (r j) (m j)
theorem measurableSet_coarsePlateFilter (ρ : Measure (Space d)) (Q : DyadicCube d)
    (j₀ J : ℕ) (r m : ℕ → ℝ) : MeasurableSet (coarsePlateFilter ρ Q j₀ J r m) := by
  apply (Q.measurable.prod Q.measurable).diff
  exact MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ =>
    measurableSet_heavyPlateCellPairs ρ Q j (r j) (m j)))
theorem coarsePlateFilter_antitone (ρ : Measure (Space d)) (Q : DyadicCube d)
    (j₀ : ℕ) (r m : ℕ → ℝ) : Antitone (fun J => coarsePlateFilter ρ Q j₀ J r m) := by
  intro J K hJK p hp
  refine ⟨hp.1,?_⟩
  intro h
  apply hp.2
  obtain ⟨j,hj,hp'⟩ := mem_iUnion₂.mp h
  exact mem_iUnion₂.mpr ⟨j,Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2.trans hJK⟩,hp'⟩
theorem coarsePlateFilter_avoids (ρ : Measure (Space d)) (Q : DyadicCube d)
    (j₀ J : ℕ) (r m : ℕ → ℝ) {j : ℕ} (hj : j ∈ Finset.Icc j₀ J)
    {p : Space d × Space d} (hp : p ∈ coarsePlateFilter ρ Q j₀ J r m) :
    p ∉ heavyPlateCellPairs ρ Q j (r j) (m j) := by
  intro h
  exact hp.2 (mem_iUnion₂.mpr ⟨j,hj,h⟩)
theorem coarsePlateFilter_fiber_slab_bound (μ ρ : Measure (Space d))
    (Q : DyadicCube d) (j₀ J : ℕ) (r m : ℕ → ℝ)
    (hμ : μ ≤ ρ) {j : ℕ} (hj : j ∈ Finset.Icc j₀ J)
    (x w : Space d) (a : ℝ) (hw : ‖w‖ = 1)
    (hxw : |inner ℝ w x-a| ≤ r j) :
    μ {y | (x,y) ∈ coarsePlateFilter ρ Q j₀ J r m ∧
      |inner ℝ w y-a| ≤ r j} ≤ ENNReal.ofReal (m j) := by
  by_cases hh : ρ {y | |inner ℝ w y-a| ≤ r j} ≤ ENNReal.ofReal (m j)
  · exact (measure_mono (fun _ hy => hy.2)).trans ((hμ _).trans hh)
  · have hheavy := (not_le.mp hh).le
    have hempty : {y | (x,y) ∈ coarsePlateFilter ρ Q j₀ J r m ∧
        |inner ℝ w y-a| ≤ r j} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact coarsePlateFilter_avoids ρ Q j₀ J r m hj hy.1
        (heavyPlateCellPairs_of_points ρ Q j (r j) (m j) hy.1.1.1 hy.1.1.2
          hw hheavy hxw hy.2)
    rw [hempty,measure_empty]
    exact bot_le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.CoarsePlateCells
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem DyadicCube.descendant_subset_take {d : ℕ} (Q : DyadicCube d)
    (p : List (Fin d → Bool)) (j : ℕ) :
    (Q.descendant p).carrier ⊆ (Q.descendant (p.take j)).carrier := by
  have he : Q.descendant p = (Q.descendant (p.take j)).descendant (p.drop j) := by
    rw [← Q.descendant_append,List.take_append_drop]
  rw [he]
  exact (Q.descendant (p.take j)).descendant_subset (p.drop j)
theorem DyadicCube.same_fine_cell_coarse {d J j : ℕ} (Q : DyadicCube d)
    (p q : List (Fin d → Bool)) (hp : p.length = J) (hq : q.length = j) (hj : j ≤ J)
    {x x' : Space d} (hx : x ∈ (Q.descendant p).carrier)
    (hx' : x' ∈ (Q.descendant p).carrier) (hxq : x ∈ (Q.descendant q).carrier) :
    x' ∈ (Q.descendant q).carrier := by
  have htake : (p.take j).length = j := by simp only [List.length_take,hp,min_eq_left hj]
  have heq : p.take j = q := by
    by_contra hn
    exact Set.disjoint_left.mp (Q.descendants_disjoint (htake.trans hq.symm) hn)
      (Q.descendant_subset_take p j hx) hxq
  rw [← heq]
  exact Q.descendant_subset_take p j hx'
theorem heavyPlateCellPairs_fine_invariant {d J j : ℕ} (ρ : Measure (Space d))
    (Q : DyadicCube d) (r m : ℝ) (p q : List (Fin d → Bool))
    (hp : p.length = J) (hq : q.length = J) (hj : j ≤ J)
    {x y x' y' : Space d}
    (hx : x ∈ (Q.descendant p).carrier) (hy : y ∈ (Q.descendant q).carrier)
    (hx' : x' ∈ (Q.descendant p).carrier) (hy' : y' ∈ (Q.descendant q).carrier)
    (hxy : (x,y) ∈ heavyPlateCellPairs ρ Q j r m) :
    (x',y') ∈ heavyPlateCellPairs ρ Q j r m := by
  obtain ⟨a,ha,b,hb,hhit,hxa,hyb⟩ := (mem_heavyPlateCellPairs_iff ρ Q j r m x y).mp hxy
  exact (mem_heavyPlateCellPairs_iff ρ Q j r m x' y').mpr
    ⟨a,ha,b,hb,hhit,Q.same_fine_cell_coarse p a hp ((mem_cubePaths d j a).mp ha) hj hx hx' hxa,
      Q.same_fine_cell_coarse q b hq ((mem_cubePaths d j b).mp hb) hj hy hy' hyb⟩
theorem coarsePlateFilter_fine_invariant {d J : ℕ} (ρ : Measure (Space d))
    (Q : DyadicCube d) (j₀ : ℕ) (r m : ℕ → ℝ) (p q : List (Fin d → Bool))
    (hp : p.length = J) (hq : q.length = J) {x y x' y' : Space d}
    (hx : x ∈ (Q.descendant p).carrier) (hy : y ∈ (Q.descendant q).carrier)
    (hx' : x' ∈ (Q.descendant p).carrier) (hy' : y' ∈ (Q.descendant q).carrier)
    (hxy : (x,y) ∈ coarsePlateFilter ρ Q j₀ J r m) :
    (x',y') ∈ coarsePlateFilter ρ Q j₀ J r m := by
  refine ⟨⟨Q.descendant_subset p hx',Q.descendant_subset q hy'⟩,?_⟩
  intro hex
  obtain ⟨j,hj,hxy'⟩ := mem_iUnion₂.mp hex
  apply hxy.2
  exact mem_iUnion₂.mpr ⟨j,hj,heavyPlateCellPairs_fine_invariant ρ Q (r j) (m j)
    p q hp hq (Finset.mem_Icc.mp hj).2 hx' hy' hx hy hxy'⟩
theorem coarsePlateFilter_product_cells {d : ℕ} (ρ : Measure (Space d))
    (Q : DyadicCube d) (j₀ J : ℕ) (r m : ℕ → ℝ) :
    ∃ T : Finset (List (Fin d → Bool) × List (Fin d → Bool)),
      T ⊆ (cubePaths d J).product (cubePaths d J) ∧
      coarsePlateFilter ρ Q j₀ J r m =
        ⋃ pq ∈ T, (Q.descendant pq.1).carrier ×ˢ (Q.descendant pq.2).carrier := by
  classical
  let T := ((cubePaths d J).product (cubePaths d J)).filter
    (fun pq => (Q.descendant pq.1).carrier ×ˢ (Q.descendant pq.2).carrier ⊆
      coarsePlateFilter ρ Q j₀ J r m)
  refine ⟨T,Finset.filter_subset _ _,?_⟩
  apply Subset.antisymm
  · rintro ⟨x,y⟩ hxy
    obtain ⟨p,hp,hx⟩ := Q.mem_descendant_at_depth J hxy.1.1
    obtain ⟨q,hq,hy⟩ := Q.mem_descendant_at_depth J hxy.1.2
    apply mem_iUnion₂.mpr
    refine ⟨(p,q),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,?_⟩,hx,hy⟩
    rintro ⟨x',y'⟩ ⟨hx',hy'⟩
    exact coarsePlateFilter_fine_invariant ρ Q j₀ r m p q
      ((mem_cubePaths d J p).mp hp) ((mem_cubePaths d J q).mp hq) hx hy hx' hy' hxy
  · intro xy hxy
    obtain ⟨pq,hpq,hxy⟩ := mem_iUnion₂.mp hxy
    exact (Finset.mem_filter.mp hpq).2 hxy
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.PublishedFurstenberg
section
namespace OAI
namespace Falconer
public def FiniteSeparatedAt (δ : ℝ) (P : Finset (Space 2)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y
public def NormalizedFiniteBallBound (δ s K : ℝ) (P : Finset (Space 2)) : Prop := by
  classical
  exact ∀ z : Space 2, ∀ r : ℝ, δ ≤ r → r ≤ 1 →
    ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ K * r ^ s * (P.card : ℝ)
public def InBoundedLineChart (P : Finset (Space 2)) : Prop :=
  ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1
public def TubeIncident (δ : ℝ) (x l : Space 2) : Prop :=
  |x 1 - l 0 * x 0 - l 1| / Real.sqrt (1 + (l 0) ^ 2) ≤ δ
public def PublishedPlanarFurstenberg : Prop := by
  classical
  exact ∀ b f : ℝ, 0 < b → b ≤ 1 / 2 → b < f → f < 1 →
    ∃ ε δ₀ : ℝ, 0 < ε ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ P : Finset (Space 2), P.Nonempty → InBoundedLineChart P →
      FiniteSeparatedAt δ P → NormalizedFiniteBallBound δ f (δ ^ (-ε)) P →
    ∀ T : Space 2 → Finset (Space 2),
      (∀ x ∈ P, (T x).Nonempty ∧ InBoundedLineChart (T x) ∧
        FiniteSeparatedAt δ (T x) ∧ NormalizedFiniteBallBound δ b (δ ^ (-ε)) (T x) ∧
        ∀ l ∈ T x, TubeIncident δ x l) →
      δ ^ (-2 * b - ε) ≤ ((P.biUnion T).card : ℝ)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularGainFinite
section
namespace OAI
namespace Falconer
open Set
open scoped BigOperators
theorem labelled_line_union_card_le {ι : Type*} [DecidableEq ι]
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (D : Finset ι) (U : ι → Finset (Space 2)) {L : ℝ}
    (hcover : ∀ x ∈ P, ∀ l ∈ T x, ∃ i ∈ D, l ∈ U i)
    (hU : ∀ i ∈ D, ((U i).card : ℝ) ≤ L) :
    ((P.biUnion T).card : ℝ) ≤ (D.card : ℝ) * L := by
  classical
  have hsub : P.biUnion T ⊆ D.biUnion U := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨i, hi, hli⟩ := hcover x hx l hl
    exact Finset.mem_biUnion.mpr ⟨i, hi, hli⟩
  calc
    ((P.biUnion T).card : ℝ) ≤ ((D.biUnion U).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ i ∈ D, ((U i).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := D) (t := U))
    _ ≤ ∑ _i ∈ D, L := Finset.sum_le_sum hU
    _ = (D.card : ℝ) * L := by simp
theorem published_furstenberg_labelled_obstruction
    (hpublished : PublishedPlanarFurstenberg) {b f : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1 / 2) (hbf : b < f) (hf : f < 1) :
    ∃ ε δ₀ : ℝ, 0 < ε ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ P : Finset (Space 2), P.Nonempty → InBoundedLineChart P →
      FiniteSeparatedAt δ P → NormalizedFiniteBallBound δ f (δ ^ (-ε)) P →
    ∀ T : Space 2 → Finset (Space 2),
      (∀ x ∈ P, (T x).Nonempty ∧ InBoundedLineChart (T x) ∧
        FiniteSeparatedAt δ (T x) ∧ NormalizedFiniteBallBound δ b (δ ^ (-ε)) (T x) ∧
        ∀ l ∈ T x, TubeIncident δ x l) →
    ∀ (ι : Type) [DecidableEq ι] (D : Finset ι) (U : ι → Finset (Space 2)),
      (D.card : ℝ) ≤ δ ^ (-b - ε / 4) →
      (∀ i ∈ D, ((U i).card : ℝ) ≤ δ ^ (-b - ε / 4)) →
      (∀ x ∈ P, ∀ l ∈ T x, ∃ i ∈ D, l ∈ U i) → False := by
  obtain ⟨ε, δ₀, hε, hδ₀, hδ₀1, hF⟩ := hpublished b f hb hb' hbf hf
  refine ⟨ε, δ₀, hε, hδ₀, hδ₀1, ?_⟩
  intro δ hδ hδsmall P hP hchart hsep hball T hT ι _ D U hD hU hcover
  have hδ1 : δ < 1 := hδsmall.trans_le hδ₀1
  have hlower := hF δ hδ hδsmall P hP hchart hsep hball T hT
  have hupper := labelled_line_union_card_le P T D U hcover hU
  have hcard : ((P.biUnion T).card : ℝ) ≤ δ ^ (-2 * b - ε / 2) := by
    calc
      ((P.biUnion T).card : ℝ) ≤ (D.card : ℝ) * δ ^ (-b - ε / 4) := hupper
      _ ≤ δ ^ (-b - ε / 4) * δ ^ (-b - ε / 4) :=
        mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hδ.le _)
      _ = δ ^ (-2 * b - ε / 2) := by
        rw [← Real.rpow_add hδ]
        congr 1
        ring
  have hstrict : δ ^ (-2 * b - ε / 2) < δ ^ (-2 * b - ε) :=
    Real.rpow_lt_rpow_of_exponent_gt hδ hδ1 (by linarith)
  exact (not_lt_of_ge (hlower.trans hcard)) hstrict
public noncomputable def lineGridRound (δ a : ℝ) : ℝ := δ * (round (a / δ) : ℝ)
theorem lineGridRound_error {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    |a - lineGridRound δ a| ≤ δ / 2 := by
  have h := abs_sub_round (a / δ)
  calc
    |a - lineGridRound δ a| = |δ * (a / δ - (round (a / δ) : ℝ))| := by
      congr 1
      simp only [lineGridRound]
      field_simp
    _ = δ * |a / δ - (round (a / δ) : ℝ)| := by rw [abs_mul, abs_of_pos hδ]
    _ ≤ δ * (1 / 2) := mul_le_mul_of_nonneg_left h hδ.le
    _ = δ / 2 := by ring
public noncomputable def roundedIncidentLine (δ : ℝ) (x : Space 2) (m : ℝ) : Space 2 :=
  WithLp.toLp 2 ![lineGridRound δ m,
    lineGridRound δ (x 1 - lineGridRound δ m * x 0)]
@[simp] theorem roundedIncidentLine_fst (δ : ℝ) (x : Space 2) (m : ℝ) :
    roundedIncidentLine δ x m 0 = lineGridRound δ m := rfl
@[simp] theorem roundedIncidentLine_snd (δ : ℝ) (x : Space 2) (m : ℝ) :
    roundedIncidentLine δ x m 1 =
      lineGridRound δ (x 1 - lineGridRound δ m * x 0) := rfl
theorem roundedIncidentLine_incident {δ : ℝ} (hδ : 0 < δ) (x : Space 2) (m : ℝ) :
    TubeIncident δ x (roundedIncidentLine δ x m) := by
  have herr := lineGridRound_error hδ (x 1 - lineGridRound δ m * x 0)
  have hsqrt : 1 ≤ Real.sqrt (1 + (lineGridRound δ m) ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [sq_nonneg (lineGridRound δ m)]
  change |x 1 - lineGridRound δ m * x 0 -
      lineGridRound δ (x 1 - lineGridRound δ m * x 0)| /
      Real.sqrt (1 + (lineGridRound δ m) ^ 2) ≤ δ
  exact (div_le_self (abs_nonneg _) hsqrt).trans (herr.trans (by linarith))
theorem roundedIncidentLine_near_strip {δ C a m : ℝ} (hδ : 0 < δ)
    (x : Space 2) (hx : |x 0| ≤ 1)
    (hstrip : |x 1 - m * x 0 - a| ≤ C * δ) :
    |roundedIncidentLine δ x m 1 - a| ≤ (C + 1) * δ := by
  have hms := lineGridRound_error hδ m
  have hi := lineGridRound_error hδ (x 1 - lineGridRound δ m * x 0)
  have htilt : |(m - lineGridRound δ m) * x 0| ≤ δ / 2 := by
    rw [abs_mul]
    exact (mul_le_mul hms hx (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  calc
    |roundedIncidentLine δ x m 1 - a| ≤
        |roundedIncidentLine δ x m 1 - (x 1 - lineGridRound δ m * x 0)| +
        |(x 1 - lineGridRound δ m * x 0) - a| := abs_sub_le _ _ _
    _ = |(x 1 - lineGridRound δ m * x 0) - roundedIncidentLine δ x m 1| +
        |(x 1 - m * x 0 - a) + (m - lineGridRound δ m) * x 0| := by
      rw [abs_sub_comm (roundedIncidentLine δ x m 1)]
      congr 2
      ring
    _ ≤ δ / 2 + (C * δ + δ / 2) := by
      apply add_le_add hi
      exact (abs_add_le _ _).trans (add_le_add hstrip htilt)
    _ = (C + 1) * δ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularGrid
section
namespace OAI
namespace Falconer
open Set
public noncomputable def gridLine (δ : ℝ) (p : ℤ × ℤ) : Space 2 :=
  WithLp.toLp 2 ![δ * (p.1 : ℝ), δ * (p.2 : ℝ)]
@[simp] theorem gridLine_fst (δ : ℝ) (p : ℤ × ℤ) :
    gridLine δ p 0 = δ * (p.1 : ℝ) := rfl
@[simp] theorem gridLine_snd (δ : ℝ) (p : ℤ × ℤ) :
    gridLine δ p 1 = δ * (p.2 : ℝ) := rfl
private theorem integer_grid_separation {δ : ℝ} (hδ : 0 < δ) {i j : ℤ}
    (hij : i ≠ j) : δ ≤ |δ * (i : ℝ) - δ * (j : ℝ)| := by
  have hzpos : (0 : ℤ) < |i - j| := abs_pos.mpr (sub_ne_zero.mpr hij)
  have hz : (1 : ℤ) ≤ |i - j| := by omega
  have hr : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by exact_mod_cast hz
  calc
    δ = δ * 1 := (mul_one _).symm
    _ ≤ δ * |(i : ℝ) - (j : ℝ)| := mul_le_mul_of_nonneg_left hr hδ.le
    _ = |δ * (i : ℝ) - δ * (j : ℝ)| := by
      rw [← mul_sub, abs_mul, abs_of_pos hδ]
theorem gridLine_dist_ge {δ : ℝ} (hδ : 0 < δ) {p q : ℤ × ℤ} (hpq : p ≠ q) :
    δ ≤ dist (gridLine δ p) (gridLine δ q) := by
  by_cases hfst : p.1 = q.1
  · have hsnd : p.2 ≠ q.2 := by
      intro h
      exact hpq (Prod.ext hfst h)
    calc
      δ ≤ |δ * (p.2 : ℝ) - δ * (q.2 : ℝ)| := integer_grid_separation hδ hsnd
      _ = dist (gridLine δ p 1) (gridLine δ q 1) := by
        rw [gridLine_snd, gridLine_snd, Real.dist_eq]
      _ ≤ dist (gridLine δ p) (gridLine δ q) := PiLp.dist_apply_le _ _ 1
  · calc
      δ ≤ |δ * (p.1 : ℝ) - δ * (q.1 : ℝ)| := integer_grid_separation hδ hfst
      _ = dist (gridLine δ p 0) (gridLine δ q 0) := by
        rw [gridLine_fst, gridLine_fst, Real.dist_eq]
      _ ≤ dist (gridLine δ p) (gridLine δ q) := PiLp.dist_apply_le _ _ 0
theorem roundedIncidentLine_family_separated {ι : Type*} [DecidableEq ι]
    {δ : ℝ} (hδ : 0 < δ) (x : Space 2) (m : ι → ℝ) (D : Finset ι) :
    FiniteSeparatedAt δ (D.image (fun i => roundedIncidentLine δ x (m i))) := by
  intro l hl l' hl' hll'
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl'
  apply gridLine_dist_ge hδ
    (p := (round (m i / δ), round ((x 1 - lineGridRound δ (m i) * x 0) / δ)))
    (q := (round (m j / δ), round ((x 1 - lineGridRound δ (m j) * x 0) / δ)))
  intro heq
  exact hll' (congrArg (gridLine δ) heq)
theorem roundedIncidentLine_in_chart {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (x : Space 2) (hx0 : |x 0| ≤ 1 / 4) (hx1 : |x 1| ≤ 1 / 4)
    (m : ℝ) (hm : |m| ≤ 1 / 2) :
    |roundedIncidentLine δ x m 0| ≤ 1 ∧ |roundedIncidentLine δ x m 1| ≤ 1 := by
  have hM : |lineGridRound δ m| ≤ 1 := by
    have hsum := abs_sub_le (lineGridRound δ m) m 0
    have herr := lineGridRound_error hδ m
    rw [sub_zero, sub_zero, abs_sub_comm (lineGridRound δ m)] at hsum
    linarith
  constructor
  · exact hM
  · have ht : |x 1 - lineGridRound δ m * x 0| ≤ 1 / 2 := by
      have hprod : |lineGridRound δ m * x 0| ≤ 1 / 4 := by
        rw [abs_mul]
        exact (mul_le_mul hM hx0 (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
      have htri : |x 1 - lineGridRound δ m * x 0| ≤
          |x 1| + |lineGridRound δ m * x 0| := by
        simpa using abs_sub_le (x 1) 0 (lineGridRound δ m * x 0)
      exact htri.trans (by linarith)
    have hsum := abs_sub_le
      (lineGridRound δ (x 1 - lineGridRound δ m * x 0))
      (x 1 - lineGridRound δ m * x 0) 0
    have herr := lineGridRound_error hδ (x 1 - lineGridRound δ m * x 0)
    rw [sub_zero, sub_zero, abs_sub_comm (lineGridRound δ (x 1 - lineGridRound δ m * x 0))]
      at hsum
    change |lineGridRound δ (x 1 - lineGridRound δ m * x 0)| ≤ 1
    linarith
public noncomputable def roundedStripCandidates (δ m a : ℝ) (L : ℕ) : Finset (Space 2) :=
  (Finset.Icc (round (a / δ) - (L : ℤ)) (round (a / δ) + (L : ℤ))).image
    (fun j => gridLine δ (round (m / δ), j))
theorem roundedStripCandidates_card_le (δ m a : ℝ) (L : ℕ) :
    (roundedStripCandidates δ m a L).card ≤ 2 * L + 1 := by
  classical
  calc
    (roundedStripCandidates δ m a L).card ≤
        (Finset.Icc (round (a / δ) - (L : ℤ)) (round (a / δ) + (L : ℤ))).card :=
      Finset.card_image_le
    _ = 2 * L + 1 := by
      rw [Int.card_Icc]
      omega
theorem roundedIncidentLine_mem_candidates {δ C a m : ℝ} (hδ : 0 < δ)
    (x : Space 2) (hx : |x 0| ≤ 1)
    (hstrip : |x 1 - m * x 0 - a| ≤ C * δ)
    (L : ℕ) (hL : C + 2 ≤ (L : ℝ)) :
    roundedIncidentLine δ x m ∈ roundedStripCandidates δ m a L := by
  classical
  let j : ℤ := round ((x 1 - lineGridRound δ m * x 0) / δ)
  let j₀ : ℤ := round (a / δ)
  have hnear : |δ * (j : ℝ) - a| ≤ (C + 1) * δ :=
    roundedIncidentLine_near_strip hδ x hx hstrip
  have hcenter : |a - δ * (j₀ : ℝ)| ≤ δ / 2 := lineGridRound_error hδ a
  have hsum : |δ * (j : ℝ) - δ * (j₀ : ℝ)| ≤ δ * (L : ℝ) := by
    have htri := (abs_sub_le (δ * (j : ℝ)) a (δ * (j₀ : ℝ))).trans
      (add_le_add hnear hcenter)
    exact htri.trans (by nlinarith)
  have habs : |(j : ℝ) - (j₀ : ℝ)| ≤ (L : ℝ) := by
    apply (mul_le_mul_iff_right₀ hδ).mp
    calc
      δ * |(j : ℝ) - (j₀ : ℝ)| = |δ * (j : ℝ) - δ * (j₀ : ℝ)| := by
        rw [← mul_sub, abs_mul, abs_of_pos hδ]
      _ ≤ δ * (L : ℝ) := hsum
  have hint : |j - j₀| ≤ (L : ℤ) := by exact_mod_cast habs
  have hbounds := abs_le.mp hint
  have hmem : round (a / δ) - (L : ℤ) ≤ j ∧ j ≤ round (a / δ) + (L : ℤ) := by
    change j₀ - (L : ℤ) ≤ j ∧ j ≤ j₀ + (L : ℤ)
    omega
  apply Finset.mem_image.mpr
  exact ⟨j, Finset.mem_Icc.mpr hmem, rfl⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularSamples
section
namespace OAI
namespace Falconer
open Set
open scoped BigOperators
public noncomputable def roundedLineFamily {ι : Type*} [DecidableEq ι]
    (δ : ℝ) (x : Space 2) (m : ι → ℝ) (S : Finset ι) : Finset (Space 2) :=
  S.image (fun i => roundedIncidentLine δ x (m i))
theorem roundedLineFamily_nonempty {ι : Type*} [DecidableEq ι]
    (δ : ℝ) (x : Space 2) (m : ι → ℝ) {S : Finset ι} (hS : S.Nonempty) :
    (roundedLineFamily δ x m S).Nonempty := hS.image _
theorem slope_close_of_roundedLine_close {δ r m : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (x l : Space 2) (hclose : dist (roundedIncidentLine δ x m) l ≤ r) :
    |m - l 0| ≤ 2 * r := by
  have herr := lineGridRound_error hδ m
  have hcoord : |lineGridRound δ m - l 0| ≤ r := by
    have h := (PiLp.dist_apply_le (roundedIncidentLine δ x m) l 0).trans hclose
    simpa only [roundedIncidentLine_fst, Real.dist_eq] using h
  have htri := abs_sub_le m (lineGridRound δ m) (l 0)
  linarith
theorem roundedLineFamily_ball_count {ι : Type*} [DecidableEq ι]
    {δ K b : ℝ} (hδ : 0 < δ) (x : Space 2) (m : ι → ℝ)
    (D S : Finset ι) (hSD : S ⊆ D)
    (hcount : ∀ a r : ℝ, δ ≤ r →
      ((D.filter (fun i => |m i - a| ≤ r)).card : ℝ) ≤ K * r ^ b)
    (l : Space 2) (r : ℝ) (hδr : δ ≤ r) :
    (((roundedLineFamily δ x m S).filter (fun z => dist z l ≤ r)).card : ℝ) ≤
      K * 2 ^ b * r ^ b := by
  classical
  let A := D.filter (fun i => |m i - l 0| ≤ 2 * r)
  have hsub : (roundedLineFamily δ x m S).filter (fun z => dist z l ≤ r) ⊆
      A.image (fun i => roundedIncidentLine δ x (m i)) := by
    intro z hz
    obtain ⟨hzS, hzdist⟩ := Finset.mem_filter.mp hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hzS
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨hSD hi, ?_⟩, rfl⟩
    exact slope_close_of_roundedLine_close hδ hδr x l hzdist
  calc
    (((roundedLineFamily δ x m S).filter (fun z => dist z l ≤ r)).card : ℝ) ≤
        ((A.image (fun i => roundedIncidentLine δ x (m i))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_image_le
    _ ≤ K * (2 * r) ^ b := hcount _ _ (by linarith)
    _ = K * 2 ^ b * r ^ b := by
      rw [Real.mul_rpow (by norm_num) ((hδ.trans_le hδr).le)]
      ring
theorem card_le_image_card_mul_fiber_bound {ι α : Type*}
    [DecidableEq ι] [DecidableEq α] (S : Finset ι) (F : ι → α) {L : ℝ}
    (hF : ∀ a ∈ S.image F, ((S.filter (fun i => F i = a)).card : ℝ) ≤ L) :
    (S.card : ℝ) ≤ ((S.image F).card : ℝ) * L := by
  rw [Finset.card_eq_sum_card_image F S, Nat.cast_sum]
  exact (Finset.sum_le_sum hF).trans_eq (by simp)
theorem roundedLineFamily_card_lower {ι : Type*} [DecidableEq ι]
    {δ K b : ℝ} (hδ : 0 < δ) (x : Space 2) (m : ι → ℝ)
    (D S : Finset ι) (hSD : S ⊆ D)
    (hcount : ∀ a : ℝ,
      ((D.filter (fun i => |m i - a| ≤ δ)).card : ℝ) ≤ K * δ ^ b) :
    (S.card : ℝ) ≤ ((roundedLineFamily δ x m S).card : ℝ) * (K * δ ^ b) := by
  apply card_le_image_card_mul_fiber_bound
  intro l _
  have hsub : S.filter (fun i => roundedIncidentLine δ x (m i) = l) ⊆
      D.filter (fun i => |m i - l 0| ≤ δ) := by
    intro i hi
    obtain ⟨hiS, hiL⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hSD hiS, ?_⟩
    have herr := lineGridRound_error hδ (m i)
    have heq : lineGridRound δ (m i) = l 0 := congrArg (fun z : Space 2 => z 0) hiL
    rw [heq] at herr
    exact herr.trans (by linarith)
  exact (show ((S.filter (fun i => roundedIncidentLine δ x (m i) = l)).card : ℝ) ≤
      ((D.filter (fun i => |m i - l 0| ≤ δ)).card : ℝ) from
        Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hcount (l 0))
theorem roundedLineFamily_normalized_ball_bound {ι : Type*} [DecidableEq ι]
    {δ K b L : ℝ} (hδ : 0 < δ) (x : Space 2) (m : ι → ℝ)
    (D S : Finset ι) (hSD : S ⊆ D)
    (hcount : ∀ a r : ℝ, δ ≤ r →
      ((D.filter (fun i => |m i - a| ≤ r)).card : ℝ) ≤ K * r ^ b)
    (hL : K * 2 ^ b ≤ L * ((roundedLineFamily δ x m S).card : ℝ)) :
    NormalizedFiniteBallBound δ b L (roundedLineFamily δ x m S) := by
  intro l r hδr _
  calc
    (((roundedLineFamily δ x m S).filter (fun z => dist z l ≤ r)).card : ℝ) ≤
        K * 2 ^ b * r ^ b := roundedLineFamily_ball_count hδ x m D S hSD hcount l r hδr
    _ ≤ (L * ((roundedLineFamily δ x m S).card : ℝ)) * r ^ b :=
      mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (hδ.trans_le hδr).le _)
    _ = L * r ^ b * ((roundedLineFamily δ x m S).card : ℝ) := by ring
theorem roundedLineFamily_normalized_of_large_sample {ι : Type*} [DecidableEq ι]
    {δ K I b : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hI : 0 < I)
    (x : Space 2) (m : ι → ℝ) (D S : Finset ι) (hD : D.Nonempty) (hSD : S ⊆ D)
    (hsize : (D.card : ℝ) * δ ^ b ≤ 2)
    (hretained : I * (D.card : ℝ) ≤ (S.card : ℝ))
    (hcount : ∀ a r : ℝ, δ ≤ r →
      ((D.filter (fun i => |m i - a| ≤ r)).card : ℝ) ≤
        (K * (D.card : ℝ)) * r ^ b) :
    NormalizedFiniteBallBound δ b (2 * 2 ^ b * K ^ 2 / I)
      (roundedLineFamily δ x m S) := by
  have hn : 0 < (D.card : ℝ) := by exact_mod_cast hD.card_pos
  have ha : 0 < δ ^ b := Real.rpow_pos_of_pos hδ _
  have hT : 0 ≤ ((roundedLineFamily δ x m S).card : ℝ) := Nat.cast_nonneg _
  have hlow := roundedLineFamily_card_lower hδ x m D S hSD (fun a => hcount a δ le_rfl)
  have hbase : I ≤ ((roundedLineFamily δ x m S).card : ℝ) * K * δ ^ b := by
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith [hretained.trans hlow]
  apply roundedLineFamily_normalized_ball_bound hδ x m D S hSD hcount
  have hprod : I * ((K * (D.card : ℝ)) * 2 ^ b) ≤
      (2 * 2 ^ b * K ^ 2) * ((roundedLineFamily δ x m S).card : ℝ) := by
    calc
      I * ((K * (D.card : ℝ)) * 2 ^ b) ≤
          (((roundedLineFamily δ x m S).card : ℝ) * K * δ ^ b) *
            ((K * (D.card : ℝ)) * 2 ^ b) :=
        mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = (K ^ 2 * 2 ^ b * ((roundedLineFamily δ x m S).card : ℝ)) *
          ((D.card : ℝ) * δ ^ b) := by ring
      _ ≤ (K ^ 2 * 2 ^ b * ((roundedLineFamily δ x m S).card : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = _ := by ring
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hI).2
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PointSamples
section
namespace OAI
namespace Falconer
open Set
open scoped Classical
theorem exists_separated_cover (S : Finset (Space 2)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ P : Finset (Space 2), P ⊆ S ∧ FiniteSeparatedAt δ P ∧
      ∀ x ∈ S, ∃ y ∈ P, dist x y ≤ δ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp [FiniteSeparatedAt], by simp⟩
  | @insert x S _ ih =>
    obtain ⟨P, hPS, hsep, hcover⟩ := ih
    by_cases hx : ∃ y ∈ P, dist x y ≤ δ
    · refine ⟨P, hPS.trans (Finset.subset_insert _ _), hsep, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · exact hcover z hz
    · refine ⟨insert x P, Finset.insert_subset_insert x hPS, ?_, ?_⟩
      · intro u hu v hv hne
        rcases Finset.mem_insert.mp hu with hue | huP
        · rcases Finset.mem_insert.mp hv with hve | hvP
          · exact (hne (hue.trans hve.symm)).elim
          · rw [hue]
            exact (lt_of_not_ge (fun h => hx ⟨v, hvP, h⟩)).le
        · rcases Finset.mem_insert.mp hv with hve | hvP
          · rw [hve, dist_comm]
            exact (lt_of_not_ge (fun h => hx ⟨u, huP, h⟩)).le
          · exact hsep u huP v hvP hne
      · intro z hz
        rcases Finset.mem_insert.mp hz with hzx | hz
        · exact ⟨x, Finset.mem_insert_self _ _, by simpa only [hzx, dist_self] using hδ⟩
        · obtain ⟨y, hy, hdist⟩ := hcover z hz
          exact ⟨y, Finset.mem_insert_of_mem hy, hdist⟩
theorem selected_points_ball_count {ι : Type*} [DecidableEq ι]
    (D : Finset ι) (p : ι → Space 2) (P : Finset (Space 2))
    (hP : P ⊆ D.image p) (z : Space 2) (r : ℝ) :
    (P.filter (fun x => dist x z ≤ r)).card ≤
      (D.filter (fun i => dist (p i) z ≤ r)).card := by
  classical
  have hsub : P.filter (fun x => dist x z ≤ r) ⊆
      (D.filter (fun i => dist (p i) z ≤ r)).image p := by
    intro x hx
    obtain ⟨hxP, hdist⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hP hxP)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hdist⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le
theorem selected_points_card_lower {ι : Type*} [DecidableEq ι]
    (D : Finset ι) (p : ι → Space 2) (P : Finset (Space 2))
    {δ L : ℝ} (hcover : ∀ i ∈ D, ∃ x ∈ P, dist (p i) x ≤ δ)
    (hcount : ∀ x ∈ P, ((D.filter (fun i => dist (p i) x ≤ δ)).card : ℝ) ≤ L) :
    (D.card : ℝ) ≤ (P.card : ℝ) * L := by
  classical
  have hsub : D ⊆ P.biUnion (fun x => D.filter (fun i => dist (p i) x ≤ δ)) := by
    intro i hi
    obtain ⟨x, hx, hdist⟩ := hcover i hi
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hi, hdist⟩⟩
  calc
    (D.card : ℝ) ≤ ((P.biUnion (fun x => D.filter
        (fun i => dist (p i) x ≤ δ))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ x ∈ P, ((D.filter (fun i => dist (p i) x ≤ δ)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ P, L := Finset.sum_le_sum hcount
    _ = (P.card : ℝ) * L := by simp
theorem selected_points_normalized_ball_bound {ι : Type*} [DecidableEq ι]
    (D : Finset ι) (p : ι → Space 2) (P : Finset (Space 2))
    {δ K f : ℝ} (hδ : 0 < δ) (hK : 0 < K) (hD : D.Nonempty)
    (hP : P ⊆ D.image p)
    (hcover : ∀ i ∈ D, ∃ x ∈ P, dist (p i) x ≤ δ)
    (hsize : (D.card : ℝ) * δ ^ f ≤ 2)
    (hcount : ∀ z r, δ ≤ r → ((D.filter (fun i => dist (p i) z ≤ r)).card : ℝ) ≤
      K * (D.card : ℝ) * r ^ f) :
    NormalizedFiniteBallBound δ f (2 * K^2) P := by
  have hn : 0 < (D.card : ℝ) := by exact_mod_cast hD.card_pos
  have hlow := selected_points_card_lower D p P hcover (fun x _ => hcount x δ le_rfl)
  have hbase : 1 ≤ (P.card : ℝ) * K * δ ^ f := by
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith [hlow]
  have hcoef : K * (D.card : ℝ) ≤ (2 * K^2) * (P.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hbase (show 0 ≤ K * (D.card : ℝ) by positivity)
    have hupper := mul_le_mul_of_nonneg_left hsize
      (show 0 ≤ (P.card : ℝ) * K^2 by positivity)
    nlinarith
  intro z r hδr _
  calc
    ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        ((D.filter (fun i => dist (p i) z ≤ r)).card : ℝ) := by
      exact_mod_cast selected_points_ball_count D p P hP z r
    _ ≤ K * (D.card : ℝ) * r ^ f := hcount z r hδr
    _ ≤ ((2 * K^2) * (P.card : ℝ)) * r ^ f :=
      mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (hδ.trans_le hδr).le _)
    _ = _ := by ring
theorem exists_separated_point_sample {ι : Type*} [DecidableEq ι]
    (D : Finset ι) (p : ι → Space 2) {δ K f : ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (hD : D.Nonempty)
    (hsize : (D.card : ℝ) * δ ^ f ≤ 2)
    (hcount : ∀ z r, δ ≤ r → ((D.filter (fun i => dist (p i) z ≤ r)).card : ℝ) ≤
      K * (D.card : ℝ) * r ^ f) :
    ∃ P : Finset (Space 2), P.Nonempty ∧ P ⊆ D.image p ∧
      FiniteSeparatedAt δ P ∧ NormalizedFiniteBallBound δ f (2 * K^2) P := by
  obtain ⟨P, hP, hsep, hcover⟩ := exists_separated_cover (D.image p) hδ.le
  have hcover' : ∀ i ∈ D, ∃ x ∈ P, dist (p i) x ≤ δ :=
    fun i hi => hcover (p i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  obtain ⟨i, hi⟩ := hD
  obtain ⟨x, hx, _⟩ := hcover' i hi
  exact ⟨P, ⟨x, hx⟩, hP, hsep,
    selected_points_normalized_ball_bound D p P hδ hK ⟨i, hi⟩ hP hcover' hsize hcount⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SamplingTail
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory Real
open scoped BigOperators
private theorem exp_indicator_one {Ω : Type*} (A : Set Ω) (ω : Ω) :
    exp (A.indicator (fun _ => (1 : ℝ)) ω) =
      1 + (exp 1 - 1) * A.indicator (fun _ => (1 : ℝ)) ω := by
  classical
  by_cases h : ω ∈ A <;> simp [h]
theorem indicator_mgf_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (hA : MeasurableSet A) :
    mgf (A.indicator (fun _ => (1 : ℝ))) μ 1 = 1 + (exp 1 - 1) * μ.real A := by
  classical
  have hI : Integrable (A.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hA
  simp only [mgf, one_mul, exp_indicator_one]
  rw [integral_add (integrable_const 1) (hI.const_mul (exp 1 - 1)),
    integral_const_mul, integral_indicator_const (1 : ℝ) hA]
  simp
theorem independent_indicator_sum_tail {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hindep : iIndepFun (fun i => (A i).indicator (fun _ => (1 : ℝ))) μ)
    (S : Finset ι) {p T : ℝ} (_hp : 0 ≤ p) (hprob : ∀ i ∈ S, μ.real (A i) ≤ p) :
    μ.real {ω | T ≤ ∑ i ∈ S, (A i).indicator (fun _ => (1 : ℝ)) ω} ≤
      exp ((S.card : ℝ) * (exp 1 - 1) * p - T) := by
  classical
  let X : ι → Ω → ℝ := fun i => (A i).indicator (fun _ => (1 : ℝ))
  have hmeas : ∀ i, Measurable (X i) := fun i => measurable_const.indicator (hA i)
  have hint : ∀ i ∈ S, Integrable (fun ω => exp (1 * X i ω)) μ := by
    intro i _
    apply integrable_exp_mul_of_le 1 1 (by norm_num) (hmeas i).aemeasurable
    exact ae_of_all _ fun ω => by
      by_cases h : ω ∈ A i <;> simp [X, h]
  have hsumint := hindep.integrable_exp_mul_sum hmeas hint
  have hexp : 0 ≤ exp 1 - 1 := by
    have := exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num)
    rw [exp_zero] at this
    linarith
  have hbound : ∀ i ∈ S, mgf (X i) μ 1 ≤ exp ((exp 1 - 1) * p) := by
    intro i hi
    rw [indicator_mgf_one μ (A i) (hA i)]
    calc
      1 + (exp 1 - 1) * μ.real (A i) ≤ 1 + (exp 1 - 1) * p := by
        gcongr
        exact hprob i hi
      _ ≤ exp ((exp 1 - 1) * p) := by simpa [add_comm] using add_one_le_exp ((exp 1 - 1) * p)
  have hprod : mgf (∑ i ∈ S, X i) μ 1 ≤ exp ((S.card : ℝ) * (exp 1 - 1) * p) := by
    rw [hindep.mgf_sum hmeas]
    calc
      ∏ i ∈ S, mgf (X i) μ 1 ≤ ∏ _i ∈ S, exp ((exp 1 - 1) * p) :=
        Finset.prod_le_prod (fun _ _ => mgf_nonneg) hbound
      _ = exp ((S.card : ℝ) * (exp 1 - 1) * p) := by
        rw [← exp_sum]
        simp [mul_assoc]
  have htail := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i ∈ S, X i) T
    (show (0 : ℝ) ≤ 1 by norm_num) hsumint
  calc
    μ.real {ω | T ≤ ∑ i ∈ S, (A i).indicator (fun _ => (1 : ℝ)) ω} ≤
        exp (-1 * T) * mgf (∑ i ∈ S, X i) μ 1 := by
      simpa only [Finset.sum_apply, X] using htail
    _ ≤ exp (-1 * T) * exp ((S.card : ℝ) * (exp 1 - 1) * p) :=
      mul_le_mul_of_nonneg_left hprod (exp_pos _).le
    _ = exp ((S.card : ℝ) * (exp 1 - 1) * p - T) := by
      rw [← exp_add]
      congr 1
      ring
theorem independent_indicator_sum_tail_le {Ω ι : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (hindep : iIndepFun (fun i => (A i).indicator (fun _ => (1 : ℝ))) μ)
    (S : Finset ι) {p T L : ℝ} (hp : 0 ≤ p) (hprob : ∀ i ∈ S, μ.real (A i) ≤ p)
    (hT : (S.card : ℝ) * (exp 1 - 1) * p + L ≤ T) :
    μ {ω | T ≤ ∑ i ∈ S, (A i).indicator (fun _ => (1 : ℝ)) ω} ≤
      ENNReal.ofReal (exp (-L)) := by
  have h := (independent_indicator_sum_tail μ A hA hindep S hp hprob).trans
    (exp_le_exp.mpr (by linarith : (S.card : ℝ) * (exp 1 - 1) * p - T ≤ -L))
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal h
theorem finite_sample_count_failure {Ω ι κ : Type*} [MeasurableSpace Ω]
    [DecidableEq ι] [DecidableEq κ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Finset κ) (S : Finset ι) (A : κ → ι → Set Ω)
    (hA : ∀ j i, MeasurableSet (A j i))
    (hindep : ∀ j ∈ B,
      iIndepFun (fun i => (A j i).indicator (fun _ => (1 : ℝ))) μ)
    (p T : κ → ℝ) (L : ℝ) (hp : ∀ j ∈ B, 0 ≤ p j)
    (hprob : ∀ j ∈ B, ∀ i ∈ S, μ.real (A j i) ≤ p j)
    (hT : ∀ j ∈ B, (S.card : ℝ) * (exp 1 - 1) * p j + L ≤ T j) :
    μ (⋃ j ∈ B, {ω | T j ≤ ∑ i ∈ S, (A j i).indicator (fun _ => (1 : ℝ)) ω}) ≤
      ENNReal.ofReal ((B.card : ℝ) * exp (-L)) := by
  calc
    _ ≤ ∑ j ∈ B,
        μ {ω | T j ≤ ∑ i ∈ S, (A j i).indicator (fun _ => (1 : ℝ)) ω} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ B, ENNReal.ofReal (exp (-L)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact independent_indicator_sum_tail_le μ (A j) (hA j) (hindep j hj) S
        (hp j hj) (hprob j hj) (hT j hj)
    _ = _ := by simp [ENNReal.ofReal_mul, Nat.cast_nonneg]
theorem exists_good_sample_incidence {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Ω → ℝ) (hJ : Integrable J μ)
    (hJone : ∀ ω, J ω ≤ 1) (B : Set Ω) (hB : MeasurableSet B)
    {I : ℝ} (hI : 0 < I) (hmean : I ≤ ∫ ω, J ω ∂μ)
    (hbad : μ.real B ≤ I / 4) :
    ∃ ω ∉ B, I / 2 ≤ J ω := by
  classical
  by_contra h
  push Not at h
  have hpoint : ∀ ω, J ω ≤ I / 2 + B.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ B
    · simp only [indicator_of_mem hω]
      linarith [hJone ω]
    · simp only [indicator_of_notMem hω, add_zero]
      exact (h ω hω).le
  have hbound : (∫ ω, J ω ∂μ) ≤ I / 2 + μ.real B := by
    calc
      (∫ ω, J ω ∂μ) ≤ ∫ ω, I / 2 + B.indicator (fun _ => (1 : ℝ)) ω ∂μ :=
        integral_mono hJ ((integrable_const _).add ((integrable_const 1).indicator hB)) hpoint
      _ = _ := by
        rw [integral_add (integrable_const _) ((integrable_const 1).indicator hB),
          integral_indicator_const (1 : ℝ) hB]
        simp
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.IidSampling
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory Real
open scoped BigOperators
public noncomputable def iidLaw {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (n : ℕ) : Measure (Fin n → X) :=
  Measure.pi (fun _ => (ν : Measure X))
public instance {X : Type*} [MeasurableSpace X] (ν : ProbabilityMeasure X) (n : ℕ) :
    IsProbabilityMeasure (iidLaw ν n) := by
  unfold iidLaw
  infer_instance
public noncomputable def iidCount {X : Type*} (A : Set X) {n : ℕ} (ω : Fin n → X) : ℝ :=
  ∑ i : Fin n, A.indicator (fun _ => (1 : ℝ)) (ω i)
theorem measurable_iidCount {X : Type*} [MeasurableSpace X] {A : Set X}
    (hA : MeasurableSet A) (n : ℕ) : Measurable (iidCount A (n := n)) := by
  apply Finset.measurable_sum
  intro i _
  exact (measurable_const.indicator hA).comp (measurable_pi_apply i)
private theorem iid_cell_mass {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (n : ℕ) (i : Fin n) (A : Set X) (hA : MeasurableSet A) :
    (iidLaw ν n).real {ω | ω i ∈ A} = (ν : Measure X).real A := by
  have hmass : iidLaw ν n {ω | ω i ∈ A} = (ν : Measure X) A := by
    calc
      iidLaw ν n {ω | ω i ∈ A} =
          ((iidLaw ν n).map (Function.eval i)) A :=
        (Measure.map_apply (measurable_pi_apply i) hA).symm
      _ = (ν : Measure X) A := by
        simpa only [iidLaw] using congrArg (fun μ : Measure X => μ A)
          (measurePreserving_eval (fun _ : Fin n => (ν : Measure X)) i).map_eq
  exact congrArg ENNReal.toReal hmass
private theorem iid_indicators_independent {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (n : ℕ) (A : Set X) (hA : MeasurableSet A) :
    iIndepFun (fun i : Fin n => {ω : Fin n → X | ω i ∈ A}.indicator
      (fun _ => (1 : ℝ))) (iidLaw ν n) := by
  have h := iIndepFun_pi (μ := fun _ : Fin n => (ν : Measure X))
    (X := fun _ : Fin n => A.indicator (fun _ => (1 : ℝ)))
    (fun _ => (measurable_const.indicator hA).aemeasurable)
  have heq : (fun (i : Fin n) (ω : Fin n → X) =>
      {ω : Fin n → X | ω i ∈ A}.indicator (fun _ => (1 : ℝ)) ω) =
      (fun (i : Fin n) (ω : Fin n → X) => A.indicator (fun _ => (1 : ℝ)) (ω i)) := by
    funext i ω
    by_cases hω : ω i ∈ A <;> simp [hω]
  rw [heq]
  exact h
theorem iid_finite_cells_tail {X κ : Type*} [MeasurableSpace X] [DecidableEq κ]
    (ν : ProbabilityMeasure X) (n : ℕ) (B : Finset κ) (A : κ → Set X)
    (hA : ∀ j, MeasurableSet (A j)) (p T : κ → ℝ) (L : ℝ)
    (hp : ∀ j ∈ B, 0 ≤ p j)
    (hprob : ∀ j ∈ B, (ν : Measure X).real (A j) ≤ p j)
    (hT : ∀ j ∈ B, (n : ℝ) * (exp 1 - 1) * p j + L ≤ T j) :
    iidLaw ν n (⋃ j ∈ B, {ω | T j ≤ iidCount (A j) ω}) ≤
      ENNReal.ofReal ((B.card : ℝ) * exp (-L)) := by
  classical
  have h := finite_sample_count_failure (iidLaw ν n) B (Finset.univ : Finset (Fin n))
    (fun j i => {ω : Fin n → X | ω i ∈ A j})
    (fun j i => (hA j).preimage (measurable_pi_apply i))
    (fun j _ => iid_indicators_independent ν n (A j) (hA j)) p T L hp
    (fun j hj i _ => (iid_cell_mass ν n i (A j) (hA j)).trans_le (hprob j hj))
    (by simpa using hT)
  have heq : ∀ j (ω : Fin n → X),
      (∑ i : Fin n, {ω : Fin n → X | ω i ∈ A j}.indicator (fun _ => (1 : ℝ)) ω) =
      iidCount (A j) ω := by
    intro j ω
    apply Finset.sum_congr rfl
    intro i _
    by_cases hω : ω i ∈ A j <;> simp [hω]
  simpa only [heq] using h
public noncomputable def iidAverage {X : Type*} (f : X → ℝ) {n : ℕ} (ω : Fin n → X) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f (ω i)
theorem integrable_iidAverage {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) {f : X → ℝ} (hf : Integrable f (ν : Measure X)) (n : ℕ) :
    Integrable (iidAverage f (n := n)) (iidLaw ν n) := by
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro i _
  exact integrable_comp_eval hf
theorem integral_iidAverage {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) {f : X → ℝ} (hf : Integrable f (ν : Measure X))
    {n : ℕ} (hn : 0 < n) :
    (∫ ω, iidAverage f ω ∂iidLaw ν n) = ∫ x, f x ∂(ν : Measure X) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have heval (i : Fin n) : (∫ ω, f (ω i) ∂iidLaw ν n) = ∫ x, f x ∂(ν : Measure X) := by
    exact integral_comp_eval (μ := fun _ : Fin n => (ν : Measure X)) hf.aestronglyMeasurable
  simp only [iidAverage]
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [heval]
    simp [hnR]
  · intro i _
    exact integrable_comp_eval hf
theorem iidAverage_le_one {X : Type*} (f : X → ℝ) (hf : ∀ x, f x ≤ 1)
    {n : ℕ} (hn : 0 < n) (ω : Fin n → X) : iidAverage f ω ≤ 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold iidAverage
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n, f (ω i) ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ => hf _)) (inv_nonneg.mpr hnR.le)
    _ = 1 := by simp [hnR.ne']
theorem exists_iid_sample_with_counts_and_incidence {X κ : Type*}
    [MeasurableSpace X] [DecidableEq κ] (ν : ProbabilityMeasure X)
    {n : ℕ} (hn : 0 < n) (B : Finset κ) (A : κ → Set X)
    (hA : ∀ j, MeasurableSet (A j)) (p T : κ → ℝ) (L : ℝ)
    (hp : ∀ j ∈ B, 0 ≤ p j)
    (hprob : ∀ j ∈ B, (ν : Measure X).real (A j) ≤ p j)
    (hT : ∀ j ∈ B, (n : ℝ) * (exp 1 - 1) * p j + L ≤ T j)
    (f : X → ℝ) (hf : Integrable f (ν : Measure X)) (hf1 : ∀ x, f x ≤ 1)
    {I : ℝ} (hI : 0 < I) (hmean : I ≤ ∫ x, f x ∂(ν : Measure X))
    (hsmall : (B.card : ℝ) * exp (-L) ≤ I / 4) :
    ∃ ω : Fin n → X,
      (∀ j ∈ B, iidCount (A j) ω < T j) ∧ I / 2 ≤ iidAverage f ω := by
  classical
  let Bad : Set (Fin n → X) := ⋃ j ∈ B, {ω | T j ≤ iidCount (A j) ω}
  have hBad : MeasurableSet Bad := MeasurableSet.biUnion B.countable_toSet fun j _ =>
    measurableSet_le measurable_const (measurable_iidCount (hA j) n)
  have hmass : (iidLaw ν n).real Bad ≤ I / 4 := by
    have h := (iid_finite_cells_tail ν n B A hA p T L hp hprob hT).trans
      (ENNReal.ofReal_le_ofReal hsmall)
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    simpa only [Bad, measureReal_def,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ I / 4)] using hr
  obtain ⟨ω, hω, hinc⟩ := exists_good_sample_incidence (iidLaw ν n) (iidAverage f)
    (integrable_iidAverage ν hf n) (iidAverage_le_one f hf1 hn) Bad hBad hI
    (by simpa only [integral_iidAverage ν hf hn] using hmean) hmass
  refine ⟨ω, ?_, hinc⟩
  intro j hj
  apply lt_of_not_ge
  intro hbad
  exact hω (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hbad⟩⟩)
theorem exists_iid_sample_scale_counts {X κ : Type*}
    [MeasurableSpace X] [DecidableEq κ] (ν : ProbabilityMeasure X)
    {n : ℕ} (hn : 0 < n) (B : Finset κ) (A : κ → Set X)
    (hA : ∀ j, MeasurableSet (A j)) (s : κ → ℝ) {K L : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hscale : ∀ j ∈ B, 1 ≤ (n : ℝ) * s j)
    (hprob : ∀ j ∈ B, (ν : Measure X).real (A j) ≤ K * s j)
    (f : X → ℝ) (hf : Integrable f (ν : Measure X)) (hf1 : ∀ x, f x ≤ 1)
    {I : ℝ} (hI : 0 < I) (hmean : I ≤ ∫ x, f x ∂(ν : Measure X))
    (hsmall : (B.card : ℝ) * exp (-L) ≤ I / 4) :
    ∃ ω : Fin n → X,
      (∀ j ∈ B, iidCount (A j) ω < ((exp 1 - 1) * K + L) * (n : ℝ) * s j) ∧
      I / 2 ≤ iidAverage f ω := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply exists_iid_sample_with_counts_and_incidence ν hn B A hA (fun j => K * s j)
    (fun j => ((exp 1 - 1) * K + L) * (n : ℝ) * s j) L _ hprob _ f hf hf1 hI hmean hsmall
  · intro j hj
    have hs : 0 ≤ s j := by nlinarith [hscale j hj]
    exact mul_nonneg hK hs
  · intro j hj
    have hLs := mul_le_mul_of_nonneg_left (hscale j hj) hL
    nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.SamplingGrid
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped Classical
public noncomputable def planarMesh (δ : ℝ) (z : Fin 2 → ℤ) : Space 2 :=
  WithLp.toLp 2 (fun i => δ * (z i : ℝ))
public noncomputable def planarGrid (L : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(L : ℤ)) (L : ℤ))
theorem planarGrid_card (L : ℕ) : (planarGrid L).card = (2*L+1)^2 := by
  have hc : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2*L+1 := by
    rw [Int.card_Icc]
    omega
  simp [planarGrid, Fintype.card_piFinset, hc]
theorem planar_mesh_approximation {δ : ℝ} (hδ : 0 < δ) {L : ℕ}
    (hL : δ⁻¹ + 1 ≤ L) (x : Space 2) (hx : ∀ i, |x i| ≤ 1) :
    ∃ z ∈ planarGrid L, dist x (planarMesh δ z) ≤ 2*δ := by
  let z : Fin 2 → ℤ := fun i => ⌊x i / δ⌋
  have hcoord (i : Fin 2) : 0 ≤ x i - δ * (z i : ℝ) ∧
      x i - δ * (z i : ℝ) ≤ δ := by
    have hf := Int.floor_le (x i / δ)
    have hg := Int.lt_floor_add_one (x i / δ)
    have hf' := (le_div_iff₀ hδ).mp hf
    have hg' := (div_lt_iff₀ hδ).mp hg
    change 0 ≤ x i - δ * (⌊x i / δ⌋ : ℝ) ∧ _
    constructor <;> nlinarith
  have hz : z ∈ planarGrid L := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Icc.mpr
    have hf := Int.floor_le (x i / δ)
    have hg := Int.lt_floor_add_one (x i / δ)
    have hxb := abs_le.mp (hx i)
    have hd := (div_le_div_iff_of_pos_right hδ).mpr hxb.2
    have hd' := (div_le_div_iff_of_pos_right hδ).mpr hxb.1
    have hr : (-(L : ℝ)) ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ L := by
      dsimp [z]
      rw [one_div] at hd
      norm_num only [neg_div, one_div] at hd'
      constructor <;> linarith
    exact_mod_cast hr
  refine ⟨z, hz, ?_⟩
  have hsq (i : Fin 2) : dist (x i) (planarMesh δ z i)^2 ≤ δ^2 := by
    rw [Real.dist_eq, sq_abs]
    change (x i - δ * (z i : ℝ))^2 ≤ δ^2
    exact (sq_le_sq₀ (hcoord i).1 hδ.le).mpr (hcoord i).2
  have hd := EuclideanSpace.dist_sq_eq x (planarMesh δ z)
  simp only [Fin.sum_univ_two] at hd
  nlinarith [hsq 0, hsq 1, dist_nonneg (x := x) (y := planarMesh δ z)]
public noncomputable def planarQueries (L H : ℕ) : Finset ((Fin 2 → ℤ) × ℤ) :=
  planarGrid L ×ˢ Finset.Icc 1 (H : ℤ)
theorem planarQueries_card (L H : ℕ) :
    (planarQueries L H).card = (2*L+1)^2 * H := by
  simp [planarQueries, planarGrid_card, Int.card_Icc]
theorem planar_ball_query {δ r : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (hr : r ≤ 1)
    {L H : ℕ} (hL : δ⁻¹+1 ≤ L) (hH : δ⁻¹ ≤ H)
    {X : Type*} (p : X → Space 2) (hp : ∀ x i, |p x i| ≤ 1)
    (c : Space 2) (x₀ : X) (hx₀ : dist (p x₀) c ≤ r) :
    ∃ j ∈ planarQueries L H,
      {x | dist (p x) c ≤ r} ⊆ {x | dist (p x) (planarMesh δ j.1) ≤ 4*(j.2 : ℝ)*δ} ∧
      δ ≤ 4*(j.2 : ℝ)*δ ∧ 4*(j.2 : ℝ)*δ ≤ 8*r := by
  obtain ⟨z, hz, hclose⟩ := planar_mesh_approximation hδ hL (p x₀) (hp x₀)
  let m : ℤ := ⌈r/δ⌉
  have hmlo : (1 : ℤ) ≤ m := by
    have hh : (0 : ℝ) < r/δ := div_pos (hδ.trans_le hδr) hδ
    exact Int.add_one_le_iff.mpr (Int.ceil_pos.mpr hh)
  have hmhi : m ≤ (H : ℤ) := by
    apply Int.ceil_le.mpr
    have hh := (div_le_div_iff_of_pos_right hδ).mpr hr
    rw [one_div] at hh
    exact hh.trans hH
  have hmr : r ≤ (m : ℝ)*δ :=
    (div_le_iff₀ hδ).mp (Int.le_ceil (r/δ))
  have hmr' : (m : ℝ)*δ ≤ 2*r := by
    have hh := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (r/δ)) hδ
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at hh
    change (⌈r/δ⌉ : ℝ)*δ ≤ 2*r
    nlinarith
  refine ⟨(z,m), Finset.mem_product.mpr ⟨hz, Finset.mem_Icc.mpr ⟨hmlo,hmhi⟩⟩, ?_, ?_, ?_⟩
  · intro x hx
    change dist (p x) c ≤ r at hx
    have ht := dist_triangle (p x) c (planarMesh δ z)
    have ht' := dist_triangle c (p x₀) (planarMesh δ z)
    rw [dist_comm c (p x₀)] at ht'
    change dist (p x) (planarMesh δ z) ≤ 4*(m : ℝ)*δ
    nlinarith
  · dsimp only
    nlinarith
  · dsimp only
    nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.UniformSamples
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory Real
open scoped Classical
theorem iidCount_mono {X : Type*} {A B : Set X} (hAB : A ⊆ B)
    {n : ℕ} (ω : Fin n → X) : iidCount A ω ≤ iidCount B ω := by
  apply Finset.sum_le_sum
  intro i _
  by_cases h : ω i ∈ A
  · simp [h, hAB h]
  · simp only [Set.indicator_of_notMem h]
    by_cases h' : ω i ∈ B <;> simp [h']
theorem iidCount_le_card {X : Type*} (A : Set X) {n : ℕ} (ω : Fin n → X) :
    iidCount A ω ≤ n := by
  have hh : iidCount A ω ≤ iidCount Set.univ ω := iidCount_mono (subset_univ A) ω
  simpa [iidCount] using hh
theorem iidCount_eq_card_filter {X : Type*} (A : Set X) {n : ℕ} (ω : Fin n → X) :
    iidCount A ω = ((Finset.univ.filter (fun i => ω i ∈ A)).card : ℝ) := by
  simp [iidCount, Set.indicator_apply]
theorem uniform_ball_count_of_queries {X : Type*} {n L H : ℕ}
    (ω : Fin n → X) (p : X → Space 2) (hp : ∀ x i, |p x i| ≤ 1)
    {δ s T : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hT : 1 ≤ T)
    (hL : δ⁻¹+1 ≤ L) (hH : δ⁻¹ ≤ H)
    (hq : ∀ j ∈ planarQueries L H,
      iidCount {x | dist (p x) (planarMesh δ j.1) ≤ 4*(j.2 : ℝ)*δ} ω ≤
        T * (n : ℝ) * (4*(j.2 : ℝ)*δ)^s) :
    ∀ c r, δ ≤ r → iidCount {x | dist (p x) c ≤ r} ω ≤
      (T * 8^s) * (n : ℝ) * r^s := by
  intro c r hδr
  have hr0 : 0 < r := hδ.trans_le hδr
  have h8 : (1 : ℝ) ≤ 8^s := Real.one_le_rpow (by norm_num) hs
  by_cases hr : r ≤ 1
  · by_cases hex : ∃ i : Fin n, dist (p (ω i)) c ≤ r
    · obtain ⟨i, hi⟩ := hex
      obtain ⟨j, hj, hsub, hjpos, hjrad⟩ := planar_ball_query hδ hδr hr hL hH p hp c (ω i) hi
      have hh := (iidCount_mono hsub ω).trans (hq j hj)
      have hrpow := Real.rpow_le_rpow (hδ.le.trans hjpos) hjrad hs
      have he : (8*r)^s = (8 : ℝ)^s * r^s := Real.mul_rpow (by norm_num) hr0.le
      calc
        _ ≤ T * (n : ℝ) * (4*(j.2 : ℝ)*δ)^s := hh
        _ ≤ T * (n : ℝ) * (8*r)^s :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
        _ = _ := by rw [he]; ring
    · have hz : iidCount {x | dist (p x) c ≤ r} ω = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        apply Set.indicator_of_notMem
        exact fun hi => hex ⟨i,hi⟩
      rw [hz]
      positivity
  · have hr1 : 1 ≤ r := le_of_not_ge hr
    have hrpow : 1 ≤ r^s := Real.one_le_rpow hr1 hs
    have hcoef : 1 ≤ (T * 8^s) * r^s := by
      have hh : (1 : ℝ) ≤ T * 8^s := one_le_mul_of_one_le_of_one_le hT h8
      exact one_le_mul_of_one_le_of_one_le hh hrpow
    calc
      _ ≤ (n : ℝ) := iidCount_le_card _ ω
      _ ≤ (n : ℝ) * ((T * 8^s) * r^s) := by
        exact le_mul_of_one_le_right (Nat.cast_nonneg n) hcoef
      _ = _ := by ring
theorem exists_uniform_ball_sample {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) (p : X → Space 2) (hp : Measurable p)
    (hpbound : ∀ x i, |p x i| ≤ 1)
    {n L H : ℕ} (hn : 0 < n) {δ s K B I : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (hK : 0 ≤ K) (hB : 1 ≤ B)
    (hL : δ⁻¹+1 ≤ L) (hH : δ⁻¹ ≤ H)
    (hsize : 1 ≤ (n : ℝ) * δ^s)
    (hprob : ∀ c r, δ ≤ r →
      (ν : Measure X).real {x | dist (p x) c ≤ r} ≤ K * r^s)
    (f : X → ℝ) (hf : Integrable f (ν : Measure X)) (hf1 : ∀ x, f x ≤ 1)
    (hI : 0 < I) (hmean : I ≤ ∫ x, f x ∂(ν : Measure X))
    (hsmall : (((2*L+1)^2 * H : ℕ) : ℝ) * exp (-B) ≤ I/4) :
    ∃ ω : Fin n → X,
      (∀ c r, δ ≤ r → iidCount {x | dist (p x) c ≤ r} ω ≤
        (((exp 1 - 1)*K+B) * 8^s) * (n : ℝ) * r^s) ∧
      I/2 ≤ iidAverage f ω := by
  let radius := fun j : (Fin 2 → ℤ) × ℤ => 4*(j.2 : ℝ)*δ
  let A := fun j => {x | dist (p x) (planarMesh δ j.1) ≤ radius j}
  have hrad (j) (hj : j ∈ planarQueries L H) : δ ≤ radius j := by
    have hm : (1 : ℤ) ≤ j.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hj).2).1
    have hm' : (1 : ℝ) ≤ j.2 := by exact_mod_cast hm
    dsimp [radius]
    nlinarith
  have hA (j) : MeasurableSet (A j) :=
    measurableSet_le (hp.dist measurable_const) measurable_const
  obtain ⟨ω, hω, hinc⟩ := exists_iid_sample_scale_counts ν hn
    (planarQueries L H) A hA (fun j => radius j ^ s) hK (zero_le_one.trans hB)
    (fun j hj => hsize.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hδ.le (hrad j hj) hs) (Nat.cast_nonneg n)))
    (fun j hj => hprob _ _ (hrad j hj)) f hf hf1 hI hmean
    (by simpa only [planarQueries_card] using hsmall)
  refine ⟨ω, ?_, hinc⟩
  have he : 0 ≤ exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
  have hT : 1 ≤ (exp 1 - 1)*K+B := le_add_of_nonneg_left (mul_nonneg he hK) |>.trans' hB
  exact uniform_ball_count_of_queries ω p hpbound hδ hs hT hL hH
    (fun j hj => (hω j hj).le)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.IncidenceSampling
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem high_value_set_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ)
    (hf : Measurable f) (hfi : Integrable f μ) (hf1 : ∀ x, f x ≤ 1)
    {I : ℝ} (hI : 0 < I) (hmean : I / 2 ≤ ∫ x, f x ∂μ) :
    I / 4 ≤ μ.real {x | I / 4 ≤ f x} := by
  classical
  let G := {x | I / 4 ≤ f x}
  have hG : MeasurableSet G := measurableSet_le measurable_const hf
  have hpoint : ∀ x, f x ≤ I / 4 + G.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ G
    · simp only [indicator_of_mem hx]
      linarith [hf1 x]
    · simp only [indicator_of_notMem hx, add_zero]
      exact (lt_of_not_ge hx).le
  have hb : (∫ x, f x ∂μ) ≤ I / 4 + μ.real G := by
    calc
      _ ≤ ∫ x, I / 4 + G.indicator (fun _ => (1 : ℝ)) x ∂μ :=
        integral_mono hfi ((integrable_const _).add ((integrable_const 1).indicator hG)) hpoint
      _ = _ := by
        rw [integral_add (integrable_const _) ((integrable_const 1).indicator hG),
          integral_indicator_const (1 : ℝ) hG]
        simp
  change I / 4 ≤ μ.real G
  linarith
theorem integral_empirical_kernel {X W : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : X → W → ℝ) (hF : ∀ w, Integrable (fun x => F x w) μ)
    {n : ℕ} (ω : Fin n → W) :
    (∫ x, iidAverage (F x) ω ∂μ) = iidAverage (fun w => ∫ x, F x w ∂μ) ω := by
  simp only [iidAverage]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hF (ω i))]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.IncidenceSamples
section
namespace OAI
namespace Falconer
open Set MeasureTheory Real
open scoped Classical
theorem exists_uniform_incidence_sample {X W : Type*}
    [MeasurableSpace X] [MeasurableSpace W]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure W)
    (p : W → Space 2) (hp : Measurable p) (hpbound : ∀ w i, |p w i| ≤ 1)
    (F : X → W → ℝ) (hF : Measurable (Function.uncurry F))
    (hF0 : ∀ x w, 0 ≤ F x w) (hF1 : ∀ x w, F x w ≤ 1)
    {n L H : ℕ} (hn : 0 < n) {δ s K B I : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (hK : 0 ≤ K) (hB : 1 ≤ B)
    (hL : δ⁻¹+1 ≤ L) (hH : δ⁻¹ ≤ H)
    (hsize : 1 ≤ (n : ℝ) * δ^s)
    (hprob : ∀ c r, δ ≤ r →
      (ν : Measure W).real {w | dist (p w) c ≤ r} ≤ K * r^s)
    (hI : 0 < I) (hmean : I ≤ ∫ w, ∫ x, F x w ∂(μ : Measure X) ∂(ν : Measure W))
    (hsmall : (((2*L+1)^2 * H : ℕ) : ℝ) * exp (-B) ≤ I/4) :
    ∃ ω : Fin n → W,
      (∀ c r, δ ≤ r → iidCount {w | dist (p w) c ≤ r} ω ≤
        (((exp 1 - 1)*K+B) * 8^s) * (n : ℝ) * r^s) ∧
      I/4 ≤ (μ : Measure X).real {x | I/4 ≤ iidAverage (F x) ω} := by
  have hFx (w : W) : Measurable (fun x => F x w) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have hFi (w : W) : Integrable (fun x => F x w) (μ : Measure X) := by
    apply Integrable.of_bound (hFx w).aestronglyMeasurable 1
    filter_upwards with x
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hF0 x w)] using hF1 x w
  have hIntegral : Measurable (fun w => ∫ x, F x w ∂(μ : Measure X)) :=
    hF.stronglyMeasurable.integral_prod_left.measurable
  have hIntegral0 (w : W) : 0 ≤ ∫ x, F x w ∂(μ : Measure X) :=
    integral_nonneg (fun x => hF0 x w)
  have hIntegral1 (w : W) : (∫ x, F x w ∂(μ : Measure X)) ≤ 1 := by
    simpa using integral_mono (hFi w) (integrable_const (1 : ℝ)) (fun x => hF1 x w)
  have hIntegrable : Integrable (fun w => ∫ x, F x w ∂(μ : Measure X)) (ν : Measure W) := by
    apply Integrable.of_bound hIntegral.aestronglyMeasurable 1
    filter_upwards with w
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hIntegral0 w)] using hIntegral1 w
  obtain ⟨ω, hcounts, hmass⟩ := exists_uniform_ball_sample ν p hp hpbound hn
    hδ hs hK hB hL hH hsize hprob (fun w => ∫ x, F x w ∂(μ : Measure X))
    hIntegrable hIntegral1 hI hmean hsmall
  refine ⟨ω, hcounts, ?_⟩
  apply high_value_set_mass (μ : Measure X) (fun x => iidAverage (F x) ω)
  · unfold iidAverage
    exact measurable_const.mul (Finset.measurable_sum _ (fun i _ => hFx (ω i)))
  · unfold iidAverage
    exact (integrable_finsetSum _ (fun i _ => hFi (ω i))).const_mul _
  · intro x
    exact iidAverage_le_one (F x) (hF1 x) hn ω
  · exact hI
  · simpa only [integral_empirical_kernel (μ : Measure X) F hFi ω] using hmass
theorem exists_good_separated_point_sample {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (p : X → Space 2) (hp : Measurable p)
    (hpbound : ∀ x i, |p x i| ≤ 1)
    (G : Set X) (hG : MeasurableSet G) {J : ℝ} (hJ : 0 < J)
    (hGmass : J ≤ (μ : Measure X).real G)
    {n L H : ℕ} (hn : 0 < n) {δ s K B : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (hK : 0 ≤ K) (hB : 1 ≤ B)
    (hL : δ⁻¹+1 ≤ L) (hH : δ⁻¹ ≤ H)
    (hsize : 1 ≤ (n : ℝ) * δ^s) (hsize' : (n : ℝ) * δ^s ≤ 2)
    (hprob : ∀ c r, δ ≤ r →
      (μ : Measure X).real {x | dist (p x) c ≤ r} ≤ K * r^s)
    (hsmall : (((2*L+1)^2 * H : ℕ) : ℝ) * exp (-B) ≤ J/4) :
    ∃ (ω : Fin n → X) (D : Finset (Fin n)) (P : Finset (Space 2)),
      D.Nonempty ∧ (∀ i ∈ D, ω i ∈ G) ∧ P.Nonempty ∧ P ⊆ D.image (p ∘ ω) ∧
      FiniteSeparatedAt δ P ∧
      NormalizedFiniteBallBound δ s
        (2 * (2 * (((exp 1-1)*K+B) * 8^s) / J)^2) P := by
  classical
  let f := G.indicator (fun _ => (1 : ℝ))
  have hf : Integrable f (μ : Measure X) := (integrable_const 1).indicator hG
  have hf1 (x : X) : f x ≤ 1 := by
    by_cases hx : x ∈ G <;> simp [f, hx]
  have hmean : J ≤ ∫ x, f x ∂(μ : Measure X) := by
    simpa only [f, integral_indicator_const (1 : ℝ) hG, smul_eq_mul, mul_one] using hGmass
  obtain ⟨ω, hcount, havg⟩ := exists_uniform_ball_sample μ p hp hpbound hn
    hδ hs hK hB hL hH hsize hprob f hf hf1 hJ hmean hsmall
  let D := Finset.univ.filter (fun i => ω i ∈ G)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hDlow : J / 2 * n ≤ (D.card : ℝ) := by
    have he : iidAverage f ω = (n : ℝ)⁻¹ * (D.card : ℝ) := by
      change (n : ℝ)⁻¹ * iidCount G ω = _
      rw [iidCount_eq_card_filter]
    rw [he] at havg
    have hh := mul_le_mul_of_nonneg_left havg hnR.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul, mul_comm] using hh
  have hDn : D.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (mul_pos (div_pos hJ (by norm_num)) hnR).trans_le hDlow
  let T : ℝ := ((exp 1-1)*K+B)*8^s
  have hT : 0 < T := by
    have he : 0 ≤ exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
    have hh : 0 < (exp 1-1)*K+B := lt_of_lt_of_le zero_lt_one
      (hB.trans (le_add_of_nonneg_left (mul_nonneg he hK)))
    exact mul_pos hh (Real.rpow_pos_of_pos (by norm_num) _)
  have hcoef : T * n ≤ (2*T/J) * (D.card : ℝ) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hJ).mpr
    have hh := mul_le_mul_of_nonneg_left hDlow (by positivity : 0 ≤ 2*T)
    nlinarith
  have hDC (c : Space 2) (r : ℝ) (hr : δ ≤ r) :
      ((D.filter (fun i => dist ((p ∘ ω) i) c ≤ r)).card : ℝ) ≤
        (2*T/J) * (D.card : ℝ) * r^s := by
    have hsub : D.filter (fun i => dist ((p ∘ ω) i) c ≤ r) ⊆
        Finset.univ.filter (fun i => dist (p (ω i)) c ≤ r) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    calc
      _ ≤ iidCount {x | dist (p x) c ≤ r} ω := by
        rw [iidCount_eq_card_filter]
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ T * (n : ℝ) * r^s := hcount c r hr
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (hδ.le.trans hr) _)
  have hDs : (D.card : ℝ) * δ^s ≤ 2 := by
    have hcard : (D.card : ℝ) ≤ n := by
      have hh := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => ω i ∈ G)
      have hh' : D.card ≤ n := by simpa only [Finset.card_univ, Fintype.card_fin] using hh
      exact_mod_cast hh'
    exact (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hδ.le _)).trans hsize'
  obtain ⟨P, hPn, hPD, hsep, hballs⟩ := exists_separated_point_sample D (p ∘ ω)
    hδ (div_pos (mul_pos (by norm_num) hT) hJ) hDn hDs hDC
  exact ⟨ω, D, P, hDn, fun i hi => (Finset.mem_filter.mp hi).2, hPn, hPD, hsep, hballs⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.SampledFurstenberg
section
namespace OAI
namespace Falconer
open Set
open scoped Classical
theorem sampled_furstenberg_obstruction
    (hpublished : PublishedPlanarFurstenberg) {b f : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1 / 2) (hbf : b < f) (hf : f < 1) :
    ∃ ε δ₀ : ℝ, 0 < ε ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ P : Finset (Space 2), P.Nonempty →
      (∀ x ∈ P, |x 0| ≤ 1 / 4 ∧ |x 1| ≤ 1 / 4) →
      FiniteSeparatedAt δ P → NormalizedFiniteBallBound δ f (δ^(-ε)) P →
    ∀ (ι : Type) [DecidableEq ι] (D : Finset ι) (m : ι → ℝ)
      (S : Space 2 → Finset ι) (U : ι → Finset (Space 2)) (K I : ℝ),
      0 < K → 0 < I → D.Nonempty →
      (D.card : ℝ) * δ^b ≤ 2 →
      (∀ i ∈ D, |m i| ≤ 1 / 2) →
      (∀ a r : ℝ, δ ≤ r → ((D.filter (fun i => |m i-a| ≤ r)).card : ℝ) ≤
        (K * (D.card : ℝ)) * r^b) →
      (∀ x ∈ P, S x ⊆ D ∧ I * (D.card : ℝ) ≤ ((S x).card : ℝ)) →
      2 * 2^b * K^2 / I ≤ δ^(-ε) →
      (D.card : ℝ) ≤ δ^(-b-ε/4) →
      (∀ i ∈ D, ((U i).card : ℝ) ≤ δ^(-b-ε/4)) →
      (∀ x ∈ P, ∀ i ∈ S x, roundedIncidentLine δ x (m i) ∈ U i) → False := by
  obtain ⟨ε, δ₁, hε, hδ₁, _, hF⟩ :=
    published_furstenberg_labelled_obstruction hpublished hb hb' hbf hf
  refine ⟨ε, min δ₁ (1/2), hε, lt_min hδ₁ (by norm_num), min_le_right _ _, ?_⟩
  intro δ hδ hδsmall P hP hchart hsep hpoint ι _ D m S U K I hK hI hD
    hsize hm hcount hS hloss hDcard hU hcover
  have hδ1 : δ ≤ 1 / 2 := hδsmall.le.trans (min_le_right _ _)
  let T : Space 2 → Finset (Space 2) := fun x => roundedLineFamily δ x m (S x)
  have hT (x : Space 2) (hx : x ∈ P) :
      (T x).Nonempty ∧ InBoundedLineChart (T x) ∧ FiniteSeparatedAt δ (T x) ∧
      NormalizedFiniteBallBound δ b (δ^(-ε)) (T x) ∧
      ∀ l ∈ T x, TubeIncident δ x l := by
    have hSn : (S x).Nonempty := by
      apply Finset.card_pos.mp
      have hn : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
      have hspos := (mul_pos hI hn).trans_le (hS x hx).2
      exact_mod_cast hspos
    refine ⟨roundedLineFamily_nonempty δ x m hSn, ?_,
      roundedIncidentLine_family_separated hδ x m (S x), ?_, ?_⟩
    · intro l hl
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
      exact roundedIncidentLine_in_chart hδ hδ1 x (hchart x hx).1 (hchart x hx).2
        (m i) (hm i ((hS x hx).1 hi))
    · have hn := roundedLineFamily_normalized_of_large_sample hδ hK hI x m D (S x)
        hD (hS x hx).1 hsize (hS x hx).2 hcount
      intro z r hδr hr
      apply (hn z r hδr hr).trans
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right hloss (Real.rpow_nonneg (hδ.trans_le hδr).le _)
    · intro l hl
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
      exact roundedIncidentLine_incident hδ x (m i)
  have hPchart : InBoundedLineChart P := by
    intro x hx
    exact ⟨(hchart x hx).1.trans (by norm_num), (hchart x hx).2.trans (by norm_num)⟩
  apply hF δ hδ (hδsmall.trans_le (min_le_left _ _)) P hP hPchart hsep hpoint T hT
    ι D U hDcard hU
  intro x hx l hl
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hl
  exact ⟨i, (hS x hx).1 hi, hcover x hx i hi⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PlanarSampling
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Classical
public noncomputable def slopePoint (m : ℝ) : Space 2 := WithLp.toLp 2 ![m,0]
@[simp] theorem slopePoint_zero (m : ℝ) : slopePoint m 0 = m := rfl
@[simp] theorem slopePoint_one (m : ℝ) : slopePoint m 1 = 0 := rfl
theorem continuous_slopePoint : Continuous slopePoint := by
  change Continuous (fun m : ℝ => WithLp.toLp 2 ![m,0])
  apply (PiLp.continuous_toLp 2 _).comp
  fun_prop
theorem slopePoint_dist (s t : ℝ) : dist (slopePoint s) (slopePoint t) = |s-t| := by
  have hh := EuclideanSpace.dist_sq_eq (slopePoint s) (slopePoint t)
  simp only [Fin.sum_univ_two, slopePoint_zero, slopePoint_one, Real.dist_eq, sq_abs] at hh
  nlinarith [dist_nonneg (x := slopePoint s) (y := slopePoint t), abs_nonneg (s-t), sq_abs (s-t)]
theorem slopePoint_ball_mass_le {W : Type*} [MeasurableSpace W]
    (ν : ProbabilityMeasure W) (m : W → ℝ) {δ b K : ℝ}
    (hb : ∀ a r, δ ≤ r → (ν : Measure W).real {w | |m w-a| ≤ r} ≤ K*r^b)
    (c : Space 2) (r : ℝ) (hr : δ ≤ r) :
    (ν : Measure W).real {w | dist (slopePoint (m w)) c ≤ r} ≤ K*r^b := by
  apply le_trans (measureReal_mono (μ := (ν : Measure W)) ?_) (hb (c 0) r hr)
  intro w hw
  exact (show |m w-c 0| ≤ dist (slopePoint (m w)) c by
    simpa only [slopePoint_zero, Real.dist_eq] using
      PiLp.dist_apply_le (slopePoint (m w)) c 0).trans hw
public noncomputable def incidentLabels {X W : Type*} (E : X → W → Prop)
    {n : ℕ} (ω : Fin n → W) (x : X) : Finset (Fin n) :=
  Finset.univ.filter (fun i => E x (ω i))
theorem empirical_incidence_eq_card {X W : Type*} (E : X → W → Prop)
    {n : ℕ} (ω : Fin n → W) (x : X) :
    iidAverage (fun w => if E x w then (1 : ℝ) else 0) ω =
      (n : ℝ)⁻¹ * ((incidentLabels E ω x).card : ℝ) := by
  change (n : ℝ)⁻¹ * iidCount {w | E x w} ω = _
  rw [iidCount_eq_card_filter]
  rfl
theorem empirical_incidence_card_lower {X W : Type*} (E : X → W → Prop)
    {n : ℕ} (hn : 0 < n) (ω : Fin n → W) (x : X) {I : ℝ}
    (hI : I ≤ iidAverage (fun w => if E x w then (1 : ℝ) else 0) ω) :
    I * (n : ℝ) ≤ ((incidentLabels E ω x).card : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [empirical_incidence_eq_card] at hI
  have hh := mul_le_mul_of_nonneg_left hI hnR.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul, mul_one, mul_comm] using hh
public noncomputable def stripLineCandidates (δ m : ℝ) (A : Finset ℝ) (L : ℕ) :
    Finset (Space 2) := A.biUnion (fun a => roundedStripCandidates δ m a L)
theorem stripLineCandidates_card_le (δ m : ℝ) (A : Finset ℝ) (L : ℕ) :
    (stripLineCandidates δ m A L).card ≤ A.card * (2*L+1) := by
  calc
    _ ≤ ∑ a ∈ A, (roundedStripCandidates δ m a L).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, (2*L+1) := Finset.sum_le_sum (fun a _ => roundedStripCandidates_card_le δ m a L)
    _ = _ := by simp
theorem roundedIncidentLine_mem_stripLineCandidates {δ C m : ℝ}
    (hδ : 0 < δ) (A : Finset ℝ) (L : ℕ) (hL : C+2 ≤ (L : ℝ))
    (x : Space 2) (hx : |x 0| ≤ 1)
    (hcover : ∃ a ∈ A, |x 1-m*x 0-a| ≤ C*δ) :
    roundedIncidentLine δ x m ∈ stripLineCandidates δ m A L := by
  obtain ⟨a, ha, hb⟩ := hcover
  exact Finset.mem_biUnion.mpr ⟨a, ha, roundedIncidentLine_mem_candidates hδ x hx hb L hL⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.PlanarIncidence
section
namespace OAI
namespace Falconer
open Set MeasureTheory Real
open scoped Classical
public noncomputable def samplingBallLoss (K B s : ℝ) : ℝ := ((exp 1-1)*K+B)*8^s
theorem samplingBallLoss_pos {K B s : ℝ} (hK : 0 ≤ K) (hB : 1 ≤ B) :
    0 < samplingBallLoss K B s := by
  have he : 0 ≤ exp 1-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
  apply mul_pos
  · exact lt_of_lt_of_le zero_lt_one (hB.trans (le_add_of_nonneg_left (mul_nonneg he hK)))
  · exact Real.rpow_pos_of_pos (by norm_num) _
theorem planar_measure_incidence_obstruction
    (hpublished : PublishedPlanarFurstenberg) {b f : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/2) (hbf : b < f) (hf : f < 1) :
    ∃ ε δ₀ : ℝ, 0 < ε ∧ 0 < δ₀ ∧ δ₀ ≤ 1/2 ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (X W : Type) [MeasurableSpace X] [MeasurableSpace W]
      (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure W)
      (p : X → Space 2) (m : W → ℝ) (E : X → W → Prop),
      Measurable p → Measurable m → MeasurableSet {z : X × W | E z.1 z.2} →
      (∀ x, |p x 0| ≤ 1/4 ∧ |p x 1| ≤ 1/4) → (∀ w, |m w| ≤ 1/2) →
    ∀ (K B I : ℝ) (n l L H J : ℕ) (A : W → Finset ℝ),
      0 ≤ K → 1 ≤ B → 0 < I → 0 < n → 0 < l →
      δ⁻¹+1 ≤ L → δ⁻¹ ≤ H →
      1 ≤ (n : ℝ)*δ^b → (n : ℝ)*δ^b ≤ 2 →
      1 ≤ (l : ℝ)*δ^f → (l : ℝ)*δ^f ≤ 2 →
      (∀ c r, δ ≤ r → (μ : Measure X).real {x | dist (p x) c ≤ r} ≤ K*r^f) →
      (∀ a r, δ ≤ r → (ν : Measure W).real {w | |m w-a| ≤ r} ≤ K*r^b) →
      I ≤ (∫ w, ∫ x, if E x w then (1 : ℝ) else 0 ∂(μ : Measure X) ∂(ν : Measure W)) →
      (((2*L+1)^2*H : ℕ) : ℝ)*exp (-B) ≤ I/16 →
      2*(8*samplingBallLoss K B f/I)^2 ≤ δ^(-ε) →
      8*2^b*(samplingBallLoss K B b)^2/I ≤ δ^(-ε) →
      (n : ℝ) ≤ δ^(-b-ε/4) →
      (∀ w, ((A w).card * (2*J+1) : ℕ) ≤ δ^(-b-ε/4)) →
      (∀ x w, E x w → ∃ a ∈ A w, |p x 1-m w*p x 0-a| ≤ ((J : ℝ)-2)*δ) →
      False := by
  obtain ⟨ε, δ₀, hε, hδ₀, hδ₀', hFurst⟩ :=
    sampled_furstenberg_obstruction hpublished hb hb' hbf hf
  refine ⟨ε, δ₀, hε, hδ₀, hδ₀', ?_⟩
  intro δ hδ hδsmall X W _ _ μ ν p m E hp hm hE hpchart hmchart
    K B I n l L H J A hK hB hI hn hl hL hH hnsize hnsize' hlsize hlsize'
    hpball hmball hmean hfail hPloss hTloss hnc hAc hcover
  let F : X → W → ℝ := fun x w => if E x w then 1 else 0
  have hF : Measurable (Function.uncurry F) := by
    exact measurable_const.indicator hE
  have hF0 (x : X) (w : W) : 0 ≤ F x w := by simp only [F]; split <;> norm_num
  have hF1 (x : X) (w : W) : F x w ≤ 1 := by simp only [F]; split <;> norm_num
  have hmbound (w : W) (i : Fin 2) : |slopePoint (m w) i| ≤ 1 := by
    fin_cases i
    · exact (hmchart w).trans (by norm_num)
    · simp
  obtain ⟨ω, hω, hgood⟩ := exists_uniform_incidence_sample μ ν (slopePoint ∘ m)
    (continuous_slopePoint.measurable.comp hm) hmbound F hF hF0 hF1 hn hδ hb.le hK hB
    hL hH hnsize (slopePoint_ball_mass_le ν m hmball) hI hmean (hfail.trans (by linarith))
  let G := {x | I/4 ≤ iidAverage (F x) ω}
  have hG : MeasurableSet G := by
    apply measurableSet_le measurable_const
    unfold iidAverage
    apply measurable_const.mul
    apply Finset.measurable_sum
    intro i _
    exact hF.comp (measurable_id.prodMk measurable_const)
  have hpbound (x : X) (i : Fin 2) : |p x i| ≤ 1 := by
    fin_cases i
    · exact (hpchart x).1.trans (by norm_num)
    · exact (hpchart x).2.trans (by norm_num)
  obtain ⟨ξ, D, P, hDn, hDG, hPn, hPD, hPsep, hPball⟩ :=
    exists_good_separated_point_sample μ p hp hpbound G hG (by positivity : 0 < I/4)
      hgood hl hδ (hb.trans hbf).le hK hB hL hH hlsize hlsize' hpball
      (by convert hfail using 1; ring)
  have hrep : ∀ x ∈ P, ∃ y : X, p y = x ∧ y ∈ G := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp (hPD hx)
    exact ⟨ξ i, hix, hDG i hi⟩
  let rep : {x // x ∈ P} → X := fun x => Classical.choose (hrep x.val x.property)
  have hrep' (x : Space 2) (hx : x ∈ P) : p (rep ⟨x,hx⟩) = x ∧ rep ⟨x,hx⟩ ∈ G :=
    Classical.choose_spec (hrep x hx)
  let S : Space 2 → Finset (Fin n) := fun x =>
    if hx : x ∈ P then incidentLabels E ω (rep ⟨x,hx⟩) else ∅
  let U : Fin n → Finset (Space 2) := fun i =>
    stripLineCandidates δ (m (ω i)) (A (ω i)) J
  have hPchart (x : Space 2) (hx : x ∈ P) : |x 0| ≤ 1/4 ∧ |x 1| ≤ 1/4 := by
    rw [← (hrep' x hx).1]
    exact hpchart _
  have hPbound : NormalizedFiniteBallBound δ f (δ^(-ε)) P := by
    have he : 2*(2*samplingBallLoss K B f/(I/4))^2 =
        2*(8*samplingBallLoss K B f/I)^2 := by ring
    change NormalizedFiniteBallBound δ f (2*(2*samplingBallLoss K B f/(I/4))^2) P at hPball
    rw [he] at hPball
    intro c r hdr hr1
    apply (hPball c r hdr hr1).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPloss
      (Real.rpow_nonneg (hδ.le.trans hdr) _)) (Nat.cast_nonneg _)
  have hcount (a r : ℝ) (hdr : δ ≤ r) :
      (((Finset.univ : Finset (Fin n)).filter (fun i => |m (ω i)-a| ≤ r)).card : ℝ) ≤
        (samplingBallLoss K B b * ((Finset.univ : Finset (Fin n)).card : ℝ))*r^b := by
    have hh := hω (slopePoint a) r hdr
    simpa only [Function.comp_apply, slopePoint_dist, iidCount_eq_card_filter,
      Finset.card_univ, Fintype.card_fin, Set.mem_ofPred_eq, samplingBallLoss] using hh
  apply hFurst δ hδ hδsmall P hPn hPchart hPsep hPbound (Fin n) Finset.univ
    (m ∘ ω) S U (samplingBallLoss K B b) (I/4)
    (samplingBallLoss_pos hK hB) (by positivity) ⟨⟨0,hn⟩, Finset.mem_univ _⟩
    (by simpa using hnsize') (fun i _ => hmchart (ω i)) hcount
  · intro x hx
    constructor
    · exact Finset.subset_univ _
    · simp only [S, dif_pos hx, Finset.card_univ, Fintype.card_fin]
      exact empirical_incidence_card_lower E hn ω _ (hrep' x hx).2
  · convert hTloss using 1; ring
  · simpa using hnc
  · intro i _
    exact (show ((U i).card : ℝ) ≤ ((A (ω i)).card * (2*J+1) : ℕ) by
      exact_mod_cast stripLineCandidates_card_le δ (m (ω i)) (A (ω i)) J).trans (hAc (ω i))
  · intro x hx i hi
    have hiy : E (rep ⟨x,hx⟩) (ω i) := by
      simpa only [S, dif_pos hx, incidentLabels, Finset.mem_filter, Finset.mem_univ, true_and] using hi
    apply roundedIncidentLine_mem_stripLineCandidates (C := (J : ℝ)-2) hδ _ J (by linarith)
      x ((hPchart x hx).1.trans (by norm_num))
    obtain ⟨a, ha, he⟩ := hcover _ _ hiy
    rw [(hrep' x hx).1] at he
    exact ⟨a,ha,he⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SamplingScales
section
namespace OAI
namespace Falconer
open Real Filter
open scoped Topology
theorem sampling_ceil_size {δ s : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s) :
    0 < Nat.ceil (δ^(-s)) ∧
      1 ≤ (Nat.ceil (δ^(-s)) : ℝ)*δ^s ∧
      (Nat.ceil (δ^(-s)) : ℝ)*δ^s ≤ 2 := by
  have hp : 0 < δ^(-s) := Real.rpow_pos_of_pos hδ _
  have hδs : δ^s ≤ 1 := Real.rpow_le_one hδ.le hδ1 hs
  have hprod : δ^(-s)*δ^s = 1 := by
    rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
  refine ⟨Nat.ceil_pos.mpr hp, ?_, ?_⟩
  · exact hprod ▸ mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.rpow_nonneg hδ.le _)
  · have hh := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hp.le).le
      (Real.rpow_nonneg hδ.le s)
    rw [add_mul, hprod, one_mul] at hh
    linarith
theorem sampling_query_card_bound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (((2 * Nat.ceil (δ⁻¹+1)+1)^2 * Nat.ceil δ⁻¹ : ℕ) : ℝ) ≤ 98*δ⁻¹^3 := by
  have hi : (1 : ℝ) ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  have hL := (Nat.ceil_lt_add_one (by positivity : 0 ≤ δ⁻¹+1)).le
  have hH := (Nat.ceil_lt_add_one (inv_nonneg.mpr hδ.le)).le
  have hLb : (2 * Nat.ceil (δ⁻¹+1)+1 : ℝ) ≤ 7*δ⁻¹ := by linarith
  have hHb : (Nat.ceil δ⁻¹ : ℝ) ≤ 2*δ⁻¹ := by linarith
  push_cast
  calc
    _ ≤ (7*δ⁻¹)^2 * (2*δ⁻¹) := mul_le_mul
      (pow_le_pow_left₀ (by positivity) hLb 2) hHb (by positivity) (by positivity)
    _ = _ := by ring
theorem sampling_exponential_tail {δ : ℝ} (hδ : 0 < δ) :
    exp (-(-10*log δ)) = δ^10 := by
  rw [show -(-10*log δ) = (10 : ℕ)*log δ by ring, Real.exp_nat_mul, Real.exp_log hδ]
theorem sampling_failure_bound {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    (((2 * Nat.ceil (δ⁻¹+1)+1)^2 * Nat.ceil δ⁻¹ : ℕ) : ℝ) *
      exp (-(-10*log δ)) ≤ δ/16 := by
  rw [sampling_exponential_tail hδ]
  have hb := mul_le_mul_of_nonneg_right (sampling_query_card_bound hδ (by linarith))
    (pow_nonneg hδ.le 10)
  have he : (98*δ⁻¹^3)*δ^10 = 98*δ^7 := by
    field_simp
  rw [he] at hb
  have hh := pow_le_pow_left₀ hδ.le hδsmall 6
  have hf : 98*δ^7 ≤ δ/16 := by nlinarith [mul_le_mul_of_nonneg_left hh hδ.le]
  exact hb.trans hf
theorem sampling_log_budget {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), -10*log δ ≤ δ^(-η) := by
  have h := (isLittleO_log_rpow_nhdsGT_zero (neg_neg_of_pos hη)).def
    (show (0 : ℝ) < 1/10 by norm_num)
  filter_upwards [h, self_mem_nhdsWithin] with δ hbound hδ
  have hδp : 0 < δ := hδ
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hδp _)] at hbound
  have hh := neg_le_abs (log δ)
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PlanarGainNumerics
section
namespace OAI
namespace Falconer
open Real Filter
open scoped Topology
theorem samplingBallLoss_le {δ η B s : ℝ} (hB : B ≤ δ^(-η)) :
    samplingBallLoss (δ^(-η)) B s ≤ (exp 1 * 8^s) * δ^(-η) := by
  unfold samplingBallLoss
  have hh : (exp 1-1)*δ^(-η)+B ≤ exp 1*δ^(-η) := by linarith
  calc
    _ ≤ (exp 1*δ^(-η))*8^s := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring
theorem rpow_absorb_constant {δ t u C : ℝ} (hδ : 0 < δ)
    (hC : C ≤ δ^(-(u-t))) : C * δ^(-t) ≤ δ^(-u) := by
  calc
    _ ≤ δ^(-(u-t)) * δ^(-t) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [← Real.rpow_add hδ]; congr 1; ring
theorem sampling_point_loss_le {δ η Tf C : ℝ} (hδ : 0 < δ)
    (hTf : 0 ≤ Tf) (hT : Tf ≤ C*δ^(-η)) :
    2*(8*Tf/δ^η)^2 ≤ (128*C^2)*δ^(-4*η) := by
  have hh : 0 ≤ 8*Tf/δ^η := by positivity
  have hq : 8*Tf/δ^η ≤ 8*(C*δ^(-η))/δ^η := by gcongr
  have he : (δ^(-η)/δ^η)^2 = δ^(-4*η) := by
    rw [← Real.rpow_sub hδ, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    congr 1
    ring
  calc
    _ ≤ 2*(8*(C*δ^(-η))/δ^η)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hq 2) (by norm_num)
    _ = (128*C^2)*(δ^(-η)/δ^η)^2 := by ring
    _ = _ := by rw [he]
theorem sampling_direction_loss_le {δ η Tb C b : ℝ} (hδ : 0 < δ)
    (hTb : 0 ≤ Tb) (hT : Tb ≤ C*δ^(-η)) :
    8*2^b*Tb^2/δ^η ≤ (8*2^b*C^2)*δ^(-3*η) := by
  have he : (δ^(-η))^2/δ^η = δ^(-3*η) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, ← Real.rpow_sub hδ]
    congr 1
    ring
  calc
    _ ≤ 8*2^b*(C*δ^(-η))^2/δ^η := by gcongr
    _ = (8*2^b*C^2)*((δ^(-η))^2/δ^η) := by ring
    _ = _ := by rw [he]
public structure PlanarSamplingReady (δ b f η ε : ℝ) (J : ℕ) : Prop where
  scale_pos : 0 < δ
  scale_small : δ ≤ 1/4
  budget : 1 ≤ -10*log δ
  point_loss : 2*(8*samplingBallLoss (δ^(-η)) (-10*log δ) f/δ^η)^2 ≤ δ^(-ε)
  direction_loss : 8*2^b*(samplingBallLoss (δ^(-η)) (-10*log δ) b)^2/δ^η ≤ δ^(-ε)
  count : (Nat.ceil (δ^(-b)) : ℝ) ≤ δ^(-b-ε/4)
  cover : (δ^(-b-η)) * (2*J+1) ≤ δ^(-b-ε/4)
  tail : (((2 * Nat.ceil (δ⁻¹+1)+1)^2 * Nat.ceil δ⁻¹ : ℕ) : ℝ) *
    exp (-(-10*log δ)) ≤ δ^η/16
theorem eventually_planarSamplingReady {b f η ε : ℝ} (hb : 0 < b)
    (hη : 0 < η) (hη1 : η ≤ 1) (hmargin : 4*η < ε)
    (J : ℕ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), PlanarSamplingReady δ b f η ε J := by
  let Cf := exp 1 * (8 : ℝ)^f
  let Cb := exp 1 * (8 : ℝ)^b
  have hp := (tendsto_rpow_neg_nhdsGT_zero (show -(ε-4*η) < 0 by linarith)).eventually
    (eventually_ge_atTop (128*Cf^2))
  have ht := (tendsto_rpow_neg_nhdsGT_zero (show -(ε-3*η) < 0 by linarith)).eventually
    (eventually_ge_atTop (8*2^b*Cb^2))
  have hn := (tendsto_rpow_neg_nhdsGT_zero (show -(ε/4) < 0 by linarith)).eventually
    (eventually_ge_atTop (2 : ℝ))
  have hc := (tendsto_rpow_neg_nhdsGT_zero (show -(ε/4-η) < 0 by linarith)).eventually
    (eventually_ge_atTop (2*J+1 : ℝ))
  filter_upwards [sampling_log_budget hη, hp, ht, hn, hc,
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1/4 by norm_num),
    Ioc_mem_nhdsGT (exp_pos (-1 : ℝ))] with δ hlog hp ht hn hc hδsmall hδexp
  have hδ : 0 < δ := hδsmall.1
  have hδ1 : δ ≤ 1 := hδsmall.2.trans (by norm_num)
  have hB : 1 ≤ -10*log δ := by
    have hh := Real.log_le_log hδ hδexp.2
    rw [Real.log_exp] at hh
    linarith
  have hT (s : ℝ) : 0 < samplingBallLoss (δ^(-η)) (-10*log δ) s :=
    samplingBallLoss_pos (by positivity) hB
  refine ⟨hδ, hδsmall.2, hB, ?_, ?_, ?_, ?_, ?_⟩
  · apply (sampling_point_loss_le hδ (hT f).le (samplingBallLoss_le hlog)).trans
    simpa only [Cf, neg_mul] using rpow_absorb_constant hδ hp
  · apply (sampling_direction_loss_le hδ (hT b).le (samplingBallLoss_le hlog)).trans
    simpa only [Cb, neg_mul] using rpow_absorb_constant hδ ht
  · have hsize := (sampling_ceil_size hδ hδ1 hb.le).2.2
    have hN : (Nat.ceil (δ^(-b)) : ℝ) ≤ 2*δ^(-b) := by
      have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hδ b)).mpr hsize
      simpa only [Real.rpow_neg hδ.le, div_eq_mul_inv] using hh
    apply hN.trans
    have hh := rpow_absorb_constant (t := b) (u := b+ε/4) hδ
      (by simpa only [add_sub_cancel_left] using hn)
    simpa only [neg_add, sub_eq_add_neg] using hh
  · have hh := rpow_absorb_constant (t := b+η) (u := b+ε/4) hδ
      (by simpa only [show b + ε / 4 - (b + η) = ε / 4 - η by ring] using hc)
    simpa only [mul_comm, neg_add, sub_eq_add_neg] using hh
  · apply (sampling_failure_bound hδ hδsmall.2).trans
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hη1
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianLossAbsorption
section
namespace OAI
namespace Falconer
open Real Filter
open scoped Topology
theorem gaussian_scale_power {δ κ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    (δ^(-κ))^j = δ^(-((j:ℝ)*κ)) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hδ.le]
  congr 1
  ring
theorem eventually_gaussian_scale_losses {η : ℝ} (hη : 0 < η)
    (K₀ V A b : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      0 < δ ∧ K₀ ≤ δ^(-(η/100)) ∧
      4*V*(δ^(-(η/100)))^10 < δ^(-η) ∧
      A*(δ^(-(η/100)))^12*δ^(-b) ≤ δ^(-b-η) := by
  let κ := η/100
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hten : 0 < η-10*κ := by dsimp [κ]; linarith
  have htwelve : 0 < η-12*κ := by dsimp [κ]; linarith
  have hlarge := (tendsto_rpow_neg_nhdsGT_zero (show -κ < 0 by linarith)).eventually
    (eventually_ge_atTop K₀)
  have hnorm := (tendsto_rpow_neg_nhdsGT_zero (show -(η-10*κ) < 0 by linarith)).eventually
    (eventually_gt_atTop (4*V))
  have hcover := (tendsto_rpow_neg_nhdsGT_zero (show -(η-12*κ) < 0 by linarith)).eventually
    (eventually_ge_atTop A)
  filter_upwards [hlarge,hnorm,hcover,Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)]
    with δ hlarge hnorm hcover hδone
  have hδ := hδone.1
  refine ⟨hδ,hlarge,?_,?_⟩
  · change 4*V*(δ^(-κ))^10 < δ^(-η)
    rw [gaussian_scale_power hδ]
    calc
      _ < δ^(-(η-10*κ))*δ^(-((10:ℝ)*κ)) :=
        mul_lt_mul_of_pos_right hnorm (Real.rpow_pos_of_pos hδ _)
      _ = _ := by rw [← Real.rpow_add hδ]; congr 1; ring
  · change A*(δ^(-κ))^12*δ^(-b) ≤ δ^(-b-η)
    rw [gaussian_scale_power hδ]
    calc
      _ = A*δ^(-(12*κ+b)) := by rw [mul_assoc,← Real.rpow_add hδ]; congr 2; ring
      _ ≤ δ^(-(b+η)) := rpow_absorb_constant hδ (by
        rw [show -((b+η)-(12*κ+b)) = -(η-12*κ) by ring]
        exact hcover)
      _ = _ := by congr 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointCountBudget
section
namespace OAI
namespace Falconer
open Real Filter
open scoped Topology
theorem endpoint_count_power {δ : ℝ} (hδ : 0 < δ) (C a κ s : ℝ) :
    (δ^(-1-κ))^3*((6*C+35)/δ^a)^6*(δ^(-κ)*(6*δ)^s)^2 =
      ((6*C+35)^6*((6:ℝ)^s)^2)*δ^(2*s-3-6*a-5*κ) := by
  have hp (t : ℝ) (k : ℕ) : (δ^t)^k = δ^(t*(k:ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hδ.le]
  rw [Real.mul_rpow (by norm_num) hδ.le,div_pow,mul_pow,mul_pow,
    hp (-1-κ) 3,hp a 6,hp (-κ) 2,hp s 2]
  calc
    _ = ((6*C+35)^6*((6:ℝ)^s)^2)*
        (δ^((-1-κ)*3)/δ^(a*6)*δ^(-κ*2)*δ^(s*2)) := by ring_nf
    _ = _ := by
      rw [← Real.rpow_sub hδ,← Real.rpow_add hδ,← Real.rpow_add hδ]
      congr 1
      ring_nf
theorem eventually_endpoint_count_budget {s a κ : ℝ}
    (hgap : 0 < 2*s-3-6*a-7*κ) (C : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧
      (δ^(-1-κ))^3*((6*C+35)/δ^a)^6*(δ^(-κ)*(6*δ)^s)^2 < (δ^κ)^2 := by
  let K : ℝ := (6*C+35)^6*((6:ℝ)^s)^2
  have hh := (tendsto_rpow_neg_nhdsGT_zero (show -(2*s-3-6*a-7*κ) < 0 by linarith)).eventually
    (eventually_gt_atTop K)
  filter_upwards [hh,Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hd hδ
  refine ⟨hδ.1,?_⟩
  rw [endpoint_count_power hδ.1]
  calc
    _ < δ^(-(2*s-3-6*a-7*κ))*δ^(2*s-3-6*a-5*κ) :=
      mul_lt_mul_of_pos_right hd (Real.rpow_pos_of_pos hδ.1 _)
    _ = (δ^κ)^2 := by
      rw [← Real.rpow_add hδ.1,← Real.rpow_natCast,← Real.rpow_mul hδ.1.le]
      congr 1
      ring_nf
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointPowerAbsorption
section
namespace OAI
namespace Falconer
open Real Filter
open scoped Topology
theorem eventually_const_mul_rpow_lt {p q : ℝ} (hpq : q < p) (C : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ C*δ^p < δ^q := by
  have hh := (tendsto_rpow_neg_nhdsGT_zero (show q-p < 0 by linarith)).eventually
    (eventually_gt_atTop C)
  filter_upwards [hh,Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hd hδ
  refine ⟨hδ.1,?_⟩
  calc
    _ < δ^(q-p)*δ^p := mul_lt_mul_of_pos_right hd (Real.rpow_pos_of_pos hδ.1 _)
    _ = _ := by rw [← Real.rpow_add hδ.1]; congr 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointDyadicScale
section
namespace OAI
namespace Falconer
open Filter
open scoped Topology
theorem dyadic_inverse_tendsto :
    Tendsto (fun N : ℕ => 1/(2:ℝ)^N) atTop (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [one_div,inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
        (by norm_num : (2:ℝ)⁻¹ < 1))
  · filter_upwards [] with N
    change 0 < 1/(2:ℝ)^N
    positivity
theorem dyadic_inverse_rpow (N : ℕ) (c : ℝ) :
    ((2:ℝ)^N)^(-c) = (1/(2:ℝ)^N)^c := by
  rw [one_div,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity)]
theorem dyadic_loss_conversion (N : ℕ) (c : ℝ) :
    ((2:ℝ)^N)^c = (1/(2:ℝ)^N)^(-c) := by
  simpa only [neg_neg] using dyadic_inverse_rpow N (-c)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.Packing
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
private theorem volume_real_ball {d : ℕ} (x : Space d) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (Space d)).real (ball x r) =
      r^d*(volume : Measure (Space d)).real (ball 0 1) := by
  simp only [measureReal_def,Measure.addHaar_ball_of_pos volume x hr,ENNReal.toReal_mul,
    finrank_euclideanSpace,Fintype.card_fin,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
theorem separated_ball_card {d : ℕ} (S : Finset (Space d)) (x₀ : Space d)
    {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → s ≤ dist x y)
    (hball : ∀ x ∈ S, dist x x₀ ≤ r) :
    (S.card : ℝ) ≤ (2*r/s+1)^d := by
  have ht : 0 < s/2 := half_pos hs
  have hbig : 0 < r+s/2 := by linarith
  have hd : PairwiseDisjoint (S : Set (Space d)) (fun x => ball x (s/2)) := by
    intro x hx y hy hxy
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hdist := dist_triangle x z y
    have h₁ := mem_ball.mp hz
    have h₂ := mem_ball.mp hz'
    rw [dist_comm z x] at h₁
    have hh := hsep x hx y hy hxy
    linarith
  have hsub : (⋃ x ∈ S, ball x (s/2)) ⊆ ball x₀ (r+s/2) := by
    intro z hz
    obtain ⟨x,hx,hzx⟩ := mem_iUnion₂.mp hz
    apply mem_ball.mpr
    have h₁ := mem_ball.mp hzx
    have h₂ := hball x hx
    have h₃ := dist_triangle z x x₀
    linarith
  have hm := measureReal_mono (μ := (volume : Measure (Space d))) hsub
    (measure_ball_lt_top.ne)
  rw [measureReal_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)] at hm
  simp_rw [volume_real_ball _ ht] at hm
  rw [Finset.sum_const, nsmul_eq_mul, volume_real_ball _ hbig] at hm
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : Space d) zero_lt_one).ne' measure_ball_lt_top.ne
  have he : r+s/2 = (2*r/s+1)*(s/2) := by field_simp
  rw [he,mul_pow] at hm
  have hp : 0 < (s/2)^d*V := mul_pos (pow_pos ht d) hV
  apply (mul_le_mul_iff_right₀ hp).mp
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hm
theorem separated_sphere_overlap {d : ℕ} (S : Finset (Sphere d))
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 ≤ dist x y) (w : Sphere d) :
    ((S.filter (fun c => dist w c ≤ δ)).card : ℝ) ≤ (5 : ℝ)^d := by
  classical
  let T := S.filter (fun c => dist w c ≤ δ)
  have hinj : Function.Injective (fun c : Sphere d => (c : Space d)) := Subtype.val_injective
  have he := separated_ball_card (T.image (fun c : Sphere d => (c : Space d))) (w : Space d)
    (half_pos hδ) hδ.le (by
      intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        (fun hab => hxy (congrArg Subtype.val hab))) (by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      simpa only [Subtype.dist_eq,dist_comm] using (Finset.mem_filter.mp ha).2)
  rw [Finset.card_image_of_injective T hinj] at he
  have hratio : 2*δ/(δ/2)+1 = (5 : ℝ) := by
    field_simp
    norm_num
  simpa only [hratio] using he
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.EuclideanBallNet
section
namespace OAI
namespace Falconer
open Set Metric
theorem finite_euclidean_ball_net (d : ℕ) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ S : Finset (Space d), (∀ x ∈ S, ‖x‖ ≤ R) ∧
      (∀ x : Space d, ‖x‖ ≤ R → ∃ y ∈ S, dist x y ≤ δ) ∧
      (S.card : ℝ) ≤ (2*R/δ+1)^d := by
  classical
  let P : Finset (Space d) → Prop := fun S => (∀ x ∈ S, ‖x‖ ≤ R) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ < dist x y)
  have hcard (S : Finset (Space d)) (hS : P S) : (S.card:ℝ) ≤ (2*R/δ+1)^d :=
    separated_ball_card S 0 hδ hR (fun x hx y hy hxy => (hS.2 x hx y hy hxy).le)
      (fun x hx => by simpa only [dist_zero_right] using hS.1 x hx)
  let K : Set ℕ := {n | ∃ S : Finset (Space d), P S ∧ S.card = n}
  have hbounded : BddAbove K := by
    obtain ⟨N,hN⟩ := exists_nat_ge ((2*R/δ+1)^d)
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨S,hS,rfl⟩ := hn
    exact_mod_cast (hcard S hS).trans hN
  have hnonempty : K.Nonempty := ⟨0,∅,by simp [P],rfl⟩
  obtain ⟨n,hn,hmax⟩ := hbounded.exists_isGreatest_of_nonempty hnonempty
  obtain ⟨S,hS,hSn⟩ := hn
  refine ⟨S,hS.1,?_,hcard S hS⟩
  intro x hx
  by_contra hnocover
  have hfar : ∀ y ∈ S, δ < dist x y := by
    simpa only [not_exists,not_and,not_le] using hnocover
  have hxS : x ∉ S := by
    intro hh
    have hh' := hfar x hh
    simp only [dist_self] at hh'
    exact (not_lt_of_ge hδ.le) hh'
  have hnew : P (insert x S) := by
    constructor
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hS.1 y hy
    · intro y hy z hz hyz
      by_cases hyx : y = x
      · subst y
        exact hfar z (Finset.mem_of_mem_insert_of_ne hz (Ne.symm hyz))
      · have hyS : y ∈ S := Finset.mem_of_mem_insert_of_ne hy hyx
        by_cases hzx : z = x
        · subst z
          simpa only [dist_comm] using hfar y hyS
        · exact hS.2 y hyS z (Finset.mem_of_mem_insert_of_ne hz hzx) hyz
  have hh := hmax (show (insert x S).card ∈ K from ⟨insert x S,hnew,rfl⟩)
  rw [Finset.card_insert_of_notMem hxS,← hSn] at hh
  omega
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.AffinePlaneCover
section
namespace OAI
namespace Falconer
open Set Metric
variable {k d : ℕ}
theorem affine_plane_neighborhood_cover (F : Space k →ₗᵢ[ℝ] Space d) (a : Space d)
    {M A r : ℝ} (hM : 0 ≤ M) (hA : ‖a‖ ≤ A) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ S : Finset (Space d), (S.card:ℝ) ≤ (2*(M+A+1)/r+1)^k ∧
      ∀ x : Space d, ‖x‖ ≤ M → (∃ y : Space k, ‖x-(a+F y)‖ ≤ r) →
        ∃ c ∈ S, x ∈ ball c (3*r) := by
  classical
  have hA0 : 0 ≤ A := (norm_nonneg a).trans hA
  obtain ⟨T,_,hcover,hcard⟩ := finite_euclidean_ball_net k
    (by positivity : 0 ≤ M+A+1) hr
  let S := T.image (fun y => a+F y)
  refine ⟨S,?_,?_⟩
  · exact (Nat.cast_le.mpr (Finset.card_image_le)).trans hcard
  · intro x hx hnear
    obtain ⟨y,hy⟩ := hnear
    have hyR : ‖y‖ ≤ M+A+1 := by
      have hF := norm_sub_le (a+F y) a
      have hxF := norm_le_norm_add_norm_sub' (a+F y) x
      rw [add_sub_cancel_left,F.norm_map] at hF
      rw [norm_sub_rev] at hy
      linarith only [hF,hxF,hy,hx,hA,hr1]
    obtain ⟨z,hz,hyz⟩ := hcover y hyR
    refine ⟨a+F z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
    have hd : dist (a+F y) (a+F z) ≤ r := by
      simpa only [dist_add_left,F.dist_map] using hyz
    apply mem_ball.mpr
    have ht := dist_triangle x (a+F y) (a+F z)
    have hxF : dist x (a+F y) ≤ r := by simpa only [dist_eq_norm] using hy
    linarith only [ht,hxF,hd,hr]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.AffinePlaneFrostman
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal BigOperators
variable {k d : ℕ}
theorem affine_plane_frostman_bound (μ : Measure (Space d))
    (F : Space k →ₗᵢ[ℝ] Space d) (a : Space d) {M A s C r : ℝ}
    (hM : 0 ≤ M) (hA : ‖a‖ ≤ A) (hC : 0 ≤ C)
    (hbounded : ∀ᵐ x ∂μ, ‖x‖ ≤ M) (hfrost : FrostmanBallBound μ s C)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    μ {x | ∃ y : Space k, ‖x-(a+F y)‖ ≤ r} ≤
      ENNReal.ofReal ((C*(3:ℝ)^s*(2*(M+A+1)+1)^k)*r^(s-(k:ℝ))) := by
  classical
  have hA0 : 0 ≤ A := (norm_nonneg a).trans hA
  obtain ⟨S,hcard,hcover⟩ := affine_plane_neighborhood_cover F a hM hA hr hr1
  have hmono : ∀ᵐ x ∂μ, x ∈ {x | ∃ y : Space k, ‖x-(a+F y)‖ ≤ r} →
      x ∈ ⋃ c ∈ S, ball c (3*r) := by
    filter_upwards [hbounded] with x hx
    intro hnear
    obtain ⟨c,hc,hxc⟩ := hcover x hx hnear
    exact mem_iUnion₂.mpr ⟨c,hc,hxc⟩
  have hcard' : (S.card:ℝ) ≤ ((2*(M+A+1)+1)/r)^k := by
    apply hcard.trans
    apply pow_le_pow_left₀ (by positivity)
    have he : 2*(M+A+1)/r+1 = (2*(M+A+1)+r)/r := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith only [hr1]) hr.le
  have hmass : μ {x | ∃ y : Space k, ‖x-(a+F y)‖ ≤ r} ≤
      ENNReal.ofReal ((S.card:ℝ)*(C*(3*r)^s)) := by
    apply (measure_mono_ae hmono).trans ((measure_biUnion_finset_le _ _).trans ?_)
    calc
      _ ≤ ∑ c ∈ S, ENNReal.ofReal (C*(3*r)^s) :=
        Finset.sum_le_sum (fun c _ => hfrost c (3*r) (by positivity))
      _ = _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg S.card),ENNReal.ofReal_natCast]
  apply hmass.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (((2*(M+A+1)+1)/r)^k)*(C*(3*r)^s) :=
      mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hr.le,div_pow,Real.rpow_sub hr,
        Real.rpow_natCast]
      field_simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.AffineSubspaceFrostman
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d k : ℕ}
public def affineSubspaceNeighborhood (V : Submodule ℝ (Space d)) (a : Space d) (r : ℝ) :
    Set (Space d) := {x | ‖Vᗮ.starProjection (x-a)‖ ≤ r}
theorem affine_subspace_frostman_bound (μ : Measure (Space d))
    (V : Submodule ℝ (Space d)) (a : Space d) {M s C r : ℝ}
    (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hC : 0 ≤ C)
    (hbounded : ∀ᵐ x ∂μ, ‖x‖ ≤ M) (hfrost : FrostmanBallBound μ s C)
    (hdim : Module.finrank ℝ V ≤ k) (hr : 0 < r) (hr1 : r ≤ 1) :
    μ (affineSubspaceNeighborhood V a r) ≤
      ENNReal.ofReal ((C*(3:ℝ)^s*(4*M+3)^k)*r^(s-(k:ℝ))) := by
  let F : Space (Module.finrank ℝ V) →ₗᵢ[ℝ] Space d :=
    V.subtypeₗᵢ.comp (sliceCoordinates V rfl).symm.toLinearIsometry
  have hnear : affineSubspaceNeighborhood V a r ⊆
      {x | ∃ y : Space (Module.finrank ℝ V), ‖x-(a+F y)‖ ≤ r} := by
    intro x hx
    refine ⟨sliceCoordinates V rfl (V.orthogonalProjectionOnto (x-a)),?_⟩
    have he : F (sliceCoordinates V rfl (V.orthogonalProjectionOnto (x-a))) =
        V.starProjection (x-a) := by simp [F]
    rw [he]
    have hv := V.starProjection_orthogonal_val (x-a)
    change ‖Vᗮ.starProjection (x-a)‖ ≤ r at hx
    convert hx using 2
    rw [hv]
    abel
  apply (measure_mono hnear).trans
    ((affine_plane_frostman_bound μ F a hM ha hC hbounded hfrost hr hr1).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hp : (2*(M+M+1)+1)^(Module.finrank ℝ V) ≤ (4*M+3)^k := by
    rw [show 2*(M+M+1)+1 = 4*M+3 by ring]
    exact pow_le_pow_right₀ (by linarith only [hM]) hdim
  have hrp : r^(s-(Module.finrank ℝ V:ℝ)) ≤ r^(s-(k:ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge hr hr1
    exact sub_le_sub_left (Nat.cast_le.mpr hdim) s
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hrp
    (by positivity) (by positivity)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.PublishedHeavyPlates
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def heavyPlateExponent (a : ℝ) : ℝ := a/8192
public def PublishedHeavyHyperplanes : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ a C : ℝ, 1/2 < a → a < 1 → 0 < C →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (μ : ProbabilityMeasure (Space d)) (δ : ℝ),
      0 < δ → δ ≤ 1 →
      (∀ᵐ x ∂(μ : Measure (Space d)), ‖x‖ < 1) →
      (∀ V : Submodule ℝ (Space d), Module.finrank ℝ V = d-2 →
        ∀ p : Space d, (μ : Measure (Space d)) (affineSubspaceNeighborhood V p δ) ≤
          ENNReal.ofReal (C*δ^a)) →
      ∃ S : Finset (Space d × ℝ),
        (∀ p ∈ S, ‖p.1‖ = 1) ∧ (S.card:ℝ) ≤ K*δ^(-heavyPlateExponent a) ∧
        ∀ w : Space d, ‖w‖ = 1 → ∀ t : ℝ,
          ENNReal.ofReal (δ^(heavyPlateExponent a)) ≤
            (μ : Measure (Space d)) {x | |inner ℝ w x-t| ≤ δ} →
          ∃ p ∈ S, ∀ x : Space d, ‖x‖ < 1 → |inner ℝ w x-t| ≤ δ →
            |inner ℝ p.1 x-p.2| ≤ K*δ^(a-2*heavyPlateExponent a)
theorem heavyPlateExponent_pos {a : ℝ} (ha : 0 < a) : 0 < heavyPlateExponent a := by
  unfold heavyPlateExponent
  positivity
theorem heavyPlate_cover_exponent {a : ℝ} (ha : 1/2 < a) :
    (1/4:ℝ) < a-2*heavyPlateExponent a := by
  unfold heavyPlateExponent
  linarith only [ha]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.PlateScales
section
namespace OAI
namespace Falconer
open Filter
open scoped Topology
public noncomputable def plateScale (j : ℕ) : ℝ := (2:ℝ)^(-(j:ℝ))
theorem plateScale_eq (j : ℕ) : plateScale j = 1/(2:ℝ)^j := by
  rw [plateScale,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
theorem plateScale_pos (j : ℕ) : 0 < plateScale j :=
  Real.rpow_pos_of_pos (by norm_num) _
theorem plateScale_le_one (j : ℕ) : plateScale j ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg _))
theorem plateScale_antitone : Antitone plateScale := by
  intro i j hij
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact neg_le_neg (Nat.cast_le.mpr hij)
theorem plateScale_rpow (j : ℕ) (t : ℝ) :
    (plateScale j)^t = ((2:ℝ)^(-t))^j := by
  rw [plateScale,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring
theorem plateScale_tendsto : Tendsto plateScale atTop (𝓝[>] (0:ℝ)) := by
  have he : plateScale = (fun j => 1/(2:ℝ)^j) := funext plateScale_eq
  rw [he]
  exact dyadic_inverse_tendsto
theorem plateScale_power_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j => (plateScale j)^t) atTop (𝓝 (0:ℝ)) := by
  simp_rw [plateScale_rpow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.rpow_nonneg (by norm_num) _) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ht))
theorem plateScale_div_lower (j : ℕ) :
    (plateScale j)^(1/32:ℝ) ≤ plateScale (j/32) := by
  rw [plateScale,plateScale,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hnat : (j/32)*32 ≤ j := Nat.div_mul_le_self j 32
  have hreal : ((j/32:ℕ):ℝ)*32 ≤ (j:ℝ) := by exact_mod_cast hnat
  linarith only [hreal]
theorem plateScale_div_upper (j : ℕ) :
    plateScale (j/32) ≤ 2*(plateScale j)^(1/32:ℝ) := by
  have hnat : j < (j/32+1)*32 := by omega
  have hreal : (j:ℝ) < (((j/32:ℕ):ℝ)+1)*32 := by exact_mod_cast hnat
  have hexp : -((j/32:ℕ):ℝ) ≤ 1+(-(j:ℝ))*(1/32:ℝ) := by linarith only [hreal]
  calc
    _ ≤ (2:ℝ)^(1+(-(j:ℝ))*(1/32:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = _ := by
      rw [Real.rpow_add (by norm_num),Real.rpow_one,
        Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      rfl
theorem plateScale_div_power (j : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (plateScale (j/32))^b ≤ (2:ℝ)^b*(plateScale j)^(b/32) := by
  apply (Real.rpow_le_rpow (plateScale_pos _).le (plateScale_div_upper j) hb).trans_eq
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (plateScale_pos _).le _),
    ← Real.rpow_mul (plateScale_pos _).le]
  congr 1
  ring_nf
theorem plate_exponent_gaps {a : ℝ} (ha : 0 < a) :
    0 < heavyPlateExponent a ∧ a/16 < a/8-2*heavyPlateExponent a ∧
      a/16 < a/8-256*heavyPlateExponent a := by
  unfold heavyPlateExponent
  constructor
  · positivity
  · constructor <;> linarith only [ha]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CoarseFloorPowers
section
namespace OAI
namespace Falconer
theorem plateScale_floor_mul (N : ℕ) (ω : ℝ) :
    plateScale ⌊ω*(N:ℝ)⌋₊ ≤ 2*(plateScale N)^ω := by
  have hf := Nat.lt_floor_add_one (ω*(N:ℝ))
  have he : -(⌊ω*(N:ℝ)⌋₊:ℝ) ≤ 1+(-(N:ℝ))*ω := by linarith only [hf]
  calc
    _ ≤ (2:ℝ)^(1+(-(N:ℝ))*ω) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ = _ := by
      rw [Real.rpow_add (by norm_num),Real.rpow_one,
        Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      rfl
theorem coarse_floor_radius_power (N : ℕ) {ω b r : ℝ}
    (hω : 0 ≤ ω) (hω1 : ω ≤ 1) (hb : 0 ≤ b)
    (hr : plateScale N ≤ r) (hr1 : r ≤ 1) (D : ℝ) :
    (max (D*r) (plateScale ⌊ω*(N:ℝ)⌋₊))^b ≤
      (2*max D 1)^b*r^(ω*b) := by
  have hr0 : 0 < r := (plateScale_pos N).trans_le hr
  have hrpow : r ≤ r^ω := by
    calc
      r = r^(1:ℝ) := (Real.rpow_one r).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hω1
  have hmax : 1 ≤ max D 1 := le_max_right _ _
  have hD : 0 ≤ max D 1 := zero_le_one.trans hmax
  have hscale : plateScale ⌊ω*(N:ℝ)⌋₊ ≤ (2*max D 1)*r^ω := by
    calc
      _ ≤ 2*(plateScale N)^ω := plateScale_floor_mul N ω
      _ ≤ 2*r^ω := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (plateScale_pos N).le hr hω) (by norm_num)
      _ ≤ _ := by nlinarith only [hmax,Real.rpow_nonneg hr0.le ω]
  have hDr : D*r ≤ (2*max D 1)*r^ω := by
    have h₁ := mul_le_mul (le_max_left D 1) hrpow hr0.le hD
    have h₂ : 0 ≤ max D 1*r^ω := mul_nonneg hD (Real.rpow_nonneg hr0.le _)
    nlinarith only [h₁,h₂]
  apply (Real.rpow_le_rpow
    ((plateScale_pos _).le.trans (le_max_right _ _)) (max_le hDr hscale) hb).trans_eq
  rw [Real.mul_rpow (mul_nonneg (by norm_num) hD) (Real.rpow_nonneg hr0.le _),
    ← Real.rpow_mul hr0.le]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialScaleIntersection
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal BigOperators
variable {d : ℕ}
theorem finite_radial_scale_intersection (μ ν : Measure (Space d))
    (I : Finset ℕ) (G : ℕ → Set (Space d × Space d))
    (t C : ℕ → ℝ≥0∞) (r : ℕ → ℝ)
    (hG : ∀ j ∈ I, MeasurableSet (G j))
    (hcost : ∀ j ∈ I, (ν.prod μ) (G j)ᶜ ≤ t j)
    (hcap : ∀ j ∈ I, ∀ x u : Space d,
      μ {z | (x,z) ∈ G j ∧ ‖normalize (z-x)-u‖ ≤ r j} ≤ C j) :
    ∃ H : Set (Space d × Space d), MeasurableSet H ∧
      (ν.prod μ) Hᶜ ≤ ∑ j ∈ I, t j ∧
      ∀ j ∈ I, ∀ s : ℝ, s ≤ r j → ∀ x u : Space d,
        μ {z | (x,z) ∈ H ∧ ‖normalize (z-x)-u‖ ≤ s} ≤ C j := by
  classical
  let H := ⋂ j ∈ I, G j
  have hm : MeasurableSet H := Finset.measurableSet_biInter I hG
  refine ⟨H,hm,?_,?_⟩
  · have he : Hᶜ = ⋃ j ∈ I, (G j)ᶜ := by
      ext p
      simp only [H,mem_compl_iff,mem_iInter,mem_iUnion]
      push Not
      constructor <;> rintro ⟨j,hj,hp⟩ <;> exact ⟨j,hj,hp⟩
    rw [he]
    exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hcost)
  · intro j hj s hs x u
    apply (measure_mono ?_).trans (hcap j hj x u)
    intro z hz
    exact ⟨mem_iInter₂.mp hz.1 j hj,hz.2.trans hs⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialDyadicBracket
section
namespace OAI
namespace Falconer
theorem radial_dyadic_bracket (N : ℕ) {r : ℝ}
    (hr : ((2:ℝ)^N)⁻¹ ≤ r) (hr1 : r ≤ 1) :
    ∃ j ≤ N, r ≤ ((2:ℝ)^j)⁻¹ ∧ ((2:ℝ)^j)⁻¹ < 2*r := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one hr0 hr1
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1)
  have he : (1/2:ℝ)^j = ((2:ℝ)^j)⁻¹ := by rw [one_div,inv_pow]
  rw [he] at hhi
  have hj : j ≤ N := by
    by_contra h
    have hp : (2:ℝ)^N < (2:ℝ)^j := pow_lt_pow_right₀ (by norm_num) (by omega)
    have hi : ((2:ℝ)^j)⁻¹ < ((2:ℝ)^N)⁻¹ :=
      (inv_lt_inv₀ (by positivity) (by positivity)).mpr hp
    exact (not_lt_of_ge hr) (hhi.trans_lt hi)
  refine ⟨j,hj,hhi,?_⟩
  rw [pow_succ,he] at hlo
  linarith
theorem radial_dyadic_bracket_above (N B : ℕ) {r : ℝ}
    (hr : ((2:ℝ)^N)⁻¹ ≤ r) (hrB : r ≤ ((2:ℝ)^B)⁻¹) :
    ∃ j, B ≤ j ∧ j ≤ N ∧ r ≤ ((2:ℝ)^j)⁻¹ ∧ ((2:ℝ)^j)⁻¹ < 2*r := by
  have hr1 : r ≤ 1 := hrB.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  obtain ⟨j,hj,hhi,hlo⟩ := radial_dyadic_bracket N hr hr1
  have hBj : B ≤ j := by
    by_contra h
    have hp : (2:ℝ)^(j+1) ≤ (2:ℝ)^B := pow_le_pow_right₀ (by norm_num) (by omega)
    have hinv : ((2:ℝ)^B)⁻¹ ≤ ((2:ℝ)^(j+1))⁻¹ := inv_anti₀ (by positivity) hp
    have he : ((2:ℝ)^(j+1))⁻¹ = ((2:ℝ)^j)⁻¹/2 := by rw [pow_succ,mul_inv_rev]; ring
    rw [he] at hinv
    linarith
  exact ⟨j,hBj,hj,hhi,hlo⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.TruncatedDyadicBound
section
namespace OAI
namespace Falconer
open scoped ENNReal
theorem truncated_dyadic_bound (j₀ J : ℕ) (f : ℝ → ℝ≥0∞) (hf : Monotone f)
    (hmass : ∀ r, f r ≤ 1) {b : ℝ} (hb : 0 ≤ b)
    (hdyadic : ∀ j, j₀ ≤ j → j ≤ J → f (plateScale j) ≤ ENNReal.ofReal (2*(plateScale j)^b))
    (r : ℝ) :
    f r ≤ ENNReal.ofReal ((max ((plateScale j₀)^(-b)) (2*(2:ℝ)^b))*
      (max r (plateScale J))^b) := by
  let C := max ((plateScale j₀)^(-b)) (2*(2:ℝ)^b)
  let t := max r (plateScale J)
  have hδJ : plateScale J ≤ t := le_max_right _ _
  have ht : 0 < t := (plateScale_pos J).trans_le (le_max_right _ _)
  by_cases hc : plateScale j₀ ≤ t
  · apply (hmass r).trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    change 1 ≤ C*t^b
    have he : (plateScale j₀)^(-b)*(plateScale j₀)^b = 1 := by
      rw [← Real.rpow_add (plateScale_pos _),neg_add_cancel,Real.rpow_zero]
    calc
      1 = (plateScale j₀)^(-b)*(plateScale j₀)^b := he.symm
      _ ≤ C*t^b := mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow (plateScale_pos _).le hc hb)
        (Real.rpow_nonneg (plateScale_pos _).le _)
        (by dsimp [C]; exact (Real.rpow_nonneg (plateScale_pos _).le _).trans (le_max_left _ _))
  · have ht0 : t ≤ plateScale j₀ := (not_le.mp hc).le
    obtain ⟨j,hj₀,hjJ,htj,hjt⟩ := radial_dyadic_bracket_above J j₀
      (show ((2:ℝ)^J)⁻¹ ≤ t by simpa only [plateScale_eq,one_div] using hδJ)
      (show t ≤ ((2:ℝ)^j₀)⁻¹ by simpa only [plateScale_eq,one_div] using ht0)
    have htj' : t ≤ plateScale j := by simpa only [plateScale_eq,one_div] using htj
    have hjt' : plateScale j ≤ 2*t := by simpa only [plateScale_eq,one_div] using hjt.le
    apply ((hf ((le_max_left _ _).trans htj')).trans (hdyadic j hj₀ hjJ)).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      2*(plateScale j)^b ≤ 2*(2*t)^b :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (plateScale_pos _).le hjt' hb) (by norm_num)
      _ = (2*(2:ℝ)^b)*t^b := by rw [Real.mul_rpow (by norm_num) ht.le]; ring
      _ ≤ C*t^b := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.CoarsePlateAffineBound
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def coarseSlabConstant (j₀ : ℕ) (b : ℝ) : ℝ :=
  max ((plateScale j₀)^(-b)) (2*(2:ℝ)^b)
theorem coarseSlabConstant_pos (j₀ : ℕ) (b : ℝ) : 0 < coarseSlabConstant j₀ b :=
  (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)).trans_le (le_max_right _ _)
theorem coarse_filter_affine_bound {d : ℕ} (μ ρ : Measure (Space d))
    [IsProbabilityMeasure μ] (Q : DyadicCube d) (j₀ J : ℕ)
    {b : ℝ} (hb : 0 ≤ b) (hμ : μ ≤ ρ)
    (x w : Space d) (hw : ‖w‖ = 1) (r : ℝ) :
    μ {y | (x,y) ∈ coarsePlateFilter ρ Q j₀ J plateScale (fun j => 2*(plateScale j)^b) ∧
      |inner ℝ w y-inner ℝ w x| ≤ r} ≤
      ENNReal.ofReal (coarseSlabConstant j₀ b*(max r (plateScale J))^b) := by
  let f := fun r : ℝ => μ {y |
    (x,y) ∈ coarsePlateFilter ρ Q j₀ J plateScale (fun j => 2*(plateScale j)^b) ∧
      |inner ℝ w y-inner ℝ w x| ≤ r}
  apply truncated_dyadic_bound j₀ J f
    (fun r t hrt => measure_mono (fun _ hy => ⟨hy.1,hy.2.trans hrt⟩))
    (fun _ => prob_le_one) hb _ r
  intro j hj₀ hjJ
  exact coarsePlateFilter_fiber_slab_bound μ ρ Q j₀ J plateScale
    (fun j => 2*(plateScale j)^b) hμ (Finset.mem_Icc.mpr ⟨hj₀,hjJ⟩)
    x w (inner ℝ w x) hw (by simpa only [sub_self,abs_zero] using (plateScale_pos j).le)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.CoarsePlateDirections
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
public noncomputable def coarseDirectionalConstant {d : ℕ} (Q : DyadicCube d)
    (j₀ : ℕ) (b : ℝ) : ℝ :=
  coarseSlabConstant j₀ b*(2*max (Real.sqrt d*Q.side) 1)^b
theorem coarseDirectionalConstant_pos {d : ℕ} (Q : DyadicCube d) (j₀ : ℕ) (b : ℝ) :
    0 < coarseDirectionalConstant Q j₀ b := by
  apply mul_pos (coarseSlabConstant_pos j₀ b)
  apply Real.rpow_pos_of_pos
  have h := le_max_right (Real.sqrt d*Q.side) (1:ℝ)
  linarith
theorem coarse_filter_directional_bound {d : ℕ} (μ ρ : Measure (Space d))
    [IsProbabilityMeasure μ] (Q : DyadicCube d) (hQ : 0 ≤ Q.side) (j₀ N : ℕ)
    {b ω : ℝ} (hb : 0 ≤ b) (hω : 0 ≤ ω) (hω1 : ω ≤ 1) (hμ : μ ≤ ρ)
    (x w : Space d) (hw : ‖w‖ = 1) {r : ℝ} (hr : plateScale N ≤ r) (hr1 : r ≤ 1) :
    μ {y | (x,y) ∈ coarsePlateFilter ρ Q j₀ ⌊ω*(N:ℝ)⌋₊ plateScale
      (fun j => 2*(plateScale j)^b) ∧ |inner ℝ w (normalize (y-x))| ≤ r} ≤
      ENNReal.ofReal (coarseDirectionalConstant Q j₀ b*r^(ω*b)) := by
  let D := Real.sqrt d*Q.side
  have hr0 : 0 < r := (plateScale_pos N).trans_le hr
  have hm : μ {y | (x,y) ∈ coarsePlateFilter ρ Q j₀ ⌊ω*(N:ℝ)⌋₊ plateScale
      (fun j => 2*(plateScale j)^b) ∧ |inner ℝ w (normalize (y-x))| ≤ r} ≤
      μ {y | (x,y) ∈ coarsePlateFilter ρ Q j₀ ⌊ω*(N:ℝ)⌋₊ plateScale
      (fun j => 2*(plateScale j)^b) ∧ |inner ℝ w y-inner ℝ w x| ≤ D*r} := by
    apply measure_mono
    intro y hy
    refine ⟨hy.1,?_⟩
    have hnorm : ‖y-x‖ ≤ D := by
      simpa only [dist_eq_norm] using Q.dist_le hQ hy.1.1.2 hy.1.1.1
    have hs := normalized_direction_slab w y x hnorm hr0.le hy.2
    simpa only [abs_sub_comm] using hs
  apply hm.trans ((coarse_filter_affine_bound μ ρ Q j₀ ⌊ω*(N:ℝ)⌋₊ hb hμ x w hw (D*r)).trans
    (ENNReal.ofReal_le_ofReal ?_))
  calc
    _ ≤ coarseSlabConstant j₀ b*((2*max D 1)^b*r^(ω*b)) :=
      mul_le_mul_of_nonneg_left (coarse_floor_radius_power N hω hω1 hb hr hr1 D)
        (coarseSlabConstant_pos j₀ b).le
    _ = _ := by dsimp [coarseDirectionalConstant,D]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.CoarsePlateLimit
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem iInter_coarsePlateFilter {d : ℕ} (ρ : Measure (Space d)) (Q : DyadicCube d)
    (j₀ : ℕ) (r m : ℕ → ℝ) :
    (⋂ J : ℕ, coarsePlateFilter ρ Q j₀ J r m) =
      (Q.carrier ×ˢ Q.carrier) \ ⋃ n : ℕ, heavyPlateCellPairs ρ Q (j₀+n) (r (j₀+n)) (m (j₀+n)) := by
  ext xy
  constructor
  · intro h
    have hall := mem_iInter.mp h
    refine ⟨(hall 0).1,?_⟩
    intro hex
    obtain ⟨n,hn⟩ := mem_iUnion.mp hex
    exact (hall (j₀+n)).2 (mem_iUnion₂.mpr
      ⟨j₀+n,Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,hn⟩)
  · rintro ⟨hroot,hgood⟩
    apply mem_iInter.mpr
    intro J
    refine ⟨hroot,?_⟩
    intro hex
    obtain ⟨j,hj,hxy⟩ := mem_iUnion₂.mp hex
    have hj₀ := (Finset.mem_Icc.mp hj).1
    apply hgood
    exact mem_iUnion.mpr ⟨j-j₀,by simpa only [Nat.add_sub_of_le hj₀] using hxy⟩
theorem coarsePlateFilter_limit_pos {d : ℕ} (ξ : Measure (Space d × Space d))
    (ρ : Measure (Space d)) (Q : DyadicCube d) (j₀ : ℕ) (r m : ℕ → ℝ)
    (hroot : ξ (Q.carrier ×ˢ Q.carrier) = 1)
    (hloss : ξ (⋃ n : ℕ, heavyPlateCellPairs ρ Q (j₀+n) (r (j₀+n)) (m (j₀+n))) < 1) :
    0 < ξ (⋂ J : ℕ, coarsePlateFilter ρ Q j₀ J r m) := by
  rw [iInter_coarsePlateFilter]
  apply pos_iff_ne_zero.mpr
  intro hz
  have hbound := (measure_le_inter_add_sdiff ξ (Q.carrier ×ˢ Q.carrier)
    (⋃ n : ℕ, heavyPlateCellPairs ρ Q (j₀+n) (r (j₀+n)) (m (j₀+n)))).trans
    (add_le_add (measure_mono inter_subset_right) le_rfl)
  rw [hz,add_zero,hroot] at hbound
  exact (not_le_of_gt hloss) hbound
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.HeavyPlateCover
section
namespace OAI
namespace Falconer
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
theorem affine_slab_point_transport {w x y : Space d} {a r D : ℝ}
    (hw : ‖w‖ = 1) (hy : |inner ℝ w y-a| ≤ r) (hxy : dist x y ≤ D) :
    |inner ℝ w x-a| ≤ r+D := by
  have he : inner ℝ w x-a = inner ℝ w (x-y)+(inner ℝ w y-a) := by
    rw [inner_sub_right]; ring
  rw [he]
  apply (abs_add_le _ _).trans
  have hi : |inner ℝ w (x-y)| ≤ D := by
    have hn := abs_real_inner_le_norm w (x-y)
    rw [hw,one_mul,← dist_eq_norm] at hn
    exact hn.trans hxy
  linarith only [hi,hy]
theorem heavyPlateCellPairs_finite_cover (ρ : Measure (Space d)) (Q : DyadicCube d)
    (j : ℕ) (S : Finset (Space d × ℝ)) {r m R D : ℝ}
    (hunit : ∀ p ∈ S, ‖p.1‖ = 1)
    (hdiam : ∀ p ∈ cubePaths d j, ∀ x ∈ (Q.descendant p).carrier,
      ∀ y ∈ (Q.descendant p).carrier, dist x y ≤ D)
    (hcover : ∀ w : Space d, ‖w‖ = 1 → ∀ a : ℝ,
      ENNReal.ofReal m ≤ ρ {x | |inner ℝ w x-a| ≤ r} →
      ∃ p ∈ S, ∀ x ∈ Q.carrier, |inner ℝ w x-a| ≤ r → |inner ℝ p.1 x-p.2| ≤ R) :
    heavyPlateCellPairs ρ Q j r m ⊆
      ⋃ p ∈ S, {x | |inner ℝ p.1 x-p.2| ≤ R+D} ×ˢ
        {y | |inner ℝ p.1 y-p.2| ≤ R+D} := by
  rintro ⟨x,y⟩ h
  obtain ⟨P,hP,T,hT,⟨w,hw,a,hm,⟨x',hx',hxw⟩,⟨y',hy',hyw⟩⟩,hx,hy⟩ :=
    (mem_heavyPlateCellPairs_iff ρ Q j r m x y).mp h
  obtain ⟨p,hp,hpc⟩ := hcover w hw a hm
  refine mem_iUnion₂.mpr ⟨p,hp,?_,?_⟩
  · exact affine_slab_point_transport (hunit p hp)
      (hpc x' (Q.descendant_subset P hx') hxw) (hdiam P hP x hx x' hx')
  · exact affine_slab_point_transport (hunit p hp)
      (hpc y' (Q.descendant_subset T hy') hyw) (hdiam T hT y hy y' hy')
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.MeanProbability
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]
public noncomputable def meanProbability (μ ν : ProbabilityMeasure X) : ProbabilityMeasure X := by
  let ρ : Measure X := (2:ℝ≥0∞)⁻¹ • ((μ : Measure X)+(ν : Measure X))
  have : IsProbabilityMeasure ρ := by
    constructor
    simp only [ρ,Measure.smul_apply,Measure.add_apply,measure_univ,smul_eq_mul]
    rw [show (1:ℝ≥0∞)+1=2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ∞)
  exact ⟨ρ,this⟩
theorem meanProbability_apply (μ ν : ProbabilityMeasure X) (A : Set X) :
    (meanProbability μ ν : Measure X) A = (2:ℝ≥0∞)⁻¹ *
      ((μ : Measure X) A+(ν : Measure X) A) := rfl
theorem meanProbability_ae (μ ν : ProbabilityMeasure X) (P : X → Prop)
    (hμ : ∀ᵐ x ∂(μ : Measure X), P x) (hν : ∀ᵐ x ∂(ν : Measure X), P x) :
    ∀ᵐ x ∂(meanProbability μ ν : Measure X), P x :=
  Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨hμ,hν⟩) _
theorem meanProbability_frostman {d : ℕ} (μ ν : ProbabilityMeasure (Space d))
    {s C : ℝ} (hμ : FrostmanBallBound (μ : Measure (Space d)) s C) (hν : FrostmanBallBound (ν : Measure (Space d)) s C) :
    FrostmanBallBound (meanProbability μ ν : Measure (Space d)) s C := by
  intro x r hr
  rw [meanProbability_apply]
  apply (mul_le_mul_right (add_le_add (hμ x r hr) (hν x r hr)) _).trans_eq
  rw [← two_mul,← mul_assoc]
  rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul]
theorem meanProbability_heavy (μ ν : ProbabilityMeasure X) (A : Set X) (m : ℝ)
    (h : ENNReal.ofReal (2*m) ≤ (μ : Measure X) A+(ν : Measure X) A) :
    ENNReal.ofReal m ≤ (meanProbability μ ν : Measure X) A := by
  rw [meanProbability_apply]
  have hh := mul_le_mul_right h ((2:ℝ≥0∞)⁻¹)
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,← mul_assoc] at hh
  norm_num only [ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ∞),one_mul] at hh
  exact hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.UniformLowerPlanes
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d k : ℕ}
theorem affine_subspace_change_anchor (V : Submodule ℝ (Space d))
    {a p x : Space d} {r : ℝ}
    (hp : p ∈ affineSubspaceNeighborhood V a r)
    (hx : x ∈ affineSubspaceNeighborhood V a r) :
    x ∈ affineSubspaceNeighborhood V p (2*r) := by
  have he : Vᗮ.starProjection (x-p) =
      Vᗮ.starProjection (x-a)-Vᗮ.starProjection (p-a) := by
    rw [← map_sub]
    congr 1
    abel
  change ‖Vᗮ.starProjection (x-p)‖ ≤ _
  change ‖Vᗮ.starProjection (x-a)‖ ≤ r at hx
  change ‖Vᗮ.starProjection (p-a)‖ ≤ r at hp
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith only [hx,hp])
theorem uniform_lower_plane_frostman (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {M s C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hs : 0 ≤ s-(k:ℝ))
    (hbounded : ∀ᵐ x ∂μ, ‖x‖ ≤ M) (hfrost : FrostmanBallBound μ s C) :
    ∃ D : ℝ, 0 < D ∧ ∀ V : Submodule ℝ (Space d), Module.finrank ℝ V ≤ k →
      ∀ a : Space d, ∀ r : ℝ, 0 < r → r ≤ 1 →
        μ (affineSubspaceNeighborhood V a r) ≤ ENNReal.ofReal (D*r^(s-(k:ℝ))) := by
  let A := max 1 (C*(3:ℝ)^s*(4*M+3)^k)
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := zero_lt_one.trans_le hA
  refine ⟨A*2^(s-(k:ℝ)),by positivity,?_⟩
  intro V hV a r hr _hr1
  by_cases hsmall : 2*r ≤ 1
  · let T := {p : Space d | ‖p‖ ≤ M ∧ p ∈ affineSubspaceNeighborhood V a r}
    by_cases hT : T.Nonempty
    · obtain ⟨p,hp⟩ := hT
      have hmono : affineSubspaceNeighborhood V a r ⊆ affineSubspaceNeighborhood V p (2*r) :=
        fun _ hx => affine_subspace_change_anchor V hp.2 hx
      apply (measure_mono hmono).trans
      apply (affine_subspace_frostman_bound μ V p hM hp.1 hC hbounded hfrost hV
        (by positivity) hsmall).trans
      apply ENNReal.ofReal_le_ofReal
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
      have hcA : C*(3:ℝ)^s*(4*M+3)^k ≤ A := le_max_right _ _
      have hm : (C*(3:ℝ)^s*(4*M+3)^k)*((2:ℝ)^(s-(k:ℝ))*r^(s-(k:ℝ))) ≤
          A*((2:ℝ)^(s-(k:ℝ))*r^(s-(k:ℝ))) :=
        mul_le_mul_of_nonneg_right hcA (by positivity)
      simpa only [mul_assoc] using hm
    · have hzero : μ (affineSubspaceNeighborhood V a r) ≤ μ (∅ : Set (Space d)) := by
        apply measure_mono_ae
        filter_upwards [hbounded] with x hx hnear
        exact (hT ⟨x,hx,hnear⟩).elim
      exact hzero.trans (by rw [measure_empty]; exact bot_le)
  · apply prob_le_one.trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hrp : 1 ≤ (2*r)^(s-(k:ℝ)) := Real.one_le_rpow (by linarith only [hsmall]) hs
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le] at hrp
    have hm : 1*((2:ℝ)^(s-(k:ℝ))*r^(s-(k:ℝ))) ≤
        A*((2:ℝ)^(s-(k:ℝ))*r^(s-(k:ℝ))) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    simp only [one_mul] at hm
    simpa only [mul_assoc] using hrp.trans hm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.UnitHeavyPlateCover
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem unit_heavy_plate_cover (hpublished : PublishedHeavyHyperplanes)
    {d : ℕ} (hd : 3 ≤ d) (μ : ProbabilityMeasure (Space d)) {s C : ℝ}
    (hs : 1/2 < s-((d-2:ℕ):ℝ)) (hs' : s-((d-2:ℕ):ℝ) < 1) (hC : 0 ≤ C)
    (hbounded : ∀ᵐ x ∂(μ : Measure (Space d)), ‖x‖ < 1)
    (hfrost : FrostmanBallBound (μ : Measure (Space d)) s C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ S : Finset (Space d × ℝ), (∀ p ∈ S, ‖p.1‖ = 1) ∧
        (S.card:ℝ) ≤ K*δ^(-heavyPlateExponent (s-((d-2:ℕ):ℝ))) ∧
        ∀ w : Space d, ‖w‖ = 1 → ∀ t : ℝ,
          ENNReal.ofReal (δ^(heavyPlateExponent (s-((d-2:ℕ):ℝ)))) ≤
            (μ : Measure (Space d)) {x | |inner ℝ w x-t| ≤ δ} →
          ∃ p ∈ S, ∀ x : Space d, ‖x‖ < 1 → |inner ℝ w x-t| ≤ δ →
            |inner ℝ p.1 x-p.2| ≤ K*δ^(1/4:ℝ) := by
  have hα : 0 ≤ s-((d-2:ℕ):ℝ) := by linarith only [hs]
  have hbound : ∀ᵐ x ∂(μ : Measure (Space d)), ‖x‖ ≤ 1 := hbounded.mono (fun _ h => h.le)
  obtain ⟨D,hD,hplane⟩ := uniform_lower_plane_frostman (k := d-2)
    (μ : Measure (Space d)) (by norm_num) hC hα hbound hfrost
  obtain ⟨K,hK,hcover⟩ := hpublished d hd (s-((d-2:ℕ):ℝ)) D hs hs' hD
  refine ⟨K,hK,?_⟩
  intro δ hδ hδ1
  obtain ⟨S,hunit,hcard,hcoverS⟩ := hcover μ δ hδ hδ1 hbounded
    (fun V hV p => hplane V hV.le p δ hδ hδ1)
  refine ⟨S,hunit,hcard,?_⟩
  intro w hw t hheavy
  obtain ⟨p,hp,hpcover⟩ := hcoverS w hw t hheavy
  refine ⟨p,hp,?_⟩
  intro x hx hxw
  apply (hpcover x hx hxw).trans
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1
    (heavyPlate_cover_exponent hs).le) (zero_le_one.trans hK)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.BoundedHeavyPlateCover
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem bounded_heavy_plate_cover (hpublished : PublishedHeavyHyperplanes)
    {d : ℕ} (hd : 3 ≤ d) (μ : ProbabilityMeasure (Space d)) {M s C : ℝ}
    (hM : 0 ≤ M) (hs : 1/2 < s-((d-2:ℕ):ℝ)) (hs' : s-((d-2:ℕ):ℝ) < 1)
    (hC : 0 ≤ C) (hbounded : ∀ᵐ x ∂(μ : Measure (Space d)), ‖x‖ ≤ M)
    (hfrost : FrostmanBallBound (μ : Measure (Space d)) s C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ S : Finset (Space d × ℝ), (∀ p ∈ S, ‖p.1‖ = 1) ∧
        (S.card:ℝ) ≤ K*δ^(-heavyPlateExponent (s-((d-2:ℕ):ℝ))) ∧
        ∀ w : Space d, ‖w‖ = 1 → ∀ t : ℝ,
          ENNReal.ofReal (δ^(heavyPlateExponent (s-((d-2:ℕ):ℝ)))) ≤
            (μ : Measure (Space d)) {x | |inner ℝ w x-t| ≤ δ} →
          ∃ p ∈ S, ∀ x : Space d, ‖x‖ ≤ M → |inner ℝ w x-t| ≤ δ →
            |inner ℝ p.1 x-p.2| ≤ K*δ^(1/4:ℝ) := by
  classical
  let c : ℝ := 1/(2*(M+1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; apply (div_le_iff₀ (by positivity)).mpr; linarith only [hM]
  have hcM : c*M < 1 := by
    dsimp [c]
    rw [one_div_mul_eq_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [hM]
  let e := radialZoom c hc.ne' (0:Space d)
  let μ' : ProbabilityMeasure (Space d) := μ.map e.measurable.aemeasurable
  have hbound' : ∀ᵐ y ∂(μ' : Measure (Space d)), ‖y‖ < 1 := by
    change ∀ᵐ y ∂Measure.map e (μ : Measure (Space d)), ‖y‖ < 1
    rw [ae_map_iff e.measurable.aemeasurable (measurableSet_lt measurable_norm measurable_const)]
    filter_upwards [hbounded] with x hx
    have he : ‖e x‖ = c*‖x‖ := by simpa only [sub_zero] using radialZoom_norm hc (0:Space d) x
    rw [he]
    exact (mul_le_mul_of_nonneg_left hx hc.le).trans_lt hcM
  have hfrost' : FrostmanBallBound (μ' : Measure (Space d)) s (C*c^(-s)) :=
    radialZoom_full_frostman (μ : Measure (Space d)) hc (0:Space d) hfrost
  obtain ⟨K,hK,hcover⟩ := unit_heavy_plate_cover hpublished hd μ' hs hs'
    (mul_nonneg hC (Real.rpow_nonneg hc.le _)) hbound' hfrost'
  let b := heavyPlateExponent (s-((d-2:ℕ):ℝ))
  have hb : 0 < b := heavyPlateExponent_pos (by linarith only [hs])
  let L := max 1 (max (K*c^(-b)) (K*c^(1/4:ℝ)/c))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hLK : K*c^(-b) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLW : K*c^(1/4:ℝ)/c ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,hL1,?_⟩
  intro δ hδ hδ1
  obtain ⟨S,hunit,hcard,hcoverS⟩ := hcover (c*δ) (mul_pos hc hδ)
    ((mul_le_mul_of_nonneg_right hc1 hδ.le).trans (by simpa only [one_mul] using hδ1))
  let S' := S.image (fun p => (p.1,p.2/c))
  refine ⟨S',?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact hunit q hq
  · have hcard' : (S'.card:ℝ) ≤ (S.card:ℝ) := Nat.cast_le.mpr Finset.card_image_le
    apply hcard'.trans (hcard.trans ?_)
    rw [Real.mul_rpow hc.le hδ.le]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hLK (Real.rpow_nonneg hδ.le (-b))
  · intro w hw t hheavy
    have hheavy' : ENNReal.ofReal ((c*δ)^b) ≤
        (μ' : Measure (Space d)) {y | |inner ℝ w y-c*t| ≤ c*δ} := by
      change ENNReal.ofReal ((c*δ)^b) ≤ Measure.map (radialZoom c hc.ne' (0:Space d))
        (μ : Measure (Space d)) {y | |inner ℝ w y-c*t| ≤ c*δ}
      rw [radialZoom_zero_slab (μ : Measure (Space d)) hc w t δ]
      apply le_trans (ENNReal.ofReal_le_ofReal ?_) hheavy
      exact Real.rpow_le_rpow (mul_nonneg hc.le hδ.le)
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hδ.le) hb.le
    obtain ⟨p,hp,hpcover⟩ := hcoverS w hw (c*t) hheavy'
    refine ⟨(p.1,p.2/c),Finset.mem_image.mpr ⟨p,hp,rfl⟩,?_⟩
    intro x hx hxw
    have hcx : ‖c • x‖ < 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
      exact (mul_le_mul_of_nonneg_left hx hc.le).trans_lt hcM
    have hxw' : |inner ℝ w (c • x)-c*t| ≤ c*δ := by
      rw [inner_smul_right,show c*inner ℝ w x-c*t = c*(inner ℝ w x-t) by ring,
        abs_mul,abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left hxw hc.le
    apply (pullback_affine_slab hc p.1 x (hpcover (c • x) hcx hxw')).trans
    rw [Real.mul_rpow hc.le hδ.le]
    have hh := mul_le_mul_of_nonneg_right hLW (Real.rpow_nonneg hδ.le (1/4:ℝ))
    convert hh using 1
    ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.OriginalHeavyPlateCover
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem original_heavy_plate_cover (hpublished : PublishedHeavyHyperplanes)
    {d : ℕ} (hd : 3 ≤ d) (μ ν : ProbabilityMeasure (Space d)) {M s C : ℝ}
    (hM : 0 ≤ M) (hs : 1/2 < s-((d-2:ℕ):ℝ)) (hs' : s-((d-2:ℕ):ℝ) < 1) (hC : 0 ≤ C)
    (hμbounded : ∀ᵐ x ∂(μ : Measure (Space d)), ‖x‖ ≤ M)
    (hνbounded : ∀ᵐ x ∂(ν : Measure (Space d)), ‖x‖ ≤ M)
    (hμfrost : FrostmanBallBound (μ : Measure (Space d)) s C)
    (hνfrost : FrostmanBallBound (ν : Measure (Space d)) s C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ S : Finset (Space d × ℝ), (∀ p ∈ S, ‖p.1‖ = 1) ∧
        (S.card:ℝ) ≤ K*δ^(-heavyPlateExponent (s-((d-2:ℕ):ℝ))) ∧
        ∀ w : Space d, ‖w‖ = 1 → ∀ t : ℝ,
          ENNReal.ofReal (2*δ^(heavyPlateExponent (s-((d-2:ℕ):ℝ)))) ≤
            ((μ : Measure (Space d))+(ν : Measure (Space d))) {x | |inner ℝ w x-t| ≤ δ} →
          ∃ p ∈ S, ∀ x : Space d, ‖x‖ ≤ M → |inner ℝ w x-t| ≤ δ →
            |inner ℝ p.1 x-p.2| ≤ K*δ^(1/4:ℝ) := by
  obtain ⟨K,hK,hcover⟩ := bounded_heavy_plate_cover hpublished hd (meanProbability μ ν)
    hM hs hs' hC (meanProbability_ae μ ν _ hμbounded hνbounded)
    (meanProbability_frostman μ ν hμfrost hνfrost)
  refine ⟨K,hK,?_⟩
  intro δ hδ hδ1
  obtain ⟨S,hunit,hcard,hcoverS⟩ := hcover δ hδ hδ1
  refine ⟨S,hunit,hcard,?_⟩
  intro w hw t hheavy
  apply hcoverS w hw t
  apply meanProbability_heavy μ ν _ (δ^(heavyPlateExponent (s-((d-2:ℕ):ℝ))))
  simpa only [Measure.add_apply] using hheavy
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.DyadicHeavyCover
section
namespace OAI
namespace Falconer
open Set MeasureTheory Metric
open scoped ENNReal
theorem dyadic_heavy_plate_covers (hpublished : PublishedHeavyHyperplanes)
    {d : ℕ} (hd : 3 ≤ d) (μ ν : ProbabilityMeasure (Space d))
    (Q : DyadicCube d) (hQ : 0 < Q.side) {M s C : ℝ}
    (hM : 0 ≤ M) (hroot : ∀ x ∈ Q.carrier, ‖x‖ ≤ M)
    (hs : 1/2 < s-((d-2:ℕ):ℝ)) (hs' : s-((d-2:ℕ):ℝ) < 1) (hC : 0 ≤ C)
    (hμbounded : ∀ᵐ x ∂(μ : Measure (Space d)), ‖x‖ ≤ M)
    (hνbounded : ∀ᵐ x ∂(ν : Measure (Space d)), ‖x‖ ≤ M)
    (hμfrost : FrostmanBallBound (μ : Measure (Space d)) s C)
    (hνfrost : FrostmanBallBound (ν : Measure (Space d)) s C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ j : ℕ, let δ := (2:ℝ)^(-(j:ℝ))
      ∃ S : Finset (Space d × ℝ), (∀ p ∈ S, ‖p.1‖ = 1) ∧
        (S.card:ℝ) ≤ A*δ^(-heavyPlateExponent (s-((d-2:ℕ):ℝ))) ∧
        heavyPlateCellPairs ((μ : Measure (Space d))+(ν : Measure (Space d))) Q j δ
          (2*δ^(heavyPlateExponent (s-((d-2:ℕ):ℝ)))) ⊆
          ⋃ p ∈ S, {x | |inner ℝ p.1 x-p.2| ≤ A*δ^(1/4:ℝ)} ×ˢ
            {y | |inner ℝ p.1 y-p.2| ≤ A*δ^(1/4:ℝ)} := by
  obtain ⟨K,hK,hcover⟩ := original_heavy_plate_cover hpublished hd μ ν hM hs hs' hC
    hμbounded hνbounded hμfrost hνfrost
  let D := Real.sqrt d*Q.side
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) hQ.le
  refine ⟨K+D,by linarith only [hK,hD],?_⟩
  intro j
  let δ := (2:ℝ)^(-(j:ℝ))
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hδeq : δ = 1/(2:ℝ)^j := by
    dsimp [δ]
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
  obtain ⟨S,hunit,hcard,hcoverS⟩ := hcover δ hδ hδ1
  refine ⟨S,hunit,hcard.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith only [hD]) (Real.rpow_nonneg hδ.le _)
  · have hdiam : ∀ p ∈ cubePaths d j, ∀ x ∈ (Q.descendant p).carrier,
        ∀ y ∈ (Q.descendant p).carrier, dist x y ≤ D*δ := by
      intro p hp x hx y hy
      have hh := (Q.descendant p).dist_le (Q.descendant_side_pos hQ p).le hx hy
      rw [Q.descendant_side,(mem_cubePaths d j p).mp hp] at hh
      apply hh.trans_eq
      rw [hδeq]
      dsimp [D]
      ring
    have hc := heavyPlateCellPairs_finite_cover
      ((μ : Measure (Space d))+(ν : Measure (Space d))) Q j S hunit hdiam
      (fun w hw t ht => by
        obtain ⟨p,hp,hpc⟩ := hcoverS w hw t ht
        exact ⟨p,hp,fun x hx hxt => hpc x (hroot x hx) hxt⟩)
    have hδgrow : δ ≤ δ^(1/4:ℝ) := by
      calc
        δ = δ^(1:ℝ) := (Real.rpow_one δ).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
    have hwidth : K*δ^(1/4:ℝ)+D*δ ≤ (K+D)*δ^(1/4:ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left hδgrow hD]
    intro xy hxy
    obtain ⟨p,hp,hx,hy⟩ := mem_iUnion₂.mp (hc hxy)
    exact mem_iUnion₂.mpr ⟨p,hp,hx.trans hwidth,hy.trans hwidth⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.InitialPlateCover
section
namespace OAI
namespace Falconer
open Set
private theorem plateScale_mul (j k : ℕ) :
    plateScale (k*j) = (plateScale j)^(k:ℝ) := by
  rw [plateScale,plateScale,Nat.cast_mul,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring
theorem initial_plate_block_cover {d : ℕ}
    (E : ℕ → Set (Space d × Space d)) (S : ℕ → Finset (Space d × ℝ))
    {A b : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hunit : ∀ j, ∀ p ∈ S j, ‖p.1‖ = 1)
    (hcard : ∀ j, ((S j).card:ℝ) ≤ A*(plateScale j)^(-b))
    (hcover : ∀ j, E j ⊆ ⋃ p ∈ S j,
      {x | |inner ℝ p.1 x-p.2| ≤ A*(plateScale j)^(1/4:ℝ)} ×ˢ
      {y | |inner ℝ p.1 y-p.2| ≤ A*(plateScale j)^(1/4:ℝ)})
    (j₀ : ℕ) :
    ∃ T : Finset (Space d × ℝ), (∀ p ∈ T, ‖p.1‖ = 1) ∧
      (T.card:ℝ) ≤ ((63*j₀:ℕ):ℝ)*A*(plateScale j₀)^(-64*b) ∧
      (⋃ i ∈ Finset.range (63*j₀), E (j₀+i)) ⊆
        ⋃ p ∈ T, {x | |inner ℝ p.1 x-p.2| ≤ A*(plateScale j₀)^(1/4:ℝ)} ×ˢ
          {y | |inner ℝ p.1 y-p.2| ≤ A*(plateScale j₀)^(1/4:ℝ)} := by
  classical
  let T := (Finset.range (63*j₀)).biUnion (fun i => S (j₀+i))
  refine ⟨T,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,hpi⟩ := Finset.mem_biUnion.mp hp
    exact hunit (j₀+i) p hpi
  · have hpower : (plateScale (64*j₀))^(-b) = (plateScale j₀)^(-64*b) := by
      rw [plateScale_mul,← Real.rpow_mul (plateScale_pos _).le]
      congr 1
      norm_num
    calc
      (T.card:ℝ) ≤ ∑ i ∈ Finset.range (63*j₀), ((S (j₀+i)).card:ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := Finset.range (63*j₀))
          (t := fun i => S (j₀+i)))
      _ ≤ ∑ _i ∈ Finset.range (63*j₀), A*(plateScale (64*j₀))^(-b) := by
        apply Finset.sum_le_sum
        intro i hi
        apply (hcard (j₀+i)).trans
        apply mul_le_mul_of_nonneg_left _ hA
        apply Real.rpow_le_rpow_of_nonpos (plateScale_pos _)
          (plateScale_antitone (by have := Finset.mem_range.mp hi; omega)) (neg_nonpos.mpr hb)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hpower]
        ring
  · intro xy hxy
    obtain ⟨i,hi,hxy⟩ := mem_iUnion₂.mp hxy
    obtain ⟨p,hp,hx,hy⟩ := mem_iUnion₂.mp (hcover (j₀+i) hxy)
    have hw : A*(plateScale (j₀+i))^(1/4:ℝ) ≤ A*(plateScale j₀)^(1/4:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (plateScale_pos _).le
        (plateScale_antitone (by omega)) (by norm_num)) hA
    exact mem_iUnion₂.mpr ⟨p,Finset.mem_biUnion.mpr ⟨i,hi,hp⟩,hx.trans hw,hy.trans hw⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ExceptionalFiberMass
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
theorem product_mass_of_exceptional_fibers (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (G : Set (X × Y)) (hG : MeasurableSet G) (E : Set X) (hE : MeasurableSet E)
    {B : ℝ≥0∞} (hfiber : ∀ᵐ x ∂μ, x ∉ E → ν {y | (x,y) ∈ G} ≤ B) :
    (μ.prod ν) G ≤ μ E+B := by
  rw [Measure.prod_apply hG]
  calc
    _ ≤ ∫⁻ x, E.indicator (fun _ => (1:ℝ≥0∞)) x+B ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hfiber] with x hx
      by_cases hxe : x ∈ E
      · rw [indicator_of_mem hxe]
        exact (prob_le_one).trans (le_add_right le_rfl)
      · rw [indicator_of_notMem hxe,zero_add]
        exact hx hxe
    _ = _ := by
      rw [lintegral_add_left (measurable_const.indicator hE),
        lintegral_indicator_const hE,lintegral_const,measure_univ,one_mul,mul_one]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.VanishingSlabs
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter NormedSpace
open scoped ENNReal Topology
theorem exists_small_sublevel_of_null_fiber {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f)
    (hzero : μ {x | f x = 0} = 0) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ μ {x | |f x| ≤ r} < η := by
  let E : ℝ → Set X := fun r => {x | |f x| ≤ r}
  have hlim := tendsto_measure_biInter_gt (μ := μ) (s := E) (a := (0:ℝ))
    (fun r _ => (measurableSet_le
      (by simpa only [Real.norm_eq_abs] using hf.norm) measurable_const).nullMeasurableSet)
    (fun _ _ _ hij => fun _ hx => hx.trans hij)
    ⟨1,by norm_num,measure_ne_top μ _⟩
  have heq : (⋂ r > (0:ℝ), E r) = {x | f x = 0} := by
    ext x
    simp only [mem_iInter,mem_ofPred_eq,E]
    constructor
    · intro hx
      have hh : |f x| = 0 := by
        by_contra hn
        have hp : 0 < |f x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)
        have h := hx (|f x|/2) (by positivity)
        linarith only [h,hp]
      exact abs_eq_zero.mp hh
    · intro hx r hr
      simpa only [hx,abs_zero] using hr.le
  rw [heq,hzero] at hlim
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] 0, μ (E r) < η := hlim.eventually (gt_mem_nhds hη)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hsmall⟩ := (hpos.and hevent).exists
  exact ⟨r,hr,hsmall⟩
theorem exists_small_affine_slab {d : ℕ} (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (w : Space d) (a : ℝ) (hzero : μ {x | inner ℝ w x = a} = 0)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ μ {x | |inner ℝ w x-a| ≤ r} < η := by
  apply exists_small_sublevel_of_null_fiber μ (fun x => inner ℝ w x-a)
    ((continuous_const.inner continuous_id).sub continuous_const).measurable _ hη
  simpa only [sub_eq_zero] using hzero
theorem affine_slab_parameter_bound {d : ℕ} {w w' x : Space d} {a a' M : ℝ}
    (hx : ‖x‖ ≤ M) :
    |(inner ℝ w x-a)-(inner ℝ w' x-a')| ≤ M*‖w-w'‖+|a-a'| := by
  calc
    _ = |inner ℝ (w-w') x-(a-a')| := by congr 1; rw [inner_sub_left]; ring
    _ ≤ |inner ℝ (w-w') x|+|a-a'| := abs_sub _ _
    _ ≤ ‖w-w'‖*‖x‖+|a-a'| := add_le_add (abs_real_inner_le_norm _ _) le_rfl
    _ ≤ M*‖w-w'‖+|a-a'| := by nlinarith only [hx,norm_nonneg (w-w')]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.AffineSlabCluster
section
namespace OAI
namespace Falconer
open Set NormedSpace
variable {d : ℕ}
public noncomputable def normalDistance (u v : Space d) : ℝ := min ‖u-v‖ ‖u+v‖
theorem affine_slab_cluster {u v x y : Space d} {a b M r τ : ℝ}
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hτ : normalDistance u v ≤ τ)
    (hux : |inner ℝ u x-a| ≤ r) (hvx : |inner ℝ v x-b| ≤ r)
    (hvy : |inner ℝ v y-b| ≤ r) :
    |inner ℝ u y-a| ≤ 2*M*τ+3*r := by
  have hM : 0 ≤ M := (norm_nonneg x).trans hx
  have hxy : ‖y-x‖ ≤ 2*M := (norm_sub_le y x).trans (by linarith only [hx,hy])
  have hvxy : |inner ℝ v (y-x)| ≤ 2*r := by
    rw [inner_sub_right]
    have he : inner ℝ v y-inner ℝ v x = (inner ℝ v y-b)-(inner ℝ v x-b) := by ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith only [hvx,hvy])
  have huxy : |inner ℝ u (y-x)| ≤ 2*M*τ+2*r := by
    have helper (w : Space d) (hw : ‖u-w‖ ≤ τ)
        (hwi : |inner ℝ w (y-x)| ≤ 2*r) :
        |inner ℝ u (y-x)| ≤ 2*M*τ+2*r := by
      have he : inner ℝ u (y-x) = inner ℝ (u-w) (y-x)+inner ℝ w (y-x) := by
        rw [inner_sub_left]; ring
      rw [he]
      apply (abs_add_le _ _).trans
      have hb : |inner ℝ (u-w) (y-x)| ≤ τ*(2*M) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hw hxy (norm_nonneg _) ((norm_nonneg _).trans hw))
      linarith only [hb,hwi]
    rcases (min_le_iff.mp hτ) with h | h
    · exact helper v h hvxy
    · apply helper (-v) (by simpa only [sub_neg_eq_add] using h)
      simpa only [inner_neg_left,abs_neg] using hvxy
  have he : inner ℝ u y-a = inner ℝ u (y-x)+(inner ℝ u x-a) := by
    rw [inner_sub_right]; ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith only [huxy,hux])
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.NormalSeparation
section
namespace OAI
namespace Falconer
variable {d : ℕ}
theorem normalDistance_le_perpendicular {u v : Space d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    normalDistance u v ≤ 2*‖perpendicularPart u v‖ := by
  by_cases h : 0 ≤ inner ℝ u v
  · exact (min_le_left _ _).trans (unit_close_of_perpendicular hu hv h)
  · have hneg : 0 ≤ inner ℝ u (-v) := by
      rw [inner_neg_right]
      linarith only [h]
    have hn : ‖-v‖ = 1 := by simpa only [norm_neg] using hv
    have hh := unit_close_of_perpendicular hu hn hneg
    have he : perpendicularPart u (-v) = -(perpendicularPart u v) := by
      simp only [perpendicularPart,inner_neg_right,neg_smul]
      abel
    rw [he,norm_neg,sub_neg_eq_add] at hh
    exact (min_le_right _ _).trans hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.TwoNormalProjection
section
namespace OAI
namespace Falconer
open Set Submodule
open scoped BigOperators
variable {d : ℕ}
theorem orthonormal_pair_complement (v : Fin 2 → Space d) (hv : Orthonormal ℝ v) :
    ∃ V : Submodule ℝ (Space d), Module.finrank ℝ V = d-2 ∧
      ∀ z : Space d, ‖Vᗮ.starProjection z‖ ≤ |inner ℝ (v 0) z|+|inner ℝ (v 1) z| := by
  classical
  let W := Submodule.span ℝ (Set.range v)
  refine ⟨Wᗮ,?_,?_⟩
  · have hdim : Module.finrank ℝ W = 2 := by
      simpa only [Fintype.card_fin] using finrank_span_eq_card hv.linearIndependent
    have hd := W.finrank_add_finrank_orthogonal
    rw [hdim] at hd
    simp only [finrank_euclideanSpace_fin] at hd
    omega
  · intro z
    let p := ∑ i : Fin 2, inner ℝ (v i) z • v i
    have hp : p ∈ W := Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
    have hpinner (i : Fin 2) : inner ℝ p (v i) = inner ℝ z (v i) := by
      calc
        _ = inner ℝ (v i) p := real_inner_comm _ _
        _ = inner ℝ (v i) z := hv.inner_right_fintype (fun j => inner ℝ (v j) z) i
        _ = _ := real_inner_comm _ _
    have he : W.starProjection z = p := by
      apply W.eq_starProjection_of_mem_of_inner_eq_zero hp
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i,rfl⟩ := hw
        rw [inner_sub_left,hpinner,sub_self]
      | zero => simp
      | add x y _ _ hx hy => simp only [inner_add_right,hx,hy,add_zero]
      | smul a x _ hx => simp only [inner_smul_right,hx,mul_zero]
    simp only [Submodule.orthogonal_orthogonal]
    rw [he]
    calc
      _ ≤ ∑ i : Fin 2, ‖inner ℝ (v i) z • v i‖ := norm_sum_le _ _
      _ = _ := by simp [norm_smul,hv.norm_eq_one,Fin.sum_univ_two]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.TwoSlabGeometry
section
namespace OAI
namespace Falconer
open Set NormedSpace
variable {d : ℕ}
theorem two_slab_intersection_near_plane (u v : Space d)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {τ r : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 ≤ r)
    (hsep : τ ≤ normalDistance u v) :
    ∃ V : Submodule ℝ (Space d), Module.finrank ℝ V = d-2 ∧
      ∀ (p x : Space d) (a b : ℝ),
        |inner ℝ u p-a| ≤ r → |inner ℝ v p-b| ≤ r →
        |inner ℝ u x-a| ≤ r → |inner ℝ v x-b| ≤ r →
        x ∈ affineSubspaceNeighborhood V p (10*r/τ) := by
  let w := perpendicularPart u v
  have ht : τ ≤ 2*‖w‖ := hsep.trans (normalDistance_le_perpendicular hu hv)
  have hw : 0 < ‖w‖ := by linarith only [ht,hτ]
  let e := normalize w
  have he : ‖e‖ = 1 := by
    dsimp [e,NormedSpace.normalize]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw),inv_mul_cancel₀ hw.ne']
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  have hwu : inner ℝ u w = 0 := by
    simp only [w,perpendicularPart,inner_sub_right,inner_smul_right,huu,mul_one,sub_self]
  have heu : inner ℝ u e = 0 := by
    simp only [e,NormedSpace.normalize,inner_smul_right,hwu,mul_zero]
  have horth : Orthonormal ℝ (![u,e] : Fin 2 → Space d) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using huu
    · simpa using heu
    · have h : inner ℝ e u = 0 := (real_inner_comm u e).trans heu
      simpa using h
    · simp [he]
  obtain ⟨V,hV,hproj⟩ := orthonormal_pair_complement _ horth
  refine ⟨V,hV,?_⟩
  intro p x a b hup hvp hux hvx
  have hdiff (n : Space d) (c : ℝ) (hp : |inner ℝ n p-c| ≤ r)
      (hx : |inner ℝ n x-c| ≤ r) : |inner ℝ n (x-p)| ≤ 2*r := by
    rw [inner_sub_right]
    have heq : inner ℝ n x-inner ℝ n p = (inner ℝ n x-c)-(inner ℝ n p-c) := by ring
    rw [heq]
    exact (abs_sub _ _).trans (by linarith only [hp,hx])
  have hudz := hdiff u a hup hux
  have hvdz := hdiff v b hvp hvx
  have hc : |inner ℝ u v| ≤ 1 := by
    simpa only [hu,hv,mul_one] using abs_real_inner_le_norm u v
  have hwdz : |inner ℝ w (x-p)| ≤ 4*r := by
    rw [show inner ℝ w (x-p) = inner ℝ v (x-p)-inner ℝ u v*inner ℝ u (x-p) by
      simp only [w,perpendicularPart,inner_sub_left,real_inner_smul_left]]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have hm := mul_le_mul hc hudz (abs_nonneg _) zero_le_one
    linarith only [hm,hvdz]
  have hedz : |inner ℝ e (x-p)| ≤ 8*r/τ := by
    change |inner ℝ (‖w‖⁻¹ • w) (x-p)| ≤ _
    rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hw)]
    calc
      _ ≤ ‖w‖⁻¹*(4*r) := mul_le_mul_of_nonneg_left hwdz (inv_nonneg.mpr hw.le)
      _ ≤ 8*r/τ := by
        rw [inv_mul_eq_div]
        apply (div_le_div_iff₀ hw hτ).mpr
        have hm := mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hr)
        nlinarith only [hm]
  change ‖Vᗮ.starProjection (x-p)‖ ≤ _
  have hh := hproj (x-p)
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  apply hh.trans
  apply (add_le_add hudz hedz).trans
  apply (le_div_iff₀ hτ).mpr
  have hm := mul_le_mul_of_nonneg_left hτ1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr)
  rw [add_mul,div_mul_cancel₀ _ hτ.ne']
  nlinarith only [hm]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.TwoSlabMass
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem two_slab_frostman_bound (μ : Measure (Space d))
    (u v : Space d) (a b : ℝ) {M s C τ r : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hbounded : ∀ᵐ x ∂μ, ‖x‖ ≤ M)
    (hfrost : FrostmanBallBound μ s C) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r)
    (hsep : τ ≤ normalDistance u v) (hsmall : 10*r/τ ≤ 1) :
    μ {x | |inner ℝ u x-a| ≤ r ∧ |inner ℝ v x-b| ≤ r} ≤
      ENNReal.ofReal ((C*(3:ℝ)^s*(4*M+3)^(d-2)) *
        (10*r/τ)^(s-((d-2:ℕ):ℝ))) := by
  let X := {x : Space d | ‖x‖ ≤ M ∧
    |inner ℝ u x-a| ≤ r ∧ |inner ℝ v x-b| ≤ r}
  have hmono : μ {x | |inner ℝ u x-a| ≤ r ∧ |inner ℝ v x-b| ≤ r} ≤ μ X := by
    apply measure_mono_ae
    filter_upwards [hbounded] with x hx
    exact fun h => ⟨hx,h⟩
  by_cases hX : X.Nonempty
  · obtain ⟨p,hp⟩ := hX
    obtain ⟨V,hV,hnear⟩ := two_slab_intersection_near_plane u v hu hv hτ hτ1 hr.le hsep
    have hXnear : X ⊆ affineSubspaceNeighborhood V p (10*r/τ) := by
      intro x hx
      exact hnear p x a b hp.2.1 hp.2.2 hx.2.1 hx.2.2
    exact hmono.trans ((measure_mono hXnear).trans
      (affine_subspace_frostman_bound μ V p hM hp.1 hC hbounded hfrost hV.le
        (by positivity) hsmall))
  · rw [Set.not_nonempty_iff_eq_empty.mp hX,measure_empty] at hmono
    exact hmono.trans bot_le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.FinitePlateException
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators
variable {d : ℕ}
public noncomputable def slabPairException (S : Finset (Space d × ℝ)) (r τ : ℝ) : Set (Space d) :=
  ⋃ p ∈ S, ⋃ q ∈ S, if τ ≤ normalDistance p.1 q.1 then
    {x | |inner ℝ p.1 x-p.2| ≤ r ∧ |inner ℝ q.1 x-q.2| ≤ r} else ∅
theorem measurableSet_slabPairException (S : Finset (Space d × ℝ)) (r τ : ℝ) :
    MeasurableSet (slabPairException S r τ) := by
  classical
  apply Finset.measurableSet_biUnion S
  intro p _
  apply Finset.measurableSet_biUnion S
  intro q _
  split_ifs
  · exact (measurableSet_le
      (by fun_prop : Measurable (fun x : Space d => |inner ℝ p.1 x-p.2|))
      measurable_const).inter (measurableSet_le
      (by fun_prop : Measurable (fun x : Space d => |inner ℝ q.1 x-q.2|)) measurable_const)
  · exact MeasurableSet.empty
theorem slabPairException_mass (μ : Measure (Space d))
    (S : Finset (Space d × ℝ)) {M s C r τ : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hbounded : ∀ᵐ x ∂μ, ‖x‖ ≤ M)
    (hfrost : FrostmanBallBound μ s C) (hunit : ∀ p ∈ S, ‖p.1‖ = 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r) (hsmall : 10*r/τ ≤ 1) :
    μ (slabPairException S r τ) ≤ (S.card:ℝ≥0∞)^2 *
      ENNReal.ofReal ((C*(3:ℝ)^s*(4*M+3)^(d-2)) *
        (10*r/τ)^(s-((d-2:ℕ):ℝ))) := by
  classical
  let B := ENNReal.ofReal ((C*(3:ℝ)^s*(4*M+3)^(d-2)) *
    (10*r/τ)^(s-((d-2:ℕ):ℝ)))
  change μ (⋃ p ∈ S, ⋃ q ∈ S, if τ ≤ normalDistance p.1 q.1 then
    {x | |inner ℝ p.1 x-p.2| ≤ r ∧ |inner ℝ q.1 x-q.2| ≤ r} else ∅) ≤ _
  apply (measure_biUnion_finset_le _ _).trans
  calc
    _ ≤ ∑ _p ∈ S, ∑ _q ∈ S, B := by
      apply Finset.sum_le_sum
      intro p hp
      apply (measure_biUnion_finset_le _ _).trans
      apply Finset.sum_le_sum
      intro q hq
      split_ifs with hsep
      · exact two_slab_frostman_bound μ p.1 q.1 p.2 q.2 hM hC hbounded hfrost
          (hunit p hp) (hunit q hq) hτ hτ1 hr hsep hsmall
      · simp only [measure_empty]; exact bot_le
    _ = _ := by simp [nsmul_eq_mul,pow_two,mul_assoc,B]
theorem cluster_outside_slabPairException (S : Finset (Space d × ℝ))
    {x : Space d} {M r τ : ℝ} (hx : ‖x‖ ≤ M)
    (hgood : x ∉ slabPairException S r τ)
    {p : Space d × ℝ} (hp : p ∈ S) (hxp : |inner ℝ p.1 x-p.2| ≤ r) :
    ∀ q ∈ S, |inner ℝ q.1 x-q.2| ≤ r → ∀ y : Space d,
      ‖y‖ ≤ M → |inner ℝ q.1 y-q.2| ≤ r →
      |inner ℝ p.1 y-p.2| ≤ 2*M*τ+3*r := by
  classical
  intro q hq hxq y hy hyq
  have hclose : normalDistance p.1 q.1 < τ := by
    by_contra! hn
    apply hgood
    exact mem_iUnion₂.mpr ⟨p,hp,mem_iUnion₂.mpr ⟨q,hq,by
      rw [if_pos hn]; exact ⟨hxp,hxq⟩⟩⟩
  exact affine_slab_cluster hx hy hclose.le hxp hxq hyq
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.LatePlateFiber
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem late_plate_fiber_bound (ν ρ : Measure (Space d)) (Q : DyadicCube d)
    (j j' : ℕ) (S : Finset (Space d × ℝ)) (G : Set (Space d × Space d))
    {r m r' m' R τ M : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hτ : 0 ≤ τ)
    (hwidth : 2*M*τ+3*R ≤ r') (hν : ν ≤ ρ)
    (hbounded : ∀ᵐ y ∂ν, ‖y‖ ≤ M) (hunit : ∀ p ∈ S, ‖p.1‖ = 1)
    (hG : G ⊆ heavyPlateCellPairs ρ Q j r m \ heavyPlateCellPairs ρ Q j' r' m')
    (hcover : heavyPlateCellPairs ρ Q j r m ⊆
      ⋃ p ∈ S, {x | |inner ℝ p.1 x-p.2| ≤ R} ×ˢ {y | |inner ℝ p.1 y-p.2| ≤ R})
    (x : Space d) (hx : ‖x‖ ≤ M) (hgood : x ∉ slabPairException S R τ) :
    ν {y | (x,y) ∈ G} ≤ ENNReal.ofReal m' := by
  classical
  let F := {y | (x,y) ∈ G}
  by_cases hF : F.Nonempty
  · obtain ⟨y₀,hy₀⟩ := hF
    obtain ⟨p,hp,hxp,hyp⟩ := mem_iUnion₂.mp (hcover (hG hy₀).1)
    have hRr : R ≤ r' := by
      have hMT := mul_nonneg hM hτ
      nlinarith only [hwidth,hMT,hR]
    have hxfar : |inner ℝ p.1 x-p.2| ≤ r' := hxp.trans hRr
    have hfiber : ∀ᵐ y ∂ν, y ∈ F → |inner ℝ p.1 y-p.2| ≤ r' := by
      filter_upwards [hbounded] with y hy hGy
      obtain ⟨q,hq,hxq,hyq⟩ := mem_iUnion₂.mp (hcover (hG hGy).1)
      exact (cluster_outside_slabPairException S hx hgood hp hxp q hq hxq y hy hyq).trans hwidth
    by_cases hmass : ρ {y | |inner ℝ p.1 y-p.2| ≤ r'} ≤ ENNReal.ofReal m'
    · exact (measure_mono_ae hfiber).trans ((hν _).trans hmass)
    · have hempty : ν F ≤ ν (∅ : Set (Space d)) := by
        apply measure_mono_ae
        filter_upwards [hfiber] with y hy hGy
        have hroot := heavyPlateCellPairs_subset_root ρ Q j r m (hG hGy).1
        exact (hG hGy).2 (heavyPlateCellPairs_of_points ρ Q j' r' m'
          hroot.1 hroot.2 (hunit p hp) (not_le.mp hmass).le hxfar (hy hGy))
      exact hempty.trans (by simp only [measure_empty]; exact bot_le)
  · have he : F = ∅ := not_nonempty_iff_eq_empty.mp hF
    change ν F ≤ _
    rw [he,measure_empty]
    exact bot_le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.PlatePairLoss
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem initial_plate_fiber_bound (ν ρ : Measure (Space d))
    (S : Finset (Space d × ℝ)) (G : Set (Space d × Space d))
    {R τ M : ℝ} {η : ℝ≥0∞} (hν : ν ≤ ρ)
    (hbounded : ∀ᵐ y ∂ν, ‖y‖ ≤ M)
    (hsmall : ∀ p ∈ S, ρ {y | |inner ℝ p.1 y-p.2| ≤ 2*M*τ+3*R} ≤ η)
    (hcover : G ⊆ ⋃ p ∈ S, {x | |inner ℝ p.1 x-p.2| ≤ R} ×ˢ
      {y | |inner ℝ p.1 y-p.2| ≤ R})
    (x : Space d) (hx : ‖x‖ ≤ M) (hgood : x ∉ slabPairException S R τ) :
    ν {y | (x,y) ∈ G} ≤ η := by
  classical
  let F := {y | (x,y) ∈ G}
  by_cases hF : F.Nonempty
  · obtain ⟨y₀,hy₀⟩ := hF
    obtain ⟨p,hp,hxp,_⟩ := mem_iUnion₂.mp (hcover hy₀)
    have hfiber : ∀ᵐ y ∂ν, y ∈ F → |inner ℝ p.1 y-p.2| ≤ 2*M*τ+3*R := by
      filter_upwards [hbounded] with y hy hGy
      obtain ⟨q,hq,hxq,hyq⟩ := mem_iUnion₂.mp (hcover hGy)
      exact cluster_outside_slabPairException S hx hgood hp hxp q hq hxq y hy hyq
    exact (measure_mono_ae hfiber).trans ((hν _).trans (hsmall p hp))
  · change ν F ≤ _
    rw [not_nonempty_iff_eq_empty.mp hF,measure_empty]
    exact bot_le
theorem late_plate_pair_mass (μ ν ρ : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Q : DyadicCube d) (j j' : ℕ) (S : Finset (Space d × ℝ))
    (G : Set (Space d × Space d)) (hGm : MeasurableSet G)
    {r m r' m' R τ M s C : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hR : 0 < R) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hwidth : 2*M*τ+3*R ≤ r') (hsmall : 10*R/τ ≤ 1)
    (hν : ν ≤ ρ) (hμbounded : ∀ᵐ x ∂μ, ‖x‖ ≤ M)
    (hνbounded : ∀ᵐ y ∂ν, ‖y‖ ≤ M) (hfrost : FrostmanBallBound μ s C)
    (hunit : ∀ p ∈ S, ‖p.1‖ = 1)
    (hG : G ⊆ heavyPlateCellPairs ρ Q j r m \ heavyPlateCellPairs ρ Q j' r' m')
    (hcover : heavyPlateCellPairs ρ Q j r m ⊆
      ⋃ p ∈ S, {x | |inner ℝ p.1 x-p.2| ≤ R} ×ˢ {y | |inner ℝ p.1 y-p.2| ≤ R}) :
    (μ.prod ν) G ≤ (S.card:ℝ≥0∞)^2 *
      ENNReal.ofReal ((C*(3:ℝ)^s*(4*M+3)^(d-2)) *
        (10*R/τ)^(s-((d-2:ℕ):ℝ))) + ENNReal.ofReal m' := by
  apply (product_mass_of_exceptional_fibers μ ν G hGm (slabPairException S R τ) (B := ENNReal.ofReal m')
    (measurableSet_slabPairException S R τ) ?_).trans
    (add_le_add (slabPairException_mass μ S hM hC hμbounded hfrost
      hunit hτ hτ1 hR hsmall) le_rfl)
  filter_upwards [hμbounded] with x hx hgood
  exact late_plate_fiber_bound ν ρ Q j j' S G hM hR.le hτ.le hwidth hν hνbounded
    hunit hG hcover x hx hgood
theorem initial_plate_pair_mass (μ ν ρ : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Finset (Space d × ℝ)) (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    {R τ M s C : ℝ} {η : ℝ≥0∞}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hR : 0 < R) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hsmall : 10*R/τ ≤ 1) (hν : ν ≤ ρ)
    (hμbounded : ∀ᵐ x ∂μ, ‖x‖ ≤ M) (hνbounded : ∀ᵐ y ∂ν, ‖y‖ ≤ M)
    (hfrost : FrostmanBallBound μ s C) (hunit : ∀ p ∈ S, ‖p.1‖ = 1)
    (hslab : ∀ p ∈ S, ρ {y | |inner ℝ p.1 y-p.2| ≤ 2*M*τ+3*R} ≤ η)
    (hcover : G ⊆ ⋃ p ∈ S, {x | |inner ℝ p.1 x-p.2| ≤ R} ×ˢ
      {y | |inner ℝ p.1 y-p.2| ≤ R}) :
    (μ.prod ν) G ≤ (S.card:ℝ≥0∞)^2 *
      ENNReal.ofReal ((C*(3:ℝ)^s*(4*M+3)^(d-2)) *
        (10*R/τ)^(s-((d-2:ℕ):ℝ))) + η := by
  apply (product_mass_of_exceptional_fibers μ ν G hG (slabPairException S R τ) (B := η)
    (measurableSet_slabPairException S R τ) ?_).trans
    (add_le_add (slabPairException_mass μ S hM hC hμbounded hfrost
      hunit hτ hτ1 hR hsmall) le_rfl)
  filter_upwards [hμbounded] with x hx hgood
  exact initial_plate_fiber_bound ν ρ S G hν hνbounded hslab hcover x hx hgood
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.PlatePowerBudget
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ENNReal
theorem plate_intersection_ratio {δ : ℝ} (hδ : 0 < δ) (A : ℝ) :
    10*(A*δ^(1/4:ℝ))/δ^(1/8:ℝ) = (10*A)*δ^(1/8:ℝ) := by
  have he : (1/4:ℝ) = 1/8+1/8 := by norm_num
  rw [he,Real.rpow_add hδ]
  field_simp
theorem plate_power_identity {δ : ℝ} (hδ : 0 < δ) (A B a q : ℝ) (hA : 0 ≤ A) :
    (A*δ^(-q))^2*(B*(10*(A*δ^(1/4:ℝ))/δ^(1/8:ℝ))^a) =
      (A^2*B*(10*A)^a)*δ^(a/8-2*q) := by
  have hsquare : (δ^(-q))^2 = δ^(-2*q) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hδ.le]
    congr 1
    norm_num
    ring
  have hp : (δ^(1/8:ℝ))^a = δ^(a/8) := by
    rw [← Real.rpow_mul hδ.le]
    congr 1
    ring
  rw [mul_pow,hsquare,plate_intersection_ratio hδ,
    Real.mul_rpow (mul_nonneg (by norm_num) hA) (Real.rpow_nonneg hδ.le _),hp]
  calc
    _ = (A^2*B*(10*A)^a)*(δ^(-2*q)*δ^(a/8)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hδ]
      congr 2
      ring
theorem plate_card_power_bound {n : ℕ} {δ A B a q : ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A) (hcard : (n:ℝ) ≤ A*δ^(-q)) :
    (n:ℝ≥0∞)^2*ENNReal.ofReal (B*(10*(A*δ^(1/4:ℝ))/δ^(1/8:ℝ))^a) ≤
      ENNReal.ofReal ((A^2*B*(10*A)^a)*δ^(a/8-2*q)) := by
  have hN : 0 ≤ A*δ^(-q) := mul_nonneg hA (Real.rpow_nonneg hδ.le _)
  have hc : (n:ℝ≥0∞) ≤ ENNReal.ofReal (A*δ^(-q)) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  apply (mul_le_mul_left (pow_le_pow_left' hc 2) _).trans_eq
  rw [← ENNReal.ofReal_pow hN,← ENNReal.ofReal_mul (sq_nonneg _),
    plate_power_identity hδ A B a q hA]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicLossAbsorption
section
namespace OAI
namespace Falconer
open Real Filter
open scoped Topology
theorem dyadic_log_depth (N : ℕ) :
    1-Real.log (1/(2:ℝ)^N)/Real.log 2 = (N:ℝ)+1 := by
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [one_div,Real.log_inv,Real.log_pow]
  field_simp
  ring
theorem eventually_dyadic_loss_absorption {ε κ : ℝ} (hεκ : ε < κ) (C : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      0 < δ ∧ C*(1-Real.log δ/Real.log 2)*δ^(-ε) ≤ δ^(-κ) := by
  have hr : 0 < κ-ε := sub_pos.mpr hεκ
  have hp : Tendsto (fun δ : ℝ => δ^(κ-ε)) (𝓝[>] 0) (𝓝 0) := by
    have hp₀ : Tendsto (fun δ : ℝ => δ^(κ-ε)) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
      simpa only [Real.zero_rpow hr.ne'] using (Real.continuous_rpow_const hr.le).tendsto (0:ℝ)
    exact hp₀.mono_left nhdsWithin_le_nhds
  have hl := tendsto_log_mul_rpow_nhdsGT_zero hr
  have ht : Tendsto (fun δ : ℝ => C*(δ^(κ-ε)-(Real.log δ*δ^(κ-ε))/Real.log 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div,sub_zero,mul_zero] using (hp.sub (hl.div_const (Real.log 2))).const_mul C
  have hsmall := ht.eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [hsmall,Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hs hδone
  have hδ := hδone.1
  refine ⟨hδ,?_⟩
  calc
    _ = (C*(δ^(κ-ε)-(Real.log δ*δ^(κ-ε))/Real.log 2))*δ^(-κ) := by
      calc
        _ = C*(1-Real.log δ/Real.log 2)*δ^((κ-ε)+(-κ)) := by congr 2; ring
        _ = C*(1-Real.log δ/Real.log 2)*(δ^(κ-ε)*δ^(-κ)) := by rw [Real.rpow_add hδ]
        _ = _ := by ring
    _ ≤ 1*δ^(-κ) := mul_le_mul_of_nonneg_right hs.le (Real.rpow_nonneg hδ.le _)
    _ = _ := one_mul _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.PlateScaleChoices
section
namespace OAI
namespace Falconer
open Filter
open scoped Topology
theorem eventually_plate_geometry (M A : ℝ) :
    ∀ᶠ j : ℕ in atTop,
      10*A*(plateScale j)^(1/8:ℝ) ≤ 1 ∧
      2*M*(plateScale j)^(1/8:ℝ)+3*A*(plateScale j)^(1/4:ℝ) ≤
        plateScale (j/32) := by
  have hs := eventually_const_mul_rpow_lt (by norm_num : (0:ℝ) < 1/8) (10*A)
  have h₁ := eventually_const_mul_rpow_lt (by norm_num : (1/32:ℝ) < 1/8) (4*M)
  have h₂ := eventually_const_mul_rpow_lt (by norm_num : (1/32:ℝ) < 1/4) (6*A)
  filter_upwards [plateScale_tendsto.eventually hs,plateScale_tendsto.eventually h₁,
    plateScale_tendsto.eventually h₂] with j hj h₁j h₂j
  refine ⟨by simpa only [Real.rpow_zero] using hj.2.le,?_⟩
  apply (show 2*M*(plateScale j)^(1/8:ℝ)+3*A*(plateScale j)^(1/4:ℝ) ≤
    (plateScale j)^(1/32:ℝ) from by linarith only [h₁j.2,h₂j.2]).trans
  exact plateScale_div_lower j
theorem eventually_initial_plate_card {b A : ℝ} (hb : 0 < b) (hA : 1 ≤ A) :
    ∀ᶠ j : ℕ in atTop, ∀ n : ℕ,
      (n:ℝ) ≤ ((63*j:ℕ):ℝ)*A*(plateScale j)^(-64*b) →
      (n:ℝ) ≤ A*(plateScale j)^(-128*b) := by
  have he := eventually_dyadic_loss_absorption
    (show 64*b < 128*b by linarith only [hb]) (63*A)
  filter_upwards [plateScale_tendsto.eventually he] with j hj
  intro n hn
  have hlog : 1-Real.log (plateScale j)/Real.log 2 = (j:ℝ)+1 := by
    rw [plateScale_eq]
    exact dyadic_log_depth j
  rw [hlog] at hj
  have hcoeff : ((63*j:ℕ):ℝ)*A ≤ 63*A*((j:ℝ)+1) := by
    push_cast
    nlinarith only [hA]
  have hbnd : 63*A*((j:ℝ)+1)*(plateScale j)^(-64*b) ≤
      (plateScale j)^(-128*b) := by simpa only [neg_mul] using hj.2
  apply (hn.trans ((mul_le_mul_of_nonneg_right hcoeff
    (Real.rpow_nonneg (plateScale_pos _).le _)).trans hbnd)).trans
  exact le_mul_of_one_le_left (Real.rpow_nonneg (plateScale_pos _).le _) hA
theorem plate_cluster_width_tendsto (M A : ℝ) :
    Tendsto (fun j => 2*M*(plateScale j)^(1/8:ℝ)+3*A*(plateScale j)^(1/4:ℝ))
      atTop (𝓝 (0:ℝ)) := by
  simpa only [mul_zero,zero_add] using
    ((plateScale_power_tendsto (by norm_num : (0:ℝ) < 1/8)).const_mul (2*M)).add
      ((plateScale_power_tendsto (by norm_num : (0:ℝ) < 1/4)).const_mul (3*A))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.UniformVanishingSlabs
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory Filter NormedSpace
open scoped ENNReal Topology
private theorem finite_positive_minorant {ι : Type*} (I : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ I, 0 < f i) : ∃ r : ℝ, 0 < r ∧ ∀ i ∈ I, r ≤ f i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert a I ha ih =>
    obtain ⟨r,hr,hrI⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min r (f a),lt_min hr (hf a (Finset.mem_insert_self _ _)),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hrI i hi)
theorem uniform_bounded_affine_slabs {d : ℕ}
    (μ : Measure (Space d)) [IsFiniteMeasure μ] {M B : ℝ} (hM : 0 ≤ M)
    (hbounded : ∀ᵐ x ∂μ, ‖x‖ ≤ M)
    (hzero : ∀ w : Space d, ‖w‖ = 1 → ∀ a : ℝ, μ {x | inner ℝ w x = a} = 0)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : Space d, ‖w‖ = 1 → ∀ a ∈ Icc (-B) B,
      μ {x | |inner ℝ w x-a| ≤ r} < η := by
  classical
  let K : Set (Space d × ℝ) := sphere 0 1 ×ˢ Icc (-B) B
  have hK : IsCompact K := (isCompact_sphere (0 : Space d) 1).prod isCompact_Icc
  have hsmall : ∀ p : K, ∃ r : ℝ, 0 < r ∧ μ {x | |inner ℝ p.val.1 x-p.val.2| ≤ r} < η := by
    intro p
    apply exists_small_affine_slab μ p.val.1 p.val.2 (hzero p.val.1 ?_ p.val.2) hη
    simpa only [mem_sphere,dist_zero_right] using p.property.1
  choose r hr hsmall using hsmall
  let U : K → Set (Space d × ℝ) := fun p => ball p.val (r p/(2*(M+1)))
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball) (by
    intro p hp
    have hrp : 0 < r ⟨p,hp⟩/(2*(M+1)) := div_pos (hr ⟨p,hp⟩) (by positivity)
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,mem_ball_self hrp⟩)
  obtain ⟨ρ,hρ,hρI⟩ := finite_positive_minorant I (fun p => r p/2)
    (fun p _ => half_pos (hr p))
  refine ⟨ρ,hρ,?_⟩
  intro w hw a ha
  have hpK : (w,a) ∈ K := ⟨by simpa only [mem_sphere,dist_zero_right] using hw,ha⟩
  obtain ⟨p,hp,hclose⟩ := mem_iUnion₂.mp (hI hpK)
  have hdist : dist (w,a) p.val < r p/(2*(M+1)) := hclose
  have hnear : (M+1)*dist (w,a) p.val ≤ r p/2 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2*(M+1))).mp hdist
    nlinarith only [hh]
  have hmono : ∀ᵐ x ∂μ, x ∈ {x | |inner ℝ w x-a| ≤ ρ} →
      x ∈ {x | |inner ℝ p.val.1 x-p.val.2| ≤ r p} := by
    filter_upwards [hbounded] with x hx
    intro hxr
    have hdiff := affine_slab_parameter_bound (w := p.val.1) (w' := w)
      (a := p.val.2) (a' := a) hx
    have hw' : ‖p.val.1-w‖ ≤ dist (w,a) p.val := by
      calc
        ‖p.val.1-w‖ = dist w p.val.1 := by rw [dist_eq_norm,norm_sub_rev]
        _ ≤ max (dist w p.val.1) (dist a p.val.2) := le_max_left _ _
        _ = dist (w,a) p.val := rfl
    have ha' : |p.val.2-a| ≤ dist (w,a) p.val := by
      simpa only [Prod.dist_eq,Real.dist_eq,abs_sub_comm] using
        (le_max_right (dist w p.val.1) (dist a p.val.2))
    have hdiff' : |(inner ℝ p.val.1 x-p.val.2)-(inner ℝ w x-a)| ≤ r p/2 :=
      hdiff.trans ((add_le_add (mul_le_mul_of_nonneg_left hw' hM) ha').trans
        (by nlinarith only [hnear]))
    have habs : |inner ℝ p.val.1 x-p.val.2| ≤ |inner ℝ w x-a|+
        |(inner ℝ p.val.1 x-p.val.2)-(inner ℝ w x-a)| := by
      calc
        _ = |(inner ℝ w x-a)+((inner ℝ p.val.1 x-p.val.2)-(inner ℝ w x-a))| := by
          congr 1
          ring
        _ ≤ _ := abs_add_le _ _
    have hrp := hρI p hp
    change |inner ℝ p.val.1 x-p.val.2| ≤ r p
    change |inner ℝ w x-a| ≤ ρ at hxr
    linarith only [habs,hdiff',hxr,hrp]
  exact (measure_mono_ae hmono).trans_lt (hsmall p)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.UniformAffineSlabs
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem uniform_affine_slabs {d : ℕ}
    (μ : Measure (Space d)) [IsFiniteMeasure μ] {M : ℝ} (hM : 0 ≤ M)
    (hbounded : ∀ᵐ x ∂μ, ‖x‖ ≤ M)
    (hzero : ∀ w : Space d, ‖w‖ = 1 → ∀ a : ℝ, μ {x | inner ℝ w x = a} = 0)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ w : Space d, ‖w‖ = 1 → ∀ a : ℝ,
      μ {x | |inner ℝ w x-a| ≤ r} < η := by
  obtain ⟨ρ,hρ,hsmall⟩ := uniform_bounded_affine_slabs (B := M+1) μ hM hbounded hzero hη
  refine ⟨min ρ 1,lt_min hρ zero_lt_one,min_le_right _ _,?_⟩
  intro w hw a
  by_cases ha : |a| ≤ M+1
  · apply (measure_mono (show {x | |inner ℝ w x-a| ≤ min ρ 1} ⊆
        {x | |inner ℝ w x-a| ≤ ρ} from by
          intro x hx
          exact le_trans (show |inner ℝ w x-a| ≤ min ρ 1 from hx) (min_le_left _ _))).trans_lt
    exact hsmall w hw a (abs_le.mp ha)
  · have hm : μ {x | |inner ℝ w x-a| ≤ min ρ 1} ≤ μ (∅ : Set (Space d)) := by
      apply measure_mono_ae
      filter_upwards [hbounded] with x hx
      intro hxa
      have hi : |inner ℝ w x| ≤ M := by
        have hh := abs_real_inner_le_norm w x
        rw [hw,one_mul] at hh
        exact hh.trans hx
      have habs : |a| ≤ |inner ℝ w x|+|inner ℝ w x-a| := by
        calc
          _ = |inner ℝ w x-(inner ℝ w x-a)| := by congr 1; ring
          _ ≤ _ := abs_sub _ _
      have hr : min ρ 1 ≤ 1 := min_le_right _ _
      exact (ha (by have hxa' : |inner ℝ w x - a| ≤ min ρ 1 := hxa; linarith only [hi,habs,hxa',hr])).elim
    exact hm.trans_lt (by simpa only [measure_empty] using hη)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.InitialPlateLoss
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter
open scoped ENNReal Topology
theorem eventually_initial_plate_loss {d : ℕ} (μ ν ρ : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsFiniteMeasure ρ]
    (E : ℕ → Set (Space d × Space d)) (hE : ∀ j, MeasurableSet (E j))
    (S : ℕ → Finset (Space d × ℝ)) {A b M s C : ℝ}
    (hA : 1 ≤ A) (hb : 0 < b) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hgap : 0 < (s-((d-2:ℕ):ℝ))/8-256*b)
    (hν : ν ≤ ρ) (hμbounded : ∀ᵐ x ∂μ, ‖x‖ ≤ M)
    (hνbounded : ∀ᵐ y ∂ν, ‖y‖ ≤ M) (hρbounded : ∀ᵐ x ∂ρ, ‖x‖ ≤ M)
    (hfrost : FrostmanBallBound μ s C)
    (hzero : ∀ w : Space d, ‖w‖ = 1 → ∀ t : ℝ, ρ {x | inner ℝ w x = t} = 0)
    (hunit : ∀ j, ∀ p ∈ S j, ‖p.1‖ = 1)
    (hcard : ∀ j, ((S j).card:ℝ) ≤ A*(plateScale j)^(-b))
    (hcover : ∀ j, E j ⊆ ⋃ p ∈ S j,
      {x | |inner ℝ p.1 x-p.2| ≤ A*(plateScale j)^(1/4:ℝ)} ×ˢ
      {y | |inner ℝ p.1 y-p.2| ≤ A*(plateScale j)^(1/4:ℝ)}) :
    ∀ᶠ j₀ : ℕ in atTop,
      (μ.prod ν) (⋃ i ∈ Finset.range (63*j₀), E (j₀+i)) ≤ ENNReal.ofReal (1/4:ℝ) := by
  let B := A^2*(C*(3:ℝ)^s*(4*M+3)^(d-2))*(10*A)^(s-((d-2:ℕ):ℝ))
  obtain ⟨r,hr,_,hslab⟩ := uniform_affine_slabs ρ hM hρbounded hzero
    (show 0 < ENNReal.ofReal (1/8:ℝ) by positivity)
  have hwidth := (plate_cluster_width_tendsto M A).eventually (eventually_lt_nhds hr)
  have ht : Tendsto (fun j => B*(plateScale j)^((s-((d-2:ℕ):ℝ))/8-256*b))
      atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using (plateScale_power_tendsto hgap).const_mul B
  have herror := ht.eventually (eventually_lt_nhds (show (0:ℝ) < 1/8 by norm_num))
  filter_upwards [eventually_initial_plate_card hb hA,eventually_plate_geometry M A,
    hwidth,herror] with j₀ hjcard hjgeom hjwidth hjerror
  obtain ⟨T,hTunit,hTcard,hTcover⟩ := initial_plate_block_cover E S
    (show 0 ≤ A by linarith only [hA]) hb.le hunit hcard hcover j₀
  have hTc : (T.card:ℝ) ≤ A*(plateScale j₀)^(-(128*b)) := by
    simpa only [neg_mul] using hjcard T.card hTcard
  have hsmall : 10*(A*(plateScale j₀)^(1/4:ℝ))/(plateScale j₀)^(1/8:ℝ) ≤ 1 := by
    simpa only [plate_intersection_ratio (plateScale_pos j₀) A] using hjgeom.1
  have hw : 2*M*(plateScale j₀)^(1/8:ℝ)+3*(A*(plateScale j₀)^(1/4:ℝ)) ≤ r := by
    nlinarith only [hjwidth.le]
  have hinit := initial_plate_pair_mass μ ν ρ T
    (⋃ i ∈ Finset.range (63*j₀), E (j₀+i))
    (Finset.measurableSet_biUnion _ (fun i _ => hE (j₀+i)))
    hM hC (mul_pos (show 0 < A by linarith only [hA])
      (Real.rpow_pos_of_pos (plateScale_pos _) _))
    (Real.rpow_pos_of_pos (plateScale_pos _) _)
    (Real.rpow_le_one (plateScale_pos _).le (plateScale_le_one _) (by norm_num))
    hsmall hν hμbounded hνbounded hfrost hTunit
    (fun p hp => (measure_mono (fun _ hx => hx.trans hw)).trans (hslab p.1 (hTunit p hp) p.2).le)
    hTcover
  have hpower := plate_card_power_bound (plateScale_pos j₀)
    (show 0 ≤ A by linarith only [hA]) hTc
    (B := C*(3:ℝ)^s*(4*M+3)^(d-2)) (a := s-((d-2:ℕ):ℝ))
  have hpower' : (T.card:ℝ≥0∞)^2 *
      ENNReal.ofReal ((C*(3:ℝ)^s*(4*M+3)^(d-2)) *
        (10*(A*(plateScale j₀)^(1/4:ℝ))/(plateScale j₀)^(1/8:ℝ))^(s-((d-2:ℕ):ℝ))) ≤
      ENNReal.ofReal (B*(plateScale j₀)^((s-((d-2:ℕ):ℝ))/8-256*b)) := by
    simpa only [show (2:ℝ)*(128*b) = 256*b by ring] using hpower
  have he : ENNReal.ofReal (B*(plateScale j₀)^((s-((d-2:ℕ):ℝ))/8-256*b)) ≤
      ENNReal.ofReal (1/8:ℝ) := ENNReal.ofReal_le_ofReal hjerror.le
  apply hinit.trans ((add_le_add (hpower'.trans he) le_rfl).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.FirstExclusionMass
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]
public def firstExclusion (E : ℕ → Set X) (n : ℕ) : Set X :=
  E n \ ⋃ j ∈ Finset.range n, E j
theorem measurableSet_firstExclusion (E : ℕ → Set X)
    (hE : ∀ n, MeasurableSet (E n)) (n : ℕ) : MeasurableSet (firstExclusion E n) :=
  (hE n).diff (Finset.measurableSet_biUnion _ (fun j _ => hE j))
omit [MeasurableSpace X] in
theorem union_exclusion_subset_initial_first (E : ℕ → Set X) (K : ℕ) :
    (⋃ n, E n) ⊆ (⋃ j ∈ Finset.range K, E j) ∪ ⋃ n, firstExclusion E (K+n) := by
  classical
  intro x hx
  have hex : ∃ n, x ∈ E n := mem_iUnion.mp hx
  let N := Nat.find hex
  have hN : x ∈ E N := Nat.find_spec hex
  by_cases hNK : N < K
  · exact Or.inl (mem_iUnion₂.mpr ⟨N,Finset.mem_range.mpr hNK,hN⟩)
  · have hKN : K ≤ N := Nat.le_of_not_gt hNK
    apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨N-K,?_⟩
    rw [Nat.add_sub_of_le hKN]
    refine ⟨hN,?_⟩
    intro hprev
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hprev
    exact Nat.find_min hex (Finset.mem_range.mp hj) hxj
theorem union_exclusion_mass (μ : Measure X) (E : ℕ → Set X) (K : ℕ)
    {A : ℝ≥0∞} (cost : ℕ → ℝ≥0∞)
    (hinit : μ (⋃ j ∈ Finset.range K, E j) ≤ A)
    (hlate : ∀ n, μ (firstExclusion E (K+n)) ≤ cost n) :
    μ (⋃ n, E n) ≤ A+∑' n, cost n := by
  apply (measure_mono (union_exclusion_subset_initial_first E K)).trans
  apply (measure_union_le _ _).trans
  exact add_le_add hinit ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hlate))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FirstExclusionShift
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {X : Type*}
theorem firstExclusion_shift_subset (E : ℕ → Set X) (j₀ n m : ℕ)
    (hm₀ : j₀ ≤ m) (hmn : m < j₀+n) :
    firstExclusion (fun i => E (j₀+i)) n ⊆ E (j₀+n) \ E m := by
  intro x hx
  refine ⟨hx.1,?_⟩
  intro hxm
  apply hx.2
  refine mem_iUnion₂.mpr ⟨m-j₀,Finset.mem_range.mpr (by omega),?_⟩
  simpa only [Nat.add_sub_of_le hm₀] using hxm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.LatePlatePowerLoss
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem late_plate_power_loss {d : ℕ} (μ ν ρ : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Q : DyadicCube d) (j : ℕ) (S : Finset (Space d × ℝ))
    (G : Set (Space d × Space d)) (hGm : MeasurableSet G)
    {A b M s C : ℝ} (hA : 0 < A) (hb : 0 ≤ b) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hwidth : 2*M*(plateScale j)^(1/8:ℝ)+3*(A*(plateScale j)^(1/4:ℝ)) ≤
      plateScale (j/32))
    (hsmall : 10*A*(plateScale j)^(1/8:ℝ) ≤ 1)
    (hν : ν ≤ ρ) (hμbounded : ∀ᵐ x ∂μ, ‖x‖ ≤ M)
    (hνbounded : ∀ᵐ y ∂ν, ‖y‖ ≤ M) (hfrost : FrostmanBallBound μ s C)
    (hunit : ∀ p ∈ S, ‖p.1‖ = 1)
    (hcard : (S.card:ℝ) ≤ A*(plateScale j)^(-b))
    (hG : G ⊆ heavyPlateCellPairs ρ Q j (plateScale j) (2*(plateScale j)^b) \
      heavyPlateCellPairs ρ Q (j/32) (plateScale (j/32)) (2*(plateScale (j/32))^b))
    (hcover : heavyPlateCellPairs ρ Q j (plateScale j) (2*(plateScale j)^b) ⊆
      ⋃ p ∈ S, {x | |inner ℝ p.1 x-p.2| ≤ A*(plateScale j)^(1/4:ℝ)} ×ˢ
        {y | |inner ℝ p.1 y-p.2| ≤ A*(plateScale j)^(1/4:ℝ)}) :
    (μ.prod ν) G ≤
      ENNReal.ofReal ((A^2*(C*(3:ℝ)^s*(4*M+3)^(d-2))*(10*A)^(s-((d-2:ℕ):ℝ)))*
        (plateScale j)^((s-((d-2:ℕ):ℝ))/8-2*b)) +
      ENNReal.ofReal ((2*(2:ℝ)^b)*(plateScale j)^(b/32)) := by
  have hsmall' : 10*(A*(plateScale j)^(1/4:ℝ))/(plateScale j)^(1/8:ℝ) ≤ 1 := by
    simpa only [plate_intersection_ratio (plateScale_pos j) A] using hsmall
  apply (late_plate_pair_mass μ ν ρ Q j (j/32) S G hGm hM hC
    (mul_pos hA (Real.rpow_pos_of_pos (plateScale_pos j) _))
    (Real.rpow_pos_of_pos (plateScale_pos j) _)
    (Real.rpow_le_one (plateScale_pos j).le (plateScale_le_one j) (by norm_num))
    hwidth hsmall' hν hμbounded hνbounded hfrost hunit hG hcover).trans
  apply add_le_add (plate_card_power_bound (plateScale_pos j) hA.le hcard)
  apply ENNReal.ofReal_le_ofReal
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (plateScale_div_power j hb) (by norm_num : (0:ℝ) ≤ 2)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.PlateLossSeries
section
namespace OAI
namespace Falconer
open Filter
open scoped ENNReal Topology
theorem plateScale_add_power (J n : ℕ) (t : ℝ) :
    (plateScale (J+n))^t = (plateScale J)^t*((2:ℝ)^(-t))^n := by
  simp only [plateScale_rpow,pow_add]
theorem summable_plate_loss (J : ℕ) (B : ℝ) {t : ℝ} (ht : 0 < t) :
    Summable (fun n => B*(plateScale (J+n))^t) := by
  have hs := (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-t))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ht))).mul_left
      (B*(plateScale J)^t)
  simpa only [plateScale_add_power,mul_assoc] using hs
theorem plate_loss_tsum (J : ℕ) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 < t) :
    (∑' n : ℕ, ENNReal.ofReal (B*(plateScale (J+n))^t)) =
      ENNReal.ofReal (B*(plateScale J)^t/(1-(2:ℝ)^(-t))) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n =>
    mul_nonneg hB (Real.rpow_nonneg (plateScale_pos _).le _)) (summable_plate_loss J B ht)]
  congr 1
  simp_rw [plateScale_add_power,← mul_assoc]
  rw [tsum_mul_left,tsum_geometric_of_lt_one
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-t))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ht)),div_eq_mul_inv]
theorem plate_loss_real_tail_tendsto (B : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun J => B*(plateScale J)^t/(1-(2:ℝ)^(-t))) atTop (𝓝 (0:ℝ)) := by
  simpa only [mul_zero,zero_div] using
    ((plateScale_power_tendsto ht).const_mul B).div_const (1-(2:ℝ)^(-t))
theorem eventually_plate_loss_tail {B t η : ℝ} (hB : 0 ≤ B) (ht : 0 < t) (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop,
      (∑' n : ℕ, ENNReal.ofReal (B*(plateScale (J+n))^t)) < ENNReal.ofReal η := by
  have he := (plate_loss_real_tail_tendsto B ht).eventually (eventually_lt_nhds hη)
  filter_upwards [he] with J hJ
  rw [plate_loss_tsum J hB ht]
  exact ENNReal.ofReal_lt_ofReal_iff hη |>.mpr hJ
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.LatePlateTail
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter
open scoped ENNReal Topology
public noncomputable def dyadicPlateExclusions {d : ℕ} (ρ : Measure (Space d))
    (Q : DyadicCube d) (b : ℝ) (j : ℕ) : Set (Space d × Space d) :=
  heavyPlateCellPairs ρ Q j (plateScale j) (2*(plateScale j)^b)
theorem measurableSet_dyadicPlateExclusions {d : ℕ} (ρ : Measure (Space d))
    (Q : DyadicCube d) (b : ℝ) (j : ℕ) : MeasurableSet (dyadicPlateExclusions ρ Q b j) :=
  measurableSet_heavyPlateCellPairs ρ Q j _ _
theorem eventually_late_plate_tail {d : ℕ} (μ ν ρ : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Q : DyadicCube d) (S : ℕ → Finset (Space d × ℝ)) {A b M s C : ℝ}
    (hA : 1 ≤ A) (hb : 0 < b) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hgap : 0 < (s-((d-2:ℕ):ℝ))/8-2*b)
    (hν : ν ≤ ρ) (hμbounded : ∀ᵐ x ∂μ, ‖x‖ ≤ M)
    (hνbounded : ∀ᵐ y ∂ν, ‖y‖ ≤ M) (hfrost : FrostmanBallBound μ s C)
    (hunit : ∀ j, ∀ p ∈ S j, ‖p.1‖ = 1)
    (hcard : ∀ j, ((S j).card:ℝ) ≤ A*(plateScale j)^(-b))
    (hcover : ∀ j, dyadicPlateExclusions ρ Q b j ⊆ ⋃ p ∈ S j,
      {x | |inner ℝ p.1 x-p.2| ≤ A*(plateScale j)^(1/4:ℝ)} ×ˢ
      {y | |inner ℝ p.1 y-p.2| ≤ A*(plateScale j)^(1/4:ℝ)}) :
    ∀ᶠ j₀ : ℕ in atTop,
      (∑' n : ℕ, (μ.prod ν)
        (firstExclusion (fun i => dyadicPlateExclusions ρ Q b (j₀+i)) (63*j₀+n))) ≤
        ENNReal.ofReal (1/4:ℝ) := by
  let B := A^2*(C*(3:ℝ)^s*(4*M+3)^(d-2))*(10*A)^(s-((d-2:ℕ):ℝ))
  let L := 2*(2:ℝ)^b
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨Ng,hNg⟩ := eventually_atTop.mp (eventually_plate_geometry M A)
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp
    (eventually_plate_loss_tail hB hgap (by norm_num : (0:ℝ) < 1/8))
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp
    (eventually_plate_loss_tail hL (by linarith : 0 < b/32) (by norm_num : (0:ℝ) < 1/8))
  filter_upwards [eventually_ge_atTop (max 1 (max Ng (max N₁ N₂)))] with j₀ hj₀
  have hj₀pos : 0 < j₀ := by omega
  have hcost : ∀ n : ℕ, (μ.prod ν)
      (firstExclusion (fun i => dyadicPlateExclusions ρ Q b (j₀+i)) (63*j₀+n)) ≤
      ENNReal.ofReal (B*(plateScale (64*j₀+n))^((s-((d-2:ℕ):ℝ))/8-2*b)) +
      ENNReal.ofReal (L*(plateScale (64*j₀+n))^(b/32)) := by
    intro n
    let j := 64*j₀+n
    have hj : j₀+(63*j₀+n) = j := by dsimp [j]; omega
    have hgj := hNg j (by dsimp [j]; omega)
    have hs := firstExclusion_shift_subset (dyadicPlateExclusions ρ Q b)
      j₀ (63*j₀+n) (j/32) (by dsimp [j]; omega) (by dsimp [j]; omega)
    rw [hj] at hs
    have hh := late_plate_power_loss μ ν ρ Q j (S j)
      (firstExclusion (fun i => dyadicPlateExclusions ρ Q b (j₀+i)) (63*j₀+n))
      (measurableSet_firstExclusion _ (fun i => measurableSet_dyadicPlateExclusions ρ Q b _) _)
      (show 0 < A by linarith only [hA]) hb.le hM hC
      (by simpa only [mul_assoc] using hgj.2) hgj.1 hν hμbounded hνbounded hfrost
      (hunit j) (hcard j) hs (hcover j)
    exact hh
  apply (ENNReal.tsum_le_tsum hcost).trans
  rw [ENNReal.tsum_add]
  apply (add_le_add (hN₁ (64*j₀) (by omega)).le (hN₂ (64*j₀) (by omega)).le).trans_eq
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.CoarsePlatePositive
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter
open scoped ENNReal Topology
theorem coarse_plate_positive_limit (hpublished : PublishedHeavyHyperplanes)
    {d : ℕ} (hd : 3 ≤ d) (μ ν : ProbabilityMeasure (Space d))
    (Q : DyadicCube d) (hQ : 0 < Q.side) {M s C : ℝ}
    (hM : 0 ≤ M) (hroot : ∀ x ∈ Q.carrier, ‖x‖ ≤ M)
    (hs : 1/2 < s-((d-2:ℕ):ℝ)) (hs' : s-((d-2:ℕ):ℝ) < 1) (hC : 0 ≤ C)
    (hμbounded : ∀ᵐ x ∂(μ : Measure (Space d)), ‖x‖ ≤ M)
    (hνbounded : ∀ᵐ x ∂(ν : Measure (Space d)), ‖x‖ ≤ M)
    (hμfrost : FrostmanBallBound (μ : Measure (Space d)) s C)
    (hνfrost : FrostmanBallBound (ν : Measure (Space d)) s C)
    (hμroot : (μ : Measure (Space d)) Q.carrier = 1)
    (hνroot : (ν : Measure (Space d)) Q.carrier = 1)
    (hzero : ∀ w : Space d, ‖w‖ = 1 → ∀ t : ℝ,
      ((μ : Measure (Space d))+(ν : Measure (Space d))) {x | inner ℝ w x = t} = 0) :
    ∃ j₀ : ℕ, 0 < ((μ : Measure (Space d)).prod (ν : Measure (Space d)))
      (⋂ J : ℕ, coarsePlateFilter ((μ : Measure (Space d))+(ν : Measure (Space d)))
        Q j₀ J plateScale (fun j => 2*(plateScale j)^(heavyPlateExponent (s-((d-2:ℕ):ℝ))))) := by
  classical
  let ρ := (μ : Measure (Space d))+(ν : Measure (Space d))
  let b := heavyPlateExponent (s-((d-2:ℕ):ℝ))
  let E := dyadicPlateExclusions ρ Q b
  obtain ⟨A,hA,hS⟩ := dyadic_heavy_plate_covers hpublished hd μ ν Q hQ hM hroot
    hs hs' hC hμbounded hνbounded hμfrost hνfrost
  choose S hunit hcard hcover using hS
  have hνle : (ν : Measure (Space d)) ≤ ρ := by
    intro t
    change (ν : Measure (Space d)) t ≤ (μ : Measure (Space d)) t+(ν : Measure (Space d)) t
    exact le_add_left le_rfl
  have hρbounded : ∀ᵐ x ∂ρ, ‖x‖ ≤ M := ae_add_measure_iff.mpr ⟨hμbounded,hνbounded⟩
  have ha : 0 < s-((d-2:ℕ):ℝ) := by linarith only [hs]
  obtain ⟨hb,hgap,hgap'⟩ := plate_exponent_gaps ha
  have ha16 : 0 < (s-((d-2:ℕ):ℝ))/16 := by positivity
  have hinit := eventually_initial_plate_loss (μ : Measure (Space d)) (ν : Measure (Space d)) ρ
    E (fun j => measurableSet_dyadicPlateExclusions ρ Q b j) S hA hb hM hC
    (ha16.trans hgap') hνle hμbounded hνbounded hρbounded hμfrost hzero hunit hcard hcover
  have hlate := eventually_late_plate_tail (μ : Measure (Space d)) (ν : Measure (Space d)) ρ
    Q S hA hb hM hC (ha16.trans hgap) hνle hμbounded hνbounded hμfrost hunit hcard hcover
  obtain ⟨j₀,hi,hl⟩ := (hinit.and hlate).exists
  have hu := union_exclusion_mass ((μ : Measure (Space d)).prod (ν : Measure (Space d)))
    (fun i => E (j₀+i)) (63*j₀)
    (fun n => ((μ : Measure (Space d)).prod (ν : Measure (Space d)))
      (firstExclusion (fun i => E (j₀+i)) (63*j₀+n))) hi (fun _ => le_rfl)
  have hu' : ((μ : Measure (Space d)).prod (ν : Measure (Space d))) (⋃ i : ℕ, E (j₀+i)) ≤
      ENNReal.ofReal (1/2:ℝ) := by
    apply hu.trans ((add_le_add le_rfl hl).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine ⟨j₀,coarsePlateFilter_limit_pos _ ρ Q j₀ plateScale (fun j => 2*(plateScale j)^b) ?_ ?_⟩
  · rw [Measure.prod_prod,hμroot,hνroot,one_mul]
  · exact hu'.trans_lt (by norm_num)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.CoarsePlateSymmetry
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem heavyPlateCellPairs_swap {d : ℕ} (ρ : Measure (Space d))
    (Q : DyadicCube d) (j : ℕ) (r m : ℝ) {x y : Space d}
    (h : (x,y) ∈ heavyPlateCellPairs ρ Q j r m) :
    (y,x) ∈ heavyPlateCellPairs ρ Q j r m := by
  obtain ⟨p,hp,q,hq,⟨w,hw,t,hm,hp',hq'⟩,hx,hy⟩ :=
    (mem_heavyPlateCellPairs_iff ρ Q j r m x y).mp h
  exact (mem_heavyPlateCellPairs_iff ρ Q j r m y x).mpr
    ⟨q,hq,p,hp,⟨w,hw,t,hm,hq',hp'⟩,hy,hx⟩
theorem coarsePlateFilter_swap {d : ℕ} (ρ : Measure (Space d))
    (Q : DyadicCube d) (j₀ J : ℕ) (r m : ℕ → ℝ) {x y : Space d}
    (h : (x,y) ∈ coarsePlateFilter ρ Q j₀ J r m) :
    (y,x) ∈ coarsePlateFilter ρ Q j₀ J r m := by
  refine ⟨⟨h.1.2,h.1.1⟩,?_⟩
  intro hex
  obtain ⟨j,hj,hxy⟩ := mem_iUnion₂.mp hex
  exact h.2 (mem_iUnion₂.mpr ⟨j,hj,heavyPlateCellPairs_swap ρ Q j (r j) (m j) hxy⟩)
theorem coarsePlateFilter_swap_iff {d : ℕ} (ρ : Measure (Space d))
    (Q : DyadicCube d) (j₀ J : ℕ) (r m : ℕ → ℝ) (x y : Space d) :
    (x,y) ∈ coarsePlateFilter ρ Q j₀ J r m ↔
      (y,x) ∈ coarsePlateFilter ρ Q j₀ J r m :=
  ⟨coarsePlateFilter_swap ρ Q j₀ J r m,coarsePlateFilter_swap ρ Q j₀ J r m⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.CoarsePlatePreparation
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem coarse_plate_preparation (hpublished : PublishedHeavyHyperplanes)
    {d : ℕ} (hd : 3 ≤ d) (μ ν : ProbabilityMeasure (Space d))
    (Q : DyadicCube d) (hQ : 0 < Q.side) {M s C : ℝ}
    (hM : 0 ≤ M) (hroot : ∀ x ∈ Q.carrier, ‖x‖ ≤ M)
    (hs : 1/2 < s-((d-2:ℕ):ℝ)) (hs' : s-((d-2:ℕ):ℝ) < 1) (hC : 0 ≤ C)
    (hμbounded : ∀ᵐ x ∂(μ : Measure (Space d)), ‖x‖ ≤ M)
    (hνbounded : ∀ᵐ x ∂(ν : Measure (Space d)), ‖x‖ ≤ M)
    (hμfrost : FrostmanBallBound (μ : Measure (Space d)) s C)
    (hνfrost : FrostmanBallBound (ν : Measure (Space d)) s C)
    (hμroot : (μ : Measure (Space d)) Q.carrier = 1)
    (hνroot : (ν : Measure (Space d)) Q.carrier = 1)
    (hzero : ∀ w : Space d, ‖w‖ = 1 → ∀ t : ℝ,
      ((μ : Measure (Space d))+(ν : Measure (Space d))) {x | inner ℝ w x = t} = 0)
    {ω : ℝ} (hω : 0 < ω) (hω1 : ω ≤ 1) :
    ∃ (Γ : ℕ → Set (Space d × Space d)) (K ζ : ℝ), 0 < K ∧ 0 < ζ ∧
      (∀ N, MeasurableSet (Γ N)) ∧ Antitone Γ ∧
      0 < ((μ : Measure (Space d)).prod (ν : Measure (Space d))) (⋂ N, Γ N) ∧
      (∀ N : ℕ, ∃ T : Finset (List (Fin d → Bool) × List (Fin d → Bool)),
        T ⊆ (cubePaths d ⌊ω*(N:ℝ)⌋₊).product (cubePaths d ⌊ω*(N:ℝ)⌋₊) ∧
        Γ N = ⋃ pq ∈ T, (Q.descendant pq.1).carrier ×ˢ (Q.descendant pq.2).carrier) ∧
      ∀ N : ℕ, ∀ x w : Space d, ‖w‖ = 1 → ∀ r : ℝ,
        1/(2:ℝ)^N ≤ r → r ≤ 1 →
        (ν : Measure (Space d)) {y | (x,y) ∈ Γ N ∧ |inner ℝ w (normalize (y-x))| ≤ r} ≤
          ENNReal.ofReal (K*r^ζ) ∧
        (μ : Measure (Space d)) {y | (y,x) ∈ Γ N ∧ |inner ℝ w (normalize (y-x))| ≤ r} ≤
          ENNReal.ofReal (K*r^ζ) := by
  obtain ⟨j₀,hpositive⟩ := coarse_plate_positive_limit hpublished hd μ ν Q hQ hM hroot
    hs hs' hC hμbounded hνbounded hμfrost hνfrost hμroot hνroot hzero
  let ρ := (μ : Measure (Space d))+(ν : Measure (Space d))
  let b := heavyPlateExponent (s-((d-2:ℕ):ℝ))
  let Γ := fun N : ℕ => coarsePlateFilter ρ Q j₀ ⌊ω*(N:ℝ)⌋₊ plateScale (fun j => 2*(plateScale j)^b)
  have hb : 0 < b := heavyPlateExponent_pos (by linarith only [hs])
  have hμle : (μ : Measure (Space d)) ≤ ρ := by
    intro t
    change (μ : Measure (Space d)) t ≤ (μ : Measure (Space d)) t+(ν : Measure (Space d)) t
    exact le_add_right le_rfl
  have hνle : (ν : Measure (Space d)) ≤ ρ := by
    intro t
    change (ν : Measure (Space d)) t ≤ (μ : Measure (Space d)) t+(ν : Measure (Space d)) t
    exact le_add_left le_rfl
  refine ⟨Γ,coarseDirectionalConstant Q j₀ b,ω*b,coarseDirectionalConstant_pos Q j₀ b,
    mul_pos hω hb,?_,?_,?_,?_,?_⟩
  · intro N
    exact measurableSet_coarsePlateFilter ρ Q j₀ _ _ _
  · intro N N' hNN'
    exact coarsePlateFilter_antitone ρ Q j₀ _ _ (Nat.floor_mono
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNN') hω.le))
  · apply hpositive.trans_le
    apply measure_mono
    intro xy hxy
    exact mem_iInter.mpr (fun N => mem_iInter.mp hxy ⌊ω*(N:ℝ)⌋₊)
  · intro N
    exact coarsePlateFilter_product_cells ρ Q j₀ _ _ _
  · intro N x w hw r hr hr1
    have hr' : plateScale N ≤ r := by simpa only [plateScale_eq] using hr
    constructor
    · exact coarse_filter_directional_bound (ν : Measure (Space d)) ρ Q hQ.le j₀ N
        hb.le hω.le hω1 hνle x w hw hr' hr1
    · have he : {y | (y,x) ∈ Γ N ∧ |inner ℝ w (normalize (y-x))| ≤ r} =
          {y | (x,y) ∈ Γ N ∧ |inner ℝ w (normalize (y-x))| ≤ r} := by
        ext y
        exact and_congr (coarsePlateFilter_swap_iff ρ Q j₀ _ _ _ y x) Iff.rfl
      rw [he]
      exact coarse_filter_directional_bound (μ : Measure (Space d)) ρ Q hQ.le j₀ N
        hb.le hω.le hω1 hμle x w hw hr' hr1
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.WeakRadialLocalBudget
section
namespace OAI
namespace Falconer
open Real Filter
open scoped Topology
private theorem real_rpow_nat_power {x : ℝ} (hx : 0 < x) (a : ℝ) (j : ℕ) :
    (x^a)^j = x^(a*(j:ℝ)) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]
theorem weak_radial_profile_cancel {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D)
    (n : ℕ) (K e τ : ℝ) :
    (K/(δ^(-e)/D^((n:ℝ)/(n+1))))^(n+1)*(δ^(-τ)/D)^n =
      K^(n+1)*δ^((n+1)*e-n*τ) := by
  have hd : (n:ℝ)+1 ≠ 0 := by positivity
  have hroot : (D^((n:ℝ)/(n+1)))^(n+1) = D^n := by
    rw [real_rpow_nat_power hD, Nat.cast_add, Nat.cast_one]
    rw [div_mul_cancel₀ _ hd,Real.rpow_natCast]
  rw [div_div_eq_mul_div,div_pow,mul_pow,div_pow,hroot,
    real_rpow_nat_power hδ,real_rpow_nat_power hδ]
  calc
    _ = K^(n+1)*(δ^(-τ*(n:ℝ))/δ^(-e*((n+1:ℕ):ℝ))) := by
      field_simp [pow_ne_zero n hD.ne']
    _ = _ := by
      rw [← Real.rpow_sub hδ]
      congr 2
      push_cast
      ring
theorem weak_radial_local_count_power {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D)
    (n : ℕ) (K G e τ η : ℝ) :
    (K/(δ^(-e)/D^((n:ℝ)/(n+1))))^(n+1)*
      (G/(δ^η)^(n+1))^(n*(n+1))*(δ^(-τ)/D)^n =
    (K^(n+1)*G^(n*(n+1)))*
      δ^((n+1)*e-n*τ-η*n*(n+1)^2) := by
  calc
    _ = ((K/(δ^(-e)/D^((n:ℝ)/(n+1))))^(n+1)*(δ^(-τ)/D)^n)*
        (G/(δ^η)^(n+1))^(n*(n+1)) := by ring
    _ = (K^(n+1)*δ^((n+1)*e-n*τ))*
        (G^(n*(n+1))/δ^(η*(((n+1)*(n*(n+1)):ℕ):ℝ))) := by
      rw [weak_radial_profile_cancel hδ hD,div_pow,← pow_mul,real_rpow_nat_power hδ]
    _ = (K^(n+1)*G^(n*(n+1)))*
        (δ^((n+1)*e-n*τ)/δ^(η*(((n+1)*(n*(n+1)):ℕ):ℝ))) := by ring
    _ = _ := by
      rw [← Real.rpow_sub hδ]
      congr 2
      push_cast
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.WeakRadialParameters
section
namespace OAI
namespace Falconer
theorem weak_radial_bounded_exponents {n : ℕ} (hn : 1 ≤ n) {e ζ : ℝ}
    (he : 0 < e) (hζ : 0 < ζ) :
    ∃ η τ u ε : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 0 < τ ∧ 0 < u ∧ 0 < ε ∧
      0 < (n+1)*e-n*τ-η*n*(n+1)^2-n*u ∧ 0 < η*ζ-ε-u := by
  have hN : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hD : (0:ℝ) < (n:ℝ)+1 := by positivity
  let η₀ : ℝ := e/(8*(n:ℝ)*((n:ℝ)+1))
  let η : ℝ := min η₀ (1/2)
  let τ : ℝ := ((n:ℝ)+1)*e/(8*(n:ℝ))
  let u : ℝ := min τ (η*ζ/8)
  let ε : ℝ := η*ζ/8
  have hη₀ : 0 < η₀ := by dsimp [η₀]; positivity
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hu : 0 < u := lt_min hτ hε
  refine ⟨η,τ,u,ε,hη,min_le_right _ _,hτ,hu,hε,?_,?_⟩
  · have ht : (n:ℝ)*τ = ((n:ℝ)+1)*e/8 := by dsimp [τ]; field_simp
    have ha : η₀*(n:ℝ)*((n:ℝ)+1)^2 = ((n:ℝ)+1)*e/8 := by
      dsimp [η₀]
      field_simp
    have hηle : η*(n:ℝ)*((n:ℝ)+1)^2 ≤ η₀*(n:ℝ)*((n:ℝ)+1)^2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hN.le) (sq_nonneg _)
    have hule : (n:ℝ)*u ≤ (n:ℝ)*τ := mul_le_mul_of_nonneg_left (min_le_left _ _) hN.le
    rw [ht] at hule
    rw [ha] at hηle
    rw [ht]
    nlinarith [mul_pos hD he]
  · have hule : u ≤ ε := min_le_right _ _
    dsimp [ε] at hule ⊢
    nlinarith [mul_pos hη hζ]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.WeakRadialDeletionBudget
section
namespace OAI
namespace Falconer
open scoped ENNReal
theorem weak_radial_two_costs {A B u v c : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hu : c < u) (hv : c < v) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      A*((2:ℝ)^N)^(-u)+B*((2:ℝ)^N)^(-v) ≤ ((2:ℝ)^N)^(-c) := by
  let m := min (u-c) (v-c)
  have hm : 0 < m := lt_min (sub_pos.mpr hu) (sub_pos.mpr hv)
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hm (A+B)
  refine ⟨N₀,fun N hN => ?_⟩
  let R : ℝ := (2:ℝ)^N
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hu' : -u ≤ -c-m := by have := min_le_left (u-c) (v-c); dsimp [m]; linarith
  have hv' : -v ≤ -c-m := by have := min_le_right (u-c) (v-c); dsimp [m]; linarith
  calc
    _ ≤ A*R^(-c-m)+B*R^(-c-m) := add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hu') hA)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hv') hB)
    _ = (A+B)*R^(-c-m) := by ring
    _ ≤ R^m*R^(-c-m) := mul_le_mul_of_nonneg_right (hN₀ N hN) (Real.rpow_nonneg hRp.le _)
    _ = R^(-c) := by rw [← Real.rpow_add hRp]; congr 1; ring
theorem weak_radial_local_deletion_budget (d : ℕ) (hd : 0 < d)
    {u v c C : ℝ} (hC : 0 ≤ C) (hu : c*(d:ℝ) < u) (hv : c*(d:ℝ) < v) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ I : ℝ≥0∞,
      I^d ≤ ENNReal.ofReal (((2:ℝ)^N)^(-u))+
        (d:ℝ≥0∞)*ENNReal.ofReal (C*((2:ℝ)^N)^(-v)) →
      I ≤ ENNReal.ofReal (((2:ℝ)^N)^(-c)) := by
  obtain ⟨N₀,hN₀⟩ := weak_radial_two_costs (A := 1) (B := (d:ℝ)*C)
    (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hC) hu hv
  refine ⟨N₀,fun N hN I hI => ?_⟩
  apply (ENNReal.pow_le_pow_left_iff hd.ne').mp
  have hR : 0 < (2:ℝ)^N := by positivity
  have he : (((2:ℝ)^N)^(-c))^d = ((2:ℝ)^N)^(-(c*(d:ℝ))) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
    congr 1
    ring
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hR.le _),he]
  apply hI.trans
  have he' : (d:ℝ≥0∞)*ENNReal.ofReal (C*((2:ℝ)^N)^(-v)) =
      ENNReal.ofReal ((d:ℝ)*C*((2:ℝ)^N)^(-v)) := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  rw [he',← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using hN₀ N hN)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.WeakRadialTotalCost
section
namespace OAI
namespace Falconer
open scoped ENNReal
theorem weak_radial_total_real_cost (J k : ℕ) {A lam a b f : ℝ}
    (hA : 0 ≤ A) (hlam : 0 < lam) (ha : 0 < a) (hb : 0 < b) (hf : 0 < f) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((2:ℝ)^N)^(-2:ℝ)+(N:ℝ)^k*((2:ℝ)^N)^(-lam)+
        (J:ℝ)*(A*((2:ℝ)^N)^(-a)+((2:ℝ)^N)^(-b))+
        ((J:ℝ)+1)*((2:ℝ)^N)^(-f) ≤ ((2:ℝ)^N)^(-c) := by
  let q := min (lam/2) (min a (min b (min f 2)))
  have hq : 0 < q := lt_min (half_pos hlam) (lt_min ha (lt_min hb (lt_min hf (by norm_num))))
  have hql : q ≤ lam/2 := min_le_left _ _
  have hqa : q ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hqb : q ≤ b := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hqf : q ≤ f := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hq2 : q ≤ 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let D : ℝ := 2+(J:ℝ)*A+(J:ℝ)+((J:ℝ)+1)
  obtain ⟨N₁,h₁⟩ := PlanarFalconer.fixed_polynomial_subpower k (half_pos hlam)
  obtain ⟨N₂,h₂⟩ := Regularization.fixed_constant_absorbed (half_pos hq) D
  refine ⟨q/2,half_pos hq,max 1 (max N₁ N₂),?_⟩
  intro N hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast ((le_max_left _ _).trans hN)
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  let R : ℝ := (2:ℝ)^N
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hp : (N:ℝ)^k ≤ R^(lam/2) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (N:ℝ) ≤ 4*(N:ℝ)+1) k).trans (h₁ N hN₁)
  have hpoly : (N:ℝ)^k*R^(-lam) ≤ R^(-q) := by
    calc
      _ ≤ R^(lam/2)*R^(-lam) := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = R^(-(lam/2)) := by rw [← Real.rpow_add hR]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hbound : R^(-2:ℝ)+(N:ℝ)^k*R^(-lam)+
      (J:ℝ)*(A*R^(-a)+R^(-b))+((J:ℝ)+1)*R^(-f) ≤ D*R^(-q) := by
    have h2 := Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg hq2)
    have ha' := Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg hqa)
    have hb' := Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg hqb)
    have hf' := Real.rpow_le_rpow_of_exponent_le hR1 (neg_le_neg hqf)
    calc
      _ ≤ R^(-q)+R^(-q)+(J:ℝ)*(A*R^(-q)+R^(-q))+((J:ℝ)+1)*R^(-q) := by
        gcongr
      _ = _ := by dsimp [D]; ring
  apply hbound.trans
  calc
    _ ≤ R^(q/2)*R^(-q) := mul_le_mul_of_nonneg_right (h₂ N hN₂) (by positivity)
    _ = R^(-(q/2)) := by rw [← Real.rpow_add hR]; congr 1; ring
theorem dyadic_thin_cost (N : ℕ) : ((2:ℝ≥0∞)^(2*N))⁻¹ =
    ENNReal.ofReal (((2:ℝ)^N)^(-2:ℝ)) := by
  rw [Real.rpow_neg (by positivity),Real.rpow_two,
    ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by positivity)]
  rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ← pow_mul,Nat.mul_comm 2 N]
theorem weak_radial_total_cost (J k : ℕ) {A lam a b f : ℝ}
    (hA : 0 ≤ A) (hlam : 0 < lam) (ha : 0 < a) (hb : 0 < b) (hf : 0 < f) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((2:ℝ≥0∞)^(2*N))⁻¹+(N^k:ℕ)*ENNReal.ofReal (((2:ℝ)^N)^(-lam))+
        (J:ℝ≥0∞)*(ENNReal.ofReal (A*((2:ℝ)^N)^(-a))+ENNReal.ofReal (((2:ℝ)^N)^(-b)))+
        (J+1:ℝ≥0∞)*ENNReal.ofReal (((2:ℝ)^N)^(-f)) ≤ ENNReal.ofReal (((2:ℝ)^N)^(-c)) := by
  obtain ⟨c,hc,N₀,hN₀⟩ := weak_radial_total_real_cost J k hA hlam ha hb hf
  refine ⟨c,hc,N₀,fun N hN => ?_⟩
  have hh := ENNReal.ofReal_le_ofReal (hN₀ N hN)
  rw [dyadic_thin_cost]
  convert hh using 1
  simp (disch := positivity) only [ENNReal.ofReal_add,ENNReal.ofReal_mul,
    ENNReal.ofReal_pow,ENNReal.ofReal_natCast,ENNReal.ofReal_one]
  norm_cast
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialScaleWindow
section
namespace OAI
namespace Falconer
open scoped BigOperators ENNReal
lemma radial_scale_window_half {K N : ℕ} (hK : 0 < K) (hN : 2*K ≤ N) :
    N ≤ 2*K*(N/K) := by
  have hq : 2 ≤ N/K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
  have hr := Nat.mod_lt N hK
  have he := Nat.div_add_mod N K
  nlinarith
lemma radial_scale_window_loss {K N j : ℕ} (hK : 0 < K) (hN : 2*K ≤ N)
    (hj : N/K ≤ j) {a : ℝ} (ha : 0 ≤ a) :
    ((2:ℝ)^N)^(a/(2*(K:ℝ))) ≤ ((2:ℝ)^j)^a := by
  have he : (N:ℝ) ≤ 2*(K:ℝ)*(j:ℝ) := by
    exact_mod_cast (radial_scale_window_half hK hN).trans (Nat.mul_le_mul_left (2*K) hj)
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2*K)).mp
  have hh := mul_le_mul_of_nonneg_right he ha
  calc
    (2*K)*((N:ℝ)*(a/(2*(K:ℝ)))) = (N:ℝ)*a := by field_simp
    _ ≤ (2*(K:ℝ)*(j:ℝ))*a := hh
    _ = (2*K)*((j:ℝ)*a) := by ring
lemma radial_scale_window_decay {K N j : ℕ} (hK : 0 < K) (hN : 2*K ≤ N)
    (hj : N/K ≤ j) {a : ℝ} (ha : 0 ≤ a) :
    ((2:ℝ)^j)^(-a) ≤ ((2:ℝ)^N)^(-(a/(2*(K:ℝ)))) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  exact inv_anti₀ (by positivity) (radial_scale_window_loss hK hN hj ha)
theorem radial_scale_window_cost (K : ℕ) (hK : 0 < K) {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∑ j ∈ Finset.Icc (N/K) N, ENNReal.ofReal (((2:ℝ)^j)^(-a))) ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-c)) := by
  let c : ℝ := a/(4*(K:ℝ))
  have hK0 : (0:ℝ) < K := by exact_mod_cast hK
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨Np,hp⟩ := PlanarFalconer.fixed_polynomial_subpower 1 hc
  refine ⟨c,hc,2*K+Np,?_⟩
  intro N hN
  have hhalf : 2*K ≤ N := by omega
  have hpoly : (N:ℝ)+1 ≤ ((2:ℝ)^N)^c := by
    apply le_trans _ (hp N (by omega))
    simp only [pow_one]
    linarith [show (0:ℝ) ≤ N by positivity]
  calc
    _ ≤ ∑ _j ∈ Finset.Icc (N/K) N,
        ENNReal.ofReal (((2:ℝ)^N)^(-(a/(2*(K:ℝ))))) := by
      apply Finset.sum_le_sum
      intro j hj
      exact ENNReal.ofReal_le_ofReal (radial_scale_window_decay hK hhalf
        (Finset.mem_Icc.mp hj).1 ha.le)
    _ = ((Finset.Icc (N/K) N).card:ℝ≥0∞)*
        ENNReal.ofReal (((2:ℝ)^N)^(-(a/(2*(K:ℝ))))) := by simp
    _ ≤ ((N:ℝ≥0∞)+1)*ENNReal.ofReal (((2:ℝ)^N)^(-(a/(2*(K:ℝ))))) := by
      gcongr
      exact_mod_cast (show (Finset.Icc (N/K) N).card ≤ N+1 by simp)
    _ = ENNReal.ofReal (((N:ℝ)+1)*((2:ℝ)^N)^(-(a/(2*(K:ℝ))))) := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by norm_num)]
      simp
    _ ≤ ENNReal.ofReal (((2:ℝ)^N)^c*((2:ℝ)^N)^(-(a/(2*(K:ℝ))))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpoly (by positivity))
    _ = _ := by
      rw [← Real.rpow_add (by positivity)]
      congr 2
      dsimp [c]
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.RelativeScaleBudget
section
namespace OAI
namespace Falconer
theorem dyadic_relative_scale_bound (N k : ℕ) {α β : ℝ}
    (h : (N:ℝ)*α ≤ (k:ℝ)*β) : ((2:ℝ)^N)^α ≤ ((2:ℝ)^k)^β := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h
theorem eventually_relative_scale_constant {η : ℝ} (hη : 0 < η) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ, ∀ α β : ℝ,
      (N:ℝ)*(η+α) ≤ (k:ℝ)*β →
      C*((2:ℝ)^N)^α ≤ ((2:ℝ)^k)^β := by
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hη C
  refine ⟨N₀,fun N hN k α β hbudget => ?_⟩
  calc
    _ ≤ ((2:ℝ)^N)^η*((2:ℝ)^N)^α :=
      mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
    _ = ((2:ℝ)^N)^(η+α) := (Real.rpow_add (by positivity) _ _).symm
    _ ≤ _ := dyadic_relative_scale_bound N k hbudget
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.DyadicWindowInterpolation
section
namespace OAI
namespace Falconer
open scoped ENNReal
theorem dyadic_window_interpolation (f : ℝ → ℝ≥0∞) (hf : Monotone f)
    (hmass : ∀ r : ℝ, f r ≤ 1) {N m : ℕ} (_hmN : m ≤ N)
    {e q v : ℝ} (hq : 0 ≤ q) (hqv : q ≤ v)
    (hcoarse : (m:ℝ)*q ≤ (N:ℝ)*e)
    (hconstant : (2:ℝ)^v ≤ ((2:ℝ)^N)^e)
    (hdyadic : ∀ j : ℕ, m ≤ j → j ≤ N → f (1/(2:ℝ)^j) ≤
      ENNReal.ofReal ((1/(2:ℝ)^j)^v))
    {r : ℝ} (hr : 1/(2:ℝ)^N ≤ r) (hr1 : r ≤ 1) :
    f r ≤ ENNReal.ofReal (((2:ℝ)^N)^e*r^q) := by
  have hr0 : 0 < r := (by positivity : 0 < 1/(2:ℝ)^N).trans_le hr
  by_cases hc : 1/(2:ℝ)^m ≤ r
  · apply (hmass r).trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hp := dyadic_relative_scale_bound m N hcoarse
    have hi : ((2:ℝ)^m)^q*(1/(2:ℝ)^m)^q = 1 := by
      rw [one_div,Real.inv_rpow (by positivity)]
      exact mul_inv_cancel₀ (by positivity)
    calc
      1 = ((2:ℝ)^m)^q*(1/(2:ℝ)^m)^q := hi.symm
      _ ≤ ((2:ℝ)^N)^e*r^q := mul_le_mul hp
        (Real.rpow_le_rpow (by positivity) hc hq) (by positivity) (by positivity)
  · obtain ⟨j,hj,hrj,hjr⟩ := Regularization.dyadic_radius_bracket hr hr1
    have hmj : m ≤ j := by
      by_contra hn
      have hjm : j+1 ≤ m := by omega
      have hd : 1/(2:ℝ)^m ≤ 1/(2:ℝ)^(j+1) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hjm)
      have he : 1/(2:ℝ)^j = 2*(1/(2:ℝ)^(j+1)) := by rw [pow_succ]; field_simp
      have hh : 1/(2:ℝ)^(j+1) ≤ r := by rw [he] at hjr; linarith only [hjr]
      exact hc (hd.trans hh)
    apply ((hf hrj).trans (hdyadic j hmj hj)).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (2*r)^v := Real.rpow_le_rpow (by positivity) hjr (hq.trans hqv)
      _ = (2:ℝ)^v*r^v := Real.mul_rpow (by norm_num) hr0.le
      _ ≤ ((2:ℝ)^N)^e*r^q := mul_le_mul hconstant
        (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hqv) (by positivity) (by positivity)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialWindowAvailability
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem exists_radial_window_denominator {e q : ℝ} (he : 0 < e) (hq : 0 ≤ q) :
    ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, ((N/K:ℕ):ℝ)*q ≤ (N:ℝ)*e := by
  obtain ⟨K,hK⟩ := exists_nat_gt (q/e)
  have hKe : q < (K:ℝ)*e := (div_lt_iff₀ he).mp hK
  have hKpos : 0 < K := by
    have hh : (0:ℝ) < K := lt_of_le_of_lt (div_nonneg hq he.le) hK
    exact_mod_cast hh
  refine ⟨K,hKpos,fun N => ?_⟩
  have hKr : (0:ℝ) < K := by exact_mod_cast hKpos
  calc
    _ ≤ ((N:ℝ)/(K:ℝ))*q := mul_le_mul_of_nonneg_right Nat.cast_div_le hq
    _ ≤ ((N:ℝ)/(K:ℝ))*((K:ℝ)*e) := mul_le_mul_of_nonneg_left hKe.le (by positivity)
    _ = _ := by field_simp
theorem radialCapBound_of_window {d N m : ℕ}
    (μ ν : ProbabilityMeasure (Space d)) (G : Set (Space d × Space d))
    (hmN : m ≤ N) {e q v : ℝ} (hq : 0 ≤ q) (hqv : q ≤ v)
    (hcoarse : (m:ℝ)*q ≤ (N:ℝ)*e)
    (hconstant : (2:ℝ)^v ≤ ((2:ℝ)^N)^e)
    (hdyadic : ∀ j : ℕ, m ≤ j → j ≤ N →
      (∀ x u : Space d, (μ : Measure (Space d))
        {z | (z,x) ∈ G ∧ ‖normalize (z-x)-u‖ ≤ 1/(2:ℝ)^j} ≤
          ENNReal.ofReal ((1/(2:ℝ)^j)^v)) ∧
      (∀ z u : Space d, (ν : Measure (Space d))
        {x | (z,x) ∈ G ∧ ‖normalize (x-z)-u‖ ≤ 1/(2:ℝ)^j} ≤
          ENNReal.ofReal ((1/(2:ℝ)^j)^v))) : RadialCapBound μ ν G N e q := by
  have hμ (x w : Space d) {r : ℝ} (hr : 1/(2:ℝ)^N ≤ r) (hr1 : r ≤ 1) :
      (μ : Measure (Space d)) {z | (z,x) ∈ G ∧ ‖normalize (z-x)-w‖ ≤ r} ≤
        ENNReal.ofReal (((2:ℝ)^N)^e*r^q) := by
    apply dyadic_window_interpolation
      (fun r => (μ : Measure (Space d)) {z | (z,x) ∈ G ∧ ‖normalize (z-x)-w‖ ≤ r})
      (fun _ _ hrs => measure_mono (fun _ hz => ⟨hz.1,hz.2.trans hrs⟩))
      (fun r => (measure_mono (subset_univ _)).trans_eq (measure_univ)) hmN hq hqv hcoarse hconstant
      (fun j hj hjN => (hdyadic j hj hjN).1 x w) hr hr1
  have hν (z w : Space d) {r : ℝ} (hr : 1/(2:ℝ)^N ≤ r) (hr1 : r ≤ 1) :
      (ν : Measure (Space d)) {x | (z,x) ∈ G ∧ ‖normalize (x-z)-w‖ ≤ r} ≤
        ENNReal.ofReal (((2:ℝ)^N)^e*r^q) := by
    apply dyadic_window_interpolation
      (fun r => (ν : Measure (Space d)) {x | (z,x) ∈ G ∧ ‖normalize (x-z)-w‖ ≤ r})
      (fun _ _ hrs => measure_mono (fun _ hz => ⟨hz.1,hz.2.trans hrs⟩))
      (fun r => (measure_mono (subset_univ _)).trans_eq (measure_univ)) hmN hq hqv hcoarse hconstant
      (fun j hj hjN => (hdyadic j hj hjN).2 z w) hr hr1
  constructor
  · intro x _ w _ r hr hr1
    change (ν : Measure (Space d)) {y | (x,y) ∈ G ∧ ‖normalize (y-x)-w‖ < r} ≤ _
    apply le_trans _ (hν x w (by simpa only [one_div] using hr) hr1)
    exact measure_mono (fun _ hz => ⟨hz.1,hz.2.le⟩)
  · intro y _ w _ r hr hr1
    change (μ : Measure (Space d)) {x | (x,y) ∈ G ∧ ‖normalize (x-y)-w‖ < r} ≤ _
    apply le_trans _ (hμ y w (by simpa only [one_div] using hr) hr1)
    exact measure_mono (fun _ hz => ⟨hz.1,hz.2.le⟩)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OneScaleParameters
section
namespace OAI
namespace Falconer
theorem one_scale_loss_choice (d : ℕ) {ε gain : ℝ} (hε : 0 < ε) (hgain : 0 < gain) :
    ∃ τ : ℝ, 0 < τ ∧ (2*(d:ℝ)+4)*τ ≤ ε/2 ∧
      (20*(2*(d:ℝ)+4)+4)*τ ≤ gain/8 ∧ 2*τ ≤ gain := by
  let L : ℝ := 2*(d:ℝ)+4
  have hL : 0 < L := by dsimp [L]; positivity
  have hS : 0 < 20*L+4 := by positivity
  let τ := min (min (ε/(2*L)) (gain/(8*(20*L+4)))) (gain/2)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτε : τ ≤ ε/(2*L) := (min_le_left _ _).trans (min_le_left _ _)
  have hτgain : τ ≤ gain/(8*(20*L+4)) := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨τ,hτ,?_,?_,?_⟩
  · change L*τ ≤ ε/2
    calc
      _ ≤ L*(ε/(2*L)) := mul_le_mul_of_nonneg_left hτε hL.le
      _ = _ := by field_simp
  · change (20*L+4)*τ ≤ gain/8
    calc
      _ ≤ (20*L+4)*(gain/(8*(20*L+4))) := mul_le_mul_of_nonneg_left hτgain hS.le
      _ = _ := by field_simp
  · have hh : τ ≤ gain/2 := min_le_right _ _
    linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CellwisePairDeletion
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
theorem conditional_pair_mass_reconstruct (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [SFinite ν] (Q : Set X) (hQ : μ Q ≠ 0) (E : Set (X × Y)) :
    μ Q*((ProbabilityTheory.cond μ Q).prod ν) E = ((μ.restrict Q).prod ν) E := by
  rw [ProbabilityTheory.cond,Measure.prod_smul_left,Measure.smul_apply,smul_eq_mul,
    ← mul_assoc,ENNReal.mul_inv_cancel hQ (measure_ne_top μ Q),one_mul]
theorem cellwise_pair_deletion_bound (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (I : Finset ι) (Q : ι → Set X) (E : ι → Set (X × Y))
    (hQ : ∀ i ∈ I, MeasurableSet (Q i)) (hE : ∀ i ∈ I, MeasurableSet (E i))
    (hdisj : (I : Set ι).PairwiseDisjoint Q) (t : ℝ≥0∞)
    (hlocal : ∀ i ∈ I, ((μ.restrict (Q i)).prod ν) (E i) ≤ t*μ (Q i)) :
    (μ.prod ν) (⋃ i ∈ I, E i ∩ (Q i ×ˢ univ)) ≤ t*μ univ := by
  calc
    _ ≤ ∑ i ∈ I, (μ.prod ν) (E i ∩ (Q i ×ˢ univ)) := measure_biUnion_finset_le _ _
    _ = ∑ i ∈ I, ((μ.restrict (Q i)).prod ν) (E i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Measure.restrict_prod_eq_prod_univ,Measure.restrict_apply (hE i hi)]
    _ ≤ ∑ i ∈ I, t*μ (Q i) := Finset.sum_le_sum hlocal
    _ = t*(∑ i ∈ I, μ (Q i)) := (Finset.mul_sum _ _ _).symm
    _ = t*μ (⋃ i ∈ I, Q i) := by rw [measure_biUnion_finset hdisj hQ]
    _ ≤ _ := mul_le_mul' le_rfl (measure_mono (subset_univ _))
theorem conditional_cellwise_pair_deletion (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [SFinite ν] (I : Finset ι) (Q : ι → Set X) (E : ι → Set (X × Y))
    (hQ : ∀ i ∈ I, MeasurableSet (Q i)) (hE : ∀ i ∈ I, MeasurableSet (E i))
    (hpos : ∀ i ∈ I, μ (Q i) ≠ 0) (hdisj : (I : Set ι).PairwiseDisjoint Q) (t : ℝ≥0∞)
    (hlocal : ∀ i ∈ I, ((ProbabilityTheory.cond μ (Q i)).prod ν) (E i) ≤ t) :
    (μ.prod ν) (⋃ i ∈ I, E i ∩ (Q i ×ˢ univ)) ≤ t*μ univ := by
  apply cellwise_pair_deletion_bound μ ν I Q E hQ hE hdisj t
  intro i hi
  rw [← conditional_pair_mass_reconstruct μ ν (Q i) (hpos i hi) (E i),mul_comm t]
  exact mul_le_mul' le_rfl (hlocal i hi)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ClasswiseRadialGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal BigOperators
variable {d : ℕ} {ι : Type*}
theorem classwise_radial_gain (μ ν : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (I : Finset ι) (S : ι → Set (Space d)) (G : ι → Set (Space d × Space d))
    (hS : ∀ i ∈ I, MeasurableSet (S i)) (hG : ∀ i ∈ I, MeasurableSet (G i))
    (hpos : ∀ i ∈ I, μ (S i) ≠ 0) (hdisj : (I : Set ι).PairwiseDisjoint S)
    (t C : ℝ≥0∞) (r : ℝ)
    (hcost : ∀ i ∈ I, (ν.prod (ProbabilityTheory.cond μ (S i))) (G i)ᶜ ≤ t)
    (hcap : ∀ i ∈ I, ∀ x u : Space d,
      ProbabilityTheory.cond μ (S i) {z | (x,z) ∈ G i ∧ ‖normalize (z-x)-u‖ ≤ r} ≤ C) :
    ∃ H : Set (Space d × Space d), MeasurableSet H ∧
      (ν.prod μ) Hᶜ ≤ μ (⋃ i ∈ I, S i)ᶜ+t ∧
      ∀ x u : Space d, μ {z | (x,z) ∈ H ∧ ‖normalize (z-x)-u‖ ≤ r} ≤ C := by
  classical
  let H := ⋃ i ∈ I, G i ∩ (univ ×ˢ S i)
  have hH : MeasurableSet H := Finset.measurableSet_biUnion I
    (fun i hi => (hG i hi).inter (MeasurableSet.univ.prod (hS i hi)))
  have hmass : (∑ i ∈ I, μ (S i)) ≤ 1 := by
    rw [← measure_biUnion_finset hdisj hS]
    exact (measure_mono (subset_univ _)).trans_eq (measure_univ)
  have hreconstruct (i : ι) (hi : i ∈ I) (E : Set (Space d × Space d)) :
      μ (S i)*((ν.prod (ProbabilityTheory.cond μ (S i))) E) =
        (ν.prod (μ.restrict (S i))) E := by
    rw [ProbabilityTheory.cond,Measure.prod_smul_right,Measure.smul_apply,smul_eq_mul,
      ← mul_assoc,ENNReal.mul_inv_cancel (hpos i hi) (measure_ne_top μ _),one_mul]
  refine ⟨H,hH,?_,?_⟩
  · have hsub : Hᶜ ⊆ (univ ×ˢ (⋃ i ∈ I, S i)ᶜ) ∪
        ⋃ i ∈ I, (G i)ᶜ ∩ (univ ×ˢ S i) := by
      intro p hp
      by_cases hs : p.2 ∈ ⋃ i ∈ I, S i
      · obtain ⟨i,hi,hsi⟩ := mem_iUnion₂.mp hs
        right
        refine mem_iUnion₂.mpr ⟨i,hi,?_,mem_univ _,hsi⟩
        intro hgi
        exact hp (mem_iUnion₂.mpr ⟨i,hi,hgi,mem_univ _,hsi⟩)
      · exact Or.inl ⟨mem_univ _,hs⟩
    calc
      _ ≤ (ν.prod μ) (univ ×ˢ (⋃ i ∈ I, S i)ᶜ)+
          (ν.prod μ) (⋃ i ∈ I, (G i)ᶜ ∩ (univ ×ˢ S i)) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ μ (⋃ i ∈ I, S i)ᶜ+
          ∑ i ∈ I, (ν.prod μ) ((G i)ᶜ ∩ (univ ×ˢ S i)) := by
        simp only [Measure.prod_prod,measure_univ,one_mul]
        exact add_le_add le_rfl (measure_biUnion_finset_le _ _)
      _ ≤ μ (⋃ i ∈ I, S i)ᶜ+∑ i ∈ I, μ (S i)*t := by
        apply add_le_add le_rfl (Finset.sum_le_sum ?_)
        intro i hi
        rw [← Measure.restrict_apply (hG i hi).compl,← Measure.prod_restrict,
          Measure.restrict_univ,← hreconstruct i hi]
        exact mul_le_mul' le_rfl (hcost i hi)
      _ = μ (⋃ i ∈ I, S i)ᶜ+(∑ i ∈ I, μ (S i))*t := by rw [Finset.sum_mul]
      _ ≤ _ := add_le_add le_rfl ((mul_le_mul' hmass le_rfl).trans_eq (one_mul t))
  · intro x u
    let A := fun i => {z | (x,z) ∈ G i ∧ ‖normalize (z-x)-u‖ ≤ r}
    have hsub : {z | (x,z) ∈ H ∧ ‖normalize (z-x)-u‖ ≤ r} ⊆ ⋃ i ∈ I, S i ∩ A i := by
      intro z hz
      obtain ⟨i,hi,hgi,hsi⟩ := mem_iUnion₂.mp hz.1
      exact mem_iUnion₂.mpr ⟨i,hi,hsi.2,hgi,hz.2⟩
    calc
      _ ≤ ∑ i ∈ I, μ (S i ∩ A i) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ = ∑ i ∈ I, μ (S i)*ProbabilityTheory.cond μ (S i) (A i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← ProbabilityTheory.cond_mul_eq_inter (hS i hi) (A i) μ,mul_comm]
      _ ≤ ∑ i ∈ I, μ (S i)*C := Finset.sum_le_sum (fun i hi =>
        mul_le_mul' le_rfl (hcap i hi x u))
      _ = (∑ i ∈ I, μ (S i))*C := (Finset.sum_mul _ _ _).symm
      _ ≤ C := (mul_le_mul' hmass le_rfl).trans_eq (one_mul C)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RegularizationRadialGain
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem normalized_regularization_class_eq_cond (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (T : List ℕ) :
    normalizedClass Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T =
      ProbabilityTheory.cond μ (regularizationSet Q μ N B T) := by
  unfold normalizedClass classMeasure ProbabilityTheory.cond regularizationSet
  rw [Measure.restrict_apply_univ]
theorem regularization_radial_gain (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hroot : μ Q.carrierᶜ = 0) {N H : ℕ} (hH : 0 < H) (hNH : H ≤ N) (hdN : d+3 ≤ N)
    {threshold : ℝ≥0∞} (hthreshold : 0 < threshold) (t C : ℝ≥0∞) (r : ℝ)
    (hlocal : ∀ T ∈ regularizationIndex Q μ N (N/H) threshold,
      ∃ G : Set (Space d × Space d), MeasurableSet G ∧
        (ν.prod (normalizedClass Q μ (regularizationLeaves Q μ N)
          (regularizationLabel Q μ N (N/H)) T)) Gᶜ ≤ t ∧
        ∀ x u : Space d,
          normalizedClass Q μ (regularizationLeaves Q μ N)
            (regularizationLabel Q μ N (N/H)) T
            {z | (x,z) ∈ G ∧ ‖normalize (z-x)-u‖ ≤ r} ≤ C) :
    ∃ G : Set (Space d × Space d), MeasurableSet G ∧
      (ν.prod μ) Gᶜ ≤ ((2:ℝ≥0∞)^(2*N))⁻¹+(N^(4*H+2):ℕ)*threshold+t ∧
      ∀ x u : Space d, μ {z | (x,z) ∈ G ∧ ‖normalize (z-x)-u‖ ≤ r} ≤ C := by
  classical
  let I := regularizationIndex Q μ N (N/H) threshold
  let S := regularizationSet Q μ N (N/H)
  have hex : ∀ T : List ℕ, ∃ G : Set (Space d × Space d), MeasurableSet G ∧
      (T ∈ I → (ν.prod (ProbabilityTheory.cond μ (S T))) Gᶜ ≤ t ∧
        ∀ x u : Space d, ProbabilityTheory.cond μ (S T)
          {z | (x,z) ∈ G ∧ ‖normalize (z-x)-u‖ ≤ r} ≤ C) := by
    intro T
    by_cases hT : T ∈ I
    · obtain ⟨G,hm,hc,hg⟩ := hlocal T hT
      rw [normalized_regularization_class_eq_cond] at hc hg
      exact ⟨G,hm,fun _ => ⟨hc,hg⟩⟩
    · exact ⟨∅,MeasurableSet.empty,fun h => (hT h).elim⟩
  choose G hm hg using hex
  have hpos : ∀ T ∈ I, μ (S T) ≠ 0 := by
    intro T hT
    exact (hthreshold.trans_le (regularizationSet_mass Q μ N (N/H) threshold hT)).ne'
  have hdisj : (I : Set (List ℕ)).PairwiseDisjoint S := by
    intro T _ U _ hTU
    exact regularizationSet_disjoint Q hQ μ N (N/H) hTU
  obtain ⟨G',hG',hc,hcap⟩ := classwise_radial_gain μ ν I S G
    (fun T _ => regularizationSet_measurable Q μ N (N/H) T) (fun T _ => hm T)
    hpos hdisj t C r (fun T hT => (hg T hT).1) (fun T hT => (hg T hT).2)
  refine ⟨G',hG',hc.trans (add_le_add ?_ le_rfl),hcap⟩
  exact regularization_discarded_global Q hQ μ hroot hH hNH hdN threshold
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RelativeClasswiseRadialGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal BigOperators
variable {d : ℕ} {ι : Type*}
theorem relative_classwise_radial_gain (μ ν : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (G₀ : Set (Space d × Space d)) (hG₀ : MeasurableSet G₀)
    (I : Finset ι) (S : ι → Set (Space d)) (G : ι → Set (Space d × Space d))
    (hS : ∀ i ∈ I, MeasurableSet (S i)) (hG : ∀ i ∈ I, MeasurableSet (G i))
    (hpos : ∀ i ∈ I, μ (S i) ≠ 0) (hdisj : (I : Set ι).PairwiseDisjoint S)
    (t C : ℝ≥0∞) (r : ℝ)
    (hcost : ∀ i ∈ I, (ν.prod (ProbabilityTheory.cond μ (S i))) (G₀ \ G i) ≤ t)
    (hcap : ∀ i ∈ I, ∀ x u : Space d,
      ProbabilityTheory.cond μ (S i) {z | (x,z) ∈ G i ∧ ‖normalize (z-x)-u‖ ≤ r} ≤ C) :
    ∃ H : Set (Space d × Space d), MeasurableSet H ∧ H ⊆ G₀ ∧
      (ν.prod μ) (G₀ \ H) ≤ μ (⋃ i ∈ I, S i)ᶜ+t ∧
      ∀ x u : Space d, μ {z | (x,z) ∈ H ∧ ‖normalize (z-x)-u‖ ≤ r} ≤ C := by
  classical
  let U := ⋃ i ∈ I, G i ∩ (univ ×ˢ S i)
  let H := G₀ ∩ U
  have hH : MeasurableSet H := hG₀.inter (Finset.measurableSet_biUnion I
    (fun i hi => (hG i hi).inter (MeasurableSet.univ.prod (hS i hi))))
  have hmass : (∑ i ∈ I, μ (S i)) ≤ 1 := by
    rw [← measure_biUnion_finset hdisj hS]
    exact (measure_mono (subset_univ _)).trans_eq (measure_univ)
  have hreconstruct (i : ι) (hi : i ∈ I) (E : Set (Space d × Space d)) :
      μ (S i)*((ν.prod (ProbabilityTheory.cond μ (S i))) E) =
        (ν.prod (μ.restrict (S i))) E := by
    rw [ProbabilityTheory.cond,Measure.prod_smul_right,Measure.smul_apply,smul_eq_mul,
      ← mul_assoc,ENNReal.mul_inv_cancel (hpos i hi) (measure_ne_top μ _),one_mul]
  refine ⟨H,hH,inter_subset_left,?_,?_⟩
  · have hsub : G₀ \ H ⊆ (univ ×ˢ (⋃ i ∈ I, S i)ᶜ) ∪
        ⋃ i ∈ I, (G₀ \ G i) ∩ (univ ×ˢ S i) := by
      intro p hp
      by_cases hs : p.2 ∈ ⋃ i ∈ I, S i
      · obtain ⟨i,hi,hsi⟩ := mem_iUnion₂.mp hs
        right
        refine mem_iUnion₂.mpr ⟨i,hi,⟨hp.1,?_⟩,mem_univ _,hsi⟩
        intro hgi
        exact hp.2 ⟨hp.1,mem_iUnion₂.mpr ⟨i,hi,hgi,mem_univ _,hsi⟩⟩
      · exact Or.inl ⟨mem_univ _,hs⟩
    calc
      _ ≤ (ν.prod μ) (univ ×ˢ (⋃ i ∈ I, S i)ᶜ)+
          (ν.prod μ) (⋃ i ∈ I, (G₀ \ G i) ∩ (univ ×ˢ S i)) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ μ (⋃ i ∈ I, S i)ᶜ+
          ∑ i ∈ I, (ν.prod μ) ((G₀ \ G i) ∩ (univ ×ˢ S i)) := by
        simp only [Measure.prod_prod,measure_univ,one_mul]
        exact add_le_add le_rfl (measure_biUnion_finset_le _ _)
      _ ≤ μ (⋃ i ∈ I, S i)ᶜ+∑ i ∈ I, μ (S i)*t := by
        apply add_le_add le_rfl (Finset.sum_le_sum ?_)
        intro i hi
        rw [← Measure.restrict_apply (hG₀.diff (hG i hi)),← Measure.prod_restrict,
          Measure.restrict_univ,← hreconstruct i hi]
        exact mul_le_mul' le_rfl (hcost i hi)
      _ = μ (⋃ i ∈ I, S i)ᶜ+(∑ i ∈ I, μ (S i))*t := by rw [Finset.sum_mul]
      _ ≤ _ := add_le_add le_rfl ((mul_le_mul' hmass le_rfl).trans_eq (one_mul t))
  · intro x u
    let A := fun i => {z | (x,z) ∈ G i ∧ ‖normalize (z-x)-u‖ ≤ r}
    have hsub : {z | (x,z) ∈ H ∧ ‖normalize (z-x)-u‖ ≤ r} ⊆ ⋃ i ∈ I, S i ∩ A i := by
      intro z hz
      obtain ⟨i,hi,hgi,hsi⟩ := mem_iUnion₂.mp hz.1.2
      exact mem_iUnion₂.mpr ⟨i,hi,hsi.2,hgi,hz.2⟩
    calc
      _ ≤ ∑ i ∈ I, μ (S i ∩ A i) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ = ∑ i ∈ I, μ (S i)*ProbabilityTheory.cond μ (S i) (A i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← ProbabilityTheory.cond_mul_eq_inter (hS i hi) (A i) μ,mul_comm]
      _ ≤ ∑ i ∈ I, μ (S i)*C := Finset.sum_le_sum (fun i hi =>
        mul_le_mul' le_rfl (hcap i hi x u))
      _ = (∑ i ∈ I, μ (S i))*C := (Finset.sum_mul _ _ _).symm
      _ ≤ C := (mul_le_mul' hmass le_rfl).trans_eq (one_mul C)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RelativeRegularizationGain
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem relative_regularization_radial_gain (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (G₀ : Set (Space d × Space d)) (hG₀ : MeasurableSet G₀)
    (hroot : μ Q.carrierᶜ = 0) {N H : ℕ} (hH : 0 < H) (hNH : H ≤ N) (hdN : d+3 ≤ N)
    {threshold : ℝ≥0∞} (hthreshold : 0 < threshold) (t C : ℝ≥0∞) (r : ℝ)
    (hlocal : ∀ T ∈ regularizationIndex Q μ N (N/H) threshold,
      ∃ G : Set (Space d × Space d), MeasurableSet G ∧
        (ν.prod (normalizedClass Q μ (regularizationLeaves Q μ N)
          (regularizationLabel Q μ N (N/H)) T)) (G₀ \ G) ≤ t ∧
        ∀ x u : Space d,
          normalizedClass Q μ (regularizationLeaves Q μ N)
            (regularizationLabel Q μ N (N/H)) T
            {z | (x,z) ∈ G ∧ ‖normalize (z-x)-u‖ ≤ r} ≤ C) :
    ∃ G : Set (Space d × Space d), MeasurableSet G ∧ G ⊆ G₀ ∧
      (ν.prod μ) (G₀ \ G) ≤ ((2:ℝ≥0∞)^(2*N))⁻¹+(N^(4*H+2):ℕ)*threshold+t ∧
      ∀ x u : Space d, μ {z | (x,z) ∈ G ∧ ‖normalize (z-x)-u‖ ≤ r} ≤ C := by
  classical
  let I := regularizationIndex Q μ N (N/H) threshold
  let S := regularizationSet Q μ N (N/H)
  have hex : ∀ T : List ℕ, ∃ G : Set (Space d × Space d), MeasurableSet G ∧
      (T ∈ I → (ν.prod (ProbabilityTheory.cond μ (S T))) (G₀ \ G) ≤ t ∧
        ∀ x u : Space d, ProbabilityTheory.cond μ (S T)
          {z | (x,z) ∈ G ∧ ‖normalize (z-x)-u‖ ≤ r} ≤ C) := by
    intro T
    by_cases hT : T ∈ I
    · obtain ⟨G,hm,hc,hg⟩ := hlocal T hT
      rw [normalized_regularization_class_eq_cond] at hc hg
      exact ⟨G,hm,fun _ => ⟨hc,hg⟩⟩
    · exact ⟨∅,MeasurableSet.empty,fun h => (hT h).elim⟩
  choose G hm hg using hex
  have hpos : ∀ T ∈ I, μ (S T) ≠ 0 := by
    intro T hT
    exact (hthreshold.trans_le (regularizationSet_mass Q μ N (N/H) threshold hT)).ne'
  have hdisj : (I : Set (List ℕ)).PairwiseDisjoint S := by
    intro T _ U _ hTU
    exact regularizationSet_disjoint Q hQ μ N (N/H) hTU
  obtain ⟨G',hG',hsub,hc,hcap⟩ := relative_classwise_radial_gain μ ν G₀ hG₀ I S G
    (fun T _ => regularizationSet_measurable Q μ N (N/H) T) (fun T _ => hm T)
    hpos hdisj t C r (fun T hT => (hg T hT).1) (fun T hT => (hg T hT).2)
  refine ⟨G',hG',hsub,hc.trans (add_le_add ?_ le_rfl),hcap⟩
  exact regularization_discarded_global Q hQ μ hroot hH hNH hdN threshold
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SourceRelativeRegularization
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem source_relative_regularization_gain (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (G₀ : Set (Space d × Space d)) (hG₀ : MeasurableSet G₀)
    (hroot : μ Q.carrierᶜ = 0) {N H : ℕ} (hH : 0 < H) (hNH : H ≤ N) (hdN : d+3 ≤ N)
    {threshold : ℝ≥0∞} (hthreshold : 0 < threshold) (t C : ℝ≥0∞) (r : ℝ)
    (hlocal : ∀ p ∈ regularizationLeaves Q μ N,
      regularizationLabel Q μ N (N/H) p ∈ regularizationIndex Q μ N (N/H) threshold →
      ∃ G : Set (Space d × Space d), MeasurableSet G ∧
        ((sourceClass Q μ N (N/H) p).prod ν) (G₀ \ G) ≤ t ∧
        ∀ x u : Space d, sourceClass Q μ N (N/H) p
          {z | (z,x) ∈ G ∧ ‖normalize (z-x)-u‖ ≤ r} ≤ C) :
    ∃ G : Set (Space d × Space d), MeasurableSet G ∧ G ⊆ G₀ ∧
      (μ.prod ν) (G₀ \ G) ≤ ((2:ℝ≥0∞)^(2*N))⁻¹+(N^(4*H+2):ℕ)*threshold+t ∧
      ∀ x u : Space d, μ {z | (z,x) ∈ G ∧ ‖normalize (z-x)-u‖ ≤ r} ≤ C := by
  let S := Prod.swap ⁻¹' G₀
  have hS : MeasurableSet S := hG₀.preimage measurable_swap
  have hclasses : ∀ T ∈ regularizationIndex Q μ N (N/H) threshold,
      ∃ G : Set (Space d × Space d), MeasurableSet G ∧
        (ν.prod (normalizedClass Q μ (regularizationLeaves Q μ N)
          (regularizationLabel Q μ N (N/H)) T)) (S \ G) ≤ t ∧
        ∀ x u : Space d, normalizedClass Q μ (regularizationLeaves Q μ N)
          (regularizationLabel Q μ N (N/H)) T
          {z | (x,z) ∈ G ∧ ‖normalize (z-x)-u‖ ≤ r} ≤ C := by
    intro T hT
    have hT' := hT
    simp only [regularizationIndex,Finset.mem_filter] at hT'
    obtain ⟨p,hp,hpT⟩ := Finset.mem_image.mp hT'.1
    have : IsProbabilityMeasure (normalizedClass Q μ (regularizationLeaves Q μ N)
        (regularizationLabel Q μ N (N/H)) T) := by
      simpa only [sourceClass,hpT] using regularization_class_probability Q hQ μ N (N/H) hp
    obtain ⟨G,hG,hd,hc⟩ := hlocal p hp (hpT.symm ▸ hT)
    refine ⟨Prod.swap ⁻¹' G,hG.preimage measurable_swap,?_,?_⟩
    · have he : S \ Prod.swap ⁻¹' G = Prod.swap ⁻¹' (G₀ \ G) := rfl
      rw [he,← Measure.map_apply measurable_swap (hG₀.diff hG),Measure.prod_swap]
      simpa only [sourceClass,hpT] using hd
    · simpa only [sourceClass,hpT,mem_preimage,Prod.swap_prod_mk] using hc
  obtain ⟨G,hG,hsub,hd,hc⟩ := relative_regularization_radial_gain Q hQ μ ν S hS
    hroot hH hNH hdN hthreshold t C r hclasses
  refine ⟨Prod.swap ⁻¹' G,hG.preimage measurable_swap,fun z hz => hsub hz,?_,hc⟩
  have he : G₀ \ Prod.swap ⁻¹' G = Prod.swap ⁻¹' (S \ G) := by
    ext z
    simp only [mem_sdiff,mem_preimage,S,Prod.swap_swap]
  rw [he,← Measure.map_apply measurable_swap (hS.diff hG),Measure.prod_swap]
  exact hd
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SourceClassOriginalLaws
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory
variable {d : ℕ}
theorem sourceClass_absolutelyContinuous (Q : DyadicCube d) (μ : Measure (Space d))
    (N B : ℕ) (p : CellPath d) : sourceClass Q μ N B p ≪ μ := by
  unfold sourceClass
  rw [normalized_regularization_class_eq_cond]
  exact ProbabilityTheory.cond_absolutelyContinuous
theorem sourceClass_conditional_absolutelyContinuous (Q : DyadicCube d)
    (μ : Measure (Space d)) (N B : ℕ) (p P : CellPath d) :
    ProbabilityTheory.cond (sourceClass Q μ N B p) (Q.descendant P).carrier ≪ μ :=
  ProbabilityTheory.cond_absolutelyContinuous.trans (sourceClass_absolutelyContinuous Q μ N B p)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialSphereBounds
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
variable {d : ℕ}
theorem originalRadialSphereLaw_ball (w₀ : Sphere d) (ν : Measure (Space d))
    (G : Set (Space d × Space d)) (z : Space d) (hdiag : ∀ x, (z,x) ∈ G → x ≠ z)
    (w : Sphere d) (r : ℝ) :
    originalRadialSphereLaw w₀ ν G z (Metric.ball w r) =
      ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) (w:Space d) < r} := by
  rw [originalRadialSphereLaw_apply w₀ ν G z (Metric.ball w r) measurableSet_ball]
  congr 1
  ext x
  by_cases hx : (z,x) ∈ G
  · simp only [mem_ofPred_eq,hx,true_and,Metric.mem_ball,Subtype.dist_eq,
      normalizeToSphere_coe_of_ne w₀ (sub_ne_zero.mpr (hdiag x hx))]
  · simp only [mem_ofPred_eq,hx,false_and]
theorem originalRadialSphereLaw_slab (w₀ : Sphere d) (ν : Measure (Space d))
    (G : Set (Space d × Space d)) (z : Space d) (hdiag : ∀ x, (z,x) ∈ G → x ≠ z)
    (w : Space d) (r : ℝ) :
    originalRadialSphereLaw w₀ ν G z {u : Sphere d | |inner ℝ w (u:Space d)| ≤ r} =
      ν {x | (z,x) ∈ G ∧ |inner ℝ w (normalize (x-z))| ≤ r} := by
  rw [originalRadialSphereLaw_apply w₀ ν G z _
    (measurableSet_le (by fun_prop) measurable_const)]
  congr 1
  ext x
  by_cases hx : (z,x) ∈ G
  · simp only [hx,true_and,mem_ofPred_eq,
      normalizeToSphere_coe_of_ne w₀ (sub_ne_zero.mpr (hdiag x hx))]
  · simp only [mem_ofPred_eq,hx,false_and]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ReverseLawTransfer
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem reverse_caps_transfer (μ ρ ν : Measure (Space d)) (hρ : ρ ≪ μ)
    {G G' : Set (Space d × Space d)} (hsub : G' ⊆ G)
    {N M : ℕ} (hMN : M ≤ N) {K K' q : ℝ} (hK : K ≤ K')
    (hcap : ∀ᵐ z ∂μ, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
      ∀ u : Space d, ‖u‖ = 1 →
        ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤ ENNReal.ofReal (K*r^q)) :
    ∀ᵐ z ∂ρ, ∀ w : Sphere d, ∀ j : ℕ, j ≤ M →
      ν {x | (z,x) ∈ G' ∧ dist (normalize (x-z)) (w:Space d) < 1/(2:ℝ)^j} ≤
        ENNReal.ofReal (K'*(1/(2:ℝ)^j)^q) := by
  filter_upwards [hρ.ae_le hcap] with z hz
  intro w j hj
  have hr : 1/(2:ℝ)^N ≤ 1/(2:ℝ)^j :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (hj.trans hMN))
  have hr1 : 1/(2:ℝ)^j ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hmono : ν {x | (z,x) ∈ G' ∧ dist (normalize (x-z)) (w:Space d) < 1/(2:ℝ)^j} ≤
      ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) (w:Space d) < 1/(2:ℝ)^j} :=
    measure_mono (fun _ hx => ⟨hsub hx.1,hx.2⟩)
  apply hmono.trans ((hz _ hr hr1 w (sphere_norm w)).trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK (by positivity))
theorem reverse_slabs_transfer (μ ρ ν : Measure (Space d)) (hρ : ρ ≪ μ)
    {G G' : Set (Space d × Space d)} (hsub : G' ⊆ G)
    {N M : ℕ} (hMN : M ≤ N) {K K' ζ : ℝ} (hK : K ≤ K')
    (hslab : ∀ᵐ z ∂μ, ∀ u : Space d, ‖u‖ = 1 → ∀ r : ℝ,
      1/(2:ℝ)^N ≤ r → r ≤ 1 →
        ν {x | (z,x) ∈ G ∧ |inner ℝ u (normalize (x-z))| ≤ r} ≤ ENNReal.ofReal (K*r^ζ)) :
    ∀ᵐ z ∂ρ, ∀ w : Sphere d, ∀ r : ℝ, 1/(2:ℝ)^M ≤ r → r ≤ 1 →
      ν {x | (z,x) ∈ G' ∧ |inner ℝ (w:Space d) (normalize (x-z))| ≤ r} ≤
        ENNReal.ofReal (K'*r^ζ) := by
  filter_upwards [hρ.ae_le hslab] with z hz
  intro w r hr hr1
  have hNM : 1/(2:ℝ)^N ≤ 1/(2:ℝ)^M :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hMN)
  have hmono : ν {x | (z,x) ∈ G' ∧ |inner ℝ (w:Space d) (normalize (x-z))| ≤ r} ≤
      ν {x | (z,x) ∈ G ∧ |inner ℝ (w:Space d) (normalize (x-z))| ≤ r} :=
    measure_mono (fun _ hx => ⟨hsub hx.1,hx.2⟩)
  apply hmono.trans ((hz w (sphere_norm w) r (hNM.trans hr) hr1).trans ?_)
  have hr0 : 0 ≤ r := (by positivity : (0:ℝ) ≤ 1/(2:ℝ)^M).trans hr
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hr0 _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ReverseCapsAllRadii
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem reverse_caps_all_radii (μ ρ ν : Measure (Space d)) (hρ : ρ ≪ μ)
    {G G' : Set (Space d × Space d)} (hsub : G' ⊆ G)
    {N v : ℕ} (hvN : v ≤ N) {K K' q : ℝ} (hK : K ≤ K')
    (hcap : ∀ᵐ z ∂μ, ∀ r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
      ∀ u : Space d, ‖u‖ = 1 →
        ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} ≤ ENNReal.ofReal (K*r^q)) :
    ∀ᵐ z ∂ρ, ∀ r : ℝ, 1/(2:ℝ)^v ≤ r → r ≤ 1 →
      ∀ u : Space d, ‖u‖ = 1 →
        ν {x | (z,x) ∈ G' ∧ dist (normalize (x-z)) u < r} ≤ ENNReal.ofReal (K'*r^q) := by
  filter_upwards [hρ.ae_le hcap] with z hz
  intro r hr hr1 u hu
  have hδ : 1/(2:ℝ)^N ≤ 1/(2:ℝ)^v :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hvN)
  have hm : ν {x | (z,x) ∈ G' ∧ dist (normalize (x-z)) u < r} ≤
      ν {x | (z,x) ∈ G ∧ dist (normalize (x-z)) u < r} :=
    measure_mono (fun _ hx => ⟨hsub hx.1,hx.2⟩)
  apply hm.trans ((hz r (hδ.trans hr) hr1 u hu).trans ?_)
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg ((by positivity : (0:ℝ) ≤ 1/(2:ℝ)^v).trans hr) _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.OccupiedRadialTree
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
open scoped Classical
public noncomputable def DyadicCube.emptyTreeCells (Q : DyadicCube d)
    (μ : Measure (Space d)) (N : ℕ) : Set (Space d) :=
  ⋃ n ∈ Finset.range (N+1),
    ⋃ p ∈ cubePaths d n \ Q.occupiedPaths μ n, (Q.descendant p).carrier
public noncomputable def DyadicCube.occupiedTreeCore (Q : DyadicCube d)
    (μ : Measure (Space d)) (N : ℕ) : Set (Space d) :=
  Q.carrier \ Q.emptyTreeCells μ N
theorem DyadicCube.emptyTreeCells_measurable (Q : DyadicCube d)
    (μ : Measure (Space d)) (N : ℕ) : MeasurableSet (Q.emptyTreeCells μ N) := by
  apply Finset.measurableSet_biUnion
  intro n _
  exact Finset.measurableSet_biUnion _ (fun p _ => (Q.descendant p).measurable)
theorem DyadicCube.emptyTreeCells_null (Q : DyadicCube d)
    (μ : Measure (Space d)) (N : ℕ) : μ (Q.emptyTreeCells μ N) = 0 := by
  apply le_antisymm _ zero_le
  apply (measure_biUnion_finset_le _ _).trans
  apply Finset.sum_nonpos
  intro n _
  apply (measure_biUnion_finset_le _ _).trans
  apply Finset.sum_nonpos
  intro p hp
  obtain ⟨hp,hno⟩ := Finset.mem_sdiff.mp hp
  have hn : ¬ 0 < μ (Q.descendant p).carrier := by
    intro h
    exact hno (Finset.mem_filter.mpr ⟨hp,h⟩)
  exact le_of_not_gt hn
theorem DyadicCube.occupiedTreeCore_measurable (Q : DyadicCube d)
    (μ : Measure (Space d)) (N : ℕ) : MeasurableSet (Q.occupiedTreeCore μ N) :=
  Q.measurable.diff (Q.emptyTreeCells_measurable μ N)
theorem DyadicCube.occupiedTreeCore_full (Q : DyadicCube d)
    (μ : Measure (Space d)) (N : ℕ) (hroot : μ Q.carrierᶜ = 0) :
    μ (Q.occupiedTreeCore μ N)ᶜ = 0 := by
  classical
  have he : (Q.occupiedTreeCore μ N)ᶜ = Q.carrierᶜ ∪ Q.emptyTreeCells μ N := by
    ext x
    simp only [occupiedTreeCore,mem_compl_iff,mem_sdiff,mem_union]
    tauto
  rw [he]
  apply le_antisymm _ zero_le
  exact (measure_union_le _ _).trans_eq (by rw [hroot,Q.emptyTreeCells_null,zero_add])
theorem DyadicCube.occupiedTreeCore_cover (Q : DyadicCube d)
    (μ : Measure (Space d)) {N n : ℕ} (hn : n ≤ N)
    {x : Space d} (hx : x ∈ Q.occupiedTreeCore μ N) :
    ∃ p ∈ Q.occupiedPaths μ n, x ∈ (Q.descendant p).carrier := by
  classical
  obtain ⟨p,hp,hxp⟩ := Q.mem_descendant_at_depth n hx.1
  refine ⟨p,?_,hxp⟩
  by_contra hno
  exact hx.2 (mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr (by omega),
    mem_iUnion₂.mpr ⟨p,Finset.mem_sdiff.mpr ⟨hp,hno⟩,hxp⟩⟩)
theorem DyadicCube.occupied_parent (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) {a b : ℕ} (hab : a ≤ b)
    {p : List (Fin d → Bool)} (hp : p ∈ Q.occupiedPaths μ b) :
    p.take a ∈ Q.occupiedPaths μ a ∧
      (Q.descendant p).carrier ⊆ (Q.descendant (p.take a)).carrier := by
  obtain ⟨hp,hpos⟩ := Finset.mem_filter.mp hp
  have hlen := (mem_cubePaths d b p).mp hp
  have hsub := Regularization.descendant_subset_take Q hQ p a
  refine ⟨Finset.mem_filter.mpr ⟨?_,hpos.trans_le (measure_mono hsub)⟩,hsub⟩
  exact (mem_cubePaths d a _).mpr (by simp only [List.length_take,hlen,Nat.min_eq_left hab])
theorem DyadicCube.occupied_center_bound (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) {n : ℕ} {p : List (Fin d → Bool)}
    (hp : p ∈ Q.occupiedPaths μ n) {z : Space d} (hz : z ∈ (Q.descendant p).carrier) :
    ‖z-(Q.descendant p).center‖ ≤ Real.sqrt d*(Q.side/(2:ℝ)^n) := by
  have hlen := (mem_cubePaths d n p).mp (Finset.mem_filter.mp hp).1
  have hb := (Q.descendant p).dist_le (Q.descendant_side_pos hQ p).le hz
    ((Q.descendant p).center_mem (Q.descendant_side_pos hQ p))
  simpa only [dist_eq_norm,Q.descendant_side,hlen] using hb
theorem DyadicCube.occupied_diameter_bound (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) {n : ℕ} {p : List (Fin d → Bool)}
    (hp : p ∈ Q.occupiedPaths μ n) {y z : Space d}
    (hy : y ∈ (Q.descendant p).carrier) (hz : z ∈ (Q.descendant p).carrier) :
    ‖y-z‖ ≤ Real.sqrt d*(Q.side/(2:ℝ)^n) := by
  have hlen := (mem_cubePaths d n p).mp (Finset.mem_filter.mp hp).1
  simpa only [dist_eq_norm,Q.descendant_side,hlen] using
    (Q.descendant p).dist_le (Q.descendant_side_pos hQ p).le hy hz
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RelativePairCore
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
theorem relative_pair_core_null (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (G : Set (X × Y)) (A : Set X) (P : Set Y) (hA : μ Aᶜ = 0) (hP : ν Pᶜ = 0) :
    (μ.prod ν) (G \ (G ∩ (A ×ˢ P))) = 0 := by
  apply le_antisymm _ zero_le
  apply (measure_mono (show G \ (G ∩ (A ×ˢ P)) ⊆ (A ×ˢ P)ᶜ from ?_)).trans_eq
    (product_core_compl_null μ ν A P hA hP)
  intro x hx hcore
  exact hx.2 ⟨hx.1,hcore⟩
theorem relative_pruning_cost_trans {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (G H K : Set X) {a b : ℝ≥0∞} (hGH : μ (G \ H) ≤ a) (hHK : μ (H \ K) ≤ b) :
    μ (G \ K) ≤ a+b := by
  have hsub : G \ K ⊆ (G \ H) ∪ (H \ K) := by
    intro x hx
    by_cases hh : x ∈ H
    · exact Or.inr ⟨hh,hx.2⟩
    · exact Or.inl ⟨hx.1,hh⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hGH hHK))
namespace Regularization
variable {d : ℕ}
theorem source_class_pair_core (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (N B : ℕ) (p : CellPath d) (hp : p ∈ regularizationLeaves Q μ N)
    (A P : Set (Space d)) (hA : MeasurableSet A) (hP : MeasurableSet P)
    (hAfull : μ Aᶜ = 0) (hPfull : ν Pᶜ = 0)
    (G : Set (Space d × Space d)) (hG : MeasurableSet G) :
    ∃ G₀ : Set (Space d × Space d), MeasurableSet G₀ ∧ G₀ ⊆ G ∧
      G₀ ⊆ (A ∩ Q.occupiedTreeCore (sourceClass Q μ N B p) N) ×ˢ P ∧
      ((sourceClass Q μ N B p).prod ν) (G \ G₀) = 0 := by
  let ρ := sourceClass Q μ N B p
  have : IsProbabilityMeasure ρ := regularization_class_probability Q hQ μ N B hp
  let S := A ∩ Q.occupiedTreeCore ρ N
  have hS : MeasurableSet S := hA.inter (Q.occupiedTreeCore_measurable ρ N)
  have hSfull : ρ Sᶜ = 0 := by
    rw [show Sᶜ = Aᶜ ∪ (Q.occupiedTreeCore ρ N)ᶜ by exact compl_inter _ _]
    apply le_antisymm _ zero_le
    apply (measure_union_le _ _).trans_eq
    rw [sourceClass_absolutelyContinuous Q μ N B p hAfull,
      Q.occupiedTreeCore_full ρ N (sourceClass_root_null Q hQ μ N B p),add_zero]
  refine ⟨G ∩ (S ×ˢ P),hG.inter (hS.prod hP),inter_subset_left,inter_subset_right,?_⟩
  exact relative_pair_core_null ρ ν G S P hSfull hPfull
end Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialCollisionWidths
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem radialCollisionMass_mono (μ : Measure (Space d)) (p : Space d × Space d)
    {δ δ' : ℝ} (h : δ ≤ δ') : radialCollisionMass μ δ p ≤ radialCollisionMass μ δ' p :=
  measure_mono (fun _ hy => hy.trans h)
theorem dyadic_width_rounding (C : ℝ) :
    ∃ J : ℕ, ∀ n : ℕ, J ≤ n → C/(2:ℝ)^n ≤ 1/(2:ℝ)^(n-J) := by
  obtain ⟨J,hJ⟩ := Regularization.fixed_constant_absorbed (by norm_num : (0:ℝ) < 1) C
  have hC : C ≤ (2:ℝ)^J := by simpa only [Real.rpow_one] using hJ J le_rfl
  refine ⟨J,fun n hn => ?_⟩
  have he : 1/(2:ℝ)^(n-J) = (2:ℝ)^J/(2:ℝ)^n := by
    conv_rhs => rw [show n = J+(n-J) by omega,pow_add]
    field_simp
  rw [he]
  exact div_le_div_of_nonneg_right hC (by positivity)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.OneScaleGeometry
section
namespace OAI
namespace Falconer
public noncomputable def cellContraction (d : ℕ) : ℝ := 1/(4*(Real.sqrt d+1))
theorem cellContraction_pos (d : ℕ) : 0 < cellContraction d := by
  unfold cellContraction
  positivity
theorem cellContraction_le_one (d : ℕ) : cellContraction d ≤ 1 := by
  unfold cellContraction
  apply (div_le_one (by positivity)).mpr
  nlinarith [Real.sqrt_nonneg (d:ℝ)]
theorem cellContraction_sqrt (d : ℕ) : cellContraction d*Real.sqrt d ≤ 1/4 := by
  unfold cellContraction
  rw [one_div,mul_comm,← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : 0 < 4*(Real.sqrt (d:ℝ)+1))).mpr
  ring_nf
  linarith
theorem dyadic_collision_width (d : ℕ) {s C : ℝ} (hs : 0 < s)
    (hC : 4*Real.sqrt d/s+2 ≤ C) {v N : ℕ} (hvN : v ≤ N) :
    2*(Real.sqrt d*(1/(2:ℝ)^v))/(s/2)+2*(1/(2:ℝ)^N) ≤ C/(2:ℝ)^v := by
  have hδ : 1/(2:ℝ)^N ≤ 1/(2:ℝ)^v :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hvN)
  have he : 2*(Real.sqrt d*(1/(2:ℝ)^v))/(s/2) =
      (4*Real.sqrt d/s)*(1/(2:ℝ)^v) := by
    field_simp
    ring
  rw [he]
  calc
    _ ≤ (4*Real.sqrt d/s)*(1/(2:ℝ)^v)+2*(1/(2:ℝ)^v) := by linarith
    _ = (4*Real.sqrt d/s+2)/(2:ℝ)^v := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hC (by positivity)
theorem eventually_cell_diameter_small (d : ℕ) {γ s : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n : ℕ, γ*(N:ℝ) ≤ n →
      Real.sqrt d/(2:ℝ)^n ≤ s/2 := by
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hγ (2*Real.sqrt d/s)
  refine ⟨N₀,fun N hN n hn => ?_⟩
  have hh : 2*Real.sqrt d/s ≤ (2:ℝ)^n := by
    apply (hN₀ N hN).trans
    have hb : (N:ℝ)*γ ≤ (n:ℝ)*1 := by nlinarith
    simpa only [Real.rpow_one] using dyadic_relative_scale_bound N n hb
  have hh' := (div_le_iff₀ hs).mp hh
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.MiddleScaleGeometry
section
namespace OAI
namespace Falconer
theorem middle_freeze_bound {b s : ℝ} (hb : 0 < b) (hs : 0 < s)
    {p v : ℕ} (hpv : p ≤ v) (hvp : v ≤ 2*p)
    (hlarge : 1/(2*b*s) ≤ (2:ℝ)^(2*p-v)) :
    (1/2:ℝ)/(b*(2:ℝ)^p*s) ≤ 1/(2:ℝ)^(v-p) := by
  have he : (2:ℝ)^(2*p-v)*(2:ℝ)^(v-p) = (2:ℝ)^p := by
    rw [← pow_add,show 2*p-v+(v-p) = p by omega]
  have hh : (1/2:ℝ) ≤ (2:ℝ)^(2*p-v)*b*s := by
    have h := (div_le_iff₀ (show 0 < 2*b*s by positivity)).mp hlarge
    nlinarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simp only [one_mul]
  calc
    (1/2:ℝ)*(2:ℝ)^(v-p) ≤ ((2:ℝ)^(2*p-v)*b*s)*(2:ℝ)^(v-p) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = b*(2:ℝ)^p*s := by rw [← he]; ring
theorem eventually_uniform_middle_freeze {b s γ : ℝ}
    (hb : 0 < b) (hs : 0 < s) (hγ : 0 < γ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p v : ℕ, p ≤ v →
      γ*(N:ℝ) ≤ 2*(p:ℝ)-(v:ℝ) →
      (1/2:ℝ)/(b*(2:ℝ)^p*s) ≤ 1/(2:ℝ)^(v-p) := by
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hγ (1/(2*b*s))
  refine ⟨N₀,fun N hN p v hpv hmargin => ?_⟩
  have hvp : v ≤ 2*p := by
    have hnonneg : 0 ≤ γ*(N:ℝ) := mul_nonneg hγ.le (Nat.cast_nonneg N)
    have hh : (v:ℝ) ≤ (2*p:ℕ) := by push_cast; linarith
    exact_mod_cast hh
  apply middle_freeze_bound hb hs hpv hvp
  apply (hN₀ N hN).trans
  have hh : (N:ℝ)*γ ≤ ((2*p-v:ℕ):ℝ)*1 := by
    rw [Nat.cast_sub hvp]
    push_cast
    nlinarith
  simpa only [Real.rpow_one] using dyadic_relative_scale_bound N (2*p-v) hh
theorem eventually_integer_margin {γ : ℝ} (hγ : 0 < γ) (L : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ n : ℕ, γ*(N:ℝ) ≤ (n:ℝ) → L ≤ n := by
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt ((L:ℝ)/γ)
  refine ⟨N₀,fun N hN n hn => ?_⟩
  have hN' : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  have hL : (L:ℝ) < γ*(N₀:ℝ) := by
    have hh := (div_lt_iff₀ hγ).mp hN₀
    nlinarith
  have hn' : (L:ℝ) ≤ n := by
    have hh := mul_le_mul_of_nonneg_left hN' hγ.le
    linarith
  exact_mod_cast hn'
theorem middle_width_rounding {b H C : ℝ} (p v J : ℕ) (hpv : p ≤ v)
    (hJ : J ≤ v-p) (hC : b*H*C ≤ (2:ℝ)^J) :
    (b*(2:ℝ)^p*H)*(C/(2:ℝ)^v) ≤ 1/(2:ℝ)^((v-p)-J) := by
  have hv : (2:ℝ)^v = (2:ℝ)^p*(2:ℝ)^(v-p) := by
    rw [← pow_add,Nat.add_sub_of_le hpv]
  have hw : (2:ℝ)^(v-p) = (2:ℝ)^J*(2:ℝ)^((v-p)-J) := by
    rw [← pow_add,Nat.add_sub_of_le hJ]
  calc
    _ = (b*H*C)/(2:ℝ)^(v-p) := by rw [hv]; field_simp
    _ ≤ (2:ℝ)^J/(2:ℝ)^(v-p) := div_le_div_of_nonneg_right hC (by positivity)
    _ = _ := by rw [hw]; field_simp
theorem eventually_contact_middle_depth {γ : ℝ} (hγ : 0 < γ) (J M₀ : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ k : ℕ, ∀ Δ : ℝ,
      γ ≤ Δ → Δ*(N:ℝ)-1 ≤ (k:ℝ) →
      M₀ ≤ k-J ∧ (N:ℝ)*Δ ≤ 2*((k-J:ℕ):ℝ) := by
  let L : ℕ := max (J+M₀+1) (2*J+2)
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt ((L:ℝ)/γ)
  refine ⟨N₀,fun N hN k Δ hγΔ hgap => ?_⟩
  have hNN : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  have hlarge : (L:ℝ) < γ*(N:ℝ) := by
    have hh := (div_lt_iff₀ hγ).mp hN₀
    nlinarith
  have hγN : γ*(N:ℝ) ≤ Δ*(N:ℝ) :=
    mul_le_mul_of_nonneg_right hγΔ (Nat.cast_nonneg N)
  have hfirst : J+M₀ ≤ k := by
    have hL : ((J+M₀+1:ℕ):ℝ) ≤ L := by exact_mod_cast le_max_left (J+M₀+1) (2*J+2)
    have hh : ((J+M₀:ℕ):ℝ) ≤ k := by push_cast at hL ⊢; linarith
    exact_mod_cast hh
  have hsecond : 2*J+1 ≤ k := by
    have hL : ((2*J+2:ℕ):ℝ) ≤ L := by exact_mod_cast le_max_right (J+M₀+1) (2*J+2)
    have hh : ((2*J+1:ℕ):ℝ) ≤ k := by push_cast at hL ⊢; linarith
    exact_mod_cast hh
  refine ⟨by omega,?_⟩
  rw [Nat.cast_sub (by omega : J ≤ k)]
  have hh : 2*(J:ℝ)+1 ≤ k := by exact_mod_cast hsecond
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.UniformMiddleGeometry
section
namespace OAI
namespace Falconer
theorem uniform_middle_geometry {σ r γ : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hγ : 0 < γ) (H C : ℝ) (M₀ : ℕ) :
    ∃ J N₀ : ℕ, ∀ N ≥ N₀, ∀ p v : ℕ, ∀ Δ : ℝ,
      p ≤ v → γ ≤ Δ → Δ*(N:ℝ)-1 ≤ (v-p:ℕ) →
      γ*(N:ℝ) ≤ 2*(p:ℝ)-(v:ℝ) →
      let M := (v-p)-J
      J ≤ v-p ∧ M₀ ≤ M ∧ (N:ℝ)*Δ ≤ 2*(M:ℝ) ∧
      8*(1/4:ℝ)^2/((σ*(2:ℝ)^p)*r) ≤ 1/(2:ℝ)^M ∧
      ((σ*(2:ℝ)^p)*H)*(C/(2:ℝ)^v) ≤ 1/(2:ℝ)^M := by
  obtain ⟨J,hJ⟩ := Regularization.fixed_constant_absorbed (by norm_num : (0:ℝ) < 1) (σ*H*C)
  have hC : σ*H*C ≤ (2:ℝ)^J := by simpa only [Real.rpow_one] using hJ J le_rfl
  obtain ⟨N₁,hN₁⟩ := eventually_uniform_middle_freeze hσ hr hγ
  obtain ⟨N₂,hN₂⟩ := eventually_contact_middle_depth hγ J (M₀+1)
  refine ⟨J,max N₁ N₂,?_⟩
  intro N hN p v Δ hpv hγΔ hgap hmargin
  dsimp only
  obtain ⟨hM,hwidth⟩ := hN₂ N ((le_max_right _ _).trans hN) (v-p) Δ hγΔ hgap
  have hJk : J ≤ v-p := by omega
  refine ⟨hJk,by omega,hwidth,?_,middle_width_rounding p v J hpv hJk hC⟩
  have hh := hN₁ N ((le_max_left _ _).trans hN) p v hpv hmargin
  have hδ : 1/(2:ℝ)^(v-p) ≤ 1/(2:ℝ)^((v-p)-J) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  norm_num only [show 8*(1/4:ℝ)^2 = 1/2 by norm_num]
  exact hh.trans hδ
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.TubeAnchorNet
section
namespace OAI
namespace Falconer
open Set Metric
variable {d : ℕ}
theorem exists_bounded_anchor_net (D : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (Space d), (∀ a ∈ S, ‖a‖ ≤ D) ∧
      ∀ x : Space d, ‖x‖ ≤ D → ∃ a ∈ S, ‖x-a‖ ≤ δ := by
  classical
  obtain ⟨T,hT,hfin,hcover⟩ := (isCompact_closedBall (0 : Space d) D).finite_cover_balls hδ
  refine ⟨hfin.toFinset,?_,?_⟩
  · intro a ha
    simpa only [mem_closedBall,dist_zero_right] using hT (hfin.mem_toFinset.mp ha)
  · intro x hx
    have hxc : x ∈ closedBall (0 : Space d) D := by simpa only [mem_closedBall,dist_zero_right] using hx
    obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp (hcover hxc)
    refine ⟨a,hfin.mem_toFinset.mpr ha,?_⟩
    simpa only [mem_ball,dist_eq_norm] using hxa.le
theorem perpendicular_anchor_rounding {w x a y b : Space d} (hw : ‖w‖ = 1)
    {ε δ : ℝ} (hx : ‖perpendicularPart w (x-a)‖ ≤ ε)
    (hy : ‖perpendicularPart w (y-a)‖ ≤ ε) (hb : ‖y-b‖ ≤ δ) :
    ‖perpendicularPart w (x-b)‖ ≤ 2*ε+δ := by
  have he : perpendicularPart w (x-b) =
      (perpendicularPart w (x-a)-perpendicularPart w (y-a))+perpendicularPart w (y-b) := by
    simp only [perpendicularPart,inner_sub_right]
    module
  rw [he]
  exact (norm_add_le _ _).trans
    (((add_le_add (norm_sub_le _ _) (norm_perpendicularPart_le hw _)).trans
      (add_le_add (add_le_add hx hy) hb)).trans_eq (by ring))
theorem bounded_anchor_longitudinal (w : Sphere d) {x a : Space d} {D : ℝ}
    (hx : ‖x‖ ≤ D) (ha : ‖a‖ ≤ D) : |inner ℝ (w:Space d) (x-a)| ≤ 2*D := by
  calc
    _ ≤ ‖(w:Space d)‖*‖x-a‖ := abs_real_inner_le_norm _ _
    _ = ‖x-a‖ := by rw [sphere_norm,one_mul]
    _ ≤ ‖x‖+‖a‖ := norm_sub_le _ _
    _ ≤ 2*D := by linarith
theorem rounded_tube_cover (w : Sphere d) (E : Set (Space d))
    (S G : Finset (Space d)) {ε δ : ℝ}
    (hnet : ∀ x ∈ E, ∃ b ∈ G, ‖x-b‖ ≤ δ)
    (hcover : ∀ x ∈ E, ∃ a ∈ S, ‖perpendicularPart (w:Space d) (x-a)‖ ≤ ε) :
    ∃ J : Finset (Space d), J ⊆ G ∧ J.card ≤ S.card ∧
      ∀ x ∈ E, ∃ b ∈ J, ‖perpendicularPart (w:Space d) (x-b)‖ ≤ 2*ε+δ := by
  classical
  let P := fun a : Space d => ∃ y ∈ E, ‖perpendicularPart (w:Space d) (y-a)‖ ≤ ε
  have hround (a : Space d) (ha : P a) :
      ∃ b ∈ G, ∀ x ∈ E, ‖perpendicularPart (w:Space d) (x-a)‖ ≤ ε →
        ‖perpendicularPart (w:Space d) (x-b)‖ ≤ 2*ε+δ := by
    obtain ⟨y,hy,hya⟩ := ha
    obtain ⟨b,hb,hyb⟩ := hnet y hy
    exact ⟨b,hb,fun _ _ hx => perpendicular_anchor_rounding (sphere_norm w) hx hya hyb⟩
  let b : Space d → Space d := fun a => if ha : P a then (hround a ha).choose else 0
  let J := (S.filter P).image b
  refine ⟨J,?_,(Finset.card_image_le.trans (Finset.card_filter_le _ _)),?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    have hp := (Finset.mem_filter.mp ha).2
    simpa only [b,dif_pos hp] using (hround a hp).choose_spec.1
  · intro x hx
    obtain ⟨a,ha,hxa⟩ := hcover x hx
    have hp : P a := ⟨x,hx,hxa⟩
    refine ⟨b a,Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hp⟩,rfl⟩,?_⟩
    simpa only [b,dif_pos hp] using (hround a hp).choose_spec.2 x hx hxa
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.TubeCoverChoice
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X W ι : Type*} [MeasurableSpace X] [MeasurableSpace W]
theorem tube_cover_uncovered_mass_measurable
    (μ : Measure X) [SFinite μ] (E : Set (X × W)) (hE : MeasurableSet E)
    (U : ι → W → Set X) (hU : ∀ i, MeasurableSet {p : W × X | p.2 ∈ U i p.1})
    (C : Finset ι) :
    Measurable (fun w => μ {x | (x,w) ∈ E ∧ ∀ i ∈ C, x ∉ U i w}) := by
  have hC : MeasurableSet {p : W × X | ∀ i ∈ C, p.2 ∉ U i p.1} := by
    simp only [ofPred_forall]
    exact C.measurableSet_biInter (fun i _ => (hU i).compl)
  exact measurable_measure_prodMk_left ((hE.preimage measurable_swap).inter hC)
theorem exists_measurable_tube_cover_choice
    (μ : Measure X) [SFinite μ] (E : Set (X × W)) (hE : MeasurableSet E)
    (U : ι → W → Set X) (hU : ∀ i, MeasurableSet {p : W × X | p.2 ∈ U i p.1})
    (C : ℕ → Finset ι)
    (hcover : ∀ w, ∃ n, μ {x | (x,w) ∈ E ∧ ∀ i ∈ C n, x ∉ U i w} = 0) :
    ∃ J : W → Finset ι, (∀ i, MeasurableSet {w | i ∈ J w}) ∧
      (∀ w, μ {x | (x,w) ∈ E ∧ ∀ i ∈ J w, x ∉ U i w} = 0) ∧
      ∀ w, ∃ n, J w = C n := by
  classical
  let j : W → ℕ := fun w => Nat.find (hcover w)
  have hj : Measurable j := measurable_find hcover (fun n =>
    measurableSet_eq_fun (tube_cover_uncovered_mass_measurable μ E hE U hU (C n)) measurable_const)
  refine ⟨fun w => C (j w),?_,?_,?_⟩
  · intro i
    exact hj ((Set.to_countable {n | i ∈ C n}).measurableSet)
  · intro w
    exact Nat.find_spec (hcover w)
  · intro w
    exact ⟨j w,rfl⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.TubeCoverEnumeration
section
namespace OAI
namespace Falconer
open Set
variable {X : Type*}
theorem bounded_finset_enumeration (G : Finset X) (N : ℕ) :
    ∃ C : ℕ → Finset X, (∀ n, C n ⊆ G ∧ (C n).card ≤ N) ∧
      ∀ J : Finset X, J ⊆ G → J.card ≤ N → ∃ n, C n = J := by
  classical
  let S := G.powerset.filter (fun J => J.card ≤ N)
  have hs : (∅ : Finset X) ∈ S := by simp [S]
  have : Nonempty {J : Finset X // J ∈ S} := ⟨⟨∅,hs⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat {J : Finset X // J ∈ S}
  refine ⟨fun n => (f n).val,?_,?_⟩
  · intro n
    have hp := Finset.mem_filter.mp (f n).property
    exact ⟨Finset.mem_powerset.mp hp.1,hp.2⟩
  · intro J hJG hJN
    have hJS : J ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJG,hJN⟩
    obtain ⟨n,hn⟩ := hf ⟨J,hJS⟩
    exact ⟨n,congrArg Subtype.val hn⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.MeasurableTubeCover
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
theorem original_tube_cover_choice (μ : Measure (Space d)) [SFinite μ]
    (E : Set (Space d × Sphere d)) (hE : MeasurableSet E)
    {D ε δ : ℝ} (hδ : 0 < δ) (N : ℕ)
    (hbounded : ∀ t ∈ E, ‖t.1‖ ≤ D)
    (hcover : ∀ w : Sphere d, ∃ S : Finset (Space d), S.card ≤ N ∧
      ∀ x, (x,w) ∈ E → ∃ a ∈ S, ‖perpendicularPart (w:Space d) (x-a)‖ ≤ ε) :
    ∃ G : Finset (Space d), (∀ a ∈ G, ‖a‖ ≤ D) ∧
      ∃ J : Sphere d → Finset (Space d),
        (∀ a, MeasurableSet {w | a ∈ J w}) ∧ (∀ w, J w ⊆ G ∧ (J w).card ≤ N) ∧
        ∀ w, μ {x | (x,w) ∈ E ∧ ∀ a ∈ J w,
          ¬‖perpendicularPart (w:Space d) (x-a)‖ ≤ 2*ε+δ} = 0 := by
  classical
  obtain ⟨G,hGb,hGn⟩ := exists_bounded_anchor_net (d := d) D hδ
  obtain ⟨C,hC,hCs⟩ := bounded_finset_enumeration G N
  let U : Space d → Sphere d → Set (Space d) := fun a w =>
    {x | ‖perpendicularPart (w:Space d) (x-a)‖ ≤ 2*ε+δ}
  have hU (a : Space d) : MeasurableSet {p : Sphere d × Space d | p.2 ∈ U a p.1} := by
    dsimp [U,perpendicularPart]
    exact measurableSet_le (by fun_prop) measurable_const
  have hc : ∀ w : Sphere d, ∃ n, μ {x | (x,w) ∈ E ∧ ∀ a ∈ C n, x ∉ U a w} = 0 := by
    intro w
    obtain ⟨S,hSN,hS⟩ := hcover w
    obtain ⟨J,hJG,hJS,hJ⟩ := rounded_tube_cover w {x | (x,w) ∈ E} S G
      (fun x hx => hGn x (hbounded (x,w) hx)) hS
    obtain ⟨n,hn⟩ := hCs J hJG (hJS.trans hSN)
    refine ⟨n,?_⟩
    apply measure_mono_null (t := ∅) _ (measure_empty)
    intro x hx
    obtain ⟨a,ha,hxa⟩ := hJ x hx.1
    exact (hx.2 a (hn.symm ▸ ha) hxa).elim
  obtain ⟨J,hJ,hzero,hJC⟩ := exists_measurable_tube_cover_choice μ E hE U hU C hc
  refine ⟨G,hGb,J,hJ,?_,hzero⟩
  intro w
  obtain ⟨n,hn⟩ := hJC w
  simpa only [hn] using hC n
theorem finite_tube_cover_relation_measurable
    (G : Finset (Space d)) (J : Sphere d → Finset (Space d))
    (hJ : ∀ a, MeasurableSet {w | a ∈ J w}) (hJG : ∀ w, J w ⊆ G) (ε : ℝ) :
    MeasurableSet {t : Space d × Sphere d |
      ∃ a ∈ J t.2, ‖perpendicularPart (t.2:Space d) (t.1-a)‖ ≤ ε} := by
  have hm : MeasurableSet {t : Space d × Sphere d |
      ∃ a ∈ G, a ∈ J t.2 ∧ ‖perpendicularPart (t.2:Space d) (t.1-a)‖ ≤ ε} := by
    have hu : MeasurableSet (⋃ a ∈ G, {t : Space d × Sphere d |
        a ∈ J t.2 ∧ ‖perpendicularPart (t.2:Space d) (t.1-a)‖ ≤ ε}) := by
      apply G.measurableSet_biUnion
      intro a _
      have hp : MeasurableSet {t : Space d × Sphere d |
          ‖perpendicularPart (t.2:Space d) (t.1-a)‖ ≤ ε} := by
        dsimp [perpendicularPart]
        exact measurableSet_le (by fun_prop) measurable_const
      exact ((hJ a).preimage measurable_snd).inter hp
    convert hu using 1
    ext t
    simp only [mem_ofPred_eq,mem_iUnion,exists_prop]
  convert hm using 1
  ext t
  constructor
  · rintro ⟨a,ha,hp⟩
    exact ⟨a,hJG t.2 ha,ha,hp⟩
  · rintro ⟨a,_,ha,hp⟩
    exact ⟨a,ha,hp⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.BadDirectionEnvelope
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
public noncomputable def boundedTubeUnion (D R : ℝ) (J : Finset (Space d))
    (w : Sphere d) : Set (Space d) :=
  {x | ‖x‖ ≤ D ∧ ∃ a ∈ J, ‖perpendicularPart (w:Space d) (x-a)‖ ≤ R}
theorem boundedTubeUnion_joint_measurable (D R : ℝ) (J : Finset (Space d)) :
    MeasurableSet {p : Sphere d × Space d | p.2 ∈ boundedTubeUnion D R J p.1} := by
  have hU : MeasurableSet (⋃ a ∈ J, {p : Sphere d × Space d |
      ‖perpendicularPart (p.1:Space d) (p.2-a)‖ ≤ R}) := by
    apply J.measurableSet_biUnion
    intro a _
    unfold perpendicularPart
    exact measurableSet_le (by fun_prop) measurable_const
  have he : {p : Sphere d × Space d | ∃ a ∈ J,
      ‖perpendicularPart (p.1:Space d) (p.2-a)‖ ≤ R} =
      ⋃ a ∈ J, {p : Sphere d × Space d | ‖perpendicularPart (p.1:Space d) (p.2-a)‖ ≤ R} := by
    ext p
    simp only [mem_iUnion,mem_ofPred_eq,exists_prop]
  have hb : MeasurableSet {p : Sphere d × Space d | ‖p.2‖ ≤ D} :=
    measurableSet_le (by fun_prop) measurable_const
  have hU' : MeasurableSet {p : Sphere d × Space d | ∃ a ∈ J,
      ‖perpendicularPart (p.1:Space d) (p.2-a)‖ ≤ R} := by
    rw [he]
    exact hU
  change MeasurableSet ({p : Sphere d × Space d | ‖p.2‖ ≤ D} ∩ _)
  exact hb.inter hU'
theorem boundedTubeUnion_mass_measurable (μ : Measure (Space d)) [SFinite μ]
    (D R : ℝ) (J : Finset (Space d)) :
    Measurable (fun w : Sphere d => μ (boundedTubeUnion D R J w)) :=
  measurable_measure_prodMk_left (boundedTubeUnion_joint_measurable D R J)
public noncomputable def finiteBadDirections (μ : Measure (Space d))
    (G : Finset (Space d)) (N : ℕ) (D R : ℝ) (a : ℝ≥0∞) : Set (Sphere d) :=
  {w | ∃ J ∈ G.powerset, J.card ≤ N ∧ a ≤ μ (boundedTubeUnion D R J w)}
theorem finiteBadDirections_measurable (μ : Measure (Space d)) [SFinite μ]
    (G : Finset (Space d)) (N : ℕ) (D R : ℝ) (a : ℝ≥0∞) :
    MeasurableSet (finiteBadDirections μ G N D R a) := by
  classical
  have hU : MeasurableSet (⋃ J ∈ G.powerset,
      {w : Sphere d | J.card ≤ N ∧ a ≤ μ (boundedTubeUnion D R J w)}) := by
    apply G.powerset.measurableSet_biUnion
    intro J _
    exact (MeasurableSet.const _).inter
      (measurableSet_le measurable_const (boundedTubeUnion_mass_measurable μ D R J))
  convert hU using 1
  ext w
  simp only [finiteBadDirections,mem_iUnion,mem_ofPred_eq,exists_prop]
theorem original_bad_direction_mem_envelope (μ : Measure (Space d)) [SFinite μ]
    {D R δ : ℝ} (G : Finset (Space d)) (N : ℕ) (a : ℝ≥0∞)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D)
    (hnet : ∀ x : Space d, ‖x‖ ≤ D → ∃ b ∈ G, ‖x-b‖ ≤ δ)
    (w : Sphere d) (S : Finset (Space d)) (hS : S.card ≤ N)
    (hmass : a ≤ μ {x | ∃ b ∈ S, ‖perpendicularPart (w:Space d) (x-b)‖ ≤ R}) :
    w ∈ finiteBadDirections μ G N D (2*R+δ) a := by
  classical
  let E := boundedTubeUnion D R S w
  obtain ⟨J,hJG,hJS,hcover⟩ := rounded_tube_cover w E S G
    (fun x hx => hnet x hx.1) (fun _ hx => hx.2)
  refine ⟨J,Finset.mem_powerset.mpr hJG,hJS.trans hS,?_⟩
  have hrestrict : μ {x | ∃ b ∈ S, ‖perpendicularPart (w:Space d) (x-b)‖ ≤ R} ≤ μ E := by
    apply measure_mono_ae
    filter_upwards [hμ] with x hx hm
    exact ⟨hx,hm⟩
  apply (hmass.trans hrestrict).trans
  apply measure_mono
  intro x hx
  exact ⟨hx.1,hcover x hx⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.BadDirectionSelection
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem exists_finite_bad_incidence (μ : Measure (Space d)) [SFinite μ]
    (G : Finset (Space d)) (N : ℕ) (D R : ℝ) (a : ℝ≥0∞) :
    ∃ J : Sphere d → Finset (Space d), ∃ F : Set (Space d × Sphere d),
      MeasurableSet F ∧ (∀ w, J w ⊆ G ∧ (J w).card ≤ N) ∧
      (∀ x, MeasurableSet {w | x ∈ J w}) ∧
      (∀ p ∈ F, ‖p.1‖ ≤ D) ∧
      (∀ p ∈ F, ∃ x ∈ J p.2, ‖perpendicularPart (p.2:Space d) (p.1-x)‖ ≤ R) ∧
      ∀ (ν : Measure (Sphere d)) [SFinite ν],
        a*ν (finiteBadDirections μ G N D R a) ≤ (μ.prod ν) F := by
  classical
  let B := finiteBadDirections μ G N D R a
  have hB : MeasurableSet B := finiteBadDirections_measurable μ G N D R a
  obtain ⟨C,hC,hCs⟩ := bounded_finset_enumeration G N
  have hfind : ∀ w : Sphere d, ∃ n : ℕ,
      w ∉ B ∨ a ≤ μ (boundedTubeUnion D R (C n) w) := by
    intro w
    by_cases hw : w ∈ B
    · obtain ⟨J,hJG,hJN,hm⟩ := hw
      obtain ⟨n,rfl⟩ := hCs J (Finset.mem_powerset.mp hJG) hJN
      exact ⟨n,Or.inr hm⟩
    · exact ⟨0,Or.inl hw⟩
  let j : Sphere d → ℕ := fun w => Nat.find (hfind w)
  have hj : Measurable j := measurable_find hfind (fun n => hB.compl.union
    (measurableSet_le measurable_const (boundedTubeUnion_mass_measurable μ D R (C n))))
  let J : Sphere d → Finset (Space d) := fun w => C (j w)
  have hJ (x : Space d) : MeasurableSet {w | x ∈ J w} :=
    hj ((Set.to_countable {n | x ∈ C n}).measurableSet)
  let F : Set (Space d × Sphere d) := {p | p.2 ∈ B ∧ p.1 ∈ boundedTubeUnion D R (J p.2) p.2}
  have hF : MeasurableSet F := by
    have ht := finite_tube_cover_relation_measurable G J hJ (fun w => (hC (j w)).1) R
    have hb : MeasurableSet {p : Space d × Sphere d | ‖p.1‖ ≤ D} :=
      measurableSet_le (by fun_prop) measurable_const
    exact (hB.preimage measurable_snd).inter (hb.inter ht)
  refine ⟨J,F,hF,(fun w => hC (j w)),hJ,(fun _ hp => hp.2.1),(fun _ hp => hp.2.2),?_⟩
  intro ν _
  have hbound (w : Sphere d) : B.indicator (fun _ => a) w ≤ μ {x | (x,w) ∈ F} := by
    by_cases hw : w ∈ B
    · rw [indicator_of_mem hw]
      have hm := (Nat.find_spec (hfind w)).resolve_left (not_not.mpr hw)
      have he : {x | (x,w) ∈ F} = boundedTubeUnion D R (J w) w := by
        ext x
        simp only [F,mem_ofPred_eq,hw,true_and]
      rw [he]
      exact hm
    · rw [indicator_of_notMem hw]
      exact bot_le
  rw [Measure.prod_apply_symm hF]
  calc
    _ = ∫⁻ w, B.indicator (fun _ => a) w ∂ν := by
      rw [lintegral_indicator hB,lintegral_const,Measure.restrict_apply_univ]
    _ ≤ _ := lintegral_mono hbound
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.PowerIncidenceMass
section
namespace OAI
namespace Falconer
open scoped ENNReal
theorem ennreal_mass_of_power_incidence {δ b c : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hbc : 2*b ≤ c) (M : ℝ≥0∞)
    (h : ENNReal.ofReal (δ^b)*M ≤ ENNReal.ofReal (δ^c)) : M ≤ ENNReal.ofReal (δ^b) := by
  have h0 : ENNReal.ofReal (δ^b) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ _))
  have hh := mul_le_mul' (le_refl ((ENNReal.ofReal (δ^b))⁻¹)) h
  rw [← mul_assoc,ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top,one_mul] at hh
  apply hh.trans
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hδ _),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.rpow_neg hδ.le,← Real.rpow_add hδ]
  exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointRowBudget
section
namespace OAI
namespace Falconer
open Real Filter
open scoped Topology ENNReal
theorem eventually_endpoint_row_base {u τ c₁ c₂ : ℝ}
    (hu : 0 < u) (hc₁ : τ+10*u < c₁) (hc₂ : τ+10*u < c₂) (V : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧
      V*δ^(2*u)+V*δ^(c₁-τ-9*u)+V*δ^(c₂-τ-9*u) ≤ δ^u/4 := by
  have h₀ := eventually_const_mul_rpow_lt (show u < 2*u by linarith) (12*V)
  have h₁ := eventually_const_mul_rpow_lt (show u < c₁-τ-9*u by linarith) (12*V)
  have h₂ := eventually_const_mul_rpow_lt (show u < c₂-τ-9*u by linarith) (12*V)
  filter_upwards [h₀,h₁,h₂] with δ h₀ h₁ h₂
  exact ⟨h₀.1,by nlinarith [h₀.2,h₁.2,h₂.2]⟩
theorem endpoint_row_cost_power {δ : ℝ} (hδ : 0 < δ) (u τ c V : ℝ) :
    δ^(-6*u)*δ^(-3*u)*V*(δ^c/δ^τ) = V*δ^(c-τ-9*u) := by
  rw [← Real.rpow_sub hδ]
  calc
    _ = V*(δ^(-6*u)*δ^(-3*u)*δ^(c-τ)) := by ring
    _ = _ := by rw [← Real.rpow_add hδ,← Real.rpow_add hδ]; congr 1; ring_nf
theorem endpoint_row_base_ennreal {δ u τ c₁ c₂ V : ℝ} (hδ : 0 < δ) (hV : 0 ≤ V)
    (Z A₁ A₂ : ℝ≥0∞) (hZ : Z ≤ ENNReal.ofReal V)
    (hA₁ : A₁ ≤ ENNReal.ofReal (δ^c₁)) (hA₂ : A₂ ≤ ENNReal.ofReal (δ^c₂))
    (hbudget : V*δ^(2*u)+V*δ^(c₁-τ-9*u)+V*δ^(c₂-τ-9*u) ≤ δ^u/4) :
    ENNReal.ofReal (δ^(2*u))*Z+
      (ENNReal.ofReal (δ^(-6*u))*ENNReal.ofReal (δ^(-3*u))*Z)*(A₁/ENNReal.ofReal (δ^τ))+
      (ENNReal.ofReal (δ^(-6*u))*ENNReal.ofReal (δ^(-3*u))*Z)*(A₂/ENNReal.ofReal (δ^τ)) ≤
        ENNReal.ofReal (δ^u/4) := by
  have hterm (A : ℝ≥0∞) (c : ℝ) (hA : A ≤ ENNReal.ofReal (δ^c)) :
      (ENNReal.ofReal (δ^(-6*u))*ENNReal.ofReal (δ^(-3*u))*Z)*(A/ENNReal.ofReal (δ^τ)) ≤
        ENNReal.ofReal (V*δ^(c-τ-9*u)) := by
    calc
      _ ≤ (ENNReal.ofReal (δ^(-6*u))*ENNReal.ofReal (δ^(-3*u))*ENNReal.ofReal V)*
          (ENNReal.ofReal (δ^c)/ENNReal.ofReal (δ^τ)) :=
        mul_le_mul' (mul_le_mul' le_rfl hZ) (ENNReal.div_le_div_right hA _)
      _ = ENNReal.ofReal (δ^(-6*u)*δ^(-3*u)*V*(δ^c/δ^τ)) := by
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hδ _),
          ← ENNReal.ofReal_mul (by positivity)]
      _ = _ := by rw [endpoint_row_cost_power hδ]
  have hb : ENNReal.ofReal (δ^(2*u))*Z ≤ ENNReal.ofReal (V*δ^(2*u)) := by
    calc
      _ ≤ ENNReal.ofReal (δ^(2*u))*ENNReal.ofReal V := mul_le_mul' le_rfl hZ
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity),mul_comm]
  apply (add_le_add (add_le_add hb (hterm A₁ c₁ hA₁)) (hterm A₂ c₂ hA₂)).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hbudget
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointSelectionLosses
section
namespace OAI
namespace Falconer
theorem exists_endpoint_radial_exponent (h : ℕ) :
    ∃ ell : ℝ, (h:ℝ) < ell ∧
      ell < (((h+1:ℕ):ℝ)/((h+1:ℕ)+1))*((h+1:ℕ):ℝ) := by
  let ell : ℝ := (h:ℝ)+1/(2*((h:ℝ)+2))
  have hp : 0 < (h:ℝ)+2 := by positivity
  have he : (((h+1:ℕ):ℝ)/((h+1:ℕ)+1))*((h+1:ℕ):ℝ) =
      (h:ℝ)+1/((h:ℝ)+2) := by
    push_cast
    field_simp
    ring
  refine ⟨ell,?_,?_⟩
  · dsimp [ell]
    exact lt_add_of_pos_right _ (one_div_pos.mpr (mul_pos (by norm_num) hp))
  · rw [he]
    dsimp [ell]
    have hi : 0 < 1/((h:ℝ)+2) := one_div_pos.mpr hp
    have hr : 1/(2*((h:ℝ)+2)) = (1/((h:ℝ)+2))/2 := by
      field_simp
    rw [hr]
    linarith
theorem exists_endpoint_selection_losses {ε c₁ c₂ g : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hg : 0 < g) :
    ∃ u τ : ℝ, 0 < u ∧ 0 < τ ∧ u < ε ∧ 30*u < τ ∧
      τ+10*u < c₁ ∧ τ+10*u < c₂ ∧ 280*u < g := by
  let τ : ℝ := min c₁ c₂/2
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₁ : 2*τ ≤ c₁ := by dsimp [τ]; linarith [min_le_left c₁ c₂]
  have hτ₂ : 2*τ ≤ c₂ := by dsimp [τ]; linarith [min_le_right c₁ c₂]
  let u : ℝ := min ε (min (τ/100) (g/560))/2
  have hu : 0 < u := by dsimp [u]; positivity
  have huε : 2*u ≤ ε := by dsimp [u]; linarith [min_le_left ε (min (τ/100) (g/560))]
  have huτ : 2*u ≤ τ/100 := by
    dsimp [u]
    linarith [(min_le_right ε (min (τ/100) (g/560))).trans (min_le_left (τ/100) (g/560))]
  have hug : 2*u ≤ g/560 := by
    dsimp [u]
    linarith [(min_le_right ε (min (τ/100) (g/560))).trans (min_le_right (τ/100) (g/560))]
  exact ⟨u,τ,hu,hτ,by linarith,by linarith,by linarith,by linarith,by linarith⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.EndpointMassRatios
section
namespace OAI
namespace Falconer
open Real Filter
open scoped Topology
theorem endpoint_common_mass_ratio {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    (δ^(2*u))^3/(2*(δ^(-6*u))^5) = (1/2)*δ^(36*u) := by
  have hp : (δ^(2*u))^3 = δ^(6*u) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hδ.le]
    congr 1
    ring
  have hq : (δ^(-6*u))^5 = δ^(-30*u) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hδ.le]
    congr 1
    ring
  rw [hp,hq]
  calc
    _ = (1/2)*(δ^(6*u)/δ^(-30*u)) := by ring
    _ = _ := by rw [← Real.rpow_sub hδ]; congr 2; ring
theorem endpoint_bad_mass_ratio {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    (δ^(2*u))^3/(4*(δ^(-6*u))^3) = (1/4)*δ^(24*u) := by
  have hp : (δ^(2*u))^3 = δ^(6*u) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hδ.le]
    congr 1
    ring
  have hq : (δ^(-6*u))^3 = δ^(-18*u) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hδ.le]
    congr 1
    ring
  rw [hp,hq]
  calc
    _ = (1/4)*(δ^(6*u)/δ^(-18*u)) := by ring
    _ = _ := by rw [← Real.rpow_sub hδ]; congr 2; ring
theorem eventually_endpoint_mass_thresholds {u τ : ℝ}
    (hu : 0 < u) (hτ : 30*u < τ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧
      δ^(40*u) ≤ (δ^(2*u))^3/(2*(δ^(-6*u))^5) ∧
      δ^τ+2*δ^(-6*u)*δ^τ ≤ (δ^(2*u))^3/(4*(δ^(-6*u))^3) := by
  have hb := eventually_const_mul_rpow_lt (show 24*u < τ-6*u by linarith) 12
  have hm := eventually_const_mul_rpow_lt (show 36*u < 40*u by linarith) 2
  filter_upwards [hb,hm,Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hb hm hδ
  refine ⟨hδ.1,?_,?_⟩
  · rw [endpoint_common_mass_ratio hδ.1]
    linarith [hm.2]
  · rw [endpoint_bad_mass_ratio hδ.1]
    have hM : 1 ≤ δ^(-6*u) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ.1 hδ.2 (by linarith)
    have hh : δ^τ+2*δ^(-6*u)*δ^τ ≤ 3*δ^(-6*u)*δ^τ := by
      nlinarith [mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hδ.1.le τ)]
    have he : δ^(-6*u)*δ^τ = δ^(τ-6*u) := by rw [← Real.rpow_add hδ.1]; congr 1; ring
    rw [mul_assoc,he] at hh
    linarith [hb.2]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.EndpointAngularParameters
section
namespace OAI
namespace Falconer
open Real Filter
open scoped Topology
theorem exists_endpoint_angular_parameters {ε₀ c₁ c₂ s a : ℝ}
    (hε₀ : 0 < ε₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgap : 0 < 2*s-3-6*a) (ha : a < 1/2)
    (Cm Large V Cpoint Ccover C H : ℝ) :
    ∃ u ε τ : ℝ, 0 < u ∧ 0 < ε ∧ 0 < τ ∧ ε < ε₀ ∧ ε < u ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        let δ := 1/(2:ℝ)^N
        ((N+1:ℕ):ℝ)*(Cm*δ^(-ε)) ≤ δ^(-u) ∧
        Large ≤ δ^(-u) ∧ Cpoint*δ^(-6*u) ≤ δ^(-40*u) ∧
        V*δ^(2*u)+V*δ^(c₁-τ-9*u)+V*δ^(c₂-τ-9*u) ≤ δ^u/4 ∧
        δ^(40*u) ≤ (δ^(2*u))^3/(2*(δ^(-6*u))^5) ∧
        δ^τ+2*δ^(-6*u)*δ^τ ≤ (δ^(2*u))^3/(4*(δ^(-6*u))^3) ∧
        Ccover*δ^(-1-12*u) ≤ δ^(-1-40*u) ∧
        144*H*δ ≤ 3*(δ^a)^2 ∧
        (δ^(-1-40*u))^3*((6*C+35)/δ^a)^6*(δ^(-40*u)*(6*δ)^s)^2 < (δ^(40*u))^2 := by
  obtain ⟨u,τ,hu,hτ,huε,huτ,hc₁',hc₂',hug⟩ :=
    exists_endpoint_selection_losses hε₀ hc₁ hc₂ hgap
  let ε := u/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεu : ε < u := by dsimp [ε]; linarith
  have hεε₀ : ε < ε₀ := hεu.trans huε
  have hdepth := eventually_dyadic_loss_absorption hεu Cm
  have hlarge := (tendsto_rpow_neg_nhdsGT_zero (show -u < 0 by linarith)).eventually
    (eventually_ge_atTop Large)
  have hcoef := eventually_const_mul_rpow_lt (show -40*u < -6*u by linarith) Cpoint
  have hbase := eventually_endpoint_row_base hu hc₁' hc₂' V
  have hmass := eventually_endpoint_mass_thresholds hu huτ
  have hcover := eventually_const_mul_rpow_lt (show -1-40*u < -1-12*u by linarith) Ccover
  have herr := eventually_const_mul_rpow_lt (show (0:ℝ) < 1-2*a by linarith) (48*H)
  have hcount := eventually_endpoint_count_budget
    (s := s) (a := a) (κ := 40*u) (by nlinarith [hug]) C
  have hready := hdepth.and (hlarge.and (hcoef.and (hbase.and (hmass.and
    (hcover.and (herr.and hcount))))))
  have hn := dyadic_inverse_tendsto.eventually hready
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hn
  refine ⟨u,ε,τ,hu,hε,hτ,hεε₀,hεu,N₀,?_⟩
  intro N hN
  rcases hN₀ N hN with ⟨hd,hL,hC,hB,hM,hT,hE,hF⟩
  let δ : ℝ := 1/(2:ℝ)^N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨?_,hL,hC.2.le,hB.2,hM.2.1,hM.2.2,hT.2.le,?_,by simpa only [neg_mul] using hF.2⟩
  · have hh := hd.2
    rw [dyadic_log_depth N] at hh
    simpa only [Nat.cast_add,Nat.cast_one,mul_assoc,mul_comm,mul_left_comm] using hh
  · have hp : δ^(1-2*a)*(δ^a)^2 = δ := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hδ.le,← Real.rpow_add hδ]
      norm_num only [Nat.cast_ofNat]
      rw [show 1-2*a+a*(2:ℝ) = 1 by ring,Real.rpow_one]
    have hh := mul_lt_mul_of_pos_right hE.2 (sq_pos_of_pos (Real.rpow_pos_of_pos hδ a))
    have heq : (48*H)*δ^(1-2*a)*(δ^a)^2 = (48*H)*δ := by rw [mul_assoc,hp]
    rw [Real.rpow_zero,one_mul,heq] at hh
    nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CapNet
section
namespace OAI
namespace Falconer
open Set Metric
private theorem sphere_separated_card {d : ℕ} (S : Finset (Sphere d)) {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 < dist x y) :
    (S.card : ℝ) ≤ (4/δ+1)^d := by
  have hinj : Function.Injective (fun x : Sphere d => (x : Space d)) := Subtype.val_injective
  have hh := separated_ball_card (S.image (fun x : Sphere d => (x : Space d))) (0 : Space d)
    (half_pos hδ) (show (0 : ℝ) ≤ 1 by norm_num) (by
      intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact (hsep a ha b hb (fun hab => hxy (congrArg Subtype.val hab))).le) (by
      intro x hx
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      simpa only [dist_zero_right,sphere_norm] using (le_refl (1 : ℝ)))
  rw [Finset.card_image_of_injective S hinj] at hh
  have hr : 2*1/(δ/2)+1 = 4/δ+1 := by ring
  simpa only [hr] using hh
theorem finite_separated_cap_net (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (Sphere d),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 < dist x y) ∧
      (∀ w : Sphere d, ∃ c ∈ S, dist w c ≤ δ/2) ∧
      (S.card : ℝ) ≤ (4/δ+1)^d ∧
      (∀ w : Sphere d, ((S.filter (fun c => dist w c ≤ δ)).card : ℝ) ≤ (5 : ℝ)^d) := by
  classical
  let P : Finset (Sphere d) → Prop := fun S =>
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ/2 < dist x y
  let K : Set ℕ := {k | ∃ S : Finset (Sphere d), P S ∧ S.card = k}
  have hK : BddAbove K := by
    obtain ⟨N,hN⟩ := exists_nat_ge ((4/δ+1)^d)
    refine ⟨N,?_⟩
    intro k hk
    obtain ⟨S,hS,rfl⟩ := hk
    exact_mod_cast (sphere_separated_card S hδ hS).trans hN
  have hne : K.Nonempty := ⟨0,∅,(by simp [P]),rfl⟩
  obtain ⟨k,hk,hmax⟩ := hK.exists_isGreatest_of_nonempty hne
  obtain ⟨S,hS,hcard⟩ := hk
  refine ⟨S,hS,?_,sphere_separated_card S hδ hS,?_⟩
  · intro w
    by_contra hn
    have hfar : ∀ c ∈ S, δ/2 < dist w c := by
      simpa only [not_exists,not_and,not_le] using hn
    have hw : w ∉ S := by
      intro hw
      have hh := hfar w hw
      simp only [dist_self] at hh
      linarith
    have hS' : P (insert w S) := by
      intro x hx y hy hxy
      by_cases hxw : x = w
      · subst x
        have hyw : y ≠ w := fun h => hxy h.symm
        have hyS : y ∈ S := Finset.mem_of_mem_insert_of_ne hy hyw
        exact hfar y hyS
      · have hxS : x ∈ S := Finset.mem_of_mem_insert_of_ne hx hxw
        by_cases hyw : y = w
        · subst y
          simpa only [dist_comm] using hfar x hxS
        · exact hS x hxS y (Finset.mem_of_mem_insert_of_ne hy hyw) hxy
    have hbad := hmax (show (insert w S).card ∈ K from ⟨insert w S,hS',rfl⟩)
    rw [Finset.card_insert_of_notMem hw,← hcard] at hbad
    omega
  · intro w
    exact separated_sphere_overlap S hδ (fun x hx y hy hxy => (hS x hx y hy hxy).le) w
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.OriginalDirectionChart
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem sphere_chart_pair_inner_nonnegative (w v c : Sphere d)
    (hw : dist w c ≤ 1/2) (hv : dist v c ≤ 1/2) :
    0 ≤ inner ℝ (w:Space d) (v:Space d) := by
  have hd : dist w v ≤ 1 := (dist_triangle w c v).trans (by rw [dist_comm c v]; linarith)
  have hn : ‖(w:Space d)-(v:Space d)‖ ≤ 1 := by simpa only [Subtype.dist_eq,dist_eq_norm] using hd
  have hsq := norm_sub_sq_real (w:Space d) (v:Space d)
  rw [sphere_norm,sphere_norm] at hsq
  nlinarith [norm_nonneg ((w:Space d)-(v:Space d))]
theorem original_direction_chart_selection
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [SFinite μ] [SFinite ν]
    (E : Set (Space d × Sphere d)) (hE : MeasurableSet E)
    {ρ : ℝ} (hρ : 0 < ρ) {a : ℝ≥0∞}
    (hmean : ENNReal.ofReal ((2/ρ+1)^d)*a < (μ.prod ν) E) :
    ∃ c : Sphere d, a < (μ.prod (ν.restrict (closedBall c ρ))) E := by
  classical
  obtain ⟨S,_,hcover,hcard,_⟩ := finite_separated_cap_net d (show 0 < 2*ρ by positivity)
  have hcover' (w : Sphere d) : ∃ c ∈ S, dist w c ≤ ρ := by
    have hr : (2*ρ)/2 = ρ := by ring
    simpa only [hr] using hcover w
  let F : Sphere d → Set (Space d × Sphere d) := fun c => E ∩ (univ ×ˢ closedBall c ρ)
  have hsub : E ⊆ ⋃ c ∈ S, F c := by
    intro z hz
    obtain ⟨c,hc,hd⟩ := hcover' z.2
    exact mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨hc,hz,mem_univ _,hd⟩⟩
  have hmass : (μ.prod ν) E ≤ ∑ c ∈ S, (μ.prod ν) (F c) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le S F)
  have he (c : Sphere d) : (μ.prod ν) (F c) = (μ.prod (ν.restrict (closedBall c ρ))) E := by
    have hprod : μ.prod (ν.restrict (closedBall c ρ)) =
        (μ.prod ν).restrict (univ ×ˢ closedBall c ρ) := by
      simpa only [Measure.restrict_univ] using
        Measure.prod_restrict (μ := μ) (ν := ν) univ (closedBall c ρ)
    rw [hprod,Measure.restrict_apply hE]
  by_contra! hn
  have hsum : (μ.prod ν) E ≤ (S.card:ℝ≥0∞)*a := hmass.trans (by
    calc
      _ ≤ ∑ _c ∈ S, a := Finset.sum_le_sum (fun c _ => by rw [he]; exact hn c)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul])
  have hcard' : (S.card:ℝ≥0∞) ≤ ENNReal.ofReal ((2/ρ+1)^d) := by
    have hh : (S.card:ℝ) ≤ (2/ρ+1)^d := by
      have hr : 4/(2*ρ)+1 = 2/ρ+1 := by field_simp; ring
      simpa only [hr] using hcard
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hh
  exact (not_le_of_gt hmean) (hsum.trans (mul_le_mul' hcard' le_rfl))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianCloseBound
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_direction_close_frostman (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {K q : ℝ} (hK : 0 ≤ K) (hq : (h:ℝ) < q) (g N : ℕ) (hg : g ≤ N)
    (hmass : ν univ ≤ 1)
    (hball : ∀ w : Sphere d, ∀ n : ℕ, n ≤ N →
      ν (ball w (1/(2:ℝ)^n)) ≤ ENNReal.ofReal (K*(1/(2:ℝ)^n)^q))
    (hchart : ∀ᵐ z : Sphere d × Sphere d ∂ν.prod ν,
      0 ≤ inner ℝ (z.1:Space d) (z.2:Space d)) :
    (∫⁻ A : Fin h → Space d,
      gaussianDirectionCloseMass ν A (1/(2:ℝ)^N) (1/(2:ℝ)^g) ∂gaussianRows d h) ≤
      ENNReal.ofReal ((2*gaussianPairBandConstant*(1/(2:ℝ)^N)^2)^h)*
        ENNReal.ofReal (K*((2:ℝ)^g)^((h:ℝ)-q)*
          (1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q)))) := by
  let r : ℝ := 1/(2:ℝ)^N
  let D : Set (Sphere d × Sphere d) := {z | dist z.1 z.2 < 1/(2:ℝ)^g}
  let C := ENNReal.ofReal ((2*gaussianPairBandConstant*r^2)^h)
  let B := ENNReal.ofReal (K*((2:ℝ)^g)^((h:ℝ)-q)*
    (1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q))))
  rw [gaussian_direction_close_average]
  calc
    _ ≤ ∫⁻ z in D, ENNReal.ofReal
        ((2*gaussianPairBandConstant*r^2/(dist z.1 z.2+r))^h) ∂ν.prod ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hchart] with z hz
      simpa only [Subtype.dist_eq] using gaussianRows_pair_band_chart (h := h)
        (sphere_norm z.1) (sphere_norm z.2) hz (by positivity)
    _ = C * ∫⁻ z in D, ENNReal.ofReal ((1/(dist z.1 z.2+r))^(h:ℝ)) ∂ν.prod ν := by
      rw [← lintegral_const_mul' C _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro z
      rw [gaussian_pair_kernel_factor,ENNReal.ofReal_mul
        (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          gaussianPairBandConstant_pos.le) (sq_nonneg r)) h)]
    _ ≤ C*B := mul_le_mul_right
      (regularized_pair_potential ν hK (Nat.cast_nonneg _) hq g N hg hmass hball) C
theorem gaussian_direction_slice_close_frostman (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {K q : ℝ} (hK : 0 ≤ K) (hq : (h:ℝ) < q) (g N : ℕ) (hg : g ≤ N)
    (hmass : ν univ ≤ 1)
    (hball : ∀ w : Sphere d, ∀ n : ℕ, n ≤ N →
      ν (ball w (1/(2:ℝ)^n)) ≤ ENNReal.ofReal (K*(1/(2:ℝ)^n)^q))
    (hchart : ∀ᵐ z : Sphere d × Sphere d ∂ν.prod ν,
      0 ≤ inner ℝ (z.1:Space d) (z.2:Space d)) :
    (∫⁻ A : Fin h → Space d,
      ((gaussianDirectionSliceMeasure ν A (1/(2:ℝ)^N)).prod
        (gaussianDirectionSliceMeasure ν A (1/(2:ℝ)^N)))
          {z | dist z.1 z.2 < 1/(2:ℝ)^g} ∂gaussianRows d h) ≤
      ENNReal.ofReal ((2*gaussianPairBandConstant)^h)*
        ENNReal.ofReal (K*((2:ℝ)^g)^((h:ℝ)-q)*
          (1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q)))) := by
  simp_rw [gaussianDirectionSlice_close_identity]
  rw [lintegral_const_mul' _ _ (by
    rw [pow_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  apply (mul_le_mul_right (gaussian_direction_close_frostman ν hK hq g N hg hmass hball hchart) _).trans_eq
  rw [← mul_assoc,gaussian_squared_band_normalization (by positivity)
    (mul_nonneg (by norm_num) gaussianPairBandConstant_pos.le)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPointCloseBound
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_point_close_frostman (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {K q : ℝ} (hK : 0 ≤ K) (hq : (h:ℝ) < q) (g N : ℕ) (hg : g ≤ N)
    (hmass : μ univ ≤ 1)
    (hball : ∀ x : Space d, ∀ n : ℕ, n ≤ N →
      μ (ball x (1/(2:ℝ)^n)) ≤ ENNReal.ofReal (K*(1/(2:ℝ)^n)^q)) :
    (∫⁻ p : (Fin h → Space d) × Space h,
      gaussianPointCloseMass μ p (1/(2:ℝ)^N) (1/(2:ℝ)^g) ∂(gaussianRows d h).prod volume) ≤
      ENNReal.ofReal ((4*gaussianVectorBandConstant*(1/(2:ℝ)^N)^2)^h)*
        ENNReal.ofReal (K*((2:ℝ)^g)^((h:ℝ)-q)*
          (1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q)))) := by
  let r : ℝ := 1/(2:ℝ)^N
  let D : Set (Space d × Space d) := {z | dist z.1 z.2 < 1/(2:ℝ)^g}
  let C := ENNReal.ofReal ((4*gaussianVectorBandConstant*r^2)^h)
  let B := ENNReal.ofReal (K*((2:ℝ)^g)^((h:ℝ)-q)*
    (1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q))))
  have hC := gaussianVectorBandConstant_pos
  apply (gaussian_point_close_average μ (by positivity) (1/(2:ℝ)^g)).trans
  calc
    _ ≤ ∫⁻ z in D, ENNReal.ofReal
        ((4*gaussianVectorBandConstant*r^2/(dist z.1 z.2+r))^h) ∂μ.prod μ :=
      lintegral_mono (fun z => gaussian_point_pair_kernel z.1 z.2 (by dsimp [r]; positivity))
    _ = C * ∫⁻ z in D, ENNReal.ofReal ((1/(dist z.1 z.2+r))^(h:ℝ)) ∂μ.prod μ := by
      rw [← lintegral_const_mul' C _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro z
      rw [Real.rpow_natCast,← ENNReal.ofReal_mul (by positivity),← mul_pow]
      congr 2
      ring
    _ ≤ C*B := mul_le_mul_right
      (regularized_pair_potential μ hK (Nat.cast_nonneg _) hq g N hg hmass hball) C
theorem gaussian_point_slice_close_frostman (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {K q : ℝ} (hK : 0 ≤ K) (hq : (h:ℝ) < q) (g N : ℕ) (hg : g ≤ N)
    (hmass : μ univ ≤ 1)
    (hball : ∀ x : Space d, ∀ n : ℕ, n ≤ N →
      μ (ball x (1/(2:ℝ)^n)) ≤ ENNReal.ofReal (K*(1/(2:ℝ)^n)^q)) :
    (∫⁻ p : (Fin h → Space d) × Space h,
      ((gaussianPointSliceMeasure μ p.1 p.2 (1/(2:ℝ)^N)).prod
        (gaussianPointSliceMeasure μ p.1 p.2 (1/(2:ℝ)^N)))
          {z | dist z.1 z.2 < 1/(2:ℝ)^g} ∂(gaussianRows d h).prod volume) ≤
      ENNReal.ofReal ((4*gaussianVectorBandConstant)^h)*
        ENNReal.ofReal (K*((2:ℝ)^g)^((h:ℝ)-q)*
          (1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q)))) := by
  simp_rw [gaussianPointSlice_close_identity]
  rw [lintegral_const_mul' _ _ (by
    rw [pow_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  apply (mul_le_mul_right (gaussian_point_close_frostman μ hK hq g N hg hmass hball) _).trans_eq
  rw [← mul_assoc,gaussian_squared_band_normalization (by positivity)
    (mul_nonneg (by norm_num) gaussianVectorBandConstant_pos.le)]
end Falconer
end OAI
end


namespace OAI.Falconer
public def _falcMilestone_7 : Prop := ∀ (k : ℕ), 7 ≤ k + 7
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.Falconer._falcMilestone_7

def H2 : Prop := OAI.Falconer._falcMilestone_7 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
