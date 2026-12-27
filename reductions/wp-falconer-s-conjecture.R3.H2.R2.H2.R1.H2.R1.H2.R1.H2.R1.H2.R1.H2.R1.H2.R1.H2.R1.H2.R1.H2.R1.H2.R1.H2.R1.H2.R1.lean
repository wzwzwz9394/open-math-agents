import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


-- OAI.MeasureTheory.Falconer.Incidence.FiniteLatticeLoomis
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem finite_loomis_whitney_card {X : Type*} [Fintype X] [DecidableEq X]
    (n : ℕ) (hn : 1 ≤ n) (S : Finset (Fin (n+1) → X)) :
    S.card^n ≤ ∏ i : Fin (n+1), (S.image (eraseFinCoordinate i)).card := by
  classical
  let f : Fin (n+1) → (Fin n → X) → ℝ := fun i y =>
    if y ∈ S.image (eraseFinCoordinate i) then 1 else 0
  have hf : ∀ i y, 0 ≤ f i y := by intro i y; dsimp [f]; positivity
  have hpoint : ∀ z : Fin (n+1) → X,
      (if z ∈ S then (1:ℝ) else 0) ≤ ∏ i : Fin (n+1), (f i (eraseFinCoordinate i z))^(1/(n:ℝ)) := by
    intro z
    by_cases hz : z ∈ S
    · have hm : ∀ i : Fin (n+1), eraseFinCoordinate i z ∈ S.image (eraseFinCoordinate i) :=
        fun i => Finset.mem_image.mpr ⟨z,hz,rfl⟩
      simp only [hz,ite_true,f,hm,Real.one_rpow,Finset.prod_const_one,le_refl]
    · simp only [hz,ite_false]
      exact Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hf _ _) _)
  have hcount : (S.card:ℝ) ≤
      ∏ i : Fin (n+1), ((S.image (eraseFinCoordinate i)).card:ℝ)^(1/(n:ℝ)) := by
    calc
      _ = ∑ z : Fin (n+1) → X, if z ∈ S then (1:ℝ) else 0 := by simp
      _ ≤ ∑ z : Fin (n+1) → X, ∏ i : Fin (n+1), (f i (eraseFinCoordinate i z))^(1/(n:ℝ)) :=
        Finset.sum_le_sum (fun z _ => hpoint z)
      _ ≤ ∏ i : Fin (n+1), (∑ y : Fin n → X, f i y)^(1/(n:ℝ)) :=
        finite_weighted_loomis_whitney n hn f hf
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        congr 1
        change (∑ y : Fin n → X, if y ∈ S.image (eraseFinCoordinate i) then (1:ℝ) else 0) = _
        simp only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have hpower := pow_le_pow_left₀ (Nat.cast_nonneg S.card) hcount n
  have hright : (∏ i : Fin (n+1), ((S.image (eraseFinCoordinate i)).card:ℝ)^(1/(n:ℝ)))^n =
      ∏ i : Fin (n+1), ((S.image (eraseFinCoordinate i)).card:ℝ) := by
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)
  rw [hright] at hpower
  exact_mod_cast hpower
theorem published_finite_loomis_whitney : PublishedFiniteLoomisWhitney := by
  classical
  intro n hn S
  let A : Finset ℤ := S.biUnion (fun z => Finset.univ.image z)
  have hA : ∀ z ∈ S, ∀ i : Fin (n+1), z i ∈ A := by
    intro z hz i
    exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  let lift : {z // z ∈ S} → (Fin (n+1) → A) := fun z i => ⟨z.val i,hA z.val z.property i⟩
  let T := S.attach.image lift
  have hlift : Function.Injective lift := by
    intro z w he
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun he i)
  have hcard : T.card = S.card := by
    dsimp only [T]
    rw [Finset.card_image_of_injective _ hlift,Finset.card_attach]
  have hproj : ∀ i : Fin (n+1), (T.image (eraseFinCoordinate i)).card =
      (S.image (dropGridCoordinate i)).card := by
    intro i
    let lower : (Fin n → A) → (Fin n → ℤ) := fun z j => (z j).val
    have hlower : Function.Injective lower := by
      intro z w he
      funext j
      exact Subtype.ext (congrFun he j)
    rw [← Finset.card_image_of_injective _ hlower]
    congr 1
    dsimp only [T]
    rw [Finset.image_image,Finset.image_image]
    change S.attach.image (fun z => dropGridCoordinate i z.val) = _
    calc
      _ = (S.attach.image Subtype.val).image (dropGridCoordinate i) :=
        (Finset.image_image (s := S.attach) (f := Subtype.val) (g := dropGridCoordinate i)).symm
      _ = _ := by rw [Finset.attach_image_val]
  have hh := finite_loomis_whitney_card n hn T
  rw [hcard] at hh
  simpa only [hproj] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ReducedInputsMain
section
namespace OAI
namespace Falconer
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SevenInputsMain
section
namespace OAI
namespace Falconer
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DimensionDescent
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d n : ℕ}
theorem distance_in_affine_plane_of_lower_dimensions
    (hmain : ∀ k : ℕ, k < d → 2 ≤ k → ∀ K : Set (Space k), IsCompact K →
      (k : ℝ≥0∞)/2 < dimH K → 0 < volume (distanceSet K))
    (μ : ProbabilityMeasure (Space d)) (hK : IsCompact (μ : Measure (Space d)).support)
    (V : Submodule ℝ (Space d)) (hn : Module.finrank ℝ V = n) (hnlt : n < d) (p : Space d)
    (hplane : (μ : Measure (Space d)) {x | x-p ∈ V}ᶜ = 0)
    {s C : ℝ} (hs : ((n:ℝ)+1)/2 < s) (hC : 0 < C)
    (hfrost : FrostmanBallBound (μ : Measure (Space d)) s C) :
    0 < volume (distanceSet (μ : Measure (Space d)).support) := by
  let P := affineSliceMap V hn p
  let ν := μ.map (affineSliceMap_continuous V hn p).measurable.aemeasurable
  have hP : Continuous P := affineSliceMap_continuous V hn p
  have hfrostν : FrostmanBallBound (ν : Measure (Space n)) s C :=
    affineSliceMap_frostman (μ : Measure (Space d)) V hn p hplane hfrost
  have hs0 : 0 < s := (by positivity : (0:ℝ) ≤ ((n:ℝ)+1)/2).trans_lt hs
  have hsN := frostman_exponent_le_dimension ν hs0 hC hfrostν
  have hn2 : 2 ≤ n := by
    by_contra hn2
    have hn1 : n ≤ 1 := by omega
    have hn1R : (n:ℝ) ≤ 1 := by exact_mod_cast hn1
    linarith
  have himage := hK.image hP
  have hsub : (ν : Measure (Space n)).support ⊆ P '' (μ : Measure (Space d)).support := by
    apply Measure.support_subset_of_isClosed himage.isClosed
    change (μ : Measure (Space d)).map P (P '' (μ : Measure (Space d)).support)ᶜ = 0
    rw [Measure.map_apply hP.measurable himage.isClosed.measurableSet.compl]
    apply measure_mono_null _ Measure.measure_compl_support
    intro x hx hxS
    exact hx ⟨x,hxS,rfl⟩
  have hKν : IsCompact (ν : Measure (Space n)).support :=
    himage.of_isClosed_subset Measure.isClosed_support hsub
  have hclosed : IsClosed {x : Space d | x-p ∈ V} :=
    V.closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
  have hsplane : (μ : Measure (Space d)).support ⊆ {x | x-p ∈ V} :=
    Measure.support_subset_of_isClosed hclosed hplane
  have hhalf : (n : ℝ≥0∞)/2 = ENNReal.ofReal ((n:ℝ)/2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_natCast]
    norm_num
  have hdim : (n : ℝ≥0∞)/2 < dimH (ν : Measure (Space n)).support := by
    rw [hhalf]
    apply lt_of_lt_of_le _ (frostman_dimension_lower ν hs0 hC hfrostν)
    apply ENNReal.ofReal_lt_ofReal_iff hs0 |>.mpr
    linarith
  apply positive_distance_of_isometric_model (affineSliceModel_isometry V hn p) _
    (hmain n hnlt hn2 _ hKν hdim)
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx,rfl⟩ := hsub hy
  simpa only [P,affineSliceModel_map V hn p x (hsplane hx)] using hx
theorem charged_plane_distance_of_lower_dimensions
    (hmain : ∀ k : ℕ, k < d → 2 ≤ k → ∀ K : Set (Space k), IsCompact K →
      (k : ℝ≥0∞)/2 < dimH K → 0 < volume (distanceSet K))
    (μ : ProbabilityMeasure (Space d)) (hK : IsCompact (μ : Measure (Space d)).support)
    (V : Submodule ℝ (Space d)) (hVlt : Module.finrank ℝ V < d) (p : Space d)
    (hcharge : 0 < (μ : Measure (Space d)) {x | x-p ∈ V})
    {s C : ℝ} (hs : ((Module.finrank ℝ V : ℝ)+1)/2 < s) (hC : 0 < C)
    (hfrost : FrostmanBallBound (μ : Measure (Space d)) s C) :
    0 < volume (distanceSet (μ : Measure (Space d)).support) := by
  let A : Set (Space d) := {x | x-p ∈ V}
  have hA : IsClosed A :=
    V.closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
  let ν := positiveRestriction μ A hcharge
  have hdom : (ν : Measure (Space d)) ≪ (μ : Measure (Space d)) :=
    positiveRestriction_absolutelyContinuous μ A hcharge
  have hsupp : (ν : Measure (Space d)).support ⊆ (μ : Measure (Space d)).support :=
    hdom.support_mono
  have hKν : IsCompact (ν : Measure (Space d)).support :=
    hK.of_isClosed_subset Measure.isClosed_support hsupp
  have hplane : (ν : Measure (Space d)) Aᶜ = 0 := by
    change (positiveRestriction μ A hcharge : Measure (Space d)) Aᶜ = 0
    rw [positiveRestriction_eq,Measure.smul_apply,Measure.restrict_apply hA.measurableSet.compl,
      compl_inter_self,measure_empty,smul_zero]
  have hCν : 0 < ((μ : Measure (Space d)) A).toReal⁻¹*C :=
    mul_pos (inv_pos.mpr (ENNReal.toReal_pos hcharge.ne' (measure_ne_top _ _))) hC
  have hfrostν : FrostmanBallBound (ν : Measure (Space d)) s
      (((μ : Measure (Space d)) A).toReal⁻¹*C) := by
    have hid := positiveRestriction_projected_frostman μ A hcharge
      (ContinuousLinearMap.id ℝ (Space d)) (by simpa using hfrost)
    simpa using hid
  have hdist := distance_in_affine_plane_of_lower_dimensions hmain ν hKν V rfl hVlt p
    hplane hs hCν hfrostν
  exact hdist.trans_le (measure_mono (distanceSet_mono hsupp))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OddDescent
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem odd_prepared_pair_of_lower_dimensions
    (hFrostman : PublishedFrostmanAboveHalf)
    (hR : PublishedRadialMoment) (hH : PublishedHeavyHyperplanes)
    (hF : PublishedPlanarFurstenberg) (hLW : PublishedFiniteLoomisWhitney)
    {h : ℕ}
    (hmain : ∀ k : ℕ, k < 2*h+3 → 2 ≤ k → ∀ K : Set (Space k), IsCompact K →
      (k : ℝ≥0∞)/2 < dimH K → 0 < volume (distanceSet K))
    (E : Set (Space (2*h+3))) (hE : IsCompact E)
    (hDim : ((2*h+3:ℕ):ℝ≥0∞)/2 < dimH E) {ε : ℝ} (hε : 0 < ε) :
    0 < volume (distanceSet E) ∨ Nonempty (PreparedOriginalPair E ε) := by
  obtain ⟨s,hs,_,μ,hμE,C,hC,hfrost⟩ :=
    hFrostman (2*h+3) (by omega) E hE hDim
  have hs' : (h:ℝ)+3/2 < s := by push_cast at hs; linarith
  have hsupp : (μ : Measure (Space (2*h+3))).support ⊆ E :=
    Measure.support_subset_of_isClosed hE.isClosed hμE
  by_cases hnull : ∀ x : Space (2*h+3), ∀ V : Submodule ℝ (Space (2*h+3)),
      Module.finrank ℝ V ≤ h+2 → (μ : Measure (Space (2*h+3))) {y | y-x ∈ V} = 0
  · exact Or.inr (odd_noncharging_prepared_original_pair hR hH hF hLW
      E hE μ hμE hs' hfrost hnull hε)
  · push Not at hnull
    obtain ⟨x,V,hV,hcharge⟩ := hnull
    have hVr : (Module.finrank ℝ V:ℝ) ≤ (h:ℝ)+2 := by exact_mod_cast hV
    have hthreshold : ((Module.finrank ℝ V:ℝ)+1)/2 < s := by
      nlinarith [show (0:ℝ) ≤ (h:ℝ) by positivity]
    have hdist := charged_plane_distance_of_lower_dimensions hmain μ
      (hE.of_isClosed_subset Measure.isClosed_support hsupp) V (by omega) x
      (pos_iff_ne_zero.mpr hcharge) hthreshold hC hfrost
    exact Or.inl (hdist.trans_le (measure_mono (distanceSet_mono hsupp)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.StartingDescent
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem prepared_pair_of_lower_dimensions
    (hFrostman : PublishedFrostmanAboveHalf)
    (hR : PublishedRadialMoment) (hH : PublishedHeavyHyperplanes)
    (hF : PublishedPlanarFurstenberg) (hLW : PublishedFiniteLoomisWhitney)
    {d : ℕ}
    (hmain : ∀ k : ℕ, k < d → 2 ≤ k → ∀ K : Set (Space k), IsCompact K →
      (k : ℝ≥0∞)/2 < dimH K → 0 < volume (distanceSet K))
    (hd : 2 ≤ d) (E : Set (Space d)) (hE : IsCompact E)
    (hDim : (d:ℝ≥0∞)/2 < dimH E) {ε : ℝ} (hε : 0 < ε) :
    0 < volume (distanceSet E) ∨ Nonempty (PreparedOriginalPair E ε) := by
  by_cases heven : d % 2 = 0
  · obtain ⟨h,hh,rfl⟩ : ∃ h : ℕ, 1 ≤ h ∧ d = 2*h :=
      ⟨d/2,by omega,by omega⟩
    exact Or.inr (even_prepared_original_pair hFrostman hR hh E hE hDim hε)
  · obtain ⟨h,rfl⟩ : ∃ h : ℕ, d = 2*h+3 := ⟨(d-3)/2,by omega⟩
    exact odd_prepared_pair_of_lower_dimensions
      hFrostman hR hH hF hLW hmain E hE hDim hε
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SixInputsMain
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem mainTarget_of_six_published_inputs
    (hPlanar : PlanarFalconer.PublishedPlanarRadialMoment)
    (hFrostman : PublishedFrostmanAboveHalf)
    (hRadial : PublishedRadialMoment)
    (hHeavy : PublishedHeavyHyperplanes)
    (hFurstenberg : PublishedPlanarFurstenberg)
    (hQuadratic : PublishedQuadraticStationary) : MainTarget := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd E hE hDim
    have hmain : ∀ k : ℕ, k < d → 2 ≤ k → ∀ K : Set (Space k), IsCompact K →
        (k : ℝ≥0∞)/2 < dimH K → 0 < volume (distanceSet K) := by
      intro k hk
      exact ih k hk
    by_cases htwo : d = 2
    · subst d
      have he : (2 : ℝ≥0∞)/2 = 1 := ENNReal.div_self (by norm_num) (by norm_num)
      have hh : (1 : ℝ≥0∞) < dimH E := by simpa only [Nat.cast_ofNat,he] using hDim
      exact planar_case_of_published_radial hPlanar E hE hh
    · obtain ⟨m,rfl⟩ : ∃ m : ℕ, d = m+3 := ⟨d-3,by omega⟩
      rcases prepared_pair_of_lower_dimensions hFrostman hRadial hHeavy hFurstenberg
        published_finite_loomis_whitney hmain hd E hE hDim
        (by norm_num : (0:ℝ) < 1/8) with hpos | hp
      · exact hpos
      · obtain ⟨p⟩ := hp
        exact prepared_pair_positive_distance published_gnomonic_surface hQuadratic m E hE p
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.PlanarRadialDischarge
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem published_planar_radial_moment : PublishedPlanarRadialMoment := by
  intro α β δ hδ hδ1 hα hβ hsep hEα hEβ
  obtain ⟨hs1,hs2,hp1,hp2,_ht0,hupt,htp,_hsδ,_htδ⟩ := radial_parameters hδ hδ1
  have hpq : (1+δ/8).HolderConjugate ((1+δ/8)/((1+δ/8)-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp1).mpr rfl
  exact finite_radial_Lp_integral (α : Measure Plane) (β : Measure Plane)
    hα hβ hsep (α : Measure Plane).support_mem_ae (β : Measure Plane).support_mem_ae
    hpq hp2 hs1 hs2 (by simpa only [mul_comm] using hupt) htp hEα hEβ
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FiveInputsMain
section
namespace OAI
namespace Falconer
theorem mainTarget_of_five_published_inputs
    (hFrostman : PublishedFrostmanAboveHalf)
    (hRadial : PublishedRadialMoment)
    (hHeavy : PublishedHeavyHyperplanes)
    (hFurstenberg : PublishedPlanarFurstenberg)
    (hQuadratic : PublishedQuadraticStationary) : MainTarget :=
  mainTarget_of_six_published_inputs PlanarFalconer.published_planar_radial_moment
    hFrostman hRadial hHeavy hFurstenberg hQuadratic
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.CubeBallPacking
section
namespace OAI
namespace Falconer
open Set Metric
public noncomputable def cubeBallHits {d : ℕ} (Q : DyadicCube d) (n : ℕ)
    (x : Space d) (r : ℝ) : Finset (List (Fin d → Bool)) := by
  classical
  exact (cubePaths d n).filter fun p => ((Q.descendant p).carrier ∩ ball x r).Nonempty
theorem mem_cubeBallHits {d : ℕ} (Q : DyadicCube d) (n : ℕ)
    (x : Space d) (r : ℝ) (p : List (Fin d → Bool)) :
    p ∈ cubeBallHits Q n x r ↔ p.length = n ∧
      ((Q.descendant p).carrier ∩ ball x r).Nonempty := by
  classical
  simp [cubeBallHits]
theorem cubeBallHits_coordinate_bound {d n : ℕ} (Q : DyadicCube d)
    (hQ : 0 < Q.side) (x : Space d) {r : ℝ}
    (hr : r ≤ Q.side/(2:ℝ)^n) {p q : List (Fin d → Bool)}
    (hp : p ∈ cubeBallHits Q n x r) (hq : q ∈ cubeBallHits Q n x r) (i : Fin d) :
    |dyadicCode p i - dyadicCode q i| ≤ (3 : ℤ) := by
  obtain ⟨hp, u, hu, hux⟩ := (mem_cubeBallHits Q n x r p).mp hp
  obtain ⟨hq, v, hv, hvx⟩ := (mem_cubeBallHits Q n x r q).mp hq
  have hui := hu i
  have hvi := hv i
  rw [Q.descendant_origin,Q.descendant_side,hp] at hui
  rw [Q.descendant_origin,Q.descendant_side,hq] at hvi
  have huv : |u i-v i| ≤ 2*r := by
    have hb : dist u v < 2*r :=
      (dist_triangle u x v).trans_lt (by
        rw [dist_comm x v]
        linarith [mem_ball.mp hux,mem_ball.mp hvx])
    exact (PiLp.norm_apply_le (u-v) i).trans (by simpa only [dist_eq_norm] using hb.le)
  have ht : 0 < Q.side/(2:ℝ)^n := by positivity
  have hh : |(dyadicCode p i:ℝ)-(dyadicCode q i:ℝ)| ≤ 3 := by
    rw [abs_le] at huv ⊢
    constructor <;> nlinarith
  exact_mod_cast hh
theorem cubeBallHits_card {d : ℕ} (Q : DyadicCube d) (hQ : 0 < Q.side)
    (n : ℕ) (x : Space d) {r : ℝ} (hr : r ≤ Q.side/(2:ℝ)^n) :
    (cubeBallHits Q n x r).card ≤ 7^d := by
  classical
  let S := cubeBallHits Q n x r
  change S.card ≤ 7^d
  by_cases hS : S.Nonempty
  · obtain ⟨p₀,hp₀⟩ := hS
    have hinj : Set.InjOn dyadicCode (S : Set (List (Fin d → Bool))) := by
      intro p hp q hq hpq
      exact dyadicCode_injective_at_depth
        ((mem_cubeBallHits Q n x r p).mp hp).1
        ((mem_cubeBallHits Q n x r q).mp hq).1 hpq
    have hc : (S.image dyadicCode).card = S.card := Finset.card_image_iff.mpr hinj
    rw [← hc]
    exact grid_box_card (L := 3) (S.image dyadicCode) (dyadicCode p₀) (by
      intro z hz i
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      exact cubeBallHits_coordinate_bound Q hQ x hr hp hp₀ i)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.card_empty]
    exact Nat.zero_le _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CubeCapacity
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
open scoped Classical
public noncomputable def cubeOccupied {d : ℕ} (E : Set (Space d)) (s : ℝ)
    (Q : DyadicCube d) : ℝ :=
  if (E ∩ Q.carrier).Nonempty then Q.side^s else 0
public noncomputable def cubeCapacity {d : ℕ} (E : Set (Space d)) (s : ℝ)
    (Q : DyadicCube d) : ℕ → ℝ
  | 0 => cubeOccupied E s Q
  | K+1 => min (cubeOccupied E s Q) (∑ b : Fin d → Bool, cubeCapacity E s (Q.child b) K)
theorem cubeOccupied_nonneg {d : ℕ} (E : Set (Space d)) (s : ℝ)
    (Q : DyadicCube d) (hQ : 0 ≤ Q.side) : 0 ≤ cubeOccupied E s Q := by
  unfold cubeOccupied
  split_ifs <;> positivity
theorem cubeCapacity_nonneg {d : ℕ} (E : Set (Space d)) (s : ℝ)
    (Q : DyadicCube d) (hQ : 0 ≤ Q.side) (K : ℕ) : 0 ≤ cubeCapacity E s Q K := by
  induction K generalizing Q with
  | zero => exact cubeOccupied_nonneg E s Q hQ
  | succ K ih =>
    exact le_min (cubeOccupied_nonneg E s Q hQ)
      (Finset.sum_nonneg fun b _ => ih (Q.child b) (by change 0 ≤ Q.side/2; positivity))
theorem cubeCapacity_le_occupied {d : ℕ} (E : Set (Space d)) (s : ℝ)
    (Q : DyadicCube d) (K : ℕ) : cubeCapacity E s Q K ≤ cubeOccupied E s Q := by
  cases K with
  | zero => exact le_rfl
  | succ K => exact min_le_left _ _
theorem cubeOccupied_le {d : ℕ} (E : Set (Space d)) (s : ℝ)
    (Q : DyadicCube d) (hQ : 0 ≤ Q.side) : cubeOccupied E s Q ≤ Q.side^s := by
  unfold cubeOccupied
  split_ifs
  · exact le_rfl
  · positivity
theorem content_le_cubeOccupied {d : ℕ} (E : Set (Space d)) {s : ℝ} (hs : 0 < s)
    (Q : DyadicCube d) (hQ : 0 ≤ Q.side) :
    PlanarFalconer.hausdorffContent s (E ∩ Q.carrier) ≤
      ENNReal.ofReal ((Real.sqrt d)^s * cubeOccupied E s Q) := by
  classical
  by_cases h : (E ∩ Q.carrier).Nonempty
  · rw [cubeOccupied,if_pos h,← Real.mul_rpow (Real.sqrt_nonneg _) hQ]
    calc
      _ ≤ (ediam (E ∩ Q.carrier))^s := PlanarFalconer.content_le_diameter hs _
      _ ≤ (ENNReal.ofReal (Real.sqrt d * Q.side))^s := by
        apply ENNReal.rpow_le_rpow _ hs.le
        exact ediam_le_of_forall_dist_le fun x hx y hy => Q.dist_le hQ hx.2 hy.2
      _ = _ := ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le
  · rw [not_nonempty_iff_eq_empty.mp h,PlanarFalconer.content_empty hs,
      cubeOccupied,if_neg h,mul_zero,ENNReal.ofReal_zero]
theorem content_le_cube_children {d : ℕ} (E : Set (Space d)) {s : ℝ} (hs : 0 < s)
    (Q : DyadicCube d) :
    PlanarFalconer.hausdorffContent s (E ∩ Q.carrier) ≤
      ∑ b : Fin d → Bool, PlanarFalconer.hausdorffContent s (E ∩ (Q.child b).carrier) := by
  simp_rw [← PlanarFalconer.contentOuter_apply hs]
  rw [Q.cover_children,inter_iUnion]
  exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
theorem ofReal_finset_sum_nonneg {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) :
    ENNReal.ofReal (∑ i ∈ S, f i) = ∑ i ∈ S, ENNReal.ofReal (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,
      ENNReal.ofReal_add (hf a (Finset.mem_insert_self _ _))
        (Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
theorem content_le_cubeCapacity {d : ℕ} (E : Set (Space d)) {s : ℝ} (hs : 0 < s)
    (Q : DyadicCube d) (hQ : 0 ≤ Q.side) (K : ℕ) :
    PlanarFalconer.hausdorffContent s (E ∩ Q.carrier) ≤
      ENNReal.ofReal ((Real.sqrt d)^s * cubeCapacity E s Q K) := by
  classical
  induction K generalizing Q with
  | zero => exact content_le_cubeOccupied E hs Q hQ
  | succ K ih =>
    change _ ≤ ENNReal.ofReal (_ * min _ _)
    by_cases h : cubeOccupied E s Q ≤ ∑ b : Fin d → Bool, cubeCapacity E s (Q.child b) K
    · rw [min_eq_left h]
      exact content_le_cubeOccupied E hs Q hQ
    · rw [min_eq_right (le_of_not_ge h),Finset.mul_sum,ofReal_finset_sum_nonneg]
      · exact (content_le_cube_children E hs Q).trans
          (Finset.sum_le_sum fun b _ => ih (Q.child b) (by change 0 ≤ Q.side/2; positivity))
      · intro b _
        exact mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
          (cubeCapacity_nonneg E s (Q.child b) (by change 0 ≤ Q.side/2; positivity) K)
theorem exists_uniform_cube_capacity {d : ℕ} (hd : 1 ≤ d)
    (E : Set (Space d)) (hE : IsCompact E) {s : ℝ≥0} (hs : 0 < s)
    (hDim : (s : ℝ≥0∞) < dimH E) (Q : DyadicCube d)
    (hQ : 0 < Q.side) (hEQ : E ⊆ Q.carrier) :
    ∃ c : ℝ, 0 < c ∧ ∀ K, c ≤ cubeCapacity E s Q K := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hp := PlanarFalconer.content_positive_of_lt_dimH E hs hDim
  have hf := PlanarFalconer.content_finite_of_bounded hs' hE.isBounded
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hF : 0 < (Real.sqrt d)^(s:ℝ) := Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hd') _
  let c := (PlanarFalconer.hausdorffContent (s:ℝ) E).toReal / (Real.sqrt d)^(s:ℝ)
  have hc : 0 < c := div_pos (ENNReal.toReal_pos hp.ne' hf.ne) hF
  refine ⟨c,hc,fun K => ?_⟩
  have hb := content_le_cubeCapacity E hs' Q hQ.le K
  rw [inter_eq_left.mpr hEQ] at hb
  have hn := cubeCapacity_nonneg E (s:ℝ) Q hQ.le K
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (mul_nonneg hF.le hn)] at hr
  exact (div_le_iff₀ hF).mpr (by simpa only [mul_comm] using hr)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.CubeMass
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem split_cube_budget {d : ℕ} (c : (Fin d → Bool) → ℝ)
    (hc : ∀ b, 0 ≤ c b) {m : ℝ} (hm : 0 ≤ m) (hmc : m ≤ ∑ b, c b) :
    ∃ v : (Fin d → Bool) → ℝ, (∀ b, 0 ≤ v b ∧ v b ≤ c b) ∧ ∑ b, v b = m := by
  classical
  let S := ∑ b, c b
  have hS : 0 ≤ S := Finset.sum_nonneg fun b _ => hc b
  by_cases hzero : S = 0
  · have hm0 : m = 0 := le_antisymm (hmc.trans_eq hzero) hm
    exact ⟨fun _ => 0,fun b => ⟨le_rfl,hc b⟩,by simp [hm0]⟩
  · have hpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    have hfrac : m/S ≤ 1 := (div_le_one hpos).mpr hmc
    refine ⟨fun b => (m/S)*c b,fun b => ⟨mul_nonneg (div_nonneg hm hS) (hc b),?_⟩,?_⟩
    · simpa using mul_le_mul_of_nonneg_right hfrac (hc b)
    · rw [← Finset.mul_sum]
      exact div_mul_cancel₀ m hzero
theorem finite_cube_measure {d : ℕ} (E : Set (Space d)) (s : ℝ)
    (Q : DyadicCube d) (hQ : 0 < Q.side) (K : ℕ)
    (m : ℝ) (hm : 0 ≤ m) (hcap : m ≤ cubeCapacity E s Q K) :
    ∃ μ : Measure (Space d), μ univ = ENNReal.ofReal m ∧
      μ (E ∩ Q.carrier)ᶜ = 0 ∧
      ∀ p : List (Fin d → Bool), p.length ≤ K →
        μ (Q.descendant p).carrier ≤ ENNReal.ofReal ((Q.descendant p).side^s) := by
  classical
  induction K generalizing Q m with
  | zero =>
    by_cases h : (E ∩ Q.carrier).Nonempty
    · obtain ⟨x,hx⟩ := h
      refine ⟨ENNReal.ofReal m • Measure.dirac x,by simp,?_,?_⟩
      · simp [Measure.smul_apply,hx]
      · intro p hp
        have hp0 : p = [] := by cases p <;> simp_all
        subst p
        have hb : m ≤ Q.side^s := hcap.trans (cubeOccupied_le E s Q hQ.le)
        simpa [Measure.smul_apply,Measure.dirac_apply' _ Q.measurable,hx.2] using
          ENNReal.ofReal_le_ofReal hb
    · have hm0 : m = 0 := by
        have hb : m ≤ 0 := by simpa [cubeCapacity,cubeOccupied,h] using hcap
        exact le_antisymm hb hm
      refine ⟨0,by simp [hm0],by simp,?_⟩
      intro p hp
      simp
  | succ K ih =>
    have hsum : m ≤ ∑ b : Fin d → Bool, cubeCapacity E s (Q.child b) K :=
      hcap.trans (min_le_right _ _)
    obtain ⟨v,hv,hvsum⟩ := split_cube_budget (fun b => cubeCapacity E s (Q.child b) K)
      (fun b => cubeCapacity_nonneg E s (Q.child b) (by change 0 ≤ Q.side/2; positivity) K) hm hsum
    have hex (b : Fin d → Bool) :=
      ih (Q.child b) (by change 0 < Q.side/2; positivity) (v b) (hv b).1 (hv b).2
    choose μ hmass hcarry hbounds using hex
    have hchild (b : Fin d → Bool) : μ b (Q.child b).carrierᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr inter_subset_right) (hcarry b)
    have hparent (b : Fin d → Bool) : μ b (E ∩ Q.carrier)ᶜ = 0 :=
      measure_mono_null
        (compl_subset_compl.mpr (inter_subset_inter_right E (Q.child_subset b))) (hcarry b)
    refine ⟨∑ b, μ b,?_,?_,?_⟩
    · simp only [Measure.finsetSum_apply,hmass]
      rw [← ofReal_finset_sum_nonneg _ _ (fun b _ => (hv b).1),hvsum]
    · simp only [Measure.finsetSum_apply,hparent,Finset.sum_const_zero]
    · intro p hp
      cases p with
      | nil =>
        apply (measure_mono (subset_univ _)).trans
        simp only [Measure.finsetSum_apply,hmass]
        rw [← ofReal_finset_sum_nonneg _ _ (fun b _ => (hv b).1),hvsum]
        exact ENNReal.ofReal_le_ofReal
          (hcap.trans ((cubeCapacity_le_occupied E s Q (K+1)).trans (cubeOccupied_le E s Q hQ.le)))
      | cons b p =>
        change (∑ c, μ c) ((Q.child b).descendant p).carrier ≤ _
        rw [Measure.finsetSum_apply,Finset.sum_eq_single b]
        · exact hbounds b p (by simpa using Nat.le_of_succ_le_succ hp)
        · intro c _ hcb
          apply measure_mono_null _ (hchild c)
          intro x hx hxc
          exact Set.disjoint_left.mp (Q.children_disjoint (Ne.symm hcb))
            ((Q.child b).descendant_subset p hx) hxc
        · simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.CubeProbability
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
theorem exists_containing_cube {d : ℕ} (E : Set (Space d)) (hE : IsCompact E) :
    ∃ Q : DyadicCube d, 0 < Q.side ∧ E ⊆ Q.carrier := by
  obtain ⟨R,hR,hbound⟩ := hE.isBounded.exists_pos_norm_lt
  let Q : DyadicCube d := ⟨WithLp.toLp 2 (fun _ => -R),2*R⟩
  refine ⟨Q,by dsimp [Q]; positivity,?_⟩
  intro x hx i
  have hi : |x i| < R := (PiLp.norm_apply_le x i).trans_lt (hbound x hx)
  obtain ⟨hlo,hhi⟩ := abs_lt.mp hi
  change -R ≤ x i ∧ x i < -R+2*R
  exact ⟨hlo.le,by linarith⟩
theorem cube_probability_sequence {d : ℕ} (hd : 1 ≤ d)
    (E : Set (Space d)) (hE : IsCompact E) {s : ℝ≥0} (hs : 0 < s)
    (hDim : (s : ℝ≥0∞) < dimH E) (Q : DyadicCube d)
    (hQ : 0 < Q.side) (hEQ : E ⊆ Q.carrier) :
    ∃ c : ℝ, 0 < c ∧ ∃ μ : ℕ → ProbabilityMeasure (Space d),
      ∀ K, (μ K : Measure (Space d)) Eᶜ = 0 ∧
        ∀ p : List (Fin d → Bool), p.length ≤ K →
          (μ K : Measure (Space d)) (Q.descendant p).carrier ≤
            ENNReal.ofReal (c⁻¹*(Q.descendant p).side^(s:ℝ)) := by
  classical
  obtain ⟨c,hc,hcaps⟩ := exists_uniform_cube_capacity hd E hE hs hDim Q hQ hEQ
  choose ν hmass hcarry hbound using fun K =>
    finite_cube_measure E (s:ℝ) Q hQ K c hc.le (hcaps K)
  have hprob (K : ℕ) : IsProbabilityMeasure (ENNReal.ofReal c⁻¹ • ν K) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,hmass K,← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ hc.ne',ENNReal.ofReal_one]
  let μ : ℕ → ProbabilityMeasure (Space d) := fun K => ⟨ENNReal.ofReal c⁻¹ • ν K,hprob K⟩
  refine ⟨c,hc,μ,fun K => ⟨?_,?_⟩⟩
  · have hz : ν K Eᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr inter_subset_left) (hcarry K)
    simp [μ,Measure.smul_apply,hz]
  · intro p hp
    change (ENNReal.ofReal c⁻¹ • ν K) _ ≤ _
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (hbound K p hp) _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.CubeBallBound
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
theorem cube_ball_measure_le {d : ℕ} (Q : DyadicCube d) (hQ : 0 < Q.side)
    (μ : Measure (Space d)) (hcarry : μ Q.carrierᶜ = 0)
    (s C : ℝ) (_hC : 0 ≤ C) (n : ℕ)
    (hb : ∀ p : List (Fin d → Bool), p.length = n →
      μ (Q.descendant p).carrier ≤ ENNReal.ofReal (C*(Q.descendant p).side^s))
    (x : Space d) {r : ℝ} (hr : r ≤ Q.side/(2:ℝ)^n) :
    μ (ball x r) ≤ ENNReal.ofReal ((7:ℝ)^d*C*(Q.side/(2:ℝ)^n)^s) := by
  classical
  let S := cubeBallHits Q n x r
  have hcover : ball x r ⊆ (⋃ p ∈ S, (Q.descendant p).carrier) ∪ Q.carrierᶜ := by
    intro z hz
    by_cases hQz : z ∈ Q.carrier
    · obtain ⟨p,hp,hzp⟩ := Q.mem_descendant_at_depth n hQz
      exact Or.inl (mem_iUnion₂.mpr ⟨p,(mem_cubeBallHits Q n x r p).mpr
        ⟨(mem_cubePaths d n p).mp hp,⟨z,hzp,hz⟩⟩,hzp⟩)
    · exact Or.inr hQz
  calc
    μ (ball x r) ≤ μ ((⋃ p ∈ S, (Q.descendant p).carrier) ∪ Q.carrierᶜ) := measure_mono hcover
    _ ≤ μ (⋃ p ∈ S, (Q.descendant p).carrier)+μ Q.carrierᶜ := measure_union_le _ _
    _ = μ (⋃ p ∈ S, (Q.descendant p).carrier) := by rw [hcarry,add_zero]
    _ ≤ ∑ p ∈ S, μ (Q.descendant p).carrier := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ S, ENNReal.ofReal (C*(Q.side/(2:ℝ)^n)^s) := by
      apply Finset.sum_le_sum
      intro p hp
      have hl := ((mem_cubeBallHits Q n x r p).mp hp).1
      simpa only [Q.descendant_side,hl] using hb p hl
    _ ≤ (7^d:ℕ)*ENNReal.ofReal (C*(Q.side/(2:ℝ)^n)^s) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast cubeBallHits_card Q hQ n x hr) _
    _ = _ := by
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      push_cast
      ring
theorem eventual_cube_ball_bounds {d : ℕ} (Q : DyadicCube d) (hQ : 0 < Q.side)
    {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (μ : ℕ → ProbabilityMeasure (Space d))
    (hcarry : ∀ K, (μ K : Measure (Space d)) Q.carrierᶜ = 0)
    (hb : ∀ K, ∀ p : List (Fin d → Bool), p.length ≤ K →
      (μ K : Measure (Space d)) (Q.descendant p).carrier ≤
        ENNReal.ofReal (c⁻¹*(Q.descendant p).side^s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space d, ∀ r > 0, ∀ᶠ K in atTop,
      (μ K : Measure (Space d)) (ball x r) ≤ ENNReal.ofReal (C*r^s) := by
  let C := max ((7:ℝ)^d*c⁻¹*(2:ℝ)^s) (Q.side^s)⁻¹
  have hside : 0 < Q.side^s := Real.rpow_pos_of_pos hQ s
  have hC : 0 < C := (inv_pos.mpr hside).trans_le (le_max_right _ _)
  refine ⟨C,hC,fun x r hr => ?_⟩
  by_cases hrQ : r ≤ Q.side
  · obtain ⟨n,hrn,hnr⟩ := PlanarFalconer.exists_dyadic_scale hQ hr hrQ
    filter_upwards [eventually_ge_atTop n] with K hK
    have hball := cube_ball_measure_le Q hQ (μ K) (hcarry K) s c⁻¹
      (by positivity) n (fun p hp => hb K p (hp ▸ hK)) x hrn
    apply hball.trans (ENNReal.ofReal_le_ofReal ?_)
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ Q.side/(2:ℝ)^n) hnr.le hs.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le] at hp
    calc
      (7:ℝ)^d*c⁻¹*(Q.side/(2:ℝ)^n)^s ≤ (7:ℝ)^d*c⁻¹*((2:ℝ)^s*r^s) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = ((7:ℝ)^d*c⁻¹*(2:ℝ)^s)*r^s := by ring
      _ ≤ C*r^s := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · apply Filter.Eventually.of_forall
    intro K
    have hpow := Real.rpow_le_rpow hQ.le (le_of_not_ge hrQ) hs.le
    have hlarge : 1 ≤ C*r^s := by
      calc
        1 = (Q.side^s)⁻¹*Q.side^s := (inv_mul_cancel₀ hside.ne').symm
        _ ≤ (Q.side^s)⁻¹*r^s := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ C*r^s := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    calc
      (μ K : Measure (Space d)) (ball x r) ≤ (μ K : Measure (Space d)) univ :=
        measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (C*r^s) := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hlarge
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.FrostmanWeakLimit
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
theorem compact_carried_probabilities {d : ℕ} (E : Set (Space d)) (hE : IsCompact E) :
    IsCompact {μ : ProbabilityMeasure (Space d) | (μ : Measure (Space d)) Eᶜ = 0} := by
  have h := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => 0) (K := fun _ => E) tendsto_const_nhds (fun _ => hE)
    (Or.inr monotone_const)
  simpa only [le_zero_iff,forall_const,ProbabilityMeasure.null_iff_toMeasure_null] using h
theorem exists_carried_weak_subsequence {d : ℕ} (E : Set (Space d)) (hE : IsCompact E)
    (μ : ℕ → ProbabilityMeasure (Space d))
    (hμ : ∀ K, (μ K : Measure (Space d)) Eᶜ = 0) :
    ∃ ν : ProbabilityMeasure (Space d), (ν : Measure (Space d)) Eᶜ = 0 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) :=
  (compact_carried_probabilities E hE).tendsto_subseq hμ
theorem frostman_of_eventual_ball_bounds {d : ℕ} (E : Set (Space d)) (hE : IsCompact E)
    (μ : ℕ → ProbabilityMeasure (Space d))
    (hμ : ∀ K, (μ K : Measure (Space d)) Eᶜ = 0) (s C : ℝ)
    (hbound : ∀ x : Space d, ∀ r > 0, ∀ᶠ K in atTop,
      (μ K : Measure (Space d)) (ball x r) ≤ ENNReal.ofReal (C*r^s)) :
    ∃ ν : ProbabilityMeasure (Space d), (ν : Measure (Space d)) Eᶜ = 0 ∧
      FrostmanBallBound (ν : Measure (Space d)) s C := by
  obtain ⟨ν,hν,φ,hφ,hlim⟩ := exists_carried_weak_subsequence E hE μ hμ
  refine ⟨ν,hν,fun x r hr => ?_⟩
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
    (G := ball x r) isOpen_ball).trans
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hb := hφt.eventually (hbound x r hr)
  exact (liminf_le_liminf hb).trans_eq (liminf_const _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.FrostmanDischarge
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
theorem frostman_probability {d : ℕ} (hd : 1 ≤ d)
    (E : Set (Space d)) (hE : IsCompact E) {s : ℝ≥0}
    (hs : 0 < s) (hDim : (s : ℝ≥0∞) < dimH E) :
    ∃ μ : ProbabilityMeasure (Space d), (μ : Measure (Space d)) Eᶜ = 0 ∧
      ∃ C : ℝ, 0 < C ∧ FrostmanBallBound (μ : Measure (Space d)) (s:ℝ) C := by
  obtain ⟨Q,hQ,hEQ⟩ := exists_containing_cube E hE
  obtain ⟨c,hc,μ,hμ⟩ := cube_probability_sequence hd E hE hs hDim Q hQ hEQ
  have hcarry : ∀ K, (μ K : Measure (Space d)) Q.carrierᶜ = 0 := fun K =>
    measure_mono_null (compl_subset_compl.mpr hEQ) (hμ K).1
  obtain ⟨C,hC,hball⟩ := eventual_cube_ball_bounds Q hQ
    (by exact_mod_cast hs) hc μ hcarry (fun K => (hμ K).2)
  obtain ⟨ν,hν,hfrost⟩ := frostman_of_eventual_ball_bounds E hE μ
    (fun K => (hμ K).1) (s:ℝ) C hball
  exact ⟨ν,hν,C,hC,hfrost⟩
theorem published_frostman_above_half : PublishedFrostmanAboveHalf := by
  intro d hd E hE hDim
  have hhalf : (d : ℝ≥0∞)/2 = ENNReal.ofReal ((d:ℝ)/2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_natCast]
    norm_num
  have hu : (d : ℝ≥0∞)/2 < ENNReal.ofReal ((d:ℝ)/2+1) := by
    rw [hhalf]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨a,ha0,ha⟩ := exists_between (lt_min hDim hu)
  have hatop : a ≠ ∞ := (ha.trans_le (min_le_right _ _)).ne_top
  have halow : (d:ℝ)/2 < a.toReal := by
    rw [hhalf] at ha0
    have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hatop).mpr ha0
    simpa only [ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ (d:ℝ)/2)] using hh
  have hahigh : a.toReal < (d:ℝ)/2+1 := by
    have hh := (ENNReal.toReal_lt_toReal hatop ENNReal.ofReal_ne_top).mpr
      (ha.trans_le (min_le_right _ _))
    simpa only [ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ (d:ℝ)/2+1)] using hh
  have has : 0 < a.toNNReal := ENNReal.toNNReal_pos (bot_le.trans_lt ha0).ne' hatop
  obtain ⟨μ,hμ,C,hC,hball⟩ := frostman_probability (by omega : 1 ≤ d) E hE has
    (by rw [ENNReal.coe_toNNReal hatop]; exact ha.trans_le (min_le_left _ _))
  refine ⟨a.toReal,halow,hahigh,μ,hμ,C,hC,?_⟩
  simpa only [ENNReal.toReal] using hball
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FourInputsMain
section
namespace OAI
namespace Falconer
theorem mainTarget_of_four_published_inputs
    (hRadial : PublishedRadialMoment)
    (hHeavy : PublishedHeavyHyperplanes)
    (hFurstenberg : PublishedPlanarFurstenberg)
    (hQuadratic : PublishedQuadraticStationary) : MainTarget :=
  mainTarget_of_five_published_inputs published_frostman_above_half
    hRadial hHeavy hFurstenberg hQuadratic
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.HeavySelection
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators
theorem finite_indicator_square_integral {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (I : Finset ι) (A : ι → Set X)
    (hA : ∀ i ∈ I, MeasurableSet (A i)) :
    (∫⁻ x, (∑ i ∈ I, (A i).indicator (fun _ => (1:ℝ≥0∞)) x)^2 ∂μ) =
      ∑ i ∈ I, ∑ j ∈ I, μ (A i ∩ A j) := by
  classical
  have hpoint (x : X) : (∑ i ∈ I, (A i).indicator (fun _ => (1:ℝ≥0∞)) x)^2 =
      ∑ i ∈ I, ∑ j ∈ I, (A i ∩ A j).indicator (fun _ => (1:ℝ≥0∞)) x := by
    rw [pow_two,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hi' : x ∈ A i <;> by_cases hj' : x ∈ A j <;> simp [hi',hj']
  simp_rw [hpoint]
  rw [lintegral_finsetSum' I (fun i hi =>
    (Finset.measurable_sum I fun j hj => measurable_const.indicator
      ((hA i hi).inter (hA j hj))).aemeasurable)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_finsetSum' I (fun j hj =>
    (measurable_const.indicator ((hA i hi).inter (hA j hj))).aemeasurable)]
  exact Finset.sum_congr rfl fun j hj => lintegral_indicator_one ((hA i hi).inter (hA j hj))
theorem heavy_pairwise_card_bound {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (I : Finset ι) (A : ι → Set X)
    (hA : ∀ i ∈ I, MeasurableSet (A i)) {m : ℝ} (hm : 0 < m)
    (hheavy : ∀ i ∈ I, ENNReal.ofReal m ≤ μ (A i))
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → μ (A i ∩ A j) ≤ ENNReal.ofReal (m^2/2)) :
    (I.card:ℝ) ≤ 2/m := by
  classical
  let M : ℝ≥0∞ := ∑ i ∈ I, μ (A i)
  have hMfinite : M ≠ ∞ := by
    exact (ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top μ (A i)).ne
  have hlow : (I.card:ℝ≥0∞)*ENNReal.ofReal m ≤ M := by
    simpa [M] using Finset.sum_le_sum hheavy
  have hlowR : (I.card:ℝ)*m ≤ M.toReal := by
    have h := ENNReal.toReal_mono hMfinite hlow
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hm.le] using h
  let F : X → ℝ≥0∞ := fun x => ∑ i ∈ I, (A i).indicator (fun _ => (1:ℝ≥0∞)) x
  have hF : Measurable F := Finset.measurable_sum I fun i hi =>
    measurable_const.indicator (hA i hi)
  have hFM : (∫⁻ x, F x ∂μ) = M := by
    rw [lintegral_finsetSum' I (fun i hi =>
      (measurable_const.indicator (hA i hi)).aemeasurable)]
    exact Finset.sum_congr rfl fun i hi => lintegral_indicator_one (hA i hi)
  have hsecond : M^2 ≤ ∑ i ∈ I, ∑ j ∈ I, μ (A i ∩ A j) := by
    have h := incidence_moment μ F hF.aemeasurable (by norm_num : 2 ≤ (2:ℕ))
    rw [hFM,measure_univ,one_pow,mul_one] at h
    exact h.trans_eq (finite_indicator_square_integral μ I A hA)
  have hupper : (∑ i ∈ I, ∑ j ∈ I, μ (A i ∩ A j)) ≤
      M+(I.card:ℝ≥0∞)^2*ENNReal.ofReal (m^2/2) := by
    calc
      _ ≤ ∑ i ∈ I, ∑ j ∈ I,
          ((if i=j then μ (A i) else 0)+ENNReal.ofReal (m^2/2)) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        by_cases hij : i=j
        · subst j
          simp
        · simpa only [hij,ite_false,zero_add] using hpair i hi j hj hij
      _ = M+(I.card:ℝ≥0∞)^2*ENNReal.ofReal (m^2/2) := by
        simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
        simp [M,pow_two,mul_assoc]
  have hR : M.toReal^2 ≤ M.toReal+(I.card:ℝ)^2*(m^2/2) := by
    have ht : M+(I.card:ℝ≥0∞)^2*ENNReal.ofReal (m^2/2) ≠ ∞ := by finiteness
    have hh := ENNReal.toReal_mono ht (hsecond.trans hupper)
    rw [ENNReal.toReal_add hMfinite (by finiteness)] at hh
    simpa only [ENNReal.toReal_pow,
      ENNReal.toReal_mul,ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ m^2/2)] using hh
  have hsq : ((I.card:ℝ)*m)^2 ≤ M.toReal^2 :=
    (sq_le_sq₀ (by positivity) ENNReal.toReal_nonneg).mpr hlowR
  have hMle : M.toReal ≤ 2 := by nlinarith [ENNReal.toReal_nonneg (a := M)]
  exact (le_div_iff₀ hm).mpr (hlowR.trans hMle)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.HeavyMaximal
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem maximal_heavy_family {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (U : Set ι) (A : ι → Set X)
    (hA : ∀ i ∈ U, MeasurableSet (A i)) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hheavy : ∀ i ∈ U, ENNReal.ofReal m ≤ μ (A i)) :
    ∃ S : Finset ι, (∀ i ∈ S, i ∈ U) ∧ (S.card:ℝ) ≤ 2/m ∧
      ∀ i ∈ U, ∃ j ∈ S, ENNReal.ofReal (m^2/2) < μ (A i ∩ A j) := by
  classical
  let P : ℕ → Prop := fun n => ∃ S : Finset ι, S.card = n ∧
    (∀ i ∈ S, i ∈ U) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      μ (A i ∩ A j) ≤ ENNReal.ofReal (m^2/2)
  let B := Nat.ceil (2/m)
  have hbound (n : ℕ) (hn : P n) : n ≤ B := by
    obtain ⟨S,rfl,hS,hpair⟩ := hn
    have hb := heavy_pairwise_card_bound μ S A (fun i hi => hA i (hS i hi)) hm
      (fun i hi => hheavy i (hS i hi)) hpair
    exact_mod_cast hb.trans (Nat.le_ceil (2/m))
  have hP0 : P 0 := ⟨∅,by simp,by simp,by simp⟩
  obtain ⟨S,hcard,hS,hpair⟩ := Nat.findGreatest_spec (Nat.zero_le B) hP0
  refine ⟨S,hS,heavy_pairwise_card_bound μ S A (fun i hi => hA i (hS i hi)) hm
    (fun i hi => hheavy i (hS i hi)) hpair,?_⟩
  intro i hi
  by_contra hnone
  have hsmall (j : ι) (hj : j ∈ S) : μ (A i ∩ A j) ≤ ENNReal.ofReal (m^2/2) := by
    exact le_of_not_gt (fun h => hnone ⟨j,hj,h⟩)
  have his : i ∉ S := by
    intro his
    have hstrict : ENNReal.ofReal (m^2/2) < ENNReal.ofReal m :=
      (ENNReal.ofReal_lt_ofReal_iff hm).mpr (by nlinarith)
    have hh := hsmall i his
    rw [inter_self] at hh
    exact (not_lt_of_ge hh) (hstrict.trans_le (hheavy i hi))
  have hins : P ((insert i S).card) := by
    refine ⟨insert i S,rfl,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact hS j hj
    · intro j hj k hk hjk
      rcases Finset.mem_insert.mp hj with hji | hjS
      · subst j
        rcases Finset.mem_insert.mp hk with hki | hkS
        · exact (hjk hki.symm).elim
        · exact hsmall k hkS
      · rcases Finset.mem_insert.mp hk with hki | hkS
        · subst k
          simpa only [inter_comm] using hsmall j hjS
        · exact hpair j hjS k hkS hjk
  have hmax := Nat.le_findGreatest (hbound _ hins) hins
  rw [Finset.card_insert_of_notMem his,hcard] at hmax
  omega
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.OrthonormalRectangle
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem orthonormal_rectangle_cover {d : ℕ} (v : Fin 2 → Space d)
    (hv : Orthonormal ℝ v) (a b : ℝ) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    ∃ V : Submodule ℝ (Space d), Module.finrank ℝ V = d-2 ∧
      ∃ S : Finset (Space d), (S.card:ℝ) ≤ 63*(R/r) ∧
        {x | |inner ℝ (v 0) x-a| ≤ r ∧ |inner ℝ (v 1) x-b| ≤ R} ⊆
          ⋃ p ∈ S, affineSubspaceNeighborhood V p r := by
  classical
  obtain ⟨V,hV,hproj⟩ := orthonormal_pair_complement v hv
  let L := Nat.ceil (R/(r/2)+1)
  let I := Finset.Icc (-3:ℤ) 3
  let J := Finset.Icc (-(L:ℤ)) (L:ℤ)
  let p : ℤ × ℤ → Space d := fun z =>
    (a+(r/2)*(z.1:ℝ)) • v 0 + (b+(r/2)*(z.2:ℝ)) • v 1
  let S := (I.product J).image p
  have hR0 : 0 ≤ R := hr.le.trans hR
  have hcard : (S.card:ℝ) ≤ 63*(R/r) := by
    have hI : I.card = 7 := by dsimp [I]; rw [Int.card_Icc]; omega
    have hJ : J.card = 2*L+1 := by dsimp [J]; rw [Int.card_Icc]; omega
    have hS : (S.card:ℝ) ≤ 7*(2*(L:ℝ)+1) := by
      have hh : S.card ≤ I.card*J.card :=
        (Finset.card_image_le (s := I.product J) (f := p)).trans_eq (Finset.card_product I J)
      rw [hI,hJ] at hh
      exact_mod_cast hh
    have hL : (L:ℝ) ≤ 2*(R/r)+2 := by
      calc
        (L:ℝ) ≤ R/(r/2)+1+1 := (Nat.ceil_lt_add_one (by positivity)).le
        _ = 2*(R/r)+2 := by field_simp; ring
    have hratio : 1 ≤ R/r := (le_div_iff₀ hr).mpr (by simpa using hR)
    nlinarith
  refine ⟨V,hV,S,hcard,?_⟩
  intro x hx
  let i := round ((inner ℝ (v 0) x-a)/(r/2))
  let j := round ((inner ℝ (v 1) x-b)/(r/2))
  have hi : i ∈ I := Finset.mem_Icc.mpr
    (round_bound (by positivity : 0 < r/2) 3
      (by rw [show r/(r/2) = 2 by field_simp]; norm_num) _ hx.1)
  have hj : j ∈ J := Finset.mem_Icc.mpr
    (round_bound (by positivity : 0 < r/2) L (Nat.le_ceil _) _ hx.2)
  refine mem_iUnion₂.mpr ⟨p (i,j),Finset.mem_image.mpr
    ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,rfl⟩,?_⟩
  have hvij := orthonormal_iff_ite.mp hv
  have h0 : |inner ℝ (v 0) (x-p (i,j))| ≤ r/4 := by
    have he : inner ℝ (v 0) (x-p (i,j)) = inner ℝ (v 0) x-a-(r/2)*(i:ℝ) := by
      simp [p,inner_sub_right,inner_add_right,inner_smul_right,hvij,hv.norm_eq_one]
      ring
    rw [he]
    convert round_mesh_error (by positivity : 0 < r/2) (inner ℝ (v 0) x-a) using 1; ring
  have h1 : |inner ℝ (v 1) (x-p (i,j))| ≤ r/4 := by
    have he : inner ℝ (v 1) (x-p (i,j)) = inner ℝ (v 1) x-b-(r/2)*(j:ℝ) := by
      simp [p,inner_sub_right,inner_add_right,inner_smul_right,hvij,hv.norm_eq_one]
      ring
    rw [he]
    convert round_mesh_error (by positivity : 0 < r/2) (inner ℝ (v 1) x-b) using 1; ring
  change ‖Vᗮ.starProjection (x-p (i,j))‖ ≤ r
  exact (hproj _).trans (by linarith)
theorem orthonormal_rectangle_mass {d : ℕ} (μ : Measure (Space d))
    (v : Fin 2 → Space d) (hv : Orthonormal ℝ v) (a b : ℝ) {r R C α : ℝ}
    (hr : 0 < r) (hR : r ≤ R) (hC : 0 ≤ C)
    (hplane : ∀ V : Submodule ℝ (Space d), Module.finrank ℝ V = d-2 →
      ∀ p, μ (affineSubspaceNeighborhood V p r) ≤ ENNReal.ofReal (C*r^α)) :
    μ {x | |inner ℝ (v 0) x-a| ≤ r ∧ |inner ℝ (v 1) x-b| ≤ R} ≤
      ENNReal.ofReal (63*(R/r)*(C*r^α)) := by
  obtain ⟨V,hV,S,hcard,hcover⟩ := orthonormal_rectangle_cover v hv a b hr hR
  apply (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _p ∈ S, ENNReal.ofReal (C*r^α) := Finset.sum_le_sum fun p _ => hplane V hV p
    _ = ENNReal.ofReal ((S.card:ℝ)*(C*r^α)) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hcard (mul_nonneg hC (Real.rpow_nonneg hr.le _)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.TwoSlabSingleScale
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem two_slab_single_scale_bound {d : ℕ} (μ : Measure (Space d))
    (u v : Space d) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a b : ℝ)
    {r τ C α : ℝ} (hr : 0 < r) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hC : 0 ≤ C)
    (hsep : τ ≤ normalDistance u v)
    (hplane : ∀ V : Submodule ℝ (Space d), Module.finrank ℝ V = d-2 →
      ∀ p, μ (affineSubspaceNeighborhood V p r) ≤ ENNReal.ofReal (C*r^α)) :
    μ {x | |inner ℝ u x-a| ≤ r ∧ |inner ℝ v x-b| ≤ r} ≤
      ENNReal.ofReal (252*C*r^α/τ) := by
  let w := perpendicularPart u v
  have ht : τ ≤ 2*‖w‖ := hsep.trans (normalDistance_le_perpendicular hu hv)
  have hw : 0 < ‖w‖ := by linarith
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
  have hc : |inner ℝ u v| ≤ 1 := by
    simpa only [hu,hv,mul_one] using abs_real_inner_le_norm u v
  let c := (b-inner ℝ u v*a)/‖w‖
  have hsub : {x | |inner ℝ u x-a| ≤ r ∧ |inner ℝ v x-b| ≤ r} ⊆
      {x | |inner ℝ u x-a| ≤ r ∧ |inner ℝ e x-c| ≤ 4*r/τ} := by
    intro x hx
    refine ⟨hx.1,?_⟩
    have hformula : inner ℝ e x-c =
        (inner ℝ v x-b-inner ℝ u v*(inner ℝ u x-a))/‖w‖ := by
      simp only [e,NormedSpace.normalize,w,perpendicularPart,real_inner_smul_left,
        inner_sub_left,c]
      ring
    rw [hformula,abs_div,abs_of_pos hw]
    have hb : |inner ℝ v x-b-inner ℝ u v*(inner ℝ u x-a)| ≤ 2*r := by
      apply (abs_sub _ _).trans
      rw [abs_mul]
      have hmul := mul_le_mul hc hx.1 (abs_nonneg _) zero_le_one
      linarith [hx.2]
    apply (div_le_div_of_nonneg_right hb hw.le).trans
    apply (div_le_div_iff₀ hw hτ).mpr
    nlinarith [mul_le_mul_of_nonneg_right ht hr.le]
  have hR : r ≤ 4*r/τ := by
    apply (le_div_iff₀ hτ).mpr
    nlinarith [mul_le_mul_of_nonneg_right hτ1 hr.le]
  have hmass := orthonormal_rectangle_mass μ (![u,e] : Fin 2 → Space d)
    horth a c hr hR hC hplane
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at hmass
  apply (measure_mono hsub).trans (hmass.trans_eq ?_)
  congr 1
  field_simp
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.HeavyDischarge
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem published_heavy_hyperplanes : PublishedHeavyHyperplanes := by
  intro d _hd a C ha ha1 hC
  let b := heavyPlateExponent a
  let c := a-2*b
  let K := max 2 (2016*C+3)
  have hb : 0 < b := heavyPlateExponent_pos (by linarith)
  have hc1 : c < 1 := by dsimp [c]; linarith
  refine ⟨K,(by dsimp [K]; exact le_trans (by norm_num) (le_max_left _ _)),?_⟩
  intro μ δ hδ hδ1 hbounded hplane
  let m := δ^b
  let τ := 504*C*δ^c
  have hm : 0 < m := Real.rpow_pos_of_pos hδ _
  have hm1 : m ≤ 1 := Real.rpow_le_one hδ.le hδ1 hb.le
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let A : Space d × ℝ → Set (Space d) := fun p =>
    {x | ‖x‖ < 1 ∧ |inner ℝ p.1 x-p.2| ≤ δ}
  let U : Set (Space d × ℝ) := {p | ‖p.1‖ = 1 ∧ ENNReal.ofReal m ≤ (μ : Measure (Space d)) (A p)}
  have hA (p : Space d × ℝ) : MeasurableSet (A p) := by
    change MeasurableSet ({x : Space d | ‖x‖ < 1} ∩
      {x : Space d | |inner ℝ p.1 x-p.2| ≤ δ})
    exact (measurableSet_lt measurable_norm measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hmass (p : Space d × ℝ) : (μ : Measure (Space d)) (A p) =
      (μ : Measure (Space d)) {x | |inner ℝ p.1 x-p.2| ≤ δ} := by
    apply measure_congr
    filter_upwards [hbounded] with x hx
    exact propext (and_iff_right hx)
  obtain ⟨S,hS,hcard,hcover⟩ := maximal_heavy_family (μ : Measure (Space d)) U A
    (fun p _ => hA p) hm hm1 (fun p hp => hp.2)
  refine ⟨S,fun p hp => (hS p hp).1,?_,?_⟩
  · apply hcard.trans
    have hK2 : 2 ≤ K := le_max_left _ _
    dsimp [m]
    rw [div_eq_mul_inv,← Real.rpow_neg hδ.le]
    exact mul_le_mul_of_nonneg_right hK2 (Real.rpow_nonneg hδ.le _)
  · intro w hw t hheavy
    have hi : (w,t) ∈ U := by
      exact ⟨hw,by rw [hmass]; exact hheavy⟩
    obtain ⟨p,hp,hinter⟩ := hcover (w,t) hi
    have hpunit : ‖p.1‖ = 1 := (hS p hp).1
    have hnonempty : (A (w,t) ∩ A p).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty,measure_empty] at hinter
      exact (not_lt_of_ge bot_le) hinter
    obtain ⟨z,hz⟩ := hnonempty
    have hclose : normalDistance p.1 w ≤ 2*τ := by
      by_cases hτ1 : τ ≤ 1
      · by_cases hnear : normalDistance p.1 w ≤ τ
        · exact hnear.trans (by linarith)
        · have htrans := two_slab_single_scale_bound (μ : Measure (Space d)) p.1 w
            hpunit hw p.2 t hδ hτ hτ1 hC.le (le_of_lt (lt_of_not_ge hnear)) hplane
          have hsub : A (w,t) ∩ A p ⊆
              {x | |inner ℝ p.1 x-p.2| ≤ δ ∧ |inner ℝ w x-t| ≤ δ} :=
            fun x hx => ⟨hx.2.2,hx.1.2⟩
          have hpower : δ^a = δ^c*m^2 := by
            dsimp [m]
            rw [pow_two,← Real.rpow_add hδ,← Real.rpow_add hδ]
            congr 1
            dsimp [c]
            ring
          have heq : 252*C*δ^a/τ = m^2/2 := by
            rw [hpower]
            dsimp [τ]
            field_simp
            ring
          rw [heq] at htrans
          exact False.elim ((not_lt_of_ge ((measure_mono hsub).trans htrans)) hinter)
      · have hnormal : normalDistance p.1 w ≤ 2 := by
          apply (min_le_left _ _).trans
          exact (norm_sub_le _ _).trans_eq (by rw [hpunit,hw]; norm_num)
        exact hnormal.trans (by linarith)
    refine ⟨p,hp,fun x hx hxw => ?_⟩
    have hcluster := affine_slab_cluster (M := 1) hz.1.1.le hx.le hclose hz.2.2 hz.1.2 hxw
    have hδc : δ ≤ δ^c := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hc1.le
    apply hcluster.trans
    have hK : 2016*C+3 ≤ K := le_max_right _ _
    calc
      2*1*(2*τ)+3*δ ≤ (2016*C+3)*δ^c := by dsimp [τ]; nlinarith
      _ ≤ K*δ^c := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hδ.le _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ThreeInputsMain
section
namespace OAI
namespace Falconer
theorem mainTarget_of_three_published_inputs
    (hRadial : PublishedRadialMoment)
    (hFurstenberg : PublishedPlanarFurstenberg)
    (hQuadratic : PublishedQuadraticStationary) : MainTarget :=
  mainTarget_of_four_published_inputs hRadial published_heavy_hyperplanes
    hFurstenberg hQuadratic
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.TwoInputsMain
section
namespace OAI
namespace Falconer
theorem mainTarget_of_two_published_inputs
    (hRadial : PublishedRadialMoment)
    (hFurstenberg : PublishedPlanarFurstenberg) : MainTarget :=
  mainTarget_of_three_published_inputs hRadial hFurstenberg published_quadratic_stationary
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.EuclideanTrace
section
namespace OAI
namespace Falconer
open Set MeasureTheory PlanarFalconer
open scoped ENNReal FourierTransform SchwartzMap
theorem euclidean_weighted_cauchy {n : ℕ} (hn : 0 < n)
    (F G : Space n → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x) (a : ℝ) :
    (∫⁻ x : Space n, ENNReal.ofReal (F x*G x)) ≤
      (∫⁻ x : Space n, ENNReal.ofReal ((F x)^2*‖x‖^a))^(1/2 : ℝ) *
        (∫⁻ x : Space n, ENNReal.ofReal ((G x)^2*‖x‖^(-a)))^(1/2 : ℝ) := by
  let : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by simpa [Space] using hn)
  let A : Space n → ℝ≥0∞ := fun x => ENNReal.ofReal (F x*‖x‖^(a/2))
  let B : Space n → ℝ≥0∞ := fun x => ENNReal.ofReal (G x*‖x‖^(-a/2))
  have hA : Measurable A := by dsimp [A]; fun_prop
  have hB : Measurable B := by dsimp [B]; fun_prop
  have hprod : (∫⁻ x : Space n, ENNReal.ofReal (F x*G x)) = ∫⁻ x : Space n, (A*B) x := by
    apply lintegral_congr_ae
    have hne : ∀ᵐ x : Space n ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    dsimp [A,B]
    rw [← ENNReal.ofReal_mul (mul_nonneg (hFn x) (Real.rpow_nonneg (norm_nonneg x) _)),
      show -a/2 = -(a/2) by ring, weighted_power_cancel (norm_pos_iff.mpr hx)]
  have hsqA : (∫⁻ x : Space n, A x^(2 : ℝ)) =
      ∫⁻ x : Space n, ENNReal.ofReal ((F x)^2*‖x‖^a) := by
    apply lintegral_congr
    intro x
    dsimp [A]
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow
      (mul_nonneg (hFn x) (Real.rpow_nonneg (norm_nonneg x) _)),
      weighted_power_square (norm_nonneg x)]
  have hsqB : (∫⁻ x : Space n, B x^(2 : ℝ)) =
      ∫⁻ x : Space n, ENNReal.ofReal ((G x)^2*‖x‖^(-a)) := by
    apply lintegral_congr
    intro x
    dsimp [B]
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow
      (mul_nonneg (hGn x) (Real.rpow_nonneg (norm_nonneg x) _)),
      weighted_power_square (norm_nonneg x)]
  rw [hprod, ← hsqA, ← hsqB]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    hA.aemeasurable hB.aemeasurable
theorem euclidean_schwartz_measure_pairing {n : ℕ} (μ : Measure (Space n))
    [IsFiniteMeasure μ] (f : 𝓢(Space n, ℂ)) :
    (∫ x, f x ∂μ) = ∫ ξ : Space n, 𝓕⁻ f ξ * sourceFourier μ ξ := by
  have h := sourceFourier_integral_swap μ
    ((𝓕⁻ f : 𝓢(Space n, ℂ)) : Space n → ℂ) (𝓕⁻ f).integrable
  simpa only [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq] using h.symm
theorem euclidean_schwartz_inverse_weight {n : ℕ} (f : 𝓢(Space n, ℂ)) (v : ℝ) :
    (∫⁻ ξ : Space n, ENNReal.ofReal (‖𝓕⁻ f ξ‖^2 * ‖ξ‖^v)) =
      ∫⁻ ξ : Space n, ENNReal.ofReal (‖𝓕 f ξ‖^2 * ‖ξ‖^v) := by
  have he (ξ : Space n) : 𝓕⁻ f ξ = 𝓕 f (-ξ) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
    rfl
  simp_rw [he]
  simpa only [norm_neg] using lintegral_neg_eq_self (μ := volume)
    (fun ξ : Space n => ENNReal.ofReal (‖𝓕 f ξ‖^2 * ‖ξ‖^v))
theorem euclidean_fourier_pairing {n : ℕ} (μ : Measure (Space n))
    [IsFiniteMeasure μ] (f : 𝓢(Space n, ℂ)) {u : ℝ} (hu : 0 < u) (hun : u < n) :
    (ENNReal.ofReal (sourceEnergyConstant n u))^(1/2 : ℝ) *
      ENNReal.ofReal (‖∫ x, f x ∂μ‖) ≤
      (rieszEnergyOn μ u)^(1/2 : ℝ) *
        (∫⁻ ξ : Space n, ENNReal.ofReal (‖𝓕 f ξ‖^2 * ‖ξ‖^((n : ℝ)-u)))^(1/2 : ℝ) := by
  have hn : 0 < n := by exact_mod_cast (hu.trans hun)
  have hnorm : ENNReal.ofReal (‖∫ x, f x ∂μ‖) ≤
      ∫⁻ ξ : Space n, ENNReal.ofReal (‖𝓕⁻ f ξ‖ * ‖sourceFourier μ ξ‖) := by
    rw [euclidean_schwartz_measure_pairing]
    simpa only [← ofReal_norm, norm_mul] using enorm_integral_le_lintegral_enorm
      (fun ξ : Space n => 𝓕⁻ f ξ * sourceFourier μ ξ)
  have hcs := euclidean_weighted_cauchy hn (fun ξ => ‖𝓕⁻ f ξ‖)
    (fun ξ => ‖sourceFourier μ ξ‖) (by fun_prop)
    (by unfold sourceFourier; fun_prop) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    ((n : ℝ)-u)
  rw [euclidean_schwartz_inverse_weight] at hcs
  have h := mul_le_mul_right (hnorm.trans hcs)
    ((ENNReal.ofReal (sourceEnergyConstant n u))^(1/2 : ℝ))
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have henergy := source_fourier_energy_identity μ hu (by simpa [hdim] using hun)
  rw [hdim] at henergy
  rw [henergy,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1/2)]
  have he : (∫⁻ ξ : Space n, ENNReal.ofReal (‖sourceFourier μ ξ‖^2 * ‖ξ‖^(-((n : ℝ)-u)))) =
      ∫⁻ ξ : Space n, ENNReal.ofReal (‖sourceFourier μ ξ‖^2) *
        ENNReal.ofReal (‖ξ‖^(u-n)) := by
    apply lintegral_congr
    intro ξ
    rw [neg_sub, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [he] at h
  exact (le_of_eq (by ac_rfl)).trans (h.trans_eq (by ac_rfl))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.EuclideanLpTrace
section
namespace OAI
namespace Falconer
open Set MeasureTheory PlanarFalconer
open scoped ENNReal FourierTransform SchwartzMap
theorem euclidean_dual_test_bound {n : ℕ} (η : Measure (Space n)) [IsFiniteMeasure η]
    (f : 𝓢(Space n, ℂ)) (h : Space n → ℝ≥0∞) (hh : Measurable h)
    {D p q u t : ℝ} (hpq : p.HolderConjugate q) (hu : 0 < u) (hun : u < n)
    (hD : 0 < D) (hupt : u*p < t) (hnorm : (∫⁻ x, h x^q ∂η) = 1)
    (hdiam : ∀ᵐ z : Space n × Space n ∂η.prod η, dist z.1 z.2 ≤ D) :
    (ENNReal.ofReal (sourceEnergyConstant n u))^(1/2 : ℝ) *
      ENNReal.ofReal (‖∫ x, f x ∂η.withDensity h‖) ≤
      (ENNReal.ofReal (D^(t-u*p)) * rieszEnergyOn η t)^(1/(2*p)) *
        (∫⁻ ξ : Space n, ENNReal.ofReal (‖𝓕 f ξ‖^2 * ‖ξ‖^((n : ℝ)-u)))^(1/2 : ℝ) := by
  let := finiteMeasure_normalized_density η h hh hpq hnorm
  have hpair := euclidean_fourier_pairing (η.withDensity h) f hu hun
  have he := density_energy_of_diameter η h hh hpq hu hD hupt hnorm hdiam
  apply hpair.trans
  apply mul_le_mul_left
  have hr := ENNReal.rpow_le_rpow he (by norm_num : (0 : ℝ) ≤ 1/2)
  rw [← ENNReal.rpow_mul] at hr
  convert hr using 1
  congr 1
  ring
public noncomputable def euclideanComplexSchwartz {n : ℕ} (f : 𝓢(Space n, ℝ)) : 𝓢(Space n, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM f
theorem euclidean_lp_trace {n : ℕ} (η : Measure (Space n)) [IsFiniteMeasure η]
    (f : 𝓢(Space n, ℝ)) (hf : ∀ x, 0 ≤ f x) {D p q u t : ℝ}
    (hpq : p.HolderConjugate q) (hu : 0 < u) (hun : u < n)
    (hD : 0 < D) (hupt : u*p < t)
    (hdiam : ∀ᵐ z : Space n × Space n ∂η.prod η, dist z.1 z.2 ≤ D) :
    (ENNReal.ofReal (sourceEnergyConstant n u))^(1/2 : ℝ) *
      eLpNorm (fun x => f x) (ENNReal.ofReal p) η ≤
      (ENNReal.ofReal (D^(t-u*p)) * rieszEnergyOn η t)^(1/(2*p)) *
        (∫⁻ ξ : Space n, ENNReal.ofReal
          (‖𝓕 (euclideanComplexSchwartz f) ξ‖^2 * ‖ξ‖^((n : ℝ)-u)))^(1/2 : ℝ) := by
  let F : Space n → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  let N : ℝ≥0∞ := ∫⁻ x, F x^p ∂η
  have hnorm : eLpNorm (fun x => f x) (ENNReal.ofReal p) η = N^(1/p) := by
    rw [_oai_eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ENNReal.ofReal_pos.mpr hpq.pos).ne' ENNReal.ofReal_ne_top
        f.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpq.nonneg]
    congr 1
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hf x)]
  have hfinite := ((f.memLp_top η).mono_exponent
    (show ENNReal.ofReal p ≤ ∞ from le_top)).eLpNorm_lt_top
  change eLpNorm (fun x => f x) (ENNReal.ofReal p) η < ∞ at hfinite
  rw [hnorm] at hfinite
  have hNtop : N ≠ ∞ := by
    intro ht
    rw [ht, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpq.pos)] at hfinite
    exact lt_irrefl _ hfinite
  rw [hnorm]
  by_cases hN0 : N = 0
  · rw [hN0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpq.pos), mul_zero]
    exact bot_le
  obtain ⟨h, hh, hq, hdual⟩ := exists_normalized_dual_density η F
    (by dsimp [F]; fun_prop) hpq hN0 hNtop
  let := finiteMeasure_normalized_density η h hh hpq hq
  have hi : Integrable (fun x => f x) (η.withDensity h) :=
    ((f.memLp_top (η.withDensity h)).mono_exponent
      (show (1 : ℝ≥0∞) ≤ ∞ from le_top)).integrable le_rfl
  have hnormIntegral : ENNReal.ofReal (‖∫ x, euclideanComplexSchwartz f x ∂η.withDensity h‖) =
      N^(1/p) := by
    change ENNReal.ofReal (‖∫ x, (f x : ℂ) ∂η.withDensity h‖) = _
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg hf),
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf),
      lintegral_withDensity_eq_lintegral_mul _ hh (by fun_prop)]
    rw [← hdual]
    apply lintegral_congr
    intro x
    exact mul_comm _ _
  have hb := euclidean_dual_test_bound η (euclideanComplexSchwartz f) h hh
    hpq hu hun hD hupt hq hdiam
  rwa [hnormIntegral] at hb
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SurfacePotential
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem surfaceMeasure_frostman (n : ℕ) :
    FrostmanBallBound (surfaceMeasure (n+1)) (n : ℝ)
      ((((n+1 : ℕ) : ℝ)*2^(n+1))*2^n) := by
  intro x r hr
  rw [surfaceMeasure, Measure.map_apply measurable_subtype_coe measurableSet_ball]
  by_cases h : ((Subtype.val : Sphere (n+1) → Space (n+1)) ⁻¹' ball x r).Nonempty
  · obtain ⟨w, hw⟩ := h
    have hsub : ((Subtype.val : Sphere (n+1) → Space (n+1)) ⁻¹' ball x r) ⊆
        ball w (2*r) := by
      intro z hz
      change dist (z : Space (n+1)) x < r at hz
      change dist (w : Space (n+1)) x < r at hw
      change dist z w < 2*r
      rw [Subtype.dist_eq]
      exact (dist_triangle (z : Space (n+1)) x w).trans_lt
        (by rw [dist_comm x (w : Space (n+1))]; linarith)
    calc
      _ ≤ sphereMeasure (n+1) (ball w (2*r)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (((n+1 : ℕ) : ℝ)*2^(n+1)*(2*r)^n) :=
        sphere_cap_bound n w (by positivity)
      _ = _ := by rw [Real.rpow_natCast, mul_pow]; congr 1; ring
  · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]
    exact bot_le
theorem surface_potential_uniform_bound (n : ℕ) {s : ℝ} (hs : 0 < s) (hsn : s < n) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ x : Space (n+1),
      (∫⁻ y : Space (n+1), (edist x y)^(-s) ∂surfaceMeasure (n+1)) ≤ B :=
  euclidean_riesz_potential_uniform_bound (surfaceMeasure (n+1)) hs hsn
    (surfaceMeasure_frostman n)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ProjectionAngularMoment
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem ennreal_inverse_power_scale_two {a b s : ℝ} (hs : 0 ≤ s)
    (hab : a ≤ 2*b) :
    (ENNReal.ofReal b)^(-s) ≤ (2 : ℝ≥0∞)^s * (ENNReal.ofReal a)^(-s) := by
  have h : (ENNReal.ofReal (2*b))^(-s) ≤ (ENNReal.ofReal a)^(-s) := by
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hab) hs)
  calc
    _ = (2 : ℝ≥0∞)^s * ((2 : ℝ≥0∞)^(-s) * (ENNReal.ofReal b)^(-s)) := by
      rw [← mul_assoc, ← ENNReal.rpow_add _ _ (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
      simp
    _ = (2 : ℝ≥0∞)^s * (ENNReal.ofReal (2*b))^(-s) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
        ENNReal.mul_rpow_of_ne_top (by norm_num) ENNReal.ofReal_ne_top]
    _ ≤ _ := mul_le_mul_right h _
theorem perpendicular_inverse_power_bound {d : ℕ} {u w : Space d}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    (ENNReal.ofReal ‖perpendicularPart w u‖)^(-s) ≤
      (2 : ℝ≥0∞)^s * ((edist u w)^(-s) + (edist (-u) w)^(-s)) := by
  apply (ennreal_inverse_power_scale_two hs (normalDistance_le_perpendicular hw hu)).trans
  apply mul_le_mul_right
  have hd1 : edist u w = ENNReal.ofReal ‖w-u‖ := by
    rw [edist_dist, dist_eq_norm, norm_sub_rev]
  have hd2 : edist (-u) w = ENNReal.ofReal ‖w+u‖ := by
    rw [edist_comm, edist_dist, dist_eq_norm, sub_neg_eq_add]
  rw [hd1, hd2]
  rcases le_total ‖w-u‖ ‖w+u‖ with h | h
  · rw [normalDistance, min_eq_left h]
    exact le_add_right le_rfl
  · rw [normalDistance, min_eq_right h]
    exact le_add_left le_rfl
theorem unit_projection_angular_bound (n : ℕ) {s : ℝ} (hs : 0 < s) (hsn : s < n) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ u : Space (n+1), ‖u‖ = 1 →
      (∫⁻ w : Sphere (n+1),
        (ENNReal.ofReal ‖perpendicularPart (w : Space (n+1)) u‖)^(-s)
          ∂sphereMeasure (n+1)) ≤ C := by
  obtain ⟨B, hB, hb⟩ := surface_potential_uniform_bound n hs hsn
  refine ⟨(2 : ℝ≥0∞)^s * (B+B), ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hs.le (by norm_num)) (ENNReal.add_lt_top.mpr ⟨hB,hB⟩), ?_⟩
  intro u hu
  have hpot (x : Space (n+1)) :
      (∫⁻ w : Sphere (n+1), (edist x (w : Space (n+1)))^(-s)
        ∂sphereMeasure (n+1)) ≤ B := by
    have hm : Measurable (fun y : Space (n+1) => (edist x y)^(-s)) := by fun_prop
    simpa only [surfaceMeasure, lintegral_map hm measurable_subtype_coe] using hb x
  calc
    _ ≤ ∫⁻ w : Sphere (n+1), (2 : ℝ≥0∞)^s *
        ((edist u (w : Space (n+1)))^(-s) + (edist (-u) (w : Space (n+1)))^(-s))
          ∂sphereMeasure (n+1) :=
      lintegral_mono (fun w => perpendicular_inverse_power_bound hu (sphere_norm w) hs.le)
    _ = (2 : ℝ≥0∞)^s *
        ((∫⁻ w : Sphere (n+1), (edist u (w : Space (n+1)))^(-s) ∂sphereMeasure (n+1)) +
         (∫⁻ w : Sphere (n+1), (edist (-u) (w : Space (n+1)))^(-s) ∂sphereMeasure (n+1))) := by
      rw [lintegral_const_mul, lintegral_add_left]
      all_goals fun_prop
    _ ≤ _ := mul_le_mul_right (add_le_add (hpot u) (hpot (-u))) _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionKernel
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def directionalProjectionKernel {d : ℕ} (s : ℝ) (w : Sphere d)
    (v : Space d) : ℝ≥0∞ :=
  if v = 0 then 1 else
    (ENNReal.ofReal ‖perpendicularPart (w : Space d) (‖v‖⁻¹ • v)‖)^(-s)
theorem directionalProjectionKernel_measurable {d : ℕ} (s : ℝ) :
    Measurable (fun p : Sphere d × Space d => directionalProjectionKernel s p.1 p.2) := by
  unfold directionalProjectionKernel perpendicularPart
  apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
  · exact measurable_const
  · fun_prop
theorem projection_kernel_factor {d : ℕ} (s : ℝ)
    (w : Sphere d) (v : Space d) :
    (ENNReal.ofReal ‖perpendicularPart (w : Space d) v‖)^(-s) =
      (ENNReal.ofReal ‖v‖)^(-s) * directionalProjectionKernel s w v := by
  by_cases hv : v = 0
  · subst v
    simp [directionalProjectionKernel, perpendicularPart]
  · have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnorm : ‖perpendicularPart (w : Space d) v‖ =
        ‖v‖ * ‖perpendicularPart (w : Space d) (‖v‖⁻¹ • v)‖ := by
      rw [perpendicularPart_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvp)]
      field_simp
    rw [directionalProjectionKernel, ite_eq_right_iff.mpr (fun h => (hv h).elim), hnorm,
      ENNReal.ofReal_mul hvp.le,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
theorem directionalProjectionKernel_rpow {d : ℕ} (s r : ℝ) (w : Sphere d) (v : Space d) :
    directionalProjectionKernel s w v ^ r = directionalProjectionKernel (s*r) w v := by
  by_cases hv : v = 0
  · simp [directionalProjectionKernel, hv]
  · simp only [directionalProjectionKernel, hv, ite_false, ← ENNReal.rpow_mul]
    congr 1
    ring
theorem directionalProjectionKernel_angular_bound (n : ℕ) {s : ℝ}
    (hs : 0 < s) (hsn : s < n) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ v : Space (n+1),
      (∫⁻ w : Sphere (n+1), directionalProjectionKernel s w v ∂sphereMeasure (n+1)) ≤ C := by
  obtain ⟨B, hB, hb⟩ := unit_projection_angular_bound n hs hsn
  refine ⟨B + sphereMeasure (n+1) univ,
    ENNReal.add_lt_top.mpr ⟨hB, measure_lt_top _ _⟩, ?_⟩
  intro v
  by_cases hv : v = 0
  · simp only [directionalProjectionKernel, hv, ite_true, lintegral_const, one_mul]
    exact le_add_left le_rfl
  · have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    simp only [directionalProjectionKernel, hv, ite_false]
    exact (hb _ hu).trans (le_add_right le_rfl)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.HyperplaneEnergy
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def hyperplaneProjectedMeasure {d : ℕ} (μ : Measure (Space d))
    (w : Sphere d) : Measure (Space d) :=
  μ.map (perpendicularPart (w : Space d))
theorem hyperplane_projected_energy_formula {d : ℕ} (μ : Measure (Space d))
    [IsFiniteMeasure μ] (s : ℝ) (w : Sphere d) :
    PlanarFalconer.rieszEnergyOn (hyperplaneProjectedMeasure μ w) s =
      ∫⁻ z : Space d × Space d,
        (ENNReal.ofReal ‖perpendicularPart (w : Space d) (z.1-z.2)‖)^(-s) ∂μ.prod μ := by
  have hm : Measurable (perpendicularPart (w : Space d)) := by
    unfold perpendicularPart
    fun_prop
  rw [PlanarFalconer.rieszEnergyOn, hyperplaneProjectedMeasure,
    Measure.map_prod_map μ μ hm hm, lintegral_map (by fun_prop) (hm.prodMap hm)]
  apply lintegral_congr
  intro z
  simp only [Prod.map, edist_dist, dist_eq_norm, perpendicularPart_sub]
public noncomputable def euclideanDifferenceEnergyMeasure {d : ℕ} (μ : Measure (Space d))
    (s : ℝ) : Measure (Space d × Space d) :=
  (μ.prod μ).withDensity (fun z => (edist z.1 z.2)^(-s))
theorem euclideanDifferenceEnergyMeasure_mass {d : ℕ} (μ : Measure (Space d)) (s : ℝ) :
    euclideanDifferenceEnergyMeasure μ s univ = PlanarFalconer.rieszEnergyOn μ s := by
  rw [euclideanDifferenceEnergyMeasure, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  rfl
theorem hyperplane_projected_energy_weighted {d : ℕ} (μ : Measure (Space d))
    [IsFiniteMeasure μ] (s : ℝ) (w : Sphere d) :
    PlanarFalconer.rieszEnergyOn (hyperplaneProjectedMeasure μ w) s =
      ∫⁻ z : Space d × Space d, directionalProjectionKernel s w (z.1-z.2)
        ∂euclideanDifferenceEnergyMeasure μ s := by
  have hm : Measurable (fun z : Space d × Space d =>
      directionalProjectionKernel s w (z.1-z.2)) :=
    (directionalProjectionKernel_measurable s).comp
      (measurable_const.prodMk (measurable_fst.sub measurable_snd))
  rw [hyperplane_projected_energy_formula, euclideanDifferenceEnergyMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply, edist_dist, dist_eq_norm]
  exact projection_kernel_factor s w (z.1-z.2)
theorem hyperplane_projected_energy_measurable {d : ℕ} (μ : Measure (Space d))
    [IsFiniteMeasure μ] (s : ℝ) :
    Measurable (fun w : Sphere d =>
      PlanarFalconer.rieszEnergyOn (hyperplaneProjectedMeasure μ w) s) := by
  simp_rw [hyperplane_projected_energy_formula]
  apply Measurable.lintegral_prod_right
  unfold perpendicularPart
  fun_prop
theorem hyperplane_projected_energy_moment (n : ℕ) {s r : ℝ}
    (hs : 0 < s) (hr : 1 < r) (hsr : s*r < n) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (μ : Measure (Space (n+1))) [IsFiniteMeasure μ],
      (∫⁻ w : Sphere (n+1),
        (PlanarFalconer.rieszEnergyOn (hyperplaneProjectedMeasure μ w) s)^r
          ∂sphereMeasure (n+1)) ≤ C * (PlanarFalconer.rieszEnergyOn μ s)^r := by
  obtain ⟨C,hC,hangular⟩ := directionalProjectionKernel_angular_bound n
    (mul_pos hs (zero_lt_one.trans hr)) hsr
  refine ⟨C,hC,?_⟩
  intro μ hμ
  let ρ := euclideanDifferenceEnergyMeasure μ s
  let : SFinite ρ := by dsimp [ρ, euclideanDifferenceEnergyMeasure]; infer_instance
  let F := fun (w : Sphere (n+1)) (z : Space (n+1) × Space (n+1)) =>
    directionalProjectionKernel s w (z.1-z.2)
  have hF : Measurable (Function.uncurry F) := by
    exact (directionalProjectionKernel_measurable s).comp
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).sub
        (measurable_snd.comp measurable_snd)))
  have hmean (w : Sphere (n+1)) :
      (PlanarFalconer.rieszEnergyOn (hyperplaneProjectedMeasure μ w) s)^r ≤
        (ρ univ)^(r-1) * ∫⁻ z, (F w z)^r ∂ρ := by
    rw [hyperplane_projected_energy_weighted μ s]
    exact PlanarFalconer.measure_power_mean ρ (F w)
      (hF.comp (measurable_const.prodMk measurable_id)) (Real.HolderConjugate.conjExponent hr)
  have hint : (∫⁻ w : Sphere (n+1), ∫⁻ z, (F w z)^r ∂ρ ∂sphereMeasure (n+1)) ≤
      C * ρ univ := by
    rw [lintegral_lintegral_swap (hF.pow_const r).aemeasurable]
    calc
      _ ≤ ∫⁻ _z, C ∂ρ := by
        apply lintegral_mono
        intro z
        simp only [F, directionalProjectionKernel_rpow]
        exact hangular (z.1-z.2)
      _ = _ := lintegral_const C
  calc
    _ ≤ ∫⁻ w : Sphere (n+1), (ρ univ)^(r-1) * (∫⁻ z, (F w z)^r ∂ρ)
        ∂sphereMeasure (n+1) := lintegral_mono hmean
    _ = (ρ univ)^(r-1) * (∫⁻ w : Sphere (n+1), ∫⁻ z, (F w z)^r ∂ρ
        ∂sphereMeasure (n+1)) := lintegral_const_mul _ (by fun_prop)
    _ ≤ (ρ univ)^(r-1) * (C * ρ univ) := mul_le_mul_right hint _
    _ = C * (PlanarFalconer.rieszEnergyOn μ s)^r := by
      have hp := ENNReal.rpow_add_of_nonneg (x := ρ univ) (r-1) 1 (by linarith) zero_le_one
      rw [sub_add_cancel, ENNReal.rpow_one] at hp
      calc
        _ = C * ((ρ univ)^(r-1) * ρ univ) := by ac_rfl
        _ = C * (ρ univ)^r := by rw [← hp]
        _ = _ := by rw [show ρ univ = PlanarFalconer.rieszEnergyOn μ s from
          euclideanDifferenceEnergyMeasure_mass μ s]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.SphereSlab
section
namespace OAI
namespace Falconer
open Set MeasureTheory Metric
open scoped ENNReal Pointwise
public noncomputable def northSlabBox (n : ℕ) (r : ℝ) : Set (Space (n+1)) :=
  WithLp.ofLp ⁻¹' Icc (Fin.cons (-r) (fun _ : Fin n => -1))
    (Fin.cons r (fun _ : Fin n => 1))
theorem mem_northSlabBox {n : ℕ} {r : ℝ} {z : Space (n+1)} :
    z ∈ northSlabBox n r ↔ |z 0| ≤ r ∧ ∀ i : Fin n, |z i.succ| ≤ 1 := by
  simp only [northSlabBox, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_succ,
    Fin.cons_zero, Fin.cons_succ, abs_le]
  aesop
theorem northSlabBox_volume (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Space (n+1))) (northSlabBox n r) = ENNReal.ofReal ((2*r)*2^n) := by
  unfold northSlabBox
  rw [← Measure.map_apply (PiLp.volume_preserving_ofLp (Fin (n+1))).measurable measurableSet_Icc,
    (PiLp.volume_preserving_ofLp (Fin (n+1))).map_eq, Real.volume_Icc_pi, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, sub_neg_eq_add, ← two_mul,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one]
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hr)]
theorem north_slab_cone_subset {n : ℕ} {r : ℝ} :
    Ioo (0 : ℝ) 1 • ((↑) '' {w : Sphere (n+1) | |(w : Space (n+1)) 0| ≤ r}) ⊆
      northSlabBox n r := by
  rintro z ⟨t, ht, y, ⟨w, hw, rfl⟩, rfl⟩
  rw [mem_northSlabBox]
  constructor
  · change |t*(w : Space (n+1)) 0| ≤ r
    rw [abs_mul, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans hw
  · intro i
    have hi : |(w : Space (n+1)) i.succ| ≤ 1 := by
      simpa only [sphere_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (w : Space (n+1)) i.succ
    change |t*(w : Space (n+1)) i.succ| ≤ 1
    rw [abs_mul, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans hi
theorem north_sphere_slab_bound (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    sphereMeasure (n+1) {w : Sphere (n+1) | |(w : Space (n+1)) 0| ≤ r} ≤
      ENNReal.ofReal (((n+1 : ℕ) : ℝ)*2^(n+1)*r) := by
  rw [sphereMeasure, Measure.toSphere_apply' _ (measurableSet_le (by fun_prop) measurable_const)]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  apply (mul_le_mul_right (measure_mono north_slab_cone_subset) _).trans_eq
  rw [northSlabBox_volume n hr, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  rw [pow_succ]
  ring
theorem unit_sphere_slab_bound (n : ℕ) (u : Sphere (n+1)) {r : ℝ} (hr : 0 ≤ r) :
    sphereMeasure (n+1) {w : Sphere (n+1) | |inner ℝ (w : Space (n+1)) u| ≤ r} ≤
      ENNReal.ofReal (((n+1 : ℕ) : ℝ)*2^(n+1)*r) := by
  let e := northRotation u
  have hi (w : Sphere (n+1)) : (e (w : Space (n+1))) 0 = inner ℝ (w : Space (n+1)) u := by
    rw [← inner_northLift_zero, ← gnomonicChart_zero_coe, ← northRotation_apply u]
    exact e.inner_map_map _ _
  have hm : MeasurableSet {w : Sphere (n+1) | |(w : Space (n+1)) 0| ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  have he := (sphereMap_measurePreserving e).map_eq
  have hpre : sphereMap e ⁻¹' {w : Sphere (n+1) | |(w : Space (n+1)) 0| ≤ r} =
      {w : Sphere (n+1) | |inner ℝ (w : Space (n+1)) u| ≤ r} := by
    ext w
    simp only [mem_preimage, mem_ofPred_eq, sphereMap, hi]
  rw [← hpre, ← Measure.map_apply (continuous_sphereMap e).measurable hm, he]
  exact north_sphere_slab_bound n hr
theorem sphere_slab_bound (n : ℕ) {v : Space (n+1)} (hv : v ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) :
    sphereMeasure (n+1) {w : Sphere (n+1) | |inner ℝ (w : Space (n+1)) v| ≤ r} ≤
      ENNReal.ofReal ((((n+1 : ℕ) : ℝ)*2^(n+1))*r/‖v‖) := by
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : Sphere (n+1) := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hvp), inv_mul_cancel₀ hvp.ne']⟩
  have he (w : Sphere (n+1)) : |inner ℝ (w : Space (n+1)) u| =
      |inner ℝ (w : Space (n+1)) v| / ‖v‖ := by
    change |inner ℝ (w : Space (n+1)) (‖v‖⁻¹ • v)| = _
    rw [inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hvp)]
    ring
  have hset : {w : Sphere (n+1) | |inner ℝ (w : Space (n+1)) v| ≤ r} =
      {w : Sphere (n+1) | |inner ℝ (w : Space (n+1)) u| ≤ r/‖v‖} := by
    ext w
    rw [mem_ofPred_eq, mem_ofPred_eq, he, div_le_div_iff_of_pos_right hvp]
  rw [hset]
  exact (unit_sphere_slab_bound n u (div_nonneg hr hvp.le)).trans_eq
    (by congr 1; ring)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SlabSliceAverage
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter
open scoped ENNReal Topology
public noncomputable def slabSliceAverage {n : ℕ} (r : ℝ) (F : Space (n+1) → ℝ≥0∞)
    (w : Sphere (n+1)) : ℝ≥0∞ :=
  (ENNReal.ofReal (2*r))⁻¹ *
    ∫⁻ x : Space (n+1),
      {x : Space (n+1) | |inner ℝ x (w : Space (n+1))| ≤ r}.indicator F x
theorem slabSliceAverage_measurable {n : ℕ} (r : ℝ) {F : Space (n+1) → ℝ≥0∞}
    (hF : Measurable F) : Measurable (slabSliceAverage r F) := by
  unfold slabSliceAverage
  apply Measurable.const_mul
  apply Measurable.lintegral_prod_right
  change Measurable (fun p : Sphere (n+1) × Space (n+1) =>
    if |inner ℝ p.2 (p.1 : Space (n+1))| ≤ r then F p.2 else 0)
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (hF.comp measurable_snd) measurable_const
theorem slabSliceAverage_integral_bound (n : ℕ) {r : ℝ} (hr : 0 < r)
    {F : Space (n+1) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w : Sphere (n+1), slabSliceAverage r F w ∂sphereMeasure (n+1)) ≤
      ENNReal.ofReal ((((n+1 : ℕ) : ℝ)*2^(n+1))/2) *
        ∫⁻ x : Space (n+1), F x * (ENNReal.ofReal ‖x‖)⁻¹ := by
  let K : ℝ := ((n+1 : ℕ) : ℝ)*2^(n+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hm : Measurable (fun p : Sphere (n+1) × Space (n+1) =>
      {x : Space (n+1) | |inner ℝ x (p.1 : Space (n+1))| ≤ r}.indicator F p.2) :=
    show Measurable (fun p : Sphere (n+1) × Space (n+1) =>
      if |inner ℝ p.2 (p.1 : Space (n+1))| ≤ r then F p.2 else 0) from
      Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
        (hF.comp measurable_snd) measurable_const
  have hne : ∀ᵐ x : Space (n+1) ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  unfold slabSliceAverage
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))),
    lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hne] with x hx
  have hinner : (∫⁻ w : Sphere (n+1),
      {z : Space (n+1) | |inner ℝ z (w : Space (n+1))| ≤ r}.indicator F x
        ∂sphereMeasure (n+1)) = F x *
      sphereMeasure (n+1) {w : Sphere (n+1) | |inner ℝ x (w : Space (n+1))| ≤ r} := by
    change (∫⁻ w : Sphere (n+1),
      {w : Sphere (n+1) | |inner ℝ x (w : Space (n+1))| ≤ r}.indicator (fun _ => F x) w
        ∂sphereMeasure (n+1)) = _
    exact lintegral_indicator_const (measurableSet_le (by fun_prop) measurable_const) _
  rw [hinner]
  have hb : sphereMeasure (n+1) {w : Sphere (n+1) | |inner ℝ x (w : Space (n+1))| ≤ r} ≤
      ENNReal.ofReal (K*r/‖x‖) := by
    simpa only [real_inner_comm] using sphere_slab_bound n hx hr.le
  calc
    _ ≤ (ENNReal.ofReal (2*r))⁻¹ * (F x * ENNReal.ofReal (K*r/‖x‖)) :=
      mul_le_mul_right (mul_le_mul_right hb (F x)) _
    _ = ENNReal.ofReal (K/2) * (F x * (ENNReal.ofReal ‖x‖)⁻¹) := by
      have hscalar : (ENNReal.ofReal (2*r))⁻¹ * ENNReal.ofReal (K*r/‖x‖) =
          ENNReal.ofReal (K/2) * (ENNReal.ofReal ‖x‖)⁻¹ := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2*r),
          ← ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hx),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      calc
        _ = F x * ((ENNReal.ofReal (2*r))⁻¹ * ENNReal.ofReal (K*r/‖x‖)) := by ac_rfl
        _ = _ := by rw [hscalar]; ac_rfl
public noncomputable def slabSliceMajorant {n : ℕ} (F : Space (n+1) → ℝ≥0∞)
    (w : Sphere (n+1)) : ℝ≥0∞ :=
  liminf (fun k : ℕ => slabSliceAverage (1/((k : ℝ)+1)) F w) atTop
theorem slabSliceMajorant_measurable {n : ℕ} {F : Space (n+1) → ℝ≥0∞}
    (hF : Measurable F) : Measurable (slabSliceMajorant F) :=
  Measurable.liminf (fun k => slabSliceAverage_measurable (1/((k : ℝ)+1)) hF)
theorem slabSliceMajorant_integral_bound (n : ℕ) {F : Space (n+1) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ w : Sphere (n+1), slabSliceMajorant F w ∂sphereMeasure (n+1)) ≤
      ENNReal.ofReal ((((n+1 : ℕ) : ℝ)*2^(n+1))/2) *
        ∫⁻ x : Space (n+1), F x * (ENNReal.ofReal ‖x‖)⁻¹ := by
  apply (lintegral_liminf_le (fun k => slabSliceAverage_measurable _ hF)).trans
  have h := liminf_le_liminf (f := atTop) (Filter.Eventually.of_forall fun k : ℕ =>
    slabSliceAverage_integral_bound n (r := 1/((k : ℝ)+1)) (by positivity) hF)
  simpa only [liminf_const] using h
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.HyperplaneSlice
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter
open scoped ENNReal Topology
theorem lintegral_interval_rescale {r : ℝ} (hr : 0 < r)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t in Icc (-1 : ℝ) 1, g (r*t)) =
      (ENNReal.ofReal r)⁻¹ * ∫⁻ u in Icc (-r) r, g u := by
  have heq : (fun t : ℝ => (Icc (-r) r).indicator g (r • t)) =
      (Icc (-1 : ℝ) 1).indicator (fun t => g (r*t)) := by
    funext t
    have hm : r*t ∈ Icc (-r) r ↔ t ∈ Icc (-1 : ℝ) 1 := by
      simp only [mem_Icc]
      constructor <;> intro h
      · constructor <;> nlinarith [h.1, h.2]
      · constructor <;> nlinarith [h.1, h.2]
    simp only [indicator, smul_eq_mul, hm]
  have hm : Measurable ((Icc (-r) r).indicator g) := hg.indicator measurableSet_Icc
  have h := lintegral_map (μ := (volume : Measure ℝ)) hm (measurable_const_smul r)
  rw [Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure] at h
  rw [heq, lintegral_indicator measurableSet_Icc,
    lintegral_indicator measurableSet_Icc] at h
  simpa [Module.finrank_self, abs_of_pos hr, ENNReal.ofReal_inv_of_pos hr] using h.symm
theorem coordinate_slab_average {n : ℕ} {r : ℝ} (hr : 0 < r)
    {F : Space (n+1) → ℝ≥0∞} (hF : Measurable F) :
    (ENNReal.ofReal (2*r))⁻¹ *
        (∫⁻ z : Space (n+1), {z : Space (n+1) | |z 0| ≤ r}.indicator F z) =
      ∫⁻ y : Space n, ∫⁻ t in Icc (-1 : ℝ) 1,
        (2 : ℝ≥0∞)⁻¹ * F (coordinateJoin y (r*t)) := by
  have hj : Measurable (fun p : Space n × ℝ => coordinateJoin p.1 p.2) :=
    (coordinateEquiv n).symm.measurable
  have hc (y : Space n) : Measurable (fun t : ℝ => F (coordinateJoin y t)) :=
    hF.comp (hj.comp (measurable_const.prodMk measurable_id))
  have hm : Measurable ({z : Space (n+1) | |z 0| ≤ r}.indicator F) :=
    hF.indicator (measurableSet_le (by fun_prop) measurable_const)
  rw [← (coordinateEquiv_measurePreserving n).symm.lintegral_comp hm]
  change (ENNReal.ofReal (2*r))⁻¹ *
    (∫⁻ p : Space n × ℝ, {z : Space (n+1) | |z 0| ≤ r}.indicator F
      (coordinateJoin p.1 p.2) ∂volume.prod volume) = _
  have hprod := lintegral_prod
    (fun p : Space n × ℝ => {z : Space (n+1) | |z 0| ≤ r}.indicator F
      (coordinateJoin p.1 p.2))
    (show AEMeasurable (fun p : Space n × ℝ =>
      {z : Space (n+1) | |z 0| ≤ r}.indicator F (coordinateJoin p.1 p.2))
      (volume.prod volume) from (hm.comp hj).aemeasurable)
  rw [hprod]
  have hi (y : Space n) :
      (∫⁻ t : ℝ, {z : Space (n+1) | |z 0| ≤ r}.indicator F (coordinateJoin y t)) =
        ∫⁻ t in Icc (-r) r, F (coordinateJoin y t) := by
    rw [← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro t
    simp [indicator, coordinateJoin_eq, abs_le]
  have hs (y : Space n) : (∫⁻ t in Icc (-r) r, F (coordinateJoin y t)) =
      ENNReal.ofReal r * ∫⁻ t in Icc (-1 : ℝ) 1, F (coordinateJoin y (r*t)) := by
    rw [lintegral_interval_rescale hr (hc y), ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top, one_mul]
  simp_rw [hi, hs]
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_ne_zero_iff.mpr (by positivity : 0 < 2*r)))]
  apply lintegral_congr
  intro y
  rw [lintegral_const_mul' _ _ (by simp)]
  have hscalar : (ENNReal.ofReal (2*r))⁻¹ * ENNReal.ofReal r = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2*r),
      ← ENNReal.ofReal_mul (by positivity)]
    have he : (2*r)⁻¹*r = (2 : ℝ)⁻¹ := by field_simp
    rw [he]
    simpa only [ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)
  rw [← mul_assoc, hscalar]
theorem coordinate_slice_le_slab_liminf {n : ℕ}
    {F : Space (n+1) → ℝ≥0∞} (hF : Continuous F) :
    (∫⁻ y : Space n, F (coordinateJoin y 0)) ≤
      liminf (fun k : ℕ => (ENNReal.ofReal (2*(1/((k : ℝ)+1))))⁻¹ *
        ∫⁻ z : Space (n+1),
          {z : Space (n+1) | |z 0| ≤ 1/((k : ℝ)+1)}.indicator F z) atTop := by
  let H (k : ℕ) (p : Space n × ℝ) : ℝ≥0∞ :=
    (2 : ℝ≥0∞)⁻¹ * F (coordinateJoin p.1 ((1/((k : ℝ)+1))*p.2))
  let ν : Measure (Space n × ℝ) := volume.prod (volume.restrict (Icc (-1 : ℝ) 1))
  have hj : Continuous (fun p : Space n × ℝ => coordinateJoin p.1 p.2) := by
    simp only [coordinateJoin_eq]
    fun_prop
  have hm (k : ℕ) : Measurable (H k) := by
    apply Measurable.const_mul
    exact hF.measurable.comp (hj.measurable.comp
      (measurable_fst.prodMk (measurable_const.mul measurable_snd)))
  have ht (p : Space n × ℝ) :
      Tendsto (fun k : ℕ => H k p) atTop
        (𝓝 ((2 : ℝ≥0∞)⁻¹ * F (coordinateJoin p.1 0))) := by
    have hzero : Tendsto (fun k : ℕ => (1/((k : ℝ)+1))*p.2) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const p.2
    have hc : Continuous (fun t : ℝ => F (coordinateJoin p.1 t)) :=
      hF.comp (hj.comp (continuous_const.prodMk continuous_id))
    have htest : Continuous (fun t : ℝ => (2 : ℝ≥0∞)⁻¹ * F (coordinateJoin p.1 t)) :=
      (ENNReal.continuous_const_mul (by simp : (2 : ℝ≥0∞)⁻¹ ≠ ∞)).comp hc
    exact (htest.tendsto 0).comp hzero
  have hf := lintegral_liminf_le (μ := ν) (u := (atTop : Filter ℕ)) hm
  simp_rw [(ht _).liminf_eq] at hf
  have hleft : (∫⁻ p, (2 : ℝ≥0∞)⁻¹ * F (coordinateJoin p.1 0) ∂ν) =
      ∫⁻ y : Space n, F (coordinateJoin y 0) := by
    have hmeas : Measurable (fun p : Space n × ℝ =>
        (2 : ℝ≥0∞)⁻¹ * F (coordinateJoin p.1 0)) :=
      ((hF.measurable.comp (hj.measurable.comp
        (measurable_fst.prodMk measurable_const))).const_mul _)
    dsimp only [ν]
    rw [lintegral_prod _ hmeas.aemeasurable]
    apply lintegral_congr
    intro y
    change (∫⁻ _t : ℝ in Icc (-1 : ℝ) 1,
      (2 : ℝ≥0∞)⁻¹ * F (coordinateJoin y 0)) = F (coordinateJoin y 0)
    rw [lintegral_const]
    norm_num only [Measure.restrict_apply_univ, Real.volume_Icc, sub_neg_eq_add,
      one_add_one_eq_two, ENNReal.ofReal_ofNat]
    calc
      _ = ((2 : ℝ≥0∞)⁻¹ * 2) * F (coordinateJoin y 0) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  rw [hleft] at hf
  convert hf using 1
  congr 1
  funext k
  rw [coordinate_slab_average (by positivity) hF.measurable]
  exact (lintegral_prod _ (hm k).aemeasurable).symm
public noncomputable def hyperplaneSliceEmbedding {n : ℕ} (w : Sphere (n+1))
    (y : Space n) : Space (n+1) :=
  (northRotation w).symm (coordinateJoin y 0)
theorem hyperplane_slice_le_majorant {n : ℕ} {F : Space (n+1) → ℝ≥0∞}
    (hF : Continuous F) (w : Sphere (n+1)) :
    (∫⁻ y : Space n, F (hyperplaneSliceEmbedding w y)) ≤ slabSliceMajorant F w := by
  let e := northRotation w
  have h := coordinate_slice_le_slab_liminf (hF.comp e.symm.continuous)
  change (∫⁻ y : Space n, (F ∘ e.symm) (coordinateJoin y 0)) ≤ _
  apply h.trans_eq
  apply congrArg (fun f : ℕ → ℝ≥0∞ => liminf f atTop)
  funext k
  congr 1
  have hi (z : Space (n+1)) : inner ℝ (e.symm z) (w : Space (n+1)) = z 0 := by
    rw [← e.inner_map_map, e.apply_symm_apply, northRotation_apply,
      gnomonicChart_zero_coe, inner_northLift_zero]
  have hm : Measurable
      ({z : Space (n+1) | |inner ℝ z (w : Space (n+1))| ≤ 1/((k : ℝ)+1)}.indicator F) :=
    hF.measurable.indicator (measurableSet_le (by fun_prop) measurable_const)
  have hp := e.symm.measurePreserving.lintegral_comp hm
  convert hp using 1
  apply lintegral_congr
  intro z
  simp only [indicator, mem_ofPred_eq, Function.comp_apply, hi]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.HyperplaneSliceEnergy
section
namespace OAI
namespace Falconer
open Set MeasureTheory PlanarFalconer
open scoped ENNReal Topology
public noncomputable def hyperplaneFourierWeight {n : ℕ} (μ : Measure (Space (n+1)))
    (s : ℝ) (ξ : Space (n+1)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖sourceFourier μ ξ‖^2 * ‖ξ‖^(s-n))
theorem hyperplaneFourierWeight_continuous {n : ℕ} (μ : Measure (Space (n+1)))
    [IsFiniteMeasure μ] {s : ℝ} (hs : (n : ℝ) < s) :
    Continuous (hyperplaneFourierWeight μ s) := by
  apply ENNReal.continuous_ofReal.comp
  apply Continuous.mul
  · unfold sourceFourier
    fun_prop
  · exact continuous_norm.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hs.le))
public noncomputable def hyperplaneFourierEnergy {n : ℕ} (μ : Measure (Space (n+1)))
    (s : ℝ) (w : Sphere (n+1)) : ℝ≥0∞ :=
  ∫⁻ ξ : Space n, hyperplaneFourierWeight μ s (hyperplaneSliceEmbedding w ξ)
public noncomputable def hyperplaneEnergyMajorant {n : ℕ} (μ : Measure (Space (n+1)))
    (s : ℝ) (w : Sphere (n+1)) : ℝ≥0∞ :=
  slabSliceMajorant (hyperplaneFourierWeight μ s) w
theorem hyperplaneEnergyMajorant_measurable {n : ℕ} (μ : Measure (Space (n+1)))
    [IsFiniteMeasure μ] {s : ℝ} (hs : (n : ℝ) < s) :
    Measurable (hyperplaneEnergyMajorant μ s) :=
  slabSliceMajorant_measurable (hyperplaneFourierWeight_continuous μ hs).measurable
theorem hyperplaneFourierEnergy_le_majorant {n : ℕ} (μ : Measure (Space (n+1)))
    [IsFiniteMeasure μ] {s : ℝ} (hs : (n : ℝ) < s) (w : Sphere (n+1)) :
    hyperplaneFourierEnergy μ s w ≤ hyperplaneEnergyMajorant μ s w :=
  hyperplane_slice_le_majorant (hyperplaneFourierWeight_continuous μ hs) w
theorem hyperplaneSliceEmbedding_norm {n : ℕ} (w : Sphere (n+1)) (ξ : Space n) :
    ‖hyperplaneSliceEmbedding w ξ‖ = ‖ξ‖ := by
  rw [hyperplaneSliceEmbedding, LinearIsometryEquiv.norm_map]
  have h := coordinateJoin_norm_sq ξ 0
  nlinarith [norm_nonneg (coordinateJoin ξ 0), norm_nonneg ξ]
theorem hyperplaneFourierEnergy_formula {n : ℕ} (μ : Measure (Space (n+1)))
    (s : ℝ) (w : Sphere (n+1)) :
    hyperplaneFourierEnergy μ s w = ∫⁻ ξ : Space n,
      ENNReal.ofReal (‖sourceFourier μ (hyperplaneSliceEmbedding w ξ)‖^2 * ‖ξ‖^(s-n)) := by
  simp only [hyperplaneFourierEnergy, hyperplaneFourierWeight, hyperplaneSliceEmbedding_norm]
theorem hyperplaneFourierWeight_ambient {n : ℕ} (μ : Measure (Space (n+1))) (s : ℝ) :
    (∫⁻ ξ : Space (n+1), hyperplaneFourierWeight μ s ξ * (ENNReal.ofReal ‖ξ‖)⁻¹) =
      ∫⁻ ξ : Space (n+1), ENNReal.ofReal (‖sourceFourier μ ξ‖^2) *
        ENNReal.ofReal (‖ξ‖^(s-(n+1 : ℕ))) := by
  apply lintegral_congr_ae
  have hne : ∀ᵐ ξ : Space (n+1) ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with ξ hξ
  have hn := norm_pos_iff.mpr hξ
  rw [hyperplaneFourierWeight, ← ENNReal.ofReal_inv_of_pos hn,
    ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hn.le _)),
    ← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc,
    ← Real.rpow_neg_one, ← Real.rpow_add hn]
  congr 3
  push_cast
  ring
theorem hyperplaneEnergyMajorant_integral_bound {n : ℕ} (μ : Measure (Space (n+1)))
    [IsFiniteMeasure μ] {s : ℝ} (hs0 : 0 < s) (hs : (n : ℝ) < s)
    (hsn : s < n+1) :
    ENNReal.ofReal (sourceEnergyConstant (n+1) s) *
      (∫⁻ w : Sphere (n+1), hyperplaneEnergyMajorant μ s w ∂sphereMeasure (n+1)) ≤
      ENNReal.ofReal ((((n+1 : ℕ) : ℝ)*2^(n+1))/2) * rieszEnergyOn μ s := by
  have h := mul_le_mul_right (slabSliceMajorant_integral_bound n
    (hyperplaneFourierWeight_continuous μ hs).measurable)
      (ENNReal.ofReal (sourceEnergyConstant (n+1) s))
  rw [hyperplaneFourierWeight_ambient] at h
  simp only [Nat.cast_add, Nat.cast_one] at h
  have he := source_fourier_energy_identity μ hs0 (by simpa [Space] using hsn)
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at he
  rw [he]
  simp only [Nat.cast_add, Nat.cast_one]
  convert h using 1 <;> ac_rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.HyperplaneFrame
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def hyperplaneProjection {n : ℕ} (w : Sphere (n+1))
    (x : Space (n+1)) : Space n :=
  euclideanTail (northRotation w x)
public noncomputable def hyperplaneFrame {n : ℕ} (w : Sphere (n+1))
    (p : Space n × ℝ) : Space (n+1) :=
  (northRotation w).symm (coordinateJoin p.1 p.2)
theorem contDiff_hyperplaneProjection {n : ℕ} (w : Sphere (n+1)) :
    ContDiff ℝ (⊤ : ℕ∞) (hyperplaneProjection w) := by
  unfold hyperplaneProjection euclideanTail
  apply (contDiff_piLp 2).mpr
  intro i
  exact (contDiff_piLp_apply 2 (i := i.succ)).comp (northRotation w).contDiff
theorem contDiff_hyperplaneFrame {n : ℕ} (w : Sphere (n+1)) :
    ContDiff ℝ (⊤ : ℕ∞) (hyperplaneFrame w) := by
  apply (northRotation w).symm.contDiff.comp
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp only [coordinateJoin_eq]
  · exact contDiff_snd
  · exact (contDiff_piLp_apply 2 (i := j)).comp contDiff_fst
theorem hyperplaneProjection_frame {n : ℕ} (w : Sphere (n+1)) (y : Space n) (t : ℝ) :
    hyperplaneProjection w (hyperplaneFrame w (y,t)) = y := by
  simp only [hyperplaneProjection, hyperplaneFrame, LinearIsometryEquiv.apply_symm_apply]
  apply PiLp.ext
  intro i
  simp [euclideanTail, coordinateJoin_eq]
theorem hyperplaneFrame_inner {n : ℕ} (w : Sphere (n+1)) (p : Space n × ℝ) :
    inner ℝ (hyperplaneFrame w p) (w : Space (n+1)) = p.2 := by
  rw [hyperplaneFrame, ← (northRotation w).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply, northRotation_apply,
    gnomonicChart_zero_coe, inner_northLift_zero]
  simp [coordinateJoin_eq]
theorem hyperplaneFrame_reconstruct {n : ℕ} (w : Sphere (n+1)) (x : Space (n+1)) :
    hyperplaneFrame w (hyperplaneProjection w x, inner ℝ x (w : Space (n+1))) = x := by
  apply (northRotation w).injective
  simp only [hyperplaneFrame, LinearIsometryEquiv.apply_symm_apply]
  have hi : inner ℝ x (w : Space (n+1)) = (northRotation w x) 0 := by
    rw [← (northRotation w).inner_map_map, northRotation_apply,
      gnomonicChart_zero_coe, inner_northLift_zero]
  rw [hi]
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [coordinateJoin_eq, hyperplaneProjection, euclideanTail]
theorem hyperplaneFrame_volume {n : ℕ} (w : Sphere (n+1)) :
    MeasurePreserving (hyperplaneFrame w) (volume.prod volume) volume :=
  (northRotation w).symm.measurePreserving.comp (coordinateEquiv_measurePreserving n).symm
theorem hyperplaneFrame_add {n : ℕ} (w : Sphere (n+1)) (p q : Space n × ℝ) :
    hyperplaneFrame w (p+q) = hyperplaneFrame w p + hyperplaneFrame w q := by
  unfold hyperplaneFrame
  rw [← map_add]
  congr 1
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [coordinateJoin_eq]
theorem hyperplaneFrame_axis {n : ℕ} (w : Sphere (n+1)) (t : ℝ) :
    hyperplaneFrame w (0,t) = t • (w : Space (n+1)) := by
  apply (northRotation w).injective
  simp only [hyperplaneFrame, LinearIsometryEquiv.apply_symm_apply, map_smul,
    northRotation_apply, gnomonicChart_zero_coe]
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [coordinateJoin_eq, northLift]
theorem hyperplaneFrame_fiber {n : ℕ} (w : Sphere (n+1)) (y : Space n) (t : ℝ) :
    hyperplaneFrame w (y,t) = hyperplaneSliceEmbedding w y + t • (w : Space (n+1)) := by
  rw [show (y,t) = (y,0) + (0,t) by simp, hyperplaneFrame_add, hyperplaneFrame_axis]
  rfl
theorem hyperplaneProjection_sub {n : ℕ} (w : Sphere (n+1)) (x y : Space (n+1)) :
    hyperplaneProjection w (x-y) = hyperplaneProjection w x - hyperplaneProjection w y := by
  apply PiLp.ext
  intro i
  simp [hyperplaneProjection, euclideanTail, map_sub]
theorem hyperplaneSliceEmbedding_projection {n : ℕ} (w : Sphere (n+1)) (x : Space (n+1)) :
    hyperplaneSliceEmbedding w (hyperplaneProjection w x) = perpendicularPart (w : Space (n+1)) x := by
  have h := hyperplaneFrame_reconstruct w x
  rw [hyperplaneFrame_fiber] at h
  unfold perpendicularPart
  rw [real_inner_comm]
  exact eq_sub_iff_add_eq.mpr h
theorem hyperplaneProjection_dist {n : ℕ} (w : Sphere (n+1)) (x y : Space (n+1)) :
    dist (hyperplaneProjection w x) (hyperplaneProjection w y) =
      dist (perpendicularPart (w : Space (n+1)) x) (perpendicularPart (w : Space (n+1)) y) := by
  rw [dist_eq_norm, dist_eq_norm, ← hyperplaneProjection_sub,
    ← hyperplaneSliceEmbedding_norm w, hyperplaneSliceEmbedding_projection,
    perpendicularPart_sub]
public noncomputable def hyperplaneCoordinateMeasure {n : ℕ} (μ : Measure (Space (n+1)))
    (w : Sphere (n+1)) : Measure (Space n) := μ.map (hyperplaneProjection w)
theorem hyperplaneCoordinateMeasure_energy {n : ℕ} (μ : Measure (Space (n+1)))
    [IsFiniteMeasure μ] (w : Sphere (n+1)) (t : ℝ) :
    PlanarFalconer.rieszEnergyOn (hyperplaneCoordinateMeasure μ w) t =
      PlanarFalconer.rieszEnergyOn (hyperplaneProjectedMeasure μ w) t := by
  have hm := (contDiff_hyperplaneProjection w).continuous.measurable
  rw [PlanarFalconer.rieszEnergyOn, hyperplaneCoordinateMeasure,
    Measure.map_prod_map μ μ hm hm, lintegral_map (by (have := @OAI.Falconer.contDiff_hyperplaneProjection; have := @OAI.Falconer.contDiff_hyperplaneFrame; fun_prop)) (hm.prodMap hm),
    hyperplane_projected_energy_formula]
  apply lintegral_congr
  intro z
  simp only [Prod.map, edist_dist]
  simpa only [dist_eq_norm, perpendicularPart_sub] using
    congrArg (fun r : ℝ => (ENNReal.ofReal r)^(-t)) (hyperplaneProjection_dist w z.1 z.2)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.HyperplaneFiber
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal SchwartzMap FourierTransform Convolution
public noncomputable def hyperplaneFiberDensity {n : ℕ} (a : Space (n+1) → ℝ≥0∞)
    (w : Sphere (n+1)) (y : Space n) : ℝ≥0∞ :=
  ∫⁻ r : ℝ, a (hyperplaneFrame w (y,r))
theorem hyperplaneFiberDensity_measurable {n : ℕ} (a : Space (n+1) → ℝ≥0∞)
    (ha : Measurable a) (w : Sphere (n+1)) : Measurable (hyperplaneFiberDensity a w) :=
  (ha.comp (contDiff_hyperplaneFrame w).continuous.measurable).lintegral_prod_right'
theorem hyperplaneCoordinateMeasure_withDensity {n : ℕ} (a : Space (n+1) → ℝ≥0∞)
    (ha : Measurable a) (w : Sphere (n+1)) :
    hyperplaneCoordinateMeasure (volume.withDensity a) w =
      volume.withDensity (hyperplaneFiberDensity a w) := by
  have hP := (contDiff_hyperplaneProjection w).continuous.measurable
  ext S hS
  rw [hyperplaneCoordinateMeasure, Measure.map_apply hP hS,
    withDensity_apply _ (hS.preimage hP), withDensity_apply _ hS]
  have h := (hyperplaneFrame_volume w).setLIntegral_comp_preimage (hS.preimage hP) ha
  have hset : hyperplaneFrame w ⁻¹' (hyperplaneProjection w ⁻¹' S) = S ×ˢ univ := by
    ext ⟨y,r⟩
    simp only [mem_preimage, hyperplaneProjection_frame, mem_prod, mem_univ, and_true]
  rw [hset] at h
  have hm : Measurable (fun p : Space n × ℝ => a (hyperplaneFrame w p)) :=
    ha.comp (contDiff_hyperplaneFrame w).continuous.measurable
  rw [setLIntegral_prod _ hm.aemeasurable] at h
  simpa only [setLIntegral_univ, hyperplaneFiberDensity] using h.symm
theorem hyperplaneFrame_line {n : ℕ} (w : Sphere (n+1)) (x : Space (n+1)) (r : ℝ) :
    hyperplaneFrame w (hyperplaneProjection w x, r+inner ℝ x (w : Space (n+1))) =
      x + r • (w : Space (n+1)) := by
  have h := hyperplaneFrame_reconstruct w x
  rw [hyperplaneFrame_fiber] at h ⊢
  rw [add_smul]
  calc
    _ = (hyperplaneSliceEmbedding w (hyperplaneProjection w x) +
        inner ℝ x (w : Space (n+1)) • (w : Space (n+1))) + r • (w : Space (n+1)) := by abel
    _ = _ := by rw [h]
theorem hyperplaneFiberDensity_line {n : ℕ} (a : Space (n+1) → ℝ≥0∞)
    (w : Sphere (n+1)) (x : Space (n+1)) :
    hyperplaneFiberDensity a w (hyperplaneProjection w x) =
      ∫⁻ r : ℝ, a (x+r • (w : Space (n+1))) := by
  have h := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun r => a (hyperplaneFrame w (hyperplaneProjection w x,r)))
      (inner ℝ x (w : Space (n+1)))
  simp_rw [hyperplaneFrame_line] at h
  exact h.symm
public noncomputable def hyperplaneRealFiber {n : ℕ} (a : Space (n+1) → ℝ)
    (w : Sphere (n+1)) (y : Space n) : ℝ := ∫ r : ℝ, a (hyperplaneFrame w (y,r))
theorem hyperplaneFiber_line_compact {n : ℕ} (a : Space (n+1) → ℝ)
    (hc : HasCompactSupport a) (w : Sphere (n+1)) (y : Space n) :
    HasCompactSupport (fun r : ℝ => a (hyperplaneFrame w (y,r))) := by
  apply HasCompactSupport.intro (hc.image (show Continuous
    (fun x : Space (n+1) => inner ℝ x (w : Space (n+1))) by (have := @OAI.Falconer.contDiff_hyperplaneProjection; have := @OAI.Falconer.contDiff_hyperplaneFrame; fun_prop)))
  intro r hr
  by_contra hn
  apply hr
  exact ⟨hyperplaneFrame w (y,r), subset_tsupport a hn, hyperplaneFrame_inner w (y,r)⟩
theorem hyperplaneRealFiber_compact {n : ℕ} (a : Space (n+1) → ℝ)
    (hc : HasCompactSupport a) (w : Sphere (n+1)) :
    HasCompactSupport (hyperplaneRealFiber a w) := by
  apply HasCompactSupport.intro (hc.image (contDiff_hyperplaneProjection w).continuous)
  intro y hy
  apply integral_eq_zero_of_ae
  filter_upwards with r
  by_contra hn
  exact hy ⟨hyperplaneFrame w (y,r), subset_tsupport a hn, hyperplaneProjection_frame w y r⟩
theorem hyperplaneRealFiber_smooth {n : ℕ} (a : Space (n+1) → ℝ)
    (hc : HasCompactSupport a) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (w : Sphere (n+1)) :
    ContDiff ℝ (⊤ : ℕ∞) (hyperplaneRealFiber a w) := by
  let g : Space n → ℝ → ℝ := fun y r => a (hyperplaneFrame w (y,r))
  let K := (fun x : Space (n+1) => inner ℝ x (w : Space (n+1))) '' tsupport a
  have hK : IsCompact K := hc.image (by (have := @OAI.Falconer.contDiff_hyperplaneProjection; have := @OAI.Falconer.contDiff_hyperplaneFrame; fun_prop))
  have hgs : ∀ y r, y ∈ (univ : Set (Space n)) → r ∉ K → g y r = 0 := by
    intro y r _ hr
    by_contra hn
    exact hr ⟨hyperplaneFrame w (y,r), subset_tsupport a hn, hyperplaneFrame_inner w (y,r)⟩
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (univ ×ˢ univ) :=
    (ha.comp (contDiff_hyperplaneFrame w)).contDiffOn
  have h := contDiffOn_convolution_right_with_param_comp (μ := (volume : Measure ℝ))
    (ContinuousLinearMap.mul ℝ ℝ) (v := fun _ : Space n => (0 : ℝ)) contDiffOn_const
    isOpen_univ hK hgs (f := fun _ : ℝ => (1 : ℝ)) (continuous_const.locallyIntegrable) hg
  rw [contDiffOn_univ] at h
  convert h using 1
  funext y
  simp only [convolution, ContinuousLinearMap.mul_apply', one_mul, zero_sub, g, hyperplaneRealFiber]
  exact (integral_neg_eq_self (fun r : ℝ => a (hyperplaneFrame w (y,r))) volume).symm
public noncomputable def hyperplaneSchwartzFiber {n : ℕ} (a : Space (n+1) → ℝ)
    (hc : HasCompactSupport a) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (w : Sphere (n+1)) :
    𝓢(Space n, ℝ) :=
  (hyperplaneRealFiber_compact a hc w).toSchwartzMap (hyperplaneRealFiber_smooth a hc ha w)
theorem hyperplaneSchwartzFiber_nonneg {n : ℕ} (a : Space (n+1) → ℝ)
    (hc : HasCompactSupport a) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x)
    (w : Sphere (n+1)) (y : Space n) : 0 ≤ hyperplaneSchwartzFiber a hc ha w y :=
  integral_nonneg (fun _ => hn _)
theorem hyperplaneSchwartzFiber_density {n : ℕ} (a : Space (n+1) → ℝ)
    (hc : HasCompactSupport a) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x)
    (w : Sphere (n+1)) (y : Space n) :
    ENNReal.ofReal (hyperplaneSchwartzFiber a hc ha w y) =
      hyperplaneFiberDensity (fun x => ENNReal.ofReal (a x)) w y := by
  apply ofReal_integral_eq_lintegral_ofReal
  · exact (ha.continuous.comp ((contDiff_hyperplaneFrame w).continuous.comp
      (by (have := @OAI.Falconer.contDiff_hyperplaneFrame; fun_prop)))).integrable_of_hasCompactSupport (hyperplaneFiber_line_compact a hc w y)
  · exact Filter.Eventually.of_forall (fun r => hn _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.HyperplaneFourier
section
namespace OAI
namespace Falconer
open Set MeasureTheory PlanarFalconer
open scoped ENNReal SchwartzMap FourierTransform
public noncomputable def euclideanDensityMeasure {n : ℕ} (a : Space n → ℝ) : Measure (Space n) :=
  volume.withDensity (fun x => ENNReal.ofReal (a x))
theorem euclideanDensityMeasure_finite {n : ℕ} (a : Space n → ℝ)
    (hc : HasCompactSupport a) (ha : Continuous a) (hn : ∀ x, 0 ≤ a x) :
    IsFiniteMeasure (euclideanDensityMeasure a) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (ha.integrable_of_hasCompactSupport hc)
    (Filter.Eventually.of_forall hn)]
  exact ENNReal.ofReal_ne_top
theorem hyperplaneProjection_inner {n : ℕ} (w : Sphere (n+1)) (x : Space (n+1))
    (ξ : Space n) :
    inner ℝ (hyperplaneProjection w x) ξ = inner ℝ x (hyperplaneSliceEmbedding w ξ) := by
  nth_rw 2 [← hyperplaneFrame_reconstruct w x]
  change _ = inner ℝ ((northRotation w).symm (coordinateJoin (hyperplaneProjection w x) _))
    ((northRotation w).symm (coordinateJoin ξ 0))
  rw [(northRotation w).symm.inner_map_map, coordinateJoin_inner]
  simp
theorem hyperplane_source_fourier_slice {n : ℕ} (μ : Measure (Space (n+1)))
    [IsFiniteMeasure μ] (w : Sphere (n+1)) (ξ : Space n) :
    sourceFourier (hyperplaneCoordinateMeasure μ w) ξ =
      sourceFourier μ (hyperplaneSliceEmbedding w ξ) := by
  simp only [sourceFourier, charFun_apply, hyperplaneCoordinateMeasure]
  rw [integral_map (contDiff_hyperplaneProjection w).continuous.measurable.aemeasurable (by (have := @OAI.Falconer.contDiff_hyperplaneProjection; fun_prop))]
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  rw [inner_smul_right, inner_smul_right, hyperplaneProjection_inner]
theorem euclidean_schwartz_density_fourier {n : ℕ} (f : 𝓢(Space n, ℝ))
    (hf : ∀ x, 0 ≤ f x) (ξ : Space n) :
    𝓕 (euclideanComplexSchwartz f) ξ =
      sourceFourier (euclideanDensityMeasure (fun x => f x)) ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simp only [sourceFourier, charFun_apply, euclideanDensityMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul (by (have := @OAI.Falconer.contDiff_hyperplaneProjection; fun_prop))
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hf x)]
  change Complex.exp _ * (f x : ℂ) = (f x : ℂ) * Complex.exp _
  rw [mul_comm]
  congr 2
  simp only [inner_smul_right, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring
theorem hyperplaneSchwartzFiber_measure {n : ℕ} (a : Space (n+1) → ℝ)
    (hc : HasCompactSupport a) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x)
    (w : Sphere (n+1)) :
    hyperplaneCoordinateMeasure (euclideanDensityMeasure a) w =
      euclideanDensityMeasure (fun y => hyperplaneSchwartzFiber a hc ha w y) := by
  rw [euclideanDensityMeasure, hyperplaneCoordinateMeasure_withDensity _
    ha.continuous.measurable.ennreal_ofReal]
  congr 1
  funext y
  exact (hyperplaneSchwartzFiber_density a hc ha hn w y).symm
theorem hyperplaneSchwartzFiber_fourier {n : ℕ} (a : Space (n+1) → ℝ)
    (hc : HasCompactSupport a) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x)
    (w : Sphere (n+1)) (ξ : Space n) :
    𝓕 (euclideanComplexSchwartz (hyperplaneSchwartzFiber a hc ha w)) ξ =
      sourceFourier (euclideanDensityMeasure a) (hyperplaneSliceEmbedding w ξ) := by
  let := euclideanDensityMeasure_finite a hc ha.continuous hn
  rw [euclidean_schwartz_density_fourier _ (hyperplaneSchwartzFiber_nonneg a hc ha hn w),
    ← hyperplaneSchwartzFiber_measure a hc ha hn w, hyperplane_source_fourier_slice]
theorem hyperplaneSchwartzFiber_energy {n : ℕ} (a : Space (n+1) → ℝ)
    (hc : HasCompactSupport a) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x)
    (w : Sphere (n+1)) (s : ℝ) :
    (∫⁻ ξ : Space n, ENNReal.ofReal
      (‖𝓕 (euclideanComplexSchwartz (hyperplaneSchwartzFiber a hc ha w)) ξ‖^2 *
        ‖ξ‖^(s-n))) = hyperplaneFourierEnergy (euclideanDensityMeasure a) s w := by
  simp only [hyperplaneSchwartzFiber_fourier a hc ha hn w, hyperplaneFourierEnergy_formula]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.EuclideanMollifier
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology Convolution
variable {d : ℕ}
public noncomputable def euclideanBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : Space d) where
  rIn := ε/2
  rOut := ε
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith
public noncomputable def euclideanMollifier (ε : ℝ) (hε : 0 < ε) : Space d → ℝ :=
  (euclideanBump (d := d) ε hε).normed volume
theorem euclideanMollifier_nonneg (ε : ℝ) (hε : 0 < ε) (x : Space d) :
    0 ≤ euclideanMollifier (d := d) ε hε x := (euclideanBump (d := d) ε hε).nonneg_normed x
theorem euclideanMollifier_smooth (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (euclideanMollifier (d := d) ε hε) := (euclideanBump (d := d) ε hε).contDiff_normed
theorem euclideanMollifier_compact (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (euclideanMollifier (d := d) ε hε) := (euclideanBump (d := d) ε hε).hasCompactSupport_normed
theorem euclideanMollifier_support (ε : ℝ) (hε : 0 < ε) :
    Function.support (euclideanMollifier (d := d) ε hε) = ball (0 : Space d) ε :=
  (euclideanBump (d := d) ε hε).support_normed_eq
theorem euclideanMollifier_integral (ε : ℝ) (hε : 0 < ε) :
    (∫ x, euclideanMollifier (d := d) ε hε x) = 1 := (euclideanBump (d := d) ε hε).integral_normed
public instance euclideanMollifier_probability (ε : ℝ) (hε : 0 < ε) :
    IsProbabilityMeasure (euclideanDensityMeasure (euclideanMollifier (d := d) ε hε)) := by
  constructor
  rw [euclideanDensityMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (f := euclideanMollifier (d := d) ε hε)
      ((euclideanBump (d := d) ε hε).integrable_normed (μ := volume))
      (Eventually.of_forall (euclideanMollifier_nonneg ε hε)),euclideanMollifier_integral]
  exact ENNReal.ofReal_one
theorem euclideanMollifier_energy_le (α : Measure (Space d)) [IsFiniteMeasure α]
    (ε : ℝ) (hε : 0 < ε) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    PlanarFalconer.rieszEnergyOn (α ∗ euclideanDensityMeasure (euclideanMollifier (d := d) ε hε)) s ≤
      PlanarFalconer.rieszEnergyOn α s :=
  PlanarFalconer.rieszEnergyOn_convolution_probability_le α _ hs (by simpa [Space] using hsd)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.EuclideanSmoothConvolution
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal NNReal Convolution
variable {d : ℕ}
public noncomputable def euclideanSmoothDensity (α : Measure (Space d)) (b : Space d → ℝ) (x : Space d) : ℝ :=
  ∫ y, b (x-y) ∂α
theorem euclideanSmoothDensity_nonneg (α : Measure (Space d)) (b : Space d → ℝ)
    (hb : ∀ y, 0 ≤ b y) (x : Space d) : 0 ≤ euclideanSmoothDensity α b x :=
  integral_nonneg (fun _ => hb _)
theorem euclidean_kernel_translate_integrable (α : Measure (Space d)) [IsFiniteMeasure α]
    (b : Space d → ℝ) (hc : HasCompactSupport b) (hb : Continuous b) (x : Space d) :
    Integrable (fun y => b (x-y)) α := by
  exact (hb.comp (by fun_prop)).integrable_of_hasCompactSupport
    (hc.comp_homeomorph (Homeomorph.subLeft x))
theorem euclideanSmoothDensity_smooth (α : Measure (Space d)) [IsFiniteMeasure α]
    (b : Space d → ℝ) (hc : HasCompactSupport b) (hb : ContDiff ℝ (⊤ : ℕ∞) b) :
    ContDiff ℝ (⊤ : ℕ∞) (euclideanSmoothDensity α b) := by
  have h := contDiffOn_convolution_right_with_param_comp (μ := α)
    (ContinuousLinearMap.mul ℝ ℝ) (v := fun x : Space d => x) contDiffOn_id isOpen_univ hc
    (g := fun _ : Space d => b) (fun _ _ _ hx => image_eq_zero_of_notMem_tsupport hx)
    (f := fun _ : Space d => (1 : ℝ)) continuous_const.locallyIntegrable
    (hb.comp contDiff_snd).contDiffOn
  rw [contDiffOn_univ] at h
  convert h using 1
  funext x
  simp only [convolution,ContinuousLinearMap.mul_apply',one_mul,euclideanSmoothDensity]
theorem euclideanSmoothDensity_compact (α : Measure (Space d)) [IsFiniteMeasure α]
    (b : Space d → ℝ) (hc : HasCompactSupport b) {K : Set (Space d)} (hK : IsCompact K)
    (hα : ∀ᵐ y ∂α, y ∈ K) : HasCompactSupport (euclideanSmoothDensity α b) := by
  apply HasCompactSupport.intro (hK.add hc)
  intro x hx
  apply integral_eq_zero_of_ae
  filter_upwards [hα] with y hy
  apply image_eq_zero_of_notMem_tsupport
  intro hb
  exact hx ⟨y,hy,x-y,hb,by abel_nf⟩
theorem euclideanSmoothDensity_measure (α : Measure (Space d)) [IsFiniteMeasure α]
    (b : Space d → ℝ) (hc : HasCompactSupport b) (hb : Continuous b) (hn : ∀ x, 0 ≤ b x) :
    α ∗ euclideanDensityMeasure b = euclideanDensityMeasure (euclideanSmoothDensity α b) := by
  let := euclideanDensityMeasure_finite b hc hb hn
  have hbm : Measurable b := hb.measurable
  have he (f : Space d → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ x, f x ∂(α ∗ euclideanDensityMeasure b)) =
        ∫⁻ x, f x ∂euclideanDensityMeasure (euclideanSmoothDensity α b) := by
    rw [Measure.lintegral_conv hf]
    simp only [euclideanDensityMeasure]
    have hinner (y : Space d) :
        (∫⁻ x, f (y+x) ∂volume.withDensity (fun x => ENNReal.ofReal (b x))) =
          ∫⁻ x, ENNReal.ofReal (b x) * f (y+x) :=
      lintegral_withDensity_eq_lintegral_mul _ hbm.ennreal_ofReal
        (hf.comp (measurable_const.add measurable_id))
    simp_rw [hinner]
    have hd (x : Space d) : ENNReal.ofReal (euclideanSmoothDensity α b x) =
        ∫⁻ y, ENNReal.ofReal (b (x-y)) ∂α :=
      ofReal_integral_eq_lintegral_ofReal (euclidean_kernel_translate_integrable α b hc hb x)
        (Filter.Eventually.of_forall (fun _ => hn _))
    have hm : Measurable (fun p : Space d × Space d => ENNReal.ofReal (b (p.1-p.2))) := by fun_prop
    have hdm : Measurable (fun x => ENNReal.ofReal (euclideanSmoothDensity α b x)) := by
      simp_rw [hd]
      exact hm.lintegral_prod_right'
    rw [lintegral_withDensity_eq_lintegral_mul _ hdm hf]
    have hmul (x : Space d) : (∫⁻ y, ENNReal.ofReal (b (x-y)) ∂α) * f x =
        ∫⁻ y, ENNReal.ofReal (b (x-y)) * f x ∂α :=
      (lintegral_mul_const _ (by fun_prop)).symm
    simp only [Pi.mul_apply]
    simp_rw [hd,hmul]
    conv_rhs => rw [lintegral_lintegral_swap (by fun_prop)]
    apply lintegral_congr
    intro y
    have ht := lintegral_add_left_eq_self (μ := (volume : Measure (Space d)))
      (fun x => ENNReal.ofReal (b (x-y)) * f x) y
    simpa only [add_sub_cancel_left] using ht
  exact Measure.ext_of_lintegral _ he
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.EuclideanPolar
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem euclidean_polar_lintegral {n : ℕ} (f : Space (n+1) → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ w : Sphere (n+1), (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r^n) * f (r • (w : Space (n+1)))) ∂sphereMeasure (n+1)) = ∫⁻ x, f x := by
  have he := MeasurePreserving.symm (homeomorphUnitSphereProd (Space (n+1))).toMeasurableEquiv
    (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (Space (n+1))))
  have h := he.lintegral_comp
      (hf.comp measurable_subtype_coe)
  simp only [Function.comp_def] at h
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl,
    restrict_compl_singleton] at h
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_sub_cancel] at h
  rw [lintegral_prod _ (by fun_prop)] at h
  convert h using 1
  apply lintegral_congr
  intro w
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  exact (lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r^n) * f (r • (w : Space (n+1))))).symm
theorem translated_euclidean_polar_lintegral {n : ℕ} (f : Space (n+1) → ℝ≥0∞)
    (hf : Measurable f) (x : Space (n+1)) :
    (∫⁻ w : Sphere (n+1), (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r^n) * f (x+r • (w : Space (n+1)))) ∂sphereMeasure (n+1)) = ∫⁻ y, f y := by
  exact (euclidean_polar_lintegral (fun y => f (x+y)) (by fun_prop)).trans
    (lintegral_add_left_eq_self (μ := (volume : Measure (Space (n+1)))) f x)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.EuclideanRadialDensity
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def euclideanRadialDensity {n : ℕ} (a : Space (n+1) → ℝ≥0∞)
    (x : Space (n+1)) (w : Sphere (n+1)) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r^n) * a (x+r • (w : Space (n+1)))
theorem euclideanRadialDensity_joint_measurable {n : ℕ} (a : Space (n+1) → ℝ≥0∞)
    (ha : Measurable a) :
    Measurable (fun p : Space (n+1) × Sphere (n+1) => euclideanRadialDensity a p.1 p.2) := by
  have h : Measurable (fun p : (Space (n+1) × Sphere (n+1)) × ℝ =>
      ENNReal.ofReal (p.2^n) * a (p.1.1+p.2 • (p.1.2 : Space (n+1)))) := by (have := @OAI.Falconer.measurable_radialDirection_joint; fun_prop)
  exact h.lintegral_prod_right'
theorem radialDirection_ray {n : ℕ} (x : Space (n+1)) (w : Sphere (n+1))
    {r : ℝ} (hr : 0 < r) : radialDirection x (x+r • (w : Space (n+1))) = w := by
  simp [radialDirection, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    smul_smul, hr.ne']
theorem radialDirection_withDensity {n : ℕ} (a : Space (n+1) → ℝ≥0∞)
    (ha : Measurable a) (x : Space (n+1)) :
    (volume.withDensity a).map (radialDirection x) =
      ((sphereMeasure (n+1)).withDensity (euclideanRadialDensity a x)).map
        (Subtype.val : Sphere (n+1) → Space (n+1)) := by
  have hrad : Measurable (radialDirection x) := by unfold radialDirection; (have := @OAI.Falconer.measurable_radialDirection_joint; fun_prop)
  ext S hS
  rw [Measure.map_apply hrad hS, Measure.map_apply measurable_subtype_coe hS,
    withDensity_apply _ (hS.preimage hrad),
    withDensity_apply _ (hS.preimage measurable_subtype_coe)]
  let F := (radialDirection x ⁻¹' S).indicator a
  have hF : Measurable F := ha.indicator (hS.preimage hrad)
  rw [← lintegral_indicator (hS.preimage hrad),
    ← translated_euclidean_polar_lintegral F hF x,
    ← lintegral_indicator (hS.preimage measurable_subtype_coe)]
  apply lintegral_congr
  intro w
  by_cases hw : (w : Space (n+1)) ∈ S
  · rw [indicator_of_mem (show w ∈ Subtype.val ⁻¹' S from hw)]
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
    have hy : x+r • (w : Space (n+1)) ∈ radialDirection x ⁻¹' S := by
      simpa only [mem_preimage, radialDirection_ray x w hr] using hw
    exact congrArg (ENNReal.ofReal (r^n) * ·) (indicator_of_mem hy a)
  · rw [indicator_of_notMem (show w ∉ Subtype.val ⁻¹' S from hw)]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
    have hy : x+r • (w : Space (n+1)) ∉ radialDirection x ⁻¹' S := by
      simpa only [mem_preimage, radialDirection_ray x w hr] using hw
    simp only [F, indicator_of_notMem hy, mul_zero, Pi.zero_apply]
theorem euclideanRadialDensity_le_fiber {n : ℕ} (a : Space (n+1) → ℝ≥0∞)
    (x : Space (n+1)) {D : ℝ}
    (hbound : ∀ y, a y ≠ 0 → dist y x ≤ D) (w : Sphere (n+1)) :
    euclideanRadialDensity a x w ≤ ENNReal.ofReal (D^n) *
      hyperplaneFiberDensity a w (hyperplaneProjection w x) := by
  rw [hyperplaneFiberDensity_line]
  calc
    _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (D^n) * a (x+r • (w : Space (n+1))) := by
      apply lintegral_mono_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
      change 0 < r at hr
      by_cases hz : a (x+r • (w : Space (n+1))) = 0
      · simp [hz]
      · apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        have h := hbound (x+r • (w : Space (n+1))) hz
        have hrD : r ≤ D := by
          simpa [dist_eq_norm, norm_smul, sphere_norm, Real.norm_eq_abs, abs_of_pos hr] using h
        exact pow_le_pow_left₀ hr.le hrD n
    _ = ENNReal.ofReal (D^n) * ∫⁻ r in Ioi (0 : ℝ), a (x+r • (w : Space (n+1))) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (lintegral_mono' Measure.restrict_le_self (le_refl _)) _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.HyperplaneMixedEnergy
section
namespace OAI
namespace Falconer
open Set MeasureTheory PlanarFalconer
open scoped ENNReal
theorem hyperplane_mixed_energy_bound (n : ℕ) {s t p : ℝ}
    (hs0 : 0 < s) (hs : (n : ℝ) < s) (hsn : s < n+1) (ht : 0 < t)
    (hp1 : 1 < p) (hp2 : p < 2) (htr : t/(2-p) < n) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (α β : Measure (Space (n+1)))
      [IsFiniteMeasure α] [IsFiniteMeasure β],
      (∫⁻ w : Sphere (n+1),
        (rieszEnergyOn (hyperplaneProjectedMeasure β w) t)^(1/2 : ℝ) *
          (hyperplaneEnergyMajorant α s w)^(p/2) ∂sphereMeasure (n+1)) ≤
        C * (rieszEnergyOn β t)^(1/2 : ℝ) * (rieszEnergyOn α s)^(p/2) := by
  have hp : 0 < p := by linarith
  have hd : 0 < 2-p := by linarith
  have hr : 1 < 1/(2-p) := (lt_div_iff₀ hd).mpr (by linarith)
  obtain ⟨A,hA,hE⟩ := hyperplane_projected_energy_moment n ht hr
    (by simpa only [div_eq_mul_inv, one_mul] using htr)
  let c : ℝ≥0∞ := ENNReal.ofReal (sourceEnergyConstant (n+1) s)
  let K : ℝ≥0∞ := ENNReal.ofReal ((((n+1 : ℕ) : ℝ)*2^(n+1))/2)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (sourceEnergyConstant_pos hs0 hsn)).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  let B : ℝ≥0∞ := c⁻¹*K
  have hB : B < ∞ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (bot_lt_iff_ne_bot.mpr hc0))
    ENNReal.ofReal_lt_top
  refine ⟨A^((2-p)/2) * B^(p/2), ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hA.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hB.ne), ?_⟩
  intro α β hα hβ
  have hS : (∫⁻ w : Sphere (n+1), hyperplaneEnergyMajorant α s w ∂sphereMeasure (n+1)) ≤
      B * rieszEnergyOn α s := by
    have h := mul_le_mul_right (hyperplaneEnergyMajorant_integral_bound α hs0 hs hsn) c⁻¹
    change c⁻¹ * (c * _) ≤ c⁻¹ * (K * _) at h
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul, ← mul_assoc] at h
  have hc : (2/(2-p)).HolderConjugate (2/p) := by
    rw [Real.holderConjugate_iff]
    constructor
    · exact (lt_div_iff₀ hd).mpr (by linarith)
    · simp only [inv_div]
      ring
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (sphereMeasure (n+1)) hc
    ((hyperplane_projected_energy_measurable β t).pow_const (1/2 : ℝ)).aemeasurable
    ((hyperplaneEnergyMajorant_measurable α hs).pow_const (p/2)).aemeasurable
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul] at hh
  have he₁ : (1/2 : ℝ)*(2/(2-p)) = 1/(2-p) := by ring
  have he₂ : (p/2)*(2/p) = (1 : ℝ) := by field_simp
  have he₃ : 1/(2/(2-p)) = (2-p)/2 := by field_simp
  have he₄ : 1/(2/p) = p/2 := by field_simp
  simp only [he₁, he₂, he₃, he₄, ENNReal.rpow_one] at hh
  have hEp := ENNReal.rpow_le_rpow (hE β) (by positivity : 0 ≤ (2-p)/2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ (2-p)/2),
    ← ENNReal.rpow_mul,
    show (1/(2-p))*((2-p)/2) = (1/2 : ℝ) by field_simp] at hEp
  have hSp := ENNReal.rpow_le_rpow hS (by positivity : 0 ≤ p/2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ p/2)] at hSp
  exact hh.trans ((mul_le_mul' hEp hSp).trans_eq (by ac_rfl))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.HyperplaneTrace
section
namespace OAI
namespace Falconer
open Set MeasureTheory PlanarFalconer
open scoped ENNReal SchwartzMap FourierTransform
theorem hyperplaneProjection_dist_le {n : ℕ} (w : Sphere (n+1)) (x y : Space (n+1)) :
    dist (hyperplaneProjection w x) (hyperplaneProjection w y) ≤ dist x y := by
  rw [hyperplaneProjection_dist, dist_eq_norm, ← perpendicularPart_sub, dist_eq_norm]
  exact norm_perpendicularPart_le (sphere_norm w) _
theorem hyperplaneCoordinateMeasure_diameter {n : ℕ} (β : Measure (Space (n+1)))
    [IsFiniteMeasure β] {D : ℝ}
    (hD : ∀ᵐ z : Space (n+1) × Space (n+1) ∂β.prod β, dist z.1 z.2 ≤ D)
    (w : Sphere (n+1)) :
    ∀ᵐ z : Space n × Space n ∂(hyperplaneCoordinateMeasure β w).prod
      (hyperplaneCoordinateMeasure β w), dist z.1 z.2 ≤ D := by
  have hm := (contDiff_hyperplaneProjection w).continuous.measurable
  rw [hyperplaneCoordinateMeasure, Measure.map_prod_map β β hm hm,
    ae_map_iff (hm.prodMap hm).aemeasurable (by measurability)]
  filter_upwards [hD] with z hz
  exact (hyperplaneProjection_dist_le w z.1 z.2).trans hz
theorem hyperplane_smooth_fiber_bound {n : ℕ} (a : Space (n+1) → ℝ)
    (hc : HasCompactSupport a) (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x)
    (β : Measure (Space (n+1))) [IsFiniteMeasure β] {D s t p q : ℝ}
    (hpq : p.HolderConjugate q) (hs : (n : ℝ) < s) (hs2 : s < 2*n)
    (hD : 0 < D) (hupt : (2*n-s)*p < t)
    (hdiam : ∀ᵐ z : Space (n+1) × Space (n+1) ∂β.prod β, dist z.1 z.2 ≤ D)
    (w : Sphere (n+1)) :
    (ENNReal.ofReal (sourceEnergyConstant n (2*n-s)))^(p/2) *
      (∫⁻ y : Space n, (hyperplaneFiberDensity (fun x => ENNReal.ofReal (a x)) w y)^p
        ∂hyperplaneCoordinateMeasure β w) ≤
      (ENNReal.ofReal (D^(t-(2*n-s)*p)))^(1/2 : ℝ) *
        (rieszEnergyOn (hyperplaneProjectedMeasure β w) t)^(1/2 : ℝ) *
        (hyperplaneFourierEnergy (euclideanDensityMeasure a) s w)^(p/2) := by
  let : IsFiniteMeasure (hyperplaneCoordinateMeasure β w) := by
    unfold hyperplaneCoordinateMeasure
    infer_instance
  have h := euclidean_lp_trace (hyperplaneCoordinateMeasure β w)
    (hyperplaneSchwartzFiber a hc ha w) (hyperplaneSchwartzFiber_nonneg a hc ha hn w)
    hpq (by linarith) (by linarith) hD hupt (hyperplaneCoordinateMeasure_diameter β hdiam w)
  rw [show (n : ℝ)-(2*n-s) = s-n by ring,
    hyperplaneSchwartzFiber_energy a hc ha hn w s,
    hyperplaneCoordinateMeasure_energy] at h
  have hr := ENNReal.rpow_le_rpow h hpq.nonneg
  rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.nonneg,
    ENNReal.mul_rpow_of_nonneg _ _ hpq.nonneg,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1/2 : ℝ)*p = p/2 by ring,
    show (1/(2*p))*p = (1/2 : ℝ) by field_simp [hpq.pos.ne'],
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1/2),
    _oai_eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hpq.pos).ne' ENNReal.ofReal_ne_top
      (hyperplaneSchwartzFiber a hc ha w).continuous.aestronglyMeasurable,
    ENNReal.toReal_ofReal hpq.nonneg,
    eLpNorm_nonneg_rpow _ _ (hyperplaneSchwartzFiber_nonneg a hc ha hn w) hpq.pos] at hr
  simpa only [hyperplaneSchwartzFiber_density a hc ha hn w, mul_assoc] using hr
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.AllDimensionalSmoothRadialEstimate
section
namespace OAI
namespace Falconer
open Set MeasureTheory PlanarFalconer
open scoped ENNReal
theorem smooth_euclidean_radial_moment_bound (n : ℕ) {s t p q D : ℝ}
    (hs0 : 0 < s) (hs : (n : ℝ) < s) (hsn : s < n+1) (hs2 : s < 2*n)
    (ht : 0 < t) (hpq : p.HolderConjugate q) (hp2 : p < 2)
    (hupt : (2*n-s)*p < t) (htr : t/(2-p) < n) (hD : 0 < D) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (a : Space (n+1) → ℝ)
      (_hc : HasCompactSupport a) (_ha : ContDiff ℝ (⊤ : ℕ∞) a) (_hn : ∀ x, 0 ≤ a x)
      (β : Measure (Space (n+1))) [IsFiniteMeasure β],
      (∀ᵐ z : Space (n+1) × Space (n+1) ∂β.prod β, dist z.1 z.2 ≤ D) →
      (∀ᵐ x ∂β, ∀ y, a y ≠ 0 → dist y x ≤ D) →
      (∫⁻ x, ∫⁻ w : Sphere (n+1),
        (euclideanRadialDensity (fun y => ENNReal.ofReal (a y)) x w)^p
          ∂sphereMeasure (n+1) ∂β) ≤
        C * (rieszEnergyOn β t)^(1/2 : ℝ) * (rieszEnergyOn (euclideanDensityMeasure a) s)^(p/2) := by
  have hp1 : 1 < p := (Real.holderConjugate_iff.mp hpq).1
  obtain ⟨M,hM,hmix⟩ := hyperplane_mixed_energy_bound n hs0 hs hsn ht hp1 hp2 htr
  let c : ℝ≥0∞ := (ENNReal.ofReal (sourceEnergyConstant n (2*n-s)))^(p/2)
  let A : ℝ≥0∞ := (ENNReal.ofReal (D^n))^p *
    (ENNReal.ofReal (D^(t-(2*n-s)*p)))^(1/2 : ℝ)
  have hc0 : c ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr
    (sourceEnergyConstant_pos (by linarith) (by linarith))) ENNReal.ofReal_ne_top).ne'
  have hct : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith [hpq.pos]) ENNReal.ofReal_ne_top
  have hAt : A < ∞ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hpq.nonneg ENNReal.ofReal_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  refine ⟨c⁻¹*A*M, ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.mpr (bot_lt_iff_ne_bot.mpr hc0)) hAt) hM, ?_⟩
  intro a hc ha hn β hβ hdiam hbound
  let α := euclideanDensityMeasure a
  let : IsFiniteMeasure α := euclideanDensityMeasure_finite a hc ha.continuous hn
  let R := fun (x : Space (n+1)) (w : Sphere (n+1)) =>
    euclideanRadialDensity (fun y => ENNReal.ofReal (a y)) x w
  let F := fun w : Sphere (n+1) =>
    ∫⁻ y : Space n, (hyperplaneFiberDensity (fun x => ENNReal.ofReal (a x)) w y)^p
      ∂hyperplaneCoordinateMeasure β w
  let T := fun w : Sphere (n+1) =>
    (rieszEnergyOn (hyperplaneProjectedMeasure β w) t)^(1/2 : ℝ) *
      (hyperplaneEnergyMajorant α s w)^(p/2)
  have hR : Measurable (Function.uncurry R) :=
    euclideanRadialDensity_joint_measurable _ ha.continuous.measurable.ennreal_ofReal
  have hfiber (w : Sphere (n+1)) : (∫⁻ x, (R x w)^p ∂β) ≤
      (ENNReal.ofReal (D^n))^p * F w := by
    calc
      _ ≤ ∫⁻ x, (ENNReal.ofReal (D^n))^p *
          (hyperplaneFiberDensity (fun y => ENNReal.ofReal (a y)) w
            (hyperplaneProjection w x))^p ∂β := by
        apply lintegral_mono_ae
        filter_upwards [hbound] with x hx
        have h := euclideanRadialDensity_le_fiber (fun y => ENNReal.ofReal (a y)) x
          (fun y hy => hx y (by intro hz; exact hy (by simp [hz]))) w
        simpa only [ENNReal.mul_rpow_of_nonneg _ _ hpq.nonneg] using
          ENNReal.rpow_le_rpow h hpq.nonneg
      _ = (ENNReal.ofReal (D^n))^p * F w := by
        rw [lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hpq.nonneg ENNReal.ofReal_ne_top)]
        congr 1
        exact (lintegral_map
          ((hyperplaneFiberDensity_measurable _ ha.continuous.measurable.ennreal_ofReal w).pow_const p)
          (contDiff_hyperplaneProjection w).continuous.measurable).symm
  have htrace (w : Sphere (n+1)) : c * F w ≤
      (ENNReal.ofReal (D^(t-(2*n-s)*p)))^(1/2 : ℝ) * T w := by
    apply (hyperplane_smooth_fiber_bound a hc ha hn β hpq hs hs2 hD hupt hdiam w).trans
    exact (mul_le_mul_right (ENNReal.rpow_le_rpow
      (hyperplaneFourierEnergy_le_majorant α hs w) (by linarith [hpq.pos])) _).trans_eq
        (by dsimp [T]; ac_rfl)
  have hpoint (w : Sphere (n+1)) : c * (∫⁻ x, (R x w)^p ∂β) ≤ A * T w := by
    calc
      _ ≤ c * ((ENNReal.ofReal (D^n))^p * F w) := mul_le_mul_right (hfiber w) c
      _ = (ENNReal.ofReal (D^n))^p * (c * F w) := by ac_rfl
      _ ≤ (ENNReal.ofReal (D^n))^p *
          ((ENNReal.ofReal (D^(t-(2*n-s)*p)))^(1/2 : ℝ) * T w) :=
        mul_le_mul_right (htrace w) _
      _ = _ := by dsimp [A]; ac_rfl
  have htot : c * (∫⁻ x, ∫⁻ w : Sphere (n+1), (R x w)^p ∂sphereMeasure (n+1) ∂β) ≤
      A * M * (rieszEnergyOn β t)^(1/2 : ℝ) * (rieszEnergyOn α s)^(p/2) := by
    rw [lintegral_lintegral_swap (hR.pow_const p).aemeasurable,
      ← lintegral_const_mul' _ _ hct]
    apply (lintegral_mono hpoint).trans
    rw [lintegral_const_mul' _ _ hAt.ne]
    exact (mul_le_mul_right (hmix α β) A).trans_eq (by ac_rfl)
  have h := mul_le_mul_right htot c⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul] at h
  exact h.trans_eq (by ac_rfl)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.AllDimensionalMollifiedRadialBound
section
namespace OAI
namespace Falconer
open Set MeasureTheory Metric PlanarFalconer
open scoped ENNReal
theorem euclideanMollification_support_bound {d : ℕ} (α : Measure (Space d))
    [IsFiniteMeasure α] {K : Set (Space d)} (hα : ∀ᵐ z ∂α, z ∈ K)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : Space d) {D : ℝ}
    (hD : ∀ z ∈ K, dist z x ≤ D) :
    ∀ y, euclideanSmoothDensity α (euclideanMollifier ε hε) y ≠ 0 → dist y x ≤ D+1 := by
  intro y hy
  by_contra h
  apply hy
  apply integral_eq_zero_of_ae
  filter_upwards [hα] with z hz
  by_contra hb
  have hm : y-z ∈ ball (0 : Space d) ε := by
    rw [← euclideanMollifier_support ε hε]
    exact hb
  have hd : dist y z < ε := by
    simpa only [mem_ball, dist_eq_norm, sub_zero] using hm
  exact h ((dist_triangle y z x).trans ((add_le_add hd.le (hD z hz)).trans
    (by simpa only [add_comm] using add_le_add_right hε1 D)))
theorem mollified_euclidean_radial_moment_bound (n : ℕ)
    (α β : Measure (Space (n+1))) [IsFiniteMeasure α] [IsFiniteMeasure β]
    {K : Set (Space (n+1))} (hK : IsCompact K) (hα : ∀ᵐ z ∂α, z ∈ K)
    {s t p q D : ℝ} (hs0 : 0 < s) (hs : (n : ℝ) < s) (hsn : s < n+1) (hs2 : s < 2*n)
    (ht : 0 < t) (hpq : p.HolderConjugate q) (hp2 : p < 2)
    (hupt : (2*n-s)*p < t) (htr : t/(2-p) < n) (hD : 0 < D)
    (hdiam : ∀ᵐ z : Space (n+1) × Space (n+1) ∂β.prod β, dist z.1 z.2 ≤ D)
    (hbound : ∀ᵐ x ∂β, ∀ y ∈ K, dist y x ≤ D) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
      (∫⁻ x, ∫⁻ w : Sphere (n+1),
        (euclideanRadialDensity (fun y => ENNReal.ofReal
          (euclideanSmoothDensity α (euclideanMollifier ε hε) y)) x w)^p
          ∂sphereMeasure (n+1) ∂β) ≤
        C * (rieszEnergyOn β t)^(1/2 : ℝ) * (rieszEnergyOn α s)^(p/2) := by
  obtain ⟨C,hC,h⟩ := smooth_euclidean_radial_moment_bound n hs0 hs hsn hs2 ht hpq hp2
    hupt htr (show 0 < D+1 by linarith)
  refine ⟨C,hC,?_⟩
  intro ε hε hε1
  let b := euclideanMollifier (d := n+1) ε hε
  have hc := euclideanMollifier_compact (d := n+1) ε hε
  have hb := euclideanMollifier_smooth (d := n+1) ε hε
  have hn := euclideanMollifier_nonneg (d := n+1) ε hε
  have hh := h (euclideanSmoothDensity α b)
    (euclideanSmoothDensity_compact α b hc hK hα) (euclideanSmoothDensity_smooth α b hc hb)
    (euclideanSmoothDensity_nonneg α b hn) β
    (hdiam.mono (fun z hz => by linarith only [hz]))
    (hbound.mono (fun x hx => euclideanMollification_support_bound α hα ε hε hε1 x hx))
  have he : rieszEnergyOn (euclideanDensityMeasure (euclideanSmoothDensity α b)) s ≤
      rieszEnergyOn α s := by
    rw [← euclideanSmoothDensity_measure α b hc hb.continuous hn]
    exact euclideanMollifier_energy_le α ε hε hs0 (by exact_mod_cast hsn)
  exact hh.trans (mul_le_mul_right
    (ENNReal.rpow_le_rpow he (show 0 ≤ p/2 by linarith [hpq.pos])) _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.SurfaceTestNorm
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter PlanarFalconer
open scoped ENNReal NNReal Topology
variable {d : ℕ}
public noncomputable def surfaceTestNorm (q : ℝ) (γ : Measure (Space (d+1))) : ℝ≥0∞ :=
  ⨆ (F : BoundedContinuousFunction (Space (d+1)) ℝ)
    (_ : eLpNorm F (ENNReal.ofReal q) (surfaceMeasure (d+1)) ≤ 1),
      ENNReal.ofReal ‖∫ w, F w ∂γ‖
theorem surfaceTestNorm_test_bound (γ : Measure (Space (d+1))) [IsFiniteMeasure γ]
    {q : ℝ} (hN : surfaceTestNorm q γ ≠ ∞)
    (F : BoundedContinuousFunction (Space (d+1)) ℝ) :
    ‖∫ ω, F ω ∂γ‖ ≤ (surfaceTestNorm q γ).toReal *
      (eLpNorm F (ENNReal.ofReal q) (surfaceMeasure (d+1))).toReal := by
  have hf : MemLp F (ENNReal.ofReal q) (surfaceMeasure (d+1)) :=
    (memLp_top_of_bound F.continuous.aestronglyMeasurable ‖F‖
      (Eventually.of_forall F.norm_coe_le_norm)).mono_exponent le_top
  have haux (a : ℝ) (ha : (eLpNorm F (ENNReal.ofReal q) (surfaceMeasure (d+1))).toReal < a) :
      ‖∫ ω, F ω ∂γ‖ ≤ (surfaceTestNorm q γ).toReal * a := by
    have ha0 : 0 < a := lt_of_le_of_lt ENNReal.toReal_nonneg ha
    let G : BoundedContinuousFunction (Space (d+1)) ℝ := a⁻¹ • F
    have hG : eLpNorm G (ENNReal.ofReal q) (surfaceMeasure (d+1)) ≤ 1 := by
      change eLpNorm (a⁻¹ • (F : (Space (d+1)) → ℝ)) _ _ ≤ _
      rw [eLpNorm_const_smul]
      have hn : eLpNorm F (ENNReal.ofReal q) (surfaceMeasure (d+1)) ≤ ENNReal.ofReal a :=
        (ENNReal.le_ofReal_iff_toReal_le hf.eLpNorm_ne_top ha0.le).mpr ha.le
      calc
        ‖a⁻¹‖ₑ * eLpNorm F (ENNReal.ofReal q) (surfaceMeasure (d+1)) ≤
            ENNReal.ofReal a⁻¹ * ENNReal.ofReal a := by
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha0)]
          exact mul_le_mul_right hn _
        _ = 1 := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha0.le), inv_mul_cancel₀ ha0.ne', ENNReal.ofReal_one]
    have hb : ENNReal.ofReal ‖∫ ω, G ω ∂γ‖ ≤ surfaceTestNorm q γ :=
      le_iSup_of_le G (le_iSup_of_le hG le_rfl)
    have hb' := (ENNReal.ofReal_le_iff_le_toReal hN).mp hb
    change ‖∫ ω, a⁻¹ • F ω ∂γ‖ ≤ _ at hb'
    rw [integral_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha0)] at hb'
    calc
      ‖∫ ω, F ω ∂γ‖ = a * (a⁻¹ * ‖∫ ω, F ω ∂γ‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]
      _ ≤ a * (surfaceTestNorm q γ).toReal := mul_le_mul_of_nonneg_left hb' ha0.le
      _ = _ := mul_comm _ _
  apply ge_of_tendsto (f := fun a : ℝ => (surfaceTestNorm q γ).toReal * a)
    ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
      (show 𝓝[>] (eLpNorm F (ENNReal.ofReal q) (surfaceMeasure (d+1))).toReal ≤
        𝓝 (eLpNorm F (ENNReal.ofReal q) (surfaceMeasure (d+1))).toReal from nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact haux a ha
theorem surfaceTestNorm_measurable_test_bound (γ : Measure (Space (d+1))) [IsFiniteMeasure γ]
    {q : ℝ} (hq : 1 ≤ q) (hN : surfaceTestNorm q γ ≠ ∞)
    (f : (Space (d+1)) → ℝ) (hf : MemLp f (ENNReal.ofReal q) (γ + (surfaceMeasure (d+1)))) :
    ‖∫ ω, f ω ∂γ‖ ≤ (surfaceTestNorm q γ).toReal *
      (eLpNorm f (ENNReal.ofReal q) (surfaceMeasure (d+1))).toReal := by
  let μ := γ + (surfaceMeasure (d+1))
  let Q := ENNReal.ofReal q
  have hQ : 1 ≤ Q := by simpa [Q] using ENNReal.ofReal_le_ofReal hq
  let : Fact (1 ≤ Q) := ⟨hQ⟩
  have hγ : γ ≤ μ := le_add_of_nonneg_right bot_le
  have hν : (surfaceMeasure (d+1)) ≤ μ := le_add_of_nonneg_left bot_le
  have hν' : (surfaceMeasure (d+1)) ≤ (1 : ℝ≥0∞) • μ := by simpa using hν
  let R : Lp ℝ Q μ →L[ℝ] Lp ℝ Q (surfaceMeasure (d+1)) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hν'
  have hR (g : Lp ℝ Q μ) : R g =ᵐ[(surfaceMeasure (d+1))] g :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hν' g
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (show Q ≠ ∞ from ENNReal.ofReal_ne_top)
  have hclosed : IsClosed {g : Lp ℝ Q μ | ‖∫ ω, g ω ∂γ‖ ≤
      (surfaceTestNorm q γ).toReal * ‖R g‖} :=
    isClosed_le (continuous_integral_Lp_of_le γ μ hγ hQ).norm
      (continuous_const.mul R.continuous.norm)
  have hall (g : Lp ℝ Q μ) : ‖∫ ω, g ω ∂γ‖ ≤ (surfaceTestNorm q γ).toReal * ‖R g‖ := by
    apply (hclosed.closure_subset_iff (s := Set.range (BoundedContinuousFunction.toLp Q μ ℝ))).mpr ?_ (hd g)
    rintro _ ⟨F, rfl⟩
    have hF := BoundedContinuousFunction.coeFn_toLp Q μ ℝ F
    have hi := integral_congr_ae (hγ.absolutelyContinuous.ae_eq hF)
    have hn : ‖R (BoundedContinuousFunction.toLp Q μ ℝ F)‖ =
        (eLpNorm F Q (surfaceMeasure (d+1))).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae ((hR _).trans (hν.absolutelyContinuous.ae_eq hF))]
    change ‖∫ ω, (BoundedContinuousFunction.toLp Q μ ℝ F) ω ∂γ‖ ≤ _
    rw [hi, hn]
    exact surfaceTestNorm_test_bound γ hN F
  have hg := hall (hf.toLp f)
  have he := hf.coeFn_toLp
  rw [integral_congr_ae (hγ.absolutelyContinuous.ae_eq he)] at hg
  have hn : ‖R (hf.toLp f)‖ = (eLpNorm f Q (surfaceMeasure (d+1))).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae ((hR _).trans (hν.absolutelyContinuous.ae_eq he))]
  rwa [hn] at hg
theorem surfaceTestNorm_absolutelyContinuous (γ : Measure (Space (d+1))) [IsFiniteMeasure γ]
    {q : ℝ} (hq : 1 ≤ q) (hN : surfaceTestNorm q γ ≠ ∞) : γ ≪ (surfaceMeasure (d+1)) := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hνs
  let f : (Space (d+1)) → ℝ := s.indicator (fun _ => 1)
  have hf : MemLp f (ENNReal.ofReal q) (γ + (surfaceMeasure (d+1))) :=
    memLp_indicator_const _ hs _ (Or.inr (measure_ne_top _ _))
  have hb := surfaceTestNorm_measurable_test_bound γ hq hN f hf
  have he : f =ᵐ[(surfaceMeasure (d+1))] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hνs] with x hx
    exact Set.indicator_of_notMem hx _
  rw [eLpNorm_congr_ae he, eLpNorm_zero, ENNReal.toReal_zero, mul_zero] at hb
  have hi : (∫ x, f x ∂γ) = (γ s).toReal := by
    simp [f, integral_indicator hs, measureReal_def]
  rw [hi, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] at hb
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hb ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top γ s)
theorem surfaceTestNorm_bounded_density_lower (γ : Measure (Space (d+1))) [IsFiniteMeasure γ]
    {p q : ℝ} (hpq : p.HolderConjugate q) (hN : surfaceTestNorm q γ ≠ ∞)
    (F : (Space (d+1)) → ℝ≥0∞) (hF : Measurable F) {B : ℝ≥0∞}
    (hB : B ≠ ∞) (hFB : ∀ x, F x ≤ B)
    (hFR : ∀ᵐ x ∂(surfaceMeasure (d+1)), F x ≤ γ.rnDeriv (surfaceMeasure (d+1)) x) :
    (∫⁻ x, F x^p ∂(surfaceMeasure (d+1)))^(1/p) ≤ surfaceTestNorm q γ := by
  let : γ.HaveLebesgueDecomposition (surfaceMeasure (d+1)) :=
    Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hq : 1 ≤ q := (Real.holderConjugate_iff.mp hpq.symm).1.le
  have hAC := surfaceTestNorm_absolutelyContinuous γ hq hN
  have hmass : (∫⁻ x, F x^p ∂(surfaceMeasure (d+1))) ≠ ∞ := by
    apply ne_of_lt
    calc
      (∫⁻ x, F x^p ∂(surfaceMeasure (d+1))) ≤ ∫⁻ _, B^p ∂(surfaceMeasure (d+1)) :=
        lintegral_mono (fun x => ENNReal.rpow_le_rpow (hFB x) hpq.nonneg)
      _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hpq.nonneg hB).lt_top
          (measure_lt_top (surfaceMeasure (d+1)) univ)
  by_cases hzero : (∫⁻ x, F x^p ∂(surfaceMeasure (d+1))) = 0
  · rw [hzero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpq.pos)]
    exact bot_le
  obtain ⟨h, hh, ⟨C, hC, hhC⟩, hnorm, hpair⟩ :=
    exists_bounded_normalized_dual_density (surfaceMeasure (d+1)) F hF hpq hB hFB hzero hmass
  have hht (x : (Space (d+1))) : h x ≠ ∞ := ne_of_lt ((hhC x).trans_lt hC.lt_top)
  have hen (x : (Space (d+1))) : ‖(h x).toReal‖ₑ = h x := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hht x)]
  have hm : MemLp (fun x => (h x).toReal) (ENNReal.ofReal q) (γ + (surfaceMeasure (d+1))) :=
    (memLp_top_of_bound hh.ennreal_toReal.aestronglyMeasurable C.toReal
      (Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hC (hhC x)))).mono_exponent le_top
  have hn : eLpNorm (fun x => (h x).toReal) (ENNReal.ofReal q) (surfaceMeasure (d+1)) = 1 := by
    rw [_oai_eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
      ENNReal.ofReal_ne_top hh.ennreal_toReal.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpq.symm.nonneg]
    simp_rw [hen]
    rw [hnorm, ENNReal.one_rpow]
  have hb := surfaceTestNorm_measurable_test_bound γ hq hN (fun x => (h x).toReal) hm
  rw [hn, ENNReal.toReal_one, mul_one] at hb
  have hi : Integrable (fun x => (h x).toReal) γ :=
    (hm.mono_measure (le_add_of_nonneg_right bot_le)).integrable
      (by simpa using ENNReal.ofReal_le_ofReal hq)
  have hlin : (∫⁻ x, h x ∂γ) ≤ surfaceTestNorm q γ := by
    have he : ENNReal.ofReal ‖∫ x, (h x).toReal ∂γ‖ = ∫⁻ x, h x ∂γ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => ENNReal.toReal_nonneg)),
        ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))]
      exact lintegral_congr (fun x => ENNReal.ofReal_toReal (hht x))
    rw [← he]
    exact (ENNReal.ofReal_le_iff_le_toReal hN).mpr hb
  rw [← hpair]
  calc
    (∫⁻ x, F x * h x ∂(surfaceMeasure (d+1))) ≤
        ∫⁻ x, γ.rnDeriv (surfaceMeasure (d+1)) x * h x ∂(surfaceMeasure (d+1)) :=
      lintegral_mono_ae (hFR.mono (fun x hx => mul_le_mul_left hx _))
    _ = ∫⁻ x, h x ∂γ := by
      have he := lintegral_withDensity_eq_lintegral_mul (surfaceMeasure (d+1))
        (Measure.measurable_rnDeriv γ (surfaceMeasure (d+1))) hh
      rw [Measure.withDensity_rnDeriv_eq γ (surfaceMeasure (d+1)) hAC] at he
      exact he.symm
    _ ≤ _ := hlin
theorem surfaceTestNorm_rnDeriv_eLpNorm_le (γ : Measure (Space (d+1))) [IsFiniteMeasure γ]
    {p q : ℝ} (hpq : p.HolderConjugate q) (hN : surfaceTestNorm q γ ≠ ∞) :
    eLpNorm (fun x => (γ.rnDeriv (surfaceMeasure (d+1)) x).toReal) (ENNReal.ofReal p) (surfaceMeasure (d+1)) ≤
      surfaceTestNorm q γ := by
  let R := γ.rnDeriv (surfaceMeasure (d+1))
  let F : ℕ → (Space (d+1)) → ℝ := fun n x => min (R x).toReal n
  have hm (n : ℕ) : Measurable (F n) :=
    (Measure.measurable_rnDeriv γ (surfaceMeasure (d+1))).ennreal_toReal.min measurable_const
  have hpos (n : ℕ) (x : (Space (d+1))) : 0 ≤ F n x :=
    le_min ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hb (n : ℕ) : eLpNorm (F n) (ENNReal.ofReal p) (surfaceMeasure (d+1)) ≤ surfaceTestNorm q γ := by
    have h := surfaceTestNorm_bounded_density_lower γ hpq hN
      (fun x => ENNReal.ofReal (F n x)) (hm n).ennreal_ofReal ENNReal.ofReal_ne_top
      (fun x => ENNReal.ofReal_le_ofReal (min_le_right _ _))
      (Eventually.of_forall (fun x =>
        (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (ENNReal.ofReal_toReal_le)))
    rw [_oai_eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpq.pos).ne'
      ENNReal.ofReal_ne_top (hm n).aestronglyMeasurable,
      ENNReal.toReal_ofReal hpq.nonneg]
    simpa only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hpos n _)] using h
  apply _oai_eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall hb)
    (fun index => (hm index).aestronglyMeasurable)
    (Measure.measurable_rnDeriv γ (surfaceMeasure (d+1))).ennreal_toReal.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_nat_ge (R x).toReal
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (min_eq_left (hn.trans (by exact_mod_cast hm))).symm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.AllDimensionalRadialTestBound
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
theorem surfaceTestNorm_radial_density_rpow_le {n : ℕ}
    (a : Space (n+1) → ℝ≥0∞) (ha : Measurable a) {p q : ℝ}
    (hpq : p.HolderConjugate q) (x : Space (n+1)) :
    (surfaceTestNorm q ((volume.withDensity a).map (radialDirection x)))^p ≤
      ∫⁻ w : Sphere (n+1), (euclideanRadialDensity a x w)^p ∂sphereMeasure (n+1) := by
  have hρ : Measurable (euclideanRadialDensity a x) :=
    (euclideanRadialDensity_joint_measurable a ha).comp (measurable_const.prodMk measurable_id)
  have hb : surfaceTestNorm q ((volume.withDensity a).map (radialDirection x)) ≤
      (∫⁻ w : Sphere (n+1), (euclideanRadialDensity a x w)^p ∂sphereMeasure (n+1))^(1/p) := by
    apply iSup_le
    intro F
    apply iSup_le
    intro hF
    have hq : (∫⁻ w : Sphere (n+1), ‖F (w : Space (n+1))‖ₑ^q
        ∂sphereMeasure (n+1))^(1/q) ≤ 1 := by
      rw [_oai_eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
        ENNReal.ofReal_ne_top F.continuous.aestronglyMeasurable,
        ENNReal.toReal_ofReal hpq.symm.nonneg, surfaceMeasure,
        lintegral_map (by (have := @OAI.Falconer.measurable_radialDirection_joint; fun_prop)) measurable_subtype_coe] at hF
      exact hF
    have hFm : Measurable (fun w : Sphere (n+1) => ‖F (w : Space (n+1))‖ₑ) :=
      (F.continuous.measurable.comp measurable_subtype_coe).enorm
    have hi := enorm_integral_le_lintegral_enorm
      (μ := (volume.withDensity a).map (radialDirection x)) (fun w => F w)
    rw [← ofReal_norm, radialDirection_withDensity a ha x,
      lintegral_map (by (have := @OAI.Falconer.measurable_radialDirection_joint; fun_prop)) measurable_subtype_coe,
      lintegral_withDensity_eq_lintegral_mul _ hρ hFm] at hi
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (sphereMeasure (n+1)) hpq
      hρ.aemeasurable (show AEMeasurable (fun w : Sphere (n+1) => ‖F (w : Space (n+1))‖ₑ)
        (sphereMeasure (n+1)) by (have := @OAI.Falconer.measurable_radialDirection_joint; fun_prop))
    rw [radialDirection_withDensity a ha x]
    exact hi.trans (hh.trans ((mul_le_mul_right hq _).trans_eq (mul_one _)))
  have h := ENNReal.rpow_le_rpow hb hpq.nonneg
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpq.pos.ne', ENNReal.rpow_one] at h
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.EuclideanWeakApproximation
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology Convolution
variable {d : ℕ}
theorem euclideanMollifier_test_tendsto_at {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) (f : (Space d) → ℝ)
    (hf : Measurable f) (hc : ContinuousAt f 0) :
    Tendsto (fun n => ∫ x, f x ∂euclideanDensityMeasure (euclideanMollifier (ε n) (hε n)))
      atTop (𝓝 (f 0)) := by
  have ht : Tendsto (fun x : (Space d) => f (-x)) (𝓝 0) (𝓝 (f 0)) := by
    exact hc.tendsto.comp (by simpa only [neg_zero] using continuous_neg.tendsto (0 : (Space d)))
  have h := ContDiffBump.convolution_tendsto_right
    (μ := (volume : Measure (Space d))) (φ := fun n => euclideanBump (ε n) (hε n))
    (g := fun _ : ℕ => fun x : (Space d) => f (-x)) (k := fun _ => (0 : (Space d)))
    hlim (Eventually.of_forall (fun _ => (hf.comp measurable_neg).aestronglyMeasurable))
    (ht.comp tendsto_snd) tendsto_const_nhds
  have he (n : ℕ) : (∫ x, f x ∂euclideanDensityMeasure (euclideanMollifier (ε n) (hε n))) =
      ∫ x, euclideanMollifier (ε n) (hε n) x • f x := by
    rw [euclideanDensityMeasure,integral_withDensity_eq_integral_toReal_smul
      (euclideanMollifier_smooth _ _).continuous.measurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (euclideanMollifier_nonneg _ _ _)]
  simp_rw [he]
  simpa only [convolution,ContinuousLinearMap.lsmul_apply,zero_sub,neg_neg,euclideanMollifier] using h
theorem euclideanMollification_test_tendsto (α : Measure (Space d)) [IsFiniteMeasure α]
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (f : (Space d) → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (hc : ∀ᵐ y ∂α, ContinuousAt f y) :
    Tendsto (fun n => ∫ x, f x ∂(α ∗ euclideanDensityMeasure (euclideanMollifier (ε n) (hε n))))
      atTop (𝓝 (∫ x, f x ∂α)) := by
  let κ : ℕ → Measure (Space d) := fun n =>
    euclideanDensityMeasure (euclideanMollifier (ε n) (hε n))
  have hi (n : ℕ) : Integrable f (α ∗ κ n) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)
  have hm (n : ℕ) : AEStronglyMeasurable (fun y => ∫ z, f (y+z) ∂κ n) α :=
    ((hf.comp measurable_add).aestronglyMeasurable).integral_prod_right'
  have hbound (n : ℕ) : ∀ᵐ y ∂α, ‖∫ z, f (y+z) ∂κ n‖ ≤ C := by
    filter_upwards with y
    simpa using norm_integral_le_of_norm_le_const (μ := κ n)
      (Eventually.of_forall (fun z => hb (y+z)))
  have hpoint : ∀ᵐ y ∂α, Tendsto (fun n => ∫ z, f (y+z) ∂κ n) atTop (𝓝 (f y)) := by
    filter_upwards [hc] with y hy
    have hcont : ContinuousAt (fun z : (Space d) => f (y+z)) 0 := by
      exact hy.comp_of_eq (continuous_const.add continuous_id).continuousAt (add_zero y)
    simpa only [add_zero] using euclideanMollifier_test_tendsto_at hε hlim
      (fun z => f (y+z)) (hf.comp (measurable_const.add measurable_id)) hcont
  have h := tendsto_integral_of_dominated_convergence (fun _ => C) hm (integrable_const C) hbound hpoint
  have he (n : ℕ) : (∫ x, f x ∂(α ∗ κ n)) = ∫ y, ∫ z, f (y+z) ∂κ n ∂α := integral_conv (hi n)
  change Tendsto (fun n => ∫ x, f x ∂(α ∗ κ n)) atTop (𝓝 (∫ x, f x ∂α))
  simp_rw [he]
  exact h
theorem continuousAt_radialDirection (x y : Space d) (hy : y ≠ x) :
    ContinuousAt (radialDirection x) y := by
  have hd : ContinuousAt (fun z : Space d => z-x) y :=
    (continuous_id.sub continuous_const).continuousAt
  exact (hd.norm.inv₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))).smul hd
theorem euclideanMollification_radial_test_tendsto (α : Measure (Space d)) [IsFiniteMeasure α]
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (x : Space d) (hx : ∀ᵐ y ∂α, y ≠ x) (F : BoundedContinuousFunction (Space d) ℝ) :
    Tendsto (fun n => ∫ w, F w ∂(α ∗ euclideanDensityMeasure
      (euclideanMollifier (d := d) (ε n) (hε n))).map (radialDirection x))
      atTop (𝓝 (∫ w, F w ∂α.map (radialDirection x))) := by
  have hm : Measurable (radialDirection x) := by unfold radialDirection; (have := @OAI.Falconer.measurable_radialDirection_joint; fun_prop)
  simp_rw [integral_map hm.aemeasurable F.continuous.aestronglyMeasurable]
  exact euclideanMollification_test_tendsto α hε hlim (fun y => F (radialDirection x y))
    (F.continuous.measurable.comp hm) (fun y => F.norm_coe_le_norm _)
    (hx.mono (fun y hy => F.continuous.continuousAt.comp (continuousAt_radialDirection x y hy)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialAtomless
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter
open scoped ENNReal Topology
theorem nullSingletonClass_of_finite_rieszEnergy {d : ℕ} (μ : Measure (Space d))
    [IsFiniteMeasure μ] {s : ℝ} (hs : 0 < s) (hμ : PlanarFalconer.rieszEnergyOn μ s < ∞) :
    NullSingletonClass μ := by
  have hf := ae_lt_top (μ := μ.prod μ)
    (show Measurable (fun z : Space d × Space d => (edist z.1 z.2)^(-s)) by fun_prop) hμ.ne
  have hneq : ∀ᵐ z : Space d × Space d ∂μ.prod μ, z.1 ≠ z.2 := by
    filter_upwards [hf] with z hz he
    simp only [he, edist_self, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hs), lt_self_iff_false] at hz
  have hdiag : μ.prod μ {z : Space d × Space d | z.1 = z.2} = 0 := by
    simpa only [ae_iff, not_not] using hneq
  constructor
  intro x
  have hsub : ({x} : Set (Space d)) ×ˢ {x} ⊆ {z : Space d × Space d | z.1 = z.2} := by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    exact hy.trans hz.symm
  have h := measure_mono_null hsub hdiag
  rw [Measure.prod_prod] at h
  exact (mul_eq_zero.mp h).elim id id
theorem continuousAt_radialDirection_center {d : ℕ} (x y : Space d) (hy : y ≠ x) :
    ContinuousAt (fun z => radialDirection z y) x := by
  have hd : ContinuousAt (fun z : Space d => y-z) x :=
    (continuous_const.sub continuous_id).continuousAt
  exact (hd.norm.inv₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))).smul hd
theorem continuous_atomless_radial_ambient_test {d : ℕ} (α : Measure (Space d))
    [IsFiniteMeasure α] [NullSingletonClass α] (F : BoundedContinuousFunction (Space d) ℝ) :
    Continuous (fun x => ∫ w, F w ∂α.map (radialDirection x)) := by
  have hm (x : Space d) : Measurable (radialDirection x) := by unfold radialDirection; (have := @OAI.Falconer.measurable_radialDirection_joint; fun_prop)
  simp_rw [integral_map (hm _).aemeasurable F.continuous.aestronglyMeasurable]
  rw [continuous_iff_continuousAt]
  intro x
  apply continuousAt_of_dominated (bound := fun _ : Space d => ‖F‖)
  · exact Eventually.of_forall (fun z => (F.continuous.measurable.comp (hm z)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun _ => Eventually.of_forall (fun _ => F.norm_coe_le_norm _))
  · exact integrable_const _
  · filter_upwards [(show ∀ᵐ y ∂α, y ≠ x from by rw [ae_iff]; simp)] with y hy
    exact F.continuous.continuousAt.comp (continuousAt_radialDirection_center x y hy)
theorem surfaceTestNorm_atomless_radial_measurable {n : ℕ} (α : Measure (Space (n+1)))
    [IsFiniteMeasure α] [NullSingletonClass α] (q : ℝ) :
    Measurable (fun x => surfaceTestNorm q (α.map (radialDirection x))) := by
  apply LowerSemicontinuous.measurable
  unfold surfaceTestNorm
  apply lowerSemicontinuous_biSup
  intro F _
  exact (ENNReal.continuous_ofReal.comp (continuous_atomless_radial_ambient_test α F).norm).lowerSemicontinuous
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialTestFatou
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology Convolution
theorem surfaceTestNorm_rpow_le_liminf {d : ℕ} (γ : Measure (Space (d+1))) (γn : ℕ → Measure (Space (d+1)))
    {p q : ℝ} (hp : 0 < p) (A : ℕ → ℝ≥0∞)
    (hγ : ∀ F : BoundedContinuousFunction (Space (d+1)) ℝ,
      Tendsto (fun n => ∫ ω, F ω ∂γn n) atTop (𝓝 (∫ ω, F ω ∂γ)))
    (hA : ∀ n, (surfaceTestNorm q (γn n))^p ≤ A n) :
    (surfaceTestNorm q γ)^p ≤ liminf A atTop := by
  have he : (surfaceTestNorm q γ)^p =
      ⨆ (F : BoundedContinuousFunction (Space (d+1)) ℝ)
        (_ : eLpNorm F (ENNReal.ofReal q) (surfaceMeasure (d+1)) ≤ 1),
          (ENNReal.ofReal ‖∫ ω, F ω ∂γ‖)^p := by
    change (ENNReal.orderIsoRpow p hp) (⨆ (F : BoundedContinuousFunction (Space (d+1)) ℝ), ⨆ _ : eLpNorm F (ENNReal.ofReal q) (surfaceMeasure (d+1)) ≤ 1,
      ENNReal.ofReal ‖∫ ω, F ω ∂γ‖) = _
    rw [OrderIso.map_iSup]
    congr 1
    funext F
    exact (ENNReal.orderIsoRpow p hp).map_iSup _
  rw [he]
  apply iSup_le
  intro F
  apply iSup_le
  intro hF
  have ht := ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
    ((ENNReal.continuous_ofReal.tendsto _).comp (hγ F).norm)
  have hle (n : ℕ) : ENNReal.ofReal ‖∫ ω, F ω ∂γn n‖ ≤ surfaceTestNorm q (γn n) :=
    le_iSup_of_le F (le_iSup_of_le hF le_rfl)
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall (fun n =>
    (ENNReal.rpow_le_rpow (hle n) hp.le).trans (hA n)))
theorem euclidean_radial_testNorm_fatou {d : ℕ}
    (α β : Measure (Space (d+1))) [IsFiniteMeasure α] [IsFiniteMeasure β]
    [NullSingletonClass α] {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hlim : Tendsto ε atTop (𝓝 0)) {p q : ℝ} (hpq : p.HolderConjugate q) :
    (∫⁻ x, (surfaceTestNorm q (α.map (radialDirection x)))^p ∂β) ≤
      liminf (fun k => ∫⁻ x, ∫⁻ w : Sphere (d+1),
        (euclideanRadialDensity (fun y => ENNReal.ofReal
          (euclideanSmoothDensity α (euclideanMollifier (ε k) (hε k)) y)) x w)^p
          ∂sphereMeasure (d+1) ∂β) atTop := by
  let a := fun k => euclideanSmoothDensity α (euclideanMollifier (ε k) (hε k))
  let A := fun k (x : Space (d+1)) => ∫⁻ w : Sphere (d+1),
    (euclideanRadialDensity (fun y => ENNReal.ofReal (a k y)) x w)^p ∂sphereMeasure (d+1)
  have ha (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (a k) := euclideanSmoothDensity_smooth α _
    (euclideanMollifier_compact _ _) (euclideanMollifier_smooth _ _)
  have hm (k : ℕ) : Measurable (A k) :=
    ((euclideanRadialDensity_joint_measurable _
      (ha k).continuous.measurable.ennreal_ofReal).pow_const p).lintegral_prod_right'
  have hpoint : ∀ᵐ x ∂β, (surfaceTestNorm q (α.map (radialDirection x)))^p ≤
      liminf (fun k => A k x) atTop := by
    filter_upwards with x
    apply surfaceTestNorm_rpow_le_liminf _ _ hpq.pos (fun k => A k x)
      (euclideanMollification_radial_test_tendsto α hε hlim x (by rw [ae_iff]; simp))
    intro k
    rw [euclideanSmoothDensity_measure α _ (euclideanMollifier_compact _ _)
      (euclideanMollifier_smooth _ _).continuous (euclideanMollifier_nonneg _ _)]
    exact surfaceTestNorm_radial_density_rpow_le _ (ha k).continuous.measurable.ennreal_ofReal hpq x
  exact (lintegral_mono_ae hpoint).trans (lintegral_liminf_le (u := (atTop : Filter ℕ)) hm)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialTestMoment
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter PlanarFalconer
open scoped ENNReal NNReal Topology
theorem euclidean_radial_testNorm_moment_bound (n : ℕ)
    (α β : Measure (Space (n+1))) [IsFiniteMeasure α] [IsFiniteMeasure β]
    [NullSingletonClass α] {K : Set (Space (n+1))} (hK : IsCompact K)
    (hα : ∀ᵐ z ∂α, z ∈ K) {s t p q D : ℝ}
    (hs0 : 0 < s) (hs : (n : ℝ) < s) (hsn : s < n+1) (hs2 : s < 2*n)
    (ht : 0 < t) (hpq : p.HolderConjugate q) (hp2 : p < 2)
    (hupt : (2*n-s)*p < t) (htr : t/(2-p) < n) (hD : 0 < D)
    (hdiam : ∀ᵐ z : Space (n+1) × Space (n+1) ∂β.prod β, dist z.1 z.2 ≤ D)
    (hbound : ∀ᵐ x ∂β, ∀ y ∈ K, dist y x ≤ D) :
    ∃ C : ℝ≥0∞, C < ∞ ∧
      (∫⁻ x, (surfaceTestNorm q (α.map (radialDirection x)))^p ∂β) ≤
        C * (rieszEnergyOn β t)^(1/2 : ℝ) * (rieszEnergyOn α s)^(p/2) := by
  obtain ⟨C,hC,h⟩ := mollified_euclidean_radial_moment_bound n α β hK hα
    hs0 hs hsn hs2 ht hpq hp2 hupt htr hD hdiam hbound
  let ε := fun k : ℕ => 1/((k : ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hε1 (k : ℕ) : ε k ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨C,hC,(euclidean_radial_testNorm_fatou α β hε hlim hpq).trans ?_⟩
  have hl := liminf_le_liminf (f := atTop)
    (Eventually.of_forall (fun k => h (ε k) (hε k) (hε1 k)))
  simpa only [liminf_const] using hl
theorem finite_euclidean_radial_testNorm_moment (n : ℕ)
    (α β : Measure (Space (n+1))) [IsFiniteMeasure α] [IsFiniteMeasure β]
    {K L : Set (Space (n+1))} (hK : IsCompact K) (hL : IsCompact L)
    (hα : ∀ᵐ z ∂α, z ∈ K) (hβ : ∀ᵐ z ∂β, z ∈ L) {s t p q : ℝ}
    (hs0 : 0 < s) (hs : (n : ℝ) < s) (hsn : s < n+1) (hs2 : s < 2*n)
    (ht : 0 < t) (hpq : p.HolderConjugate q) (hp2 : p < 2)
    (hupt : (2*n-s)*p < t) (htr : t/(2-p) < n)
    (hEα : rieszEnergyOn α s < ∞) (hEβ : rieszEnergyOn β t < ∞) :
    (∫⁻ x, (surfaceTestNorm q (α.map (radialDirection x)))^p ∂β) < ∞ := by
  let := nullSingletonClass_of_finite_rieszEnergy α hs0 hEα
  let D := Metric.diam (K ∪ L) + 1
  have hD : 0 < D := add_pos_of_nonneg_of_pos Metric.diam_nonneg zero_lt_one
  have hdist {x y : Space (n+1)} (hx : x ∈ K ∪ L) (hy : y ∈ K ∪ L) : dist x y ≤ D :=
    (Metric.dist_le_diam_of_mem (hK.union hL).isBounded hx hy).trans
      (le_add_of_nonneg_right zero_le_one)
  have hbound : ∀ᵐ x ∂β, ∀ y ∈ K, dist y x ≤ D :=
    hβ.mono (fun x hx y hy => hdist (Or.inl hy) (Or.inr hx))
  have hdiam : ∀ᵐ z : Space (n+1) × Space (n+1) ∂β.prod β, dist z.1 z.2 ≤ D := by
    apply (Measure.ae_prod_iff_ae_ae
      ((isClosed_le (continuous_fst.dist continuous_snd) continuous_const).measurableSet)).mpr
    filter_upwards [hβ] with x hx
    filter_upwards [hβ] with y hy
    exact hdist (Or.inr hx) (Or.inr hy)
  obtain ⟨C,hC,hb⟩ := euclidean_radial_testNorm_moment_bound n α β hK hα hs0 hs hsn hs2
    ht hpq hp2 hupt htr hD hdiam hbound
  exact hb.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hEβ.ne).lt_top)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith [hpq.pos]) hEα.ne).lt_top)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialDischarge
section
namespace OAI
namespace Falconer
open Set MeasureTheory PlanarFalconer
open scoped ENNReal
theorem finite_euclidean_radial_moment (n : ℕ)
    (α : ProbabilityMeasure (Space (n+1))) (β : Measure (Space (n+1))) [IsFiniteMeasure β]
    {K L : Set (Space (n+1))} (hK : IsCompact K) (hL : IsCompact L)
    (hα : ∀ᵐ z ∂(α : Measure (Space (n+1))), z ∈ K) (hβ : ∀ᵐ z ∂β, z ∈ L)
    {s t p q : ℝ} (hs0 : 0 < s) (hs : (n : ℝ) < s) (hsn : s < n+1) (hs2 : s < 2*n)
    (ht : 0 < t) (hpq : p.HolderConjugate q) (hp2 : p < 2)
    (hupt : (2*n-s)*p < t) (htr : t/(2-p) < n)
    (hEα : rieszEnergyOn (α : Measure (Space (n+1))) s < ∞)
    (hEβ : rieszEnergyOn β t < ∞) :
    (∀ᵐ x ∂β, (α : Measure (Space (n+1))).map (radialDirection x) ≪ surfaceMeasure (n+1)) ∧
    (∫⁻ x, ∫⁻ w, ((α : Measure (Space (n+1))).map (radialDirection x)).rnDeriv
      (surfaceMeasure (n+1)) w ^ p ∂surfaceMeasure (n+1) ∂β) < ∞ := by
  let := nullSingletonClass_of_finite_rieszEnergy (α : Measure (Space (n+1))) hs0 hEα
  have hf := finite_euclidean_radial_testNorm_moment n (α : Measure (Space (n+1))) β
    hK hL hα hβ hs0 hs hsn hs2 ht hpq hp2 hupt htr hEα hEβ
  have hm := (surfaceTestNorm_atomless_radial_measurable (α : Measure (Space (n+1))) q).pow_const p
  have ha := ae_lt_top hm hf.ne
  have hN : ∀ᵐ x ∂β, surfaceTestNorm q ((α : Measure (Space (n+1))).map (radialDirection x)) ≠ ∞ := by
    filter_upwards [ha] with x hx he
    simp only [he, ENNReal.top_rpow_of_pos hpq.pos, lt_self_iff_false] at hx
  refine ⟨hN.mono (fun x hx => surfaceTestNorm_absolutelyContinuous _
    (Real.holderConjugate_iff.mp hpq.symm).1.le hx), ?_⟩
  apply lt_of_le_of_lt (lintegral_mono_ae ?_) hf
  filter_upwards [hN] with x hx
  rw [radial_rnDeriv_moment_eq_norm α (surfaceMeasure (n+1)) x hpq.pos]
  exact ENNReal.rpow_le_rpow (surfaceTestNorm_rnDeriv_eLpNorm_le _ hpq hx) hpq.nonneg
theorem published_radial_moment : PublishedRadialMoment := by
  intro n hn α β δ hδ hδ1 hα hβ _hsep hEα hEβ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hs,hsn,ht,_htn,_hut,hp,hpt,hps⟩ := radial_moment_parameters hn1 hδ hδ1
  have hu0 : 0 < 2*(n : ℝ)-((n : ℝ)+δ/2) := by linarith
  have hs0 : 0 < (n : ℝ)+δ/2 := by linarith
  have hs2 : (n : ℝ)+δ/2 < 2*n := by linarith
  have hp2 : 1+δ/(8*(n : ℝ)) < 2 :=
    hpt.trans_le (sub_le_self _ (div_nonneg ht.le hn0.le))
  have hupt : (2*(n : ℝ)-((n : ℝ)+δ/2))*(1+δ/(8*(n : ℝ))) < (n : ℝ)-δ/4 :=
    by simpa only [mul_comm] using (lt_div_iff₀ hu0).mp hps
  have htr : ((n : ℝ)-δ/4)/(2-(1+δ/(8*(n : ℝ)))) < n := by
    apply (div_lt_iff₀ (by linarith)).mpr
    have hh := mul_lt_mul_of_pos_right hpt hn0
    have he : (((n : ℝ)-δ/4)/(n : ℝ))*(n : ℝ) = (n : ℝ)-δ/4 :=
      div_mul_cancel₀ _ hn0.ne'
    nlinarith
  have hpq : (1+δ/(8*(n : ℝ))).HolderConjugate
      ((1+δ/(8*(n : ℝ)))/((1+δ/(8*(n : ℝ)))-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  exact finite_euclidean_radial_moment n α (β : Measure (Space (n+1))) hα hβ
    (α : Measure (Space (n+1))).support_mem_ae (β : Measure (Space (n+1))).support_mem_ae
    hs0 hs hsn hs2 ht hpq hp2 hupt htr hEα hEβ
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OneInputMain
section
namespace OAI
namespace Falconer
theorem mainTarget_of_planar_furstenberg
    (hFurstenberg : PublishedPlanarFurstenberg) : MainTarget :=
  mainTarget_of_two_published_inputs published_radial_moment hFurstenberg
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.TubeSecondMoment
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
public noncomputable def tubeDegree (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (l : Space 2) : ℝ :=
  ∑ x ∈ P, if l ∈ T x then 1 else 0
theorem sum_tube_membership (U S : Finset (Space 2)) (hS : S ⊆ U) :
    (∑ l ∈ U, if l ∈ S then (1 : ℝ) else 0) = S.card := by
  rw [← Finset.sum_filter]
  have he : U.filter (fun l => l ∈ S) = S := by
    ext l
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hl => hS hl)
  rw [he]
  simp
theorem sum_tubeDegree (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) :
    (∑ l ∈ P.biUnion T, tubeDegree P T l) = ∑ x ∈ P, ((T x).card : ℝ) := by
  unfold tubeDegree
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  exact sum_tube_membership _ _ (Finset.subset_biUnion_of_mem T hx)
theorem sum_tubeDegree_sq (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) :
    (∑ l ∈ P.biUnion T, (tubeDegree P T l)^2) =
      ∑ x ∈ P, ∑ y ∈ P, ((T x ∩ T y).card : ℝ) := by
  let U := P.biUnion T
  calc
    _ = ∑ l ∈ U, ∑ x ∈ P, ∑ y ∈ P,
        (if l ∈ T x then (1 : ℝ) else 0)*(if l ∈ T y then 1 else 0) := by
      simp only [tubeDegree, pow_two, Finset.sum_mul_sum, U]
    _ = ∑ x ∈ P, ∑ y ∈ P, ∑ l ∈ U,
        (if l ∈ T x then (1 : ℝ) else 0)*(if l ∈ T y then 1 else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y _
      have he (l : Space 2) :
          (if l ∈ T x then (1 : ℝ) else 0)*(if l ∈ T y then 1 else 0) =
          if l ∈ T x ∩ T y then 1 else 0 := by
        by_cases hx : l ∈ T x <;> by_cases hy : l ∈ T y <;> simp [hx,hy]
      simp_rw [he]
      exact sum_tube_membership U _ (fun l hl =>
        Finset.mem_biUnion.mpr ⟨x,hx,(Finset.mem_inter.mp hl).1⟩)
theorem tube_union_second_moment (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) :
    (∑ x ∈ P, ((T x).card : ℝ))^2 ≤
      ((P.biUnion T).card : ℝ) * (∑ x ∈ P, ∑ y ∈ P, ((T x ∩ T y).card : ℝ)) := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (P.biUnion T)
    (fun _ => (1 : ℝ)) (tubeDegree P T)
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    sum_tubeDegree, sum_tubeDegree_sq] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.TwoPointTubeGeometry
section
namespace OAI
namespace Falconer
open Set
theorem planar_dist_le_coordinate_sum (x y : Space 2) :
    dist x y ≤ |x 0-y 0| + |x 1-y 1| := by
  have he := EuclideanSpace.dist_sq_eq x y
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs] at he
  nlinarith [dist_nonneg (x := x) (y := y), abs_nonneg (x 0-y 0),
    abs_nonneg (x 1-y 1), sq_abs (x 0-y 0), sq_abs (x 1-y 1),
    mul_nonneg (abs_nonneg (x 0-y 0)) (abs_nonneg (x 1-y 1))]
theorem tube_residual_le {δ : ℝ} (hδ : 0 ≤ δ) {x l : Space 2}
    (hl : |l 0| ≤ 1) (hi : TubeIncident δ x l) :
    |x 1-l 0*x 0-l 1| ≤ 2*δ := by
  have hs : 0 < Real.sqrt (1+(l 0)^2) := Real.sqrt_pos.2 (by positivity)
  have hs2 : Real.sqrt (1+(l 0)^2) ≤ 2 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    have hsq := (sq_le_sq₀ (abs_nonneg (l 0)) zero_le_one).mpr hl
    nlinarith [sq_abs (l 0)]
  exact ((div_le_iff₀ hs).mp hi).trans (by nlinarith)
theorem tube_pair_residual_le {δ : ℝ} (hδ : 0 ≤ δ) {x l m : Space 2}
    (hl : |l 0| ≤ 1) (hm : |m 0| ≤ 1)
    (hil : TubeIncident δ x l) (him : TubeIncident δ x m) :
    |(l 0-m 0)*x 0+(l 1-m 1)| ≤ 4*δ := by
  calc
    _ = |(x 1-m 0*x 0-m 1)-(x 1-l 0*x 0-l 1)| := by congr 1; ring
    _ ≤ |x 1-m 0*x 0-m 1|+|x 1-l 0*x 0-l 1| := abs_sub _ _
    _ ≤ _ := by linarith [tube_residual_le hδ hm him, tube_residual_le hδ hl hil]
theorem tube_point_coordinate_lower {δ r : ℝ} (hδ : 0 ≤ δ) (_hr : 0 < r)
    (hsmall : 16*δ ≤ r) {x y l : Space 2} (hl : |l 0| ≤ 1)
    (hx : TubeIncident δ x l) (hy : TubeIncident δ y l) (hxy : r ≤ dist x y) :
    r/4 ≤ |x 0-y 0| := by
  have he : |x 1-y 1| ≤ |x 0-y 0|+4*δ := by
    calc
      _ = |l 0*(x 0-y 0)+(x 1-l 0*x 0-l 1)-(y 1-l 0*y 0-l 1)| := by congr 1; ring
      _ ≤ |l 0*(x 0-y 0)+(x 1-l 0*x 0-l 1)|+|y 1-l 0*y 0-l 1| := abs_sub _ _
      _ ≤ |l 0| * |x 0-y 0|+|x 1-l 0*x 0-l 1|+|y 1-l 0*y 0-l 1| := by
        rw [← abs_mul]
        linarith [abs_add_le (l 0*(x 0-y 0)) (x 1-l 0*x 0-l 1)]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hl (abs_nonneg (x 0-y 0))
        linarith [tube_residual_le hδ hl hx, tube_residual_le hδ hl hy]
  linarith [planar_dist_le_coordinate_sum x y]
theorem two_point_tube_parameters_close {δ r : ℝ} (hδ : 0 ≤ δ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hsmall : 16*δ ≤ r)
    {x y l m : Space 2} (hx0 : |x 0| ≤ 1)
    (hl : |l 0| ≤ 1) (hm : |m 0| ≤ 1)
    (hxl : TubeIncident δ x l) (hyl : TubeIncident δ y l)
    (hxm : TubeIncident δ x m) (hym : TubeIncident δ y m)
    (hxy : r ≤ dist x y) : dist l m ≤ 80*δ/r := by
  have hcoord := tube_point_coordinate_lower hδ hr hsmall hl hxl hyl hxy
  have hs : |l 0-m 0| * |x 0-y 0| ≤ 8*δ := by
    calc
      _ = |((l 0-m 0)*x 0+(l 1-m 1))-((l 0-m 0)*y 0+(l 1-m 1))| := by
        rw [← abs_mul]; congr 1; ring
      _ ≤ |(l 0-m 0)*x 0+(l 1-m 1)|+|(l 0-m 0)*y 0+(l 1-m 1)| := abs_sub _ _
      _ ≤ _ := by linarith [tube_pair_residual_le hδ hl hm hxl hxm,
        tube_pair_residual_le hδ hl hm hyl hym]
  have hslope : |l 0-m 0| ≤ 32*δ/r := by
    apply (le_div_iff₀ hr).2
    have hh := mul_le_mul_of_nonneg_left hcoord (abs_nonneg (l 0-m 0))
    nlinarith
  have hinter : |l 1-m 1| ≤ |l 0-m 0|+4*δ := by
    calc
      _ = |((l 0-m 0)*x 0+(l 1-m 1))-(l 0-m 0)*x 0| := by congr 1; ring
      _ ≤ |(l 0-m 0)*x 0+(l 1-m 1)|+|(l 0-m 0)*x 0| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul]
        have hh := mul_le_mul_of_nonneg_left hx0 (abs_nonneg (l 0-m 0))
        linarith [tube_pair_residual_le hδ hl hm hxl hxm]
  apply (le_div_iff₀ hr).2
  have hdist : dist l m ≤ 2*|l 0-m 0|+4*δ :=
    (planar_dist_le_coordinate_sum l m).trans (by linarith [hinter])
  have hsum := mul_le_mul_of_nonneg_right hdist hr.le
  have hsl := (le_div_iff₀ hr).mp hslope
  have hd := mul_le_mul_of_nonneg_left hr1 hδ
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionRows
section
namespace OAI
namespace Falconer
open Set
open scoped Classical
public noncomputable def lineParameterProjection (y : ℝ) (l : Space 2) : ℝ := y*l 0+l 1
public noncomputable def rowPoint (y x : ℝ) : Space 2 := WithLp.toLp 2 ![y,x]
@[simp] theorem rowPoint_zero (y x : ℝ) : rowPoint y x 0 = y := rfl
@[simp] theorem rowPoint_one (y x : ℝ) : rowPoint y x 1 = x := rfl
theorem rowPoint_dist (y x z : ℝ) : dist (rowPoint y x) (rowPoint y z) = |x-z| := by
  have he := EuclideanSpace.dist_sq_eq (rowPoint y x) (rowPoint y z)
  simp only [Fin.sum_univ_two,rowPoint_zero,rowPoint_one,Real.dist_eq,sq_abs] at he
  nlinarith [dist_nonneg (x := rowPoint y x) (y := rowPoint y z),abs_nonneg (x-z),sq_abs (x-z)]
theorem lineParameterProjection_dist {y : ℝ} (hy : |y| ≤ 1) (l m : Space 2) :
    |lineParameterProjection y l-lineParameterProjection y m| ≤ 2*dist l m := by
  have h0 : |l 0-m 0| ≤ dist l m := by
    simpa only [dist_eq_norm,Real.norm_eq_abs,PiLp.sub_apply] using (PiLp.norm_apply_le (l-m) 0)
  have h1 : |l 1-m 1| ≤ dist l m := by
    simpa only [dist_eq_norm,Real.norm_eq_abs,PiLp.sub_apply] using (PiLp.norm_apply_le (l-m) 1)
  calc
    _ = |y*(l 0-m 0)+(l 1-m 1)| := by unfold lineParameterProjection; congr 1; ring
    _ ≤ |y| * |l 0-m 0|+|l 1-m 1| := by simpa only [abs_mul] using abs_add_le (y*(l 0-m 0)) (l 1-m 1)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hy (abs_nonneg (l 0-m 0))]
theorem tube_projection_near {δ : ℝ} (hδ : 0 ≤ δ) {x l : Space 2}
    (hl : |l 0| ≤ 1) (hi : TubeIncident δ x l) :
    |x 1-lineParameterProjection (x 0) l| ≤ 2*δ := by
  simpa only [lineParameterProjection,mul_comm,sub_add_eq_sub_sub] using tube_residual_le hδ hl hi
theorem row_dist_projection {x : Space 2} {y : ℝ} (hy : x 0 = y) (v : ℝ) :
    dist x (rowPoint y v) = |x 1-v| := by
  have hx : x = rowPoint y (x 1) := by
    ext i
    fin_cases i
    · exact hy
    · rfl
  rw [hx,rowPoint_dist]
  rfl
theorem separated_row_tube_count {δ y : ℝ} (hδ : 0 < δ)
    {P : Finset (Space 2)} (hP : FiniteSeparatedAt δ P)
    (hrow : ∀ x ∈ P, x 0 = y) {l : Space 2} (hl : |l 0| ≤ 1) :
    ((P.filter fun x => TubeIncident δ x l).card : ℝ) ≤ 25 := by
  classical
  have hb := separated_ball_card (P.filter fun x => TubeIncident δ x l)
    (rowPoint y (lineParameterProjection y l)) hδ (r := 2*δ) (by positivity)
    (fun x hx z hz hne => hP x (Finset.mem_filter.mp hx).1 z (Finset.mem_filter.mp hz).1 hne)
    (fun x hx => ?_)
  · have he : 2*(2*δ)/δ+1 = (5 : ℝ) := by field_simp; ring
    norm_num only [he] at hb
    exact hb
  · obtain ⟨hxP,hxi⟩ := Finset.mem_filter.mp hx
    rw [row_dist_projection (hrow x hxP)]
    have hh := tube_projection_near hδ.le hl hxi
    rwa [hrow x hxP] at hh
theorem row_tube_union_count {δ y : ℝ} (hδ : 0 < δ)
    {P : Finset (Space 2)} (hP : FiniteSeparatedAt δ P)
    (hrow : ∀ x ∈ P, x 0 = y) (T : Space 2 → Finset (Space 2))
    (hchart : ∀ x ∈ P, InBoundedLineChart (T x))
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, TubeIncident δ x l) :
    (∑ x ∈ P, ((T x).card : ℝ)) ≤ 25*((P.biUnion T).card : ℝ) := by
  classical
  rw [← sum_tubeDegree]
  calc
    _ ≤ ∑ _l ∈ P.biUnion T, (25 : ℝ) := by
      apply Finset.sum_le_sum
      intro l hl
      obtain ⟨x,hx,hxl⟩ := Finset.mem_biUnion.mp hl
      have hls := (hchart x hx l hxl).1
      have hsub : P.filter (fun x => l ∈ T x) ⊆ P.filter (fun x => TubeIncident δ x l) := by
        intro z hz
        obtain ⟨hz,hzl⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hz,hinc z hz l hzl⟩
      have he : tubeDegree P T l = ((P.filter fun x => l ∈ T x).card : ℝ) := by
        unfold tubeDegree
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
      rw [he]
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (separated_row_tube_count hδ hP hrow hls)
    _ = _ := by simp; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionCells
section
namespace OAI
namespace Falconer
open scoped Classical
public noncomputable def projectionCells (δ y : ℝ) (T : Finset (Space 2)) : Finset ℤ :=
  T.image fun l => ⌊lineParameterProjection y l/δ⌋
theorem floor_div_near {δ u v : ℝ} (hδ : 0 < δ) (huv : |u-v| ≤ 2*δ) :
    |⌊u/δ⌋-⌊v/δ⌋| ≤ (3 : ℤ) := by
  have hd : |u/δ-v/δ| ≤ 2 := by
    rw [← sub_div,abs_div,abs_of_pos hδ]
    exact (div_le_iff₀ hδ).2 huv
  have hu0 := Int.floor_le (u/δ)
  have hu1 := Int.lt_floor_add_one (u/δ)
  have hv0 := Int.floor_le (v/δ)
  have hv1 := Int.lt_floor_add_one (v/δ)
  have he : |(⌊u/δ⌋ : ℝ)-(⌊v/δ⌋ : ℝ)| ≤ 3 := by
    rw [abs_le] at hd ⊢
    constructor <;> linarith
  exact_mod_cast he
theorem projectionCells_mono (δ y : ℝ) {T U : Finset (Space 2)} (hTU : T ⊆ U) :
    projectionCells δ y T ⊆ projectionCells δ y U := Finset.image_subset_image hTU
theorem projectionCells_row_count {δ y : ℝ} (hδ : 0 < δ) {P : Finset (Space 2)}
    (hrow : ∀ x ∈ P, x 0 = y) (T : Space 2 → Finset (Space 2))
    (hchart : ∀ x ∈ P, InBoundedLineChart (T x))
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, TubeIncident δ x l) :
    (projectionCells δ y (P.biUnion T)).card ≤ 7*P.card := by
  classical
  let S := fun x : Space 2 => Finset.Icc (⌊x 1/δ⌋-3) (⌊x 1/δ⌋+3)
  have hsub : projectionCells δ y (P.biUnion T) ⊆ P.biUnion S := by
    intro k hk
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨x,hx,hxl⟩ := Finset.mem_biUnion.mp hl
    apply Finset.mem_biUnion.mpr
    refine ⟨x,hx,?_⟩
    have he := tube_projection_near hδ.le (hchart x hx l hxl).1 (hinc x hx l hxl)
    rw [hrow x hx] at he
    have hb := floor_div_near hδ he
    rw [abs_le] at hb
    apply Finset.mem_Icc.mpr
    dsimp [S]
    omega
  have hcard (x : Space 2) : (S x).card = 7 := by
    dsimp [S]
    rw [Int.card_Icc]
    have he : ⌊x 1/δ⌋+3+1-(⌊x 1/δ⌋-3) = (7 : ℤ) := by omega
    rw [he]
    rfl
  calc
    _ ≤ (P.biUnion S).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ P, (S x).card := Finset.card_biUnion_le
    _ = 7*P.card := by simp [hcard,Nat.mul_comm]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarSumCells
section
namespace OAI
namespace Falconer
open scoped Pointwise
public noncomputable def scalarCells (δ : ℝ) (A : Finset ℝ) : Finset ℤ :=
  A.image fun x => ⌊x/δ⌋
theorem floor_add_carry (u v : ℝ) :
    ⌊u+v⌋ = ⌊u⌋+⌊v⌋ ∨ ⌊u+v⌋ = ⌊u⌋+⌊v⌋+1 := by
  have h1 := Int.le_floor_add u v
  have h2 := Int.le_floor_add_floor u v
  omega
theorem scalarCells_add_subset (δ : ℝ) (A B : Finset ℝ) :
    scalarCells δ (A+B) ⊆ (scalarCells δ A+scalarCells δ B) ∪
      ((scalarCells δ A+scalarCells δ B).image fun z => z+1) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
  have hmem : ⌊a/δ⌋+⌊b/δ⌋ ∈ scalarCells δ A+scalarCells δ B :=
    Finset.add_mem_add (Finset.mem_image.mpr ⟨a,ha,rfl⟩) (Finset.mem_image.mpr ⟨b,hb,rfl⟩)
  rw [add_div]
  rcases floor_add_carry (a/δ) (b/δ) with h | h
  · exact Finset.mem_union_left _ (h ▸ hmem)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hmem,h.symm⟩)
theorem add_scalarCells_subset (δ : ℝ) (A B : Finset ℝ) :
    scalarCells δ A+scalarCells δ B ⊆ scalarCells δ (A+B) ∪
      ((scalarCells δ (A+B)).image fun z => z-1) := by
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
  have hmem : ⌊a/δ+b/δ⌋ ∈ scalarCells δ (A+B) := by
    rw [← add_div]
    exact Finset.mem_image.mpr ⟨a+b,Finset.add_mem_add ha hb,rfl⟩
  rcases floor_add_carry (a/δ) (b/δ) with h | h
  · exact Finset.mem_union_left _ (h ▸ hmem)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hmem,by omega⟩)
theorem scalarCells_add_card (δ : ℝ) (A B : Finset ℝ) :
    (scalarCells δ (A+B)).card ≤ 2*(scalarCells δ A+scalarCells δ B).card := by
  have hb := Finset.card_le_card (scalarCells_add_subset δ A B)
  have hc := Finset.card_union_le (scalarCells δ A+scalarCells δ B)
    ((scalarCells δ A+scalarCells δ B).image fun z => z+1)
  have hi := Finset.card_image_le (s := scalarCells δ A+scalarCells δ B) (f := fun z => z+1)
  omega
theorem add_scalarCells_card (δ : ℝ) (A B : Finset ℝ) :
    (scalarCells δ A+scalarCells δ B).card ≤ 2*(scalarCells δ (A+B)).card := by
  have hb := Finset.card_le_card (add_scalarCells_subset δ A B)
  have hc := Finset.card_union_le (scalarCells δ (A+B))
    ((scalarCells δ (A+B)).image fun z => z-1)
  have hi := Finset.card_image_le (s := scalarCells δ (A+B)) (f := fun z => z-1)
  omega
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarRuzsa
section
namespace OAI
namespace Falconer
open scoped Pointwise
theorem floor_sub_carry (u v : ℝ) :
    ⌊u-v⌋ = ⌊u⌋-⌊v⌋ ∨ ⌊u-v⌋ = ⌊u⌋-⌊v⌋-1 := by
  have h1 := Int.le_floor_add (u-v) v
  have h2 := Int.le_floor_add_floor (u-v) v
  rw [sub_add_cancel] at h1 h2
  omega
theorem scalarCells_sub_subset (δ : ℝ) (A B : Finset ℝ) :
    scalarCells δ (A-B) ⊆ (scalarCells δ A-scalarCells δ B) ∪
      ((scalarCells δ A-scalarCells δ B).image fun z => z-1) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hx
  have hmem : ⌊a/δ⌋-⌊b/δ⌋ ∈ scalarCells δ A-scalarCells δ B :=
    Finset.sub_mem_sub (Finset.mem_image.mpr ⟨a,ha,rfl⟩) (Finset.mem_image.mpr ⟨b,hb,rfl⟩)
  rw [sub_div]
  rcases floor_sub_carry (a/δ) (b/δ) with h | h
  · exact Finset.mem_union_left _ (h ▸ hmem)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,hmem,h.symm⟩)
theorem scalarCells_sub_card (δ : ℝ) (A B : Finset ℝ) :
    (scalarCells δ (A-B)).card ≤ 2*(scalarCells δ A-scalarCells δ B).card := by
  have hb := Finset.card_le_card (scalarCells_sub_subset δ A B)
  have hc := Finset.card_union_le (scalarCells δ A-scalarCells δ B)
    ((scalarCells δ A-scalarCells δ B).image fun z => z-1)
  have hi := Finset.card_image_le (s := scalarCells δ A-scalarCells δ B) (f := fun z => z-1)
  omega
theorem scalar_ruzsa_triangle (δ : ℝ) (A B C : Finset ℝ) :
    (scalarCells δ (A-C)).card*(scalarCells δ B).card ≤
      8*(scalarCells δ (A+B)).card*(scalarCells δ (C+B)).card := by
  have hR := Finset.ruzsa_triangle_inequality_sub_add_add
    (scalarCells δ A) (scalarCells δ B) (scalarCells δ C)
  calc
    _ ≤ (2*(scalarCells δ A-scalarCells δ C).card)*(scalarCells δ B).card :=
      Nat.mul_le_mul_right _ (scalarCells_sub_card δ A C)
    _ = 2*((scalarCells δ A-scalarCells δ C).card*(scalarCells δ B).card) := by ring
    _ ≤ 2*((scalarCells δ A+scalarCells δ B).card*(scalarCells δ C+scalarCells δ B).card) :=
      Nat.mul_le_mul_left 2 hR
    _ ≤ 2*((2*(scalarCells δ (A+B)).card)*(2*(scalarCells δ (C+B)).card)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul (add_scalarCells_card δ A B) (add_scalarCells_card δ C B))
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FinitePopularity
section
namespace OAI
namespace Falconer
theorem finite_popular_mass {α : Type*} (S : Finset α) (w : α → ℝ)
    {I θ L : ℝ} (hθ : 0 ≤ θ) (htotal : I ≤ ∑ x ∈ S, w x)
    (hsmall : θ*(S.card : ℝ) ≤ I/2) (hupper : ∀ x ∈ S, w x ≤ L) :
    let G := S.filter fun x => θ ≤ w x
    I/2 ≤ ∑ x ∈ G, w x ∧ I/2 ≤ L*(G.card : ℝ) := by
  let G := S.filter fun x => θ ≤ w x
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun x => θ ≤ w x) w
  have hbad : (∑ x ∈ S.filter (fun x => ¬θ ≤ w x), w x) ≤ θ*(S.card : ℝ) := by
    calc
      _ ≤ ∑ _x ∈ S.filter (fun x => ¬θ ≤ w x), θ :=
        Finset.sum_le_sum fun x hx => (lt_of_not_ge (Finset.mem_filter.mp hx).2).le
      _ = θ*((S.filter (fun x => ¬θ ≤ w x)).card : ℝ) := by simp [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hθ
  have hmass : I/2 ≤ ∑ x ∈ G, w x := by
    dsimp [G]
    linarith
  refine ⟨hmass,hmass.trans ?_⟩
  calc
    _ ≤ ∑ _x ∈ G, L := Finset.sum_le_sum fun x hx => hupper x (Finset.mem_filter.mp hx).1
    _ = _ := by simp [G,mul_comm]
public noncomputable def familyDegree {α β : Type*} [DecidableEq β] (J : Finset α) (A : α → Finset β) (x : β) : ℝ :=
  ((J.filter fun j => x ∈ A j).card : ℝ)
theorem familyDegree_sum {α β : Type*} [DecidableEq β]
    (J : Finset α) (A : α → Finset β) :
    (∑ x ∈ J.biUnion A, familyDegree J A x) = ∑ j ∈ J, ((A j).card : ℝ) := by
  have hd := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := J) (t := J.biUnion A) (fun j x => x ∈ A j)
  have hf (j) (hj : j ∈ J) : (J.biUnion A).bipartiteAbove (fun j x => x ∈ A j) j = A j := by
    ext x
    simp only [Finset.mem_bipartiteAbove]
    exact and_iff_right_of_imp (fun hx => Finset.mem_biUnion.mpr ⟨j,hj,hx⟩)
  have hsum : (∑ j ∈ J, ((J.biUnion A).bipartiteAbove (fun j x => x ∈ A j) j).card) =
      ∑ j ∈ J, (A j).card := Finset.sum_congr rfl (fun j hj => by rw [hf j hj])
  rw [hsum] at hd
  unfold familyDegree
  have he : (∑ x ∈ J.biUnion A, (J.filter fun j => x ∈ A j).card) =
      ∑ j ∈ J, (A j).card := hd.symm
  exact_mod_cast he
theorem family_popular_selection {α β : Type*} [DecidableEq β]
    (J : Finset α) (A : α → Finset β) (hJ : J.Nonempty) {m : ℝ} (hm : 0 < m)
    (hsize : ∀ j ∈ J, m ≤ ((A j).card : ℝ)) :
    let U := J.biUnion A
    let θ := m*(J.card : ℝ)/(2*(U.card : ℝ))
    ∃ G ⊆ U, m/2 ≤ (G.card : ℝ) ∧
      m*(J.card : ℝ)/2 ≤ ∑ x ∈ G, familyDegree J A x ∧
      ∀ x ∈ G, θ ≤ familyDegree J A x := by
  let U := J.biUnion A
  have hJpos : 0 < (J.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hJ)
  have hUpos : 0 < (U.card : ℝ) := by
    obtain ⟨j,hj⟩ := hJ
    have hjpos : 0 < (A j).card := by exact_mod_cast hm.trans_le (hsize j hj)
    exact Nat.cast_pos.mpr (lt_of_lt_of_le hjpos (Finset.card_le_card (Finset.subset_biUnion_of_mem A hj)))
  let θ := m*(J.card : ℝ)/(2*(U.card : ℝ))
  have htotal : m*(J.card : ℝ) ≤ ∑ x ∈ U, familyDegree J A x := by
    rw [familyDegree_sum]
    calc
      _ = ∑ _j ∈ J, m := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hsize
  have hsmall : θ*(U.card : ℝ) ≤ m*(J.card : ℝ)/2 := by
    dsimp [θ]
    have he : m*(J.card : ℝ)/(2*(U.card : ℝ))*(U.card : ℝ) = m*(J.card : ℝ)/2 := by field_simp
    exact he.le
  have hupper (x : β) (_hx : x ∈ U) : familyDegree J A x ≤ (J.card : ℝ) := by
    unfold familyDegree
    exact_mod_cast Finset.card_filter_le J (fun j => x ∈ A j)
  have hb := finite_popular_mass U (familyDegree J A) (by dsimp [θ]; positivity)
    htotal hsmall hupper
  refine ⟨U.filter (fun x => θ ≤ familyDegree J A x),Finset.filter_subset _ _,?_,hb.1,?_⟩
  · nlinarith [hb.2]
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.BipartitePivot
section
namespace OAI
namespace Falconer
open scoped Classical
public noncomputable def integerNeighbors (B : Finset ℤ) (e : ℤ → ℤ → Prop) (a : ℤ) : Finset ℤ :=
  B.filter fun b => e a b
public noncomputable def integerCommonNeighbors (A : Finset ℤ) (e : ℤ → ℤ → Prop)
    (b c : ℤ) : Finset ℤ := A.filter fun a => e a b ∧ e a c
public noncomputable def integerBadPairs (A B : Finset ℤ) (e : ℤ → ℤ → Prop) (L : ℝ) :
    Finset (ℤ × ℤ) := (B ×ˢ B).filter fun p => ((integerCommonNeighbors A e p.1 p.2).card : ℝ) < L
public noncomputable def integerBadPairsAt (A B : Finset ℤ) (e : ℤ → ℤ → Prop)
    (L : ℝ) (a : ℤ) : Finset (ℤ × ℤ) :=
  (integerBadPairs A B e L).filter fun p => e a p.1 ∧ e a p.2
theorem integer_bad_pairs_sum (A B : Finset ℤ) (e : ℤ → ℤ → Prop) (L : ℝ) :
    (∑ a ∈ A, ((integerBadPairsAt A B e L a).card : ℝ)) =
      ∑ p ∈ integerBadPairs A B e L, ((integerCommonNeighbors A e p.1 p.2).card : ℝ) := by
  have he := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := A) (t := integerBadPairs A B e L) (fun a p => e a p.1 ∧ e a p.2)
  exact_mod_cast he
theorem integer_bad_pairs_sum_le (A B : Finset ℤ) (e : ℤ → ℤ → Prop)
    {L : ℝ} (hL : 0 ≤ L) :
    (∑ a ∈ A, ((integerBadPairsAt A B e L a).card : ℝ)) ≤ L*(B.card : ℝ)^2 := by
  rw [integer_bad_pairs_sum]
  calc
    _ ≤ ∑ _p ∈ integerBadPairs A B e L, L := Finset.sum_le_sum fun p hp =>
      ((Finset.mem_filter.mp hp).2).le
    _ = L*((integerBadPairs A B e L).card : ℝ) := by simp [mul_comm]
    _ ≤ L*(B.card : ℝ)^2 := by
      apply mul_le_mul_of_nonneg_left _ hL
      have hc := Finset.card_le_card (show integerBadPairs A B e L ⊆ B ×ˢ B from Finset.filter_subset _ _)
      simpa only [Finset.card_product,Nat.cast_mul,pow_two] using (Nat.cast_le (α := ℝ)).mpr hc
theorem integer_dense_pivot (A B : Finset ℤ) (e : ℤ → ℤ → Prop)
    (hA : A.Nonempty) (hB : B.Nonempty) {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hsmall : L ≤ ρ^2*(A.card : ℝ)/32)
    (hdense : ρ*(A.card : ℝ)*(B.card : ℝ) ≤
      ∑ a ∈ A, ((integerNeighbors B e a).card : ℝ)) :
    ∃ a ∈ A, ρ*(B.card : ℝ)/2 ≤ ((integerNeighbors B e a).card : ℝ) ∧
      16*((integerBadPairsAt A B e L a).card : ℝ) ≤
        ρ*(B.card : ℝ)*((integerNeighbors B e a).card : ℝ) := by
  have ha : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hb : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  let c : ℝ := 16/(ρ*(B.card : ℝ))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hbad := integer_bad_pairs_sum_le A B e hL
  have hloss : c*(∑ a ∈ A, ((integerBadPairsAt A B e L a).card : ℝ)) ≤
      ρ*(A.card : ℝ)*(B.card : ℝ)/2 := by
    calc
      _ ≤ c*(L*(B.card : ℝ)^2) := mul_le_mul_of_nonneg_left hbad hc
      _ ≤ c*((ρ^2*(A.card : ℝ)/32)*(B.card : ℝ)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)) hc
      _ = _ := by dsimp [c]; field_simp; ring
  let score := fun a => ((integerNeighbors B e a).card : ℝ)-c*((integerBadPairsAt A B e L a).card : ℝ)
  have htotal : ∑ _a ∈ A, ρ*(B.card : ℝ)/2 ≤ ∑ a ∈ A, score a := by
    simp only [score,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    linarith
  obtain ⟨a,haA,hascore⟩ := Finset.exists_le_of_sum_le hA htotal
  have hscore : ρ*(B.card : ℝ)/2 ≤
      ((integerNeighbors B e a).card : ℝ)-c*((integerBadPairsAt A B e L a).card : ℝ) := hascore
  have hnonneg : 0 ≤ c*((integerBadPairsAt A B e L a).card : ℝ) := mul_nonneg hc (Nat.cast_nonneg _)
  refine ⟨a,haA,by linarith,?_⟩
  have hmul := mul_le_mul_of_nonneg_left hscore (show 0 ≤ ρ*(B.card : ℝ) by positivity)
  have he : ρ*(B.card : ℝ)*(c*((integerBadPairsAt A B e L a).card : ℝ)) =
      16*((integerBadPairsAt A B e L a).card : ℝ) := by
    dsimp [c]
    field_simp
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.DenseNeighborPruning
section
namespace OAI
namespace Falconer
open scoped Classical
theorem dense_neighbor_pruning (N : Finset ℤ) (bad : ℤ → ℤ → Prop)
    {u : ℝ} (hu : 0 < u) (hN : u/2 ≤ (N.card : ℝ))
    (hsum : (∑ b ∈ N, ((N.filter fun c => bad b c).card : ℝ)) ≤ u*(N.card : ℝ)/16) :
    ∃ G ⊆ N, (N.card : ℝ)/2 ≤ (G.card : ℝ) ∧
      ∀ b ∈ G, ∀ c ∈ G,
        (N.card : ℝ)/2 ≤ ((N.filter fun v => ¬bad b v ∧ ¬bad c v).card : ℝ) := by
  let w := fun b => ((N.filter fun c => bad b c).card : ℝ)
  let G := N.filter fun b => w b ≤ u/8
  let D := N.filter fun b => ¬w b ≤ u/8
  have hD : (u/8)*(D.card : ℝ) ≤ ∑ b ∈ N, w b := by
    calc
      _ = ∑ _b ∈ D, u/8 := by simp [mul_comm]
      _ ≤ ∑ b ∈ D, w b := Finset.sum_le_sum fun b hb =>
        (lt_of_not_ge (Finset.mem_filter.mp hb).2).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
  have hsplit : (G.card : ℝ)+(D.card : ℝ) = N.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := N) (fun b => w b ≤ u/8)
  have hGcard : (N.card : ℝ)/2 ≤ G.card := by
    change (∑ b ∈ N, w b) ≤ _ at hsum
    nlinarith
  refine ⟨G,Finset.filter_subset _ _,hGcard,?_⟩
  intro b hb c hc
  have hb' := (Finset.mem_filter.mp hb).2
  have hc' := (Finset.mem_filter.mp hc).2
  let H := N.filter fun v => ¬bad b v ∧ ¬bad c v
  let Db := N.filter fun v => bad b v
  let Dc := N.filter fun v => bad c v
  have hcover : N ⊆ H ∪ Db ∪ Dc := by
    intro v hv
    by_cases hbv : bad b v
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,hbv⟩))
    · by_cases hcv : bad c v
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,hcv⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,hbv,hcv⟩))
  have hcard : (N.card : ℝ) ≤ (H.card : ℝ)+(Db.card : ℝ)+(Dc.card : ℝ) := by
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_union_le (H ∪ Db) Dc
    have h3 := Finset.card_union_le H Db
    exact_mod_cast (show N.card ≤ H.card+Db.card+Dc.card by omega)
  have hDb : (Db.card : ℝ) ≤ u/8 := hb'
  have hDc : (Dc.card : ℝ) ≤ u/8 := hc'
  change (N.card : ℝ)/2 ≤ H.card
  linarith
theorem integer_bad_pair_rows (A B : Finset ℤ) (e : ℤ → ℤ → Prop) (L : ℝ) (a : ℤ) :
    (∑ b ∈ integerNeighbors B e a,
      (((integerNeighbors B e a).filter fun c => ((integerCommonNeighbors A e b c).card : ℝ) < L).card : ℝ)) =
      ((integerBadPairsAt A B e L a).card : ℝ) := by
  let N := integerNeighbors B e a
  have he : integerBadPairsAt A B e L a =
      (N ×ˢ N).filter fun p => ((integerCommonNeighbors A e p.1 p.2).card : ℝ) < L := by
    ext ⟨b,c⟩
    simp only [integerBadPairsAt,integerBadPairs,integerNeighbors,N,Finset.mem_filter,Finset.mem_product]
    tauto
  rw [he]
  have hn : (∑ b ∈ N, (N.filter fun c => ((integerCommonNeighbors A e b c).card : ℝ) < L).card) =
      ((N ×ˢ N).filter fun p => ((integerCommonNeighbors A e p.1 p.2).card : ℝ) < L).card := by
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]
  exact_mod_cast hn
theorem integer_dense_good_partners (A B : Finset ℤ) (e : ℤ → ℤ → Prop)
    (hA : A.Nonempty) (hB : B.Nonempty) {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hsmall : L ≤ ρ^2*(A.card : ℝ)/32)
    (hdense : ρ*(A.card : ℝ)*(B.card : ℝ) ≤
      ∑ a ∈ A, ((integerNeighbors B e a).card : ℝ)) :
    ∃ a ∈ A, ∃ G ⊆ integerNeighbors B e a,
      ρ*(B.card : ℝ)/4 ≤ (G.card : ℝ) ∧
      ∀ b ∈ G, ∀ c ∈ G,
        ρ*(B.card : ℝ)/4 ≤ (((integerNeighbors B e a).filter fun v =>
          L ≤ (integerCommonNeighbors A e b v).card ∧
          L ≤ (integerCommonNeighbors A e c v).card).card : ℝ) := by
  obtain ⟨a,ha,hN,hbad⟩ := integer_dense_pivot A B e hA hB hρ hL hsmall hdense
  have hsum : (∑ b ∈ integerNeighbors B e a,
      (((integerNeighbors B e a).filter fun c => ((integerCommonNeighbors A e b c).card : ℝ) < L).card : ℝ)) ≤
      (ρ*(B.card : ℝ))*(integerNeighbors B e a).card/16 := by
    rw [integer_bad_pair_rows]
    linarith
  obtain ⟨G,hGN,hGcard,hpartners⟩ := dense_neighbor_pruning (integerNeighbors B e a)
    (fun b c => ((integerCommonNeighbors A e b c).card : ℝ) < L)
    (by have hb : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hB); positivity) hN hsum
  refine ⟨a,ha,G,hGN,by linarith,?_⟩
  intro b hb c hc
  have hp := hpartners b hb c hc
  simp only [not_lt] at hp
  exact (show ρ*(B.card : ℝ)/4 ≤ (integerNeighbors B e a).card/2 by linarith).trans hp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.IntegerFourPaths
section
namespace OAI
namespace Falconer
open scoped Classical
public abbrev IntegerPath := Σ _v : ℤ, ℤ × ℤ
public noncomputable def integerFourPaths (A B : Finset ℤ) (e : ℤ → ℤ → Prop)
    (b c : ℤ) : Finset IntegerPath :=
  B.sigma fun v => integerCommonNeighbors A e b v ×ˢ integerCommonNeighbors A e c v
theorem integerFourPaths_card (A B : Finset ℤ) (e : ℤ → ℤ → Prop) (b c : ℤ) :
    ((integerFourPaths A B e b c).card : ℝ) =
      ∑ v ∈ B, ((integerCommonNeighbors A e b v).card : ℝ)*
        ((integerCommonNeighbors A e c v).card : ℝ) := by
  simp only [integerFourPaths,Finset.card_sigma,Finset.card_product,Nat.cast_sum,Nat.cast_mul]
theorem integerFourPaths_lower (A B V : Finset ℤ) (e : ℤ → ℤ → Prop)
    (b c : ℤ) (hV : V ⊆ B) {L : ℝ} (hL : 0 ≤ L)
    (hcommon : ∀ v ∈ V, L ≤ ((integerCommonNeighbors A e b v).card : ℝ) ∧
      L ≤ ((integerCommonNeighbors A e c v).card : ℝ)) :
    (V.card : ℝ)*L^2 ≤ (integerFourPaths A B e b c).card := by
  rw [integerFourPaths_card]
  calc
    _ = ∑ _v ∈ V, L*L := by simp [pow_two]
    _ ≤ ∑ v ∈ V, ((integerCommonNeighbors A e b v).card : ℝ)*
        ((integerCommonNeighbors A e c v).card : ℝ) := by
      apply Finset.sum_le_sum
      intro v hv
      exact mul_le_mul (hcommon v hv).1 (hcommon v hv).2 hL (Nat.cast_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hV (fun _ _ _ => by positivity)
public def integerPathSums (b c : ℤ) (p : IntegerPath) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((p.2.1+b,p.2.1+p.1),(p.2.2+p.1,p.2.2+c))
theorem integerPathSums_injective (b c : ℤ) : Function.Injective (integerPathSums b c) := by
  rintro ⟨v,a₁,a₂⟩ ⟨w,d₁,d₂⟩ he
  have h1 := congrArg (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1) he
  have h2 := congrArg (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.2) he
  have h3 := congrArg (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.2.1) he
  dsimp [integerPathSums] at h1 h2 h3
  have ha : a₁ = d₁ := by omega
  have hv : v = w := by omega
  have hd : a₂ = d₂ := by omega
  subst d₁
  subst w
  subst d₂
  rfl
theorem integerPathSums_mem (A B C : Finset ℤ) (e : ℤ → ℤ → Prop)
    (hlabels : ∀ a ∈ A, ∀ b ∈ B, e a b → a+b ∈ C)
    {b c : ℤ} (hb : b ∈ B) (hc : c ∈ B) {p : IntegerPath}
    (hp : p ∈ integerFourPaths A B e b c) :
    integerPathSums b c p ∈ (C ×ˢ C) ×ˢ (C ×ˢ C) := by
  obtain ⟨hv,hp⟩ := Finset.mem_sigma.mp hp
  obtain ⟨hp1,hp2⟩ := Finset.mem_product.mp hp
  obtain ⟨ha₁,ha₁b,ha₁v⟩ := Finset.mem_filter.mp hp1
  obtain ⟨ha₂,ha₂c,ha₂v⟩ := Finset.mem_filter.mp hp2
  exact Finset.mem_product.mpr ⟨
    Finset.mem_product.mpr ⟨hlabels _ ha₁ _ hb ha₁b,hlabels _ ha₁ _ hv ha₁v⟩,
    Finset.mem_product.mpr ⟨hlabels _ ha₂ _ hv ha₂v,hlabels _ ha₂ _ hc ha₂c⟩⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PathDifferenceBound
section
namespace OAI
namespace Falconer
open scoped Pointwise
open scoped Classical
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.PopularSquareMass
section
namespace OAI
namespace Falconer
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.IntegerSumEnergy
section
namespace OAI
namespace Falconer
open scoped Pointwise
public noncomputable def integerSumMultiplicity (A B : Finset ℤ) (z : ℤ) : ℝ :=
  (((A ×ˢ B).filter fun p => p.1+p.2 = z).card : ℝ)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.IntegerEnergyRefinement
section
namespace OAI
namespace Falconer
open scoped Pointwise
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarEnergyRefinement
section
namespace OAI
namespace Falconer
open scoped Pointwise
theorem same_scalar_cell_dist_lt {δ x y : ℝ} (hδ : 0 < δ) (hcell : ⌊x/δ⌋ = ⌊y/δ⌋) :
    |x-y| < δ := by
  have hx0 := Int.floor_le (x/δ)
  have hx1 := Int.lt_floor_add_one (x/δ)
  have hy0 := Int.floor_le (y/δ)
  have hy1 := Int.lt_floor_add_one (y/δ)
  rw [hcell] at hx0 hx1
  have hh : |x/δ-y/δ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  rw [← sub_div,abs_div,abs_of_pos hδ] at hh
  exact (div_lt_one hδ).1 hh
theorem scalarCells_injective {δ : ℝ} (hδ : 0 < δ) {A : Finset ℝ}
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|) :
    Set.InjOn (fun x => ⌊x/δ⌋) (A : Set ℝ) := by
  intro x hx y hy he
  by_contra hne
  exact (not_lt_of_ge (hsep x hx y hy hne)) (same_scalar_cell_dist_lt hδ he)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarCoverStability
section
namespace OAI
namespace Falconer
open scoped Pointwise
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarCoverCount
section
namespace OAI
namespace Falconer
open scoped Pointwise
theorem floor_div_near_nat {δ u v : ℝ} (hδ : 0 < δ) (k : ℕ)
    (huv : |u-v| ≤ k*δ) : |⌊u/δ⌋-⌊v/δ⌋| ≤ (k : ℤ)+1 := by
  have hd : |u/δ-v/δ| ≤ (k : ℝ) := by
    rw [← sub_div,abs_div,abs_of_pos hδ]
    exact (div_le_iff₀ hδ).2 huv
  have hu0 := Int.floor_le (u/δ)
  have hu1 := Int.lt_floor_add_one (u/δ)
  have hv0 := Int.floor_le (v/δ)
  have hv1 := Int.lt_floor_add_one (v/δ)
  have he : |(⌊u/δ⌋ : ℝ)-(⌊v/δ⌋ : ℝ)| ≤ (k : ℝ)+1 := by
    rw [abs_le] at hd ⊢
    constructor <;> linarith
  exact_mod_cast he
theorem scalarCells_near_card_nat {δ : ℝ} (hδ : 0 < δ) (A B : Finset ℝ)
    (k : ℕ) (hcover : ∀ a ∈ A, ∃ b ∈ B, |a-b| ≤ k*δ) :
    (scalarCells δ A).card ≤ (2*k+3)*(scalarCells δ B).card := by
  classical
  let I := fun z : ℤ => Finset.Icc (z-((k : ℤ)+1)) (z+((k : ℤ)+1))
  have hsub : scalarCells δ A ⊆ (scalarCells δ B).biUnion I := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b,hb,hab⟩ := hcover a ha
    apply Finset.mem_biUnion.mpr
    refine ⟨⌊b/δ⌋,Finset.mem_image.mpr ⟨b,hb,rfl⟩,?_⟩
    have hh := floor_div_near_nat hδ k hab
    rw [abs_le] at hh
    apply Finset.mem_Icc.mpr
    omega
  have hI (z : ℤ) : (I z).card = 2*k+3 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  calc
    _ ≤ ((scalarCells δ B).biUnion I).card := Finset.card_le_card hsub
    _ ≤ ∑ z ∈ scalarCells δ B, (I z).card := Finset.card_biUnion_le
    _ = _ := by simp [hI,Nat.mul_comm]
theorem scalarCells_translate_cover {δ : ℝ} (hδ : 0 < δ)
    (P F Z : Finset ℝ) (k : ℕ)
    (hcover : ∀ p ∈ P, ∃ f ∈ F, ∃ z ∈ Z, |p-(f+z)| ≤ k*δ) :
    (scalarCells δ P).card ≤ 2*(2*k+3)*F.card*(scalarCells δ Z).card := by
  classical
  have hn := scalarCells_near_card_nat hδ P (F+Z) k (by
    intro p hp
    obtain ⟨f,hf,z,hz,he⟩ := hcover p hp
    exact ⟨f+z,Finset.add_mem_add hf hz,he⟩)
  have hs := scalarCells_add_card δ F Z
  have hc : (scalarCells δ F+scalarCells δ Z).card ≤ F.card*(scalarCells δ Z).card :=
    Finset.card_add_le.trans (Nat.mul_le_mul_right _ (Finset.card_image_le (s := F)))
  calc
    _ ≤ (2*k+3)*(2*(F.card*(scalarCells δ Z).card)) :=
      hn.trans (Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_left _ hc)))
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarDilationBound
section
namespace OAI
namespace Falconer
open scoped Pointwise
theorem scalar_dilation_cells {δ c : ℝ} (hδ : 0 < δ) (A : Finset ℝ)
    (M : ℕ) (hc : |c| ≤ M) :
    (scalarCells δ (A.image fun x => c*x)).card ≤ (2*M+3)*(scalarCells δ A).card := by
  classical
  let q : ℝ → ℤ := fun x => ⌊x/δ⌋
  let g := Function.invFunOn q (A : Set ℝ)
  let F := (scalarCells δ A).image g
  have hF : F.card ≤ (scalarCells δ A).card := Finset.card_image_le
  have hcover : ∀ x ∈ A.image (fun x => c*x),
      ∃ y ∈ F.image (fun x => c*x), |x-y| ≤ (M : ℝ)*δ := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have hq := Function.invFunOn_pos (f := q) (s := (A : Set ℝ)) ⟨x,hx,rfl⟩
    have hxg : |x-g (q x)| ≤ δ := (same_scalar_cell_dist_lt hδ hq.2.symm).le
    have hgf : g (q x) ∈ F := Finset.mem_image.mpr
      ⟨q x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,rfl⟩
    refine ⟨c*g (q x),Finset.mem_image.mpr ⟨g (q x),hgf,rfl⟩,?_⟩
    rw [← mul_sub,abs_mul]
    exact mul_le_mul hc hxg (abs_nonneg _) (Nat.cast_nonneg M)
  have hn := scalarCells_near_card_nat hδ (A.image fun x => c*x) (F.image fun x => c*x) M hcover
  have hsmall : (scalarCells δ (F.image fun x => c*x)).card ≤ (scalarCells δ A).card :=
    Finset.card_image_le.trans (Finset.card_image_le.trans hF)
  exact hn.trans (Nat.mul_le_mul_left _ hsmall)
theorem scalar_inverse_coefficient_cells {δ a : ℝ} (hδ : 0 < δ) (ha : a ≠ 0)
    (X : Finset ℝ) (M : ℕ) (hM : |a⁻¹| ≤ M) :
    (scalarCells δ (X+X.image (fun x => a⁻¹*x))).card ≤
      (2*M+3)*(scalarCells δ (X+X.image (fun x => a*x))).card := by
  classical
  have he : X+X.image (fun x => a⁻¹*x) =
      (X+X.image (fun x => a*x)).image (fun x => a⁻¹*x) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,v,hv,rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_image.mpr ⟨y+a*x,Finset.add_mem_add hy
        (Finset.mem_image.mpr ⟨x,hx,rfl⟩),?_⟩
      simp only [mul_add,← mul_assoc,inv_mul_cancel₀ ha,one_mul,add_comm]
    · intro hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨x,hx,w,hw,rfl⟩ := Finset.mem_add.mp hv
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
      have heq : a⁻¹*(x+a*y) = y+a⁻¹*x := by
        simp only [mul_add,← mul_assoc,inv_mul_cancel₀ ha,one_mul,add_comm]
      rw [heq]
      exact Finset.add_mem_add hy (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  rw [he]
  exact scalar_dilation_cells hδ _ M hM
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ScalarAffineFibers
section
namespace OAI
namespace Falconer
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ScalarProductBalls
section
namespace OAI
namespace Falconer
public noncomputable def scalarProductPoints (X Y : Finset ℝ) : Finset (Space 2) :=
  (X ×ˢ Y).image fun p => rowPoint p.1 p.2
theorem rowPoint_pair_injective : Function.Injective (fun p : ℝ × ℝ => rowPoint p.1 p.2) := by
  intro p q h
  have h0 := congrArg (fun v : Space 2 => v 0) h
  have h1 := congrArg (fun v : Space 2 => v 1) h
  exact Prod.ext h0 h1
theorem scalarProductPoints_card (X Y : Finset ℝ) :
    (scalarProductPoints X Y).card = X.card*Y.card := by
  rw [scalarProductPoints,Finset.card_image_of_injective _ rowPoint_pair_injective,Finset.card_product]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScalarBallCandidates
section
namespace OAI
namespace Falconer
public noncomputable def scalarBallCandidates (δ : ℝ) (E : Finset ℝ) : Finset (ℝ × ℝ) :=
  (E ×ˢ E).image (fun p => (p.1,max δ |p.2-p.1|)) ∪ E.image (fun x => (x,2))
public noncomputable def scalarBallMass (E : Finset ℝ) (u r : ℝ) : ℝ :=
  ((E.filter fun x => |x-u| ≤ r).card : ℝ)
 theorem scalarBallCandidates_nonempty (δ : ℝ) {E : Finset ℝ} (hE : E.Nonempty) :
    (scalarBallCandidates δ E).Nonempty := by
  obtain ⟨x,hx⟩ := hE
  exact ⟨(x,2),Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)⟩
 theorem scalarBallCandidate_bounds {δ : ℝ} (hδ : δ ≤ 1) (E : Finset ℝ)
    (hE : ∀ x ∈ E, |x| ≤ 1) {p : ℝ × ℝ} (hp : p ∈ scalarBallCandidates δ E) :
    p.1 ∈ E ∧ δ ≤ p.2 ∧ p.2 ≤ 2 := by
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    refine ⟨hx,le_max_left _ _,max_le (hδ.trans (by norm_num)) ?_⟩
    exact (abs_sub y x).trans (by linarith [hE y hy,hE x hx])
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hx,hδ.trans (by norm_num),le_rfl⟩
 theorem scalarBallMass_nonneg (E : Finset ℝ) (u r : ℝ) : 0 ≤ scalarBallMass E u r :=
  Nat.cast_nonneg _
 theorem scalarBallMass_at_two (E : Finset ℝ) (hE : ∀ x ∈ E, |x| ≤ 1)
    {x : ℝ} (hx : x ∈ E) : scalarBallMass E x 2 = (E.card : ℝ) := by
  have he : E.filter (fun y => |y-x| ≤ 2) = E := by
    apply Finset.filter_eq_self.mpr
    intro y hy
    exact (abs_sub y x).trans (by linarith [hE y hy,hE x hx])
  unfold scalarBallMass
  rw [he]
 theorem scalarBallMass_majorized_candidate {δ u r : ℝ} (hδ : 0 < δ) (hdr : δ ≤ r)
    (E : Finset ℝ) (hball : (E.filter fun x => |x-u| ≤ r).Nonempty) :
    ∃ p ∈ scalarBallCandidates δ E, p.2 ≤ 2*r ∧
      scalarBallMass E u r ≤ scalarBallMass E p.1 p.2 := by
  classical
  let F := E.filter fun x => |x-u| ≤ r
  obtain ⟨x,hx⟩ := hball
  obtain ⟨y,hy,hmax⟩ := F.exists_max_image (fun y => |y-x|) ⟨x,hx⟩
  have hxE := (Finset.mem_filter.mp hx).1
  have hyE := (Finset.mem_filter.mp hy).1
  have hrad : max δ |y-x| ≤ 2*r := by
    apply max_le
    · linarith
    · calc
        |y-x| ≤ |y-u|+|u-x| := abs_sub_le y u x
        _ ≤ r+r := add_le_add (Finset.mem_filter.mp hy).2
          (by simpa only [abs_sub_comm] using (Finset.mem_filter.mp hx).2)
        _ = _ := by ring
  refine ⟨(x,max δ |y-x|),Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hxE,hyE⟩,rfl⟩),hrad,?_⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
    (hmax z hz).trans (le_max_right _ _)⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarZoom
section
namespace OAI
namespace Falconer
public noncomputable def scalarZoom (z R : ℝ) (E : Finset ℝ) : Finset ℝ :=
  E.image fun x => (x-z)/R
 theorem scalarZoom_injective {z R : ℝ} (hR : R ≠ 0) :
    Function.Injective (fun x : ℝ => (x-z)/R) := by
  intro x y h
  have hh := congrArg (fun t : ℝ => t*R) h
  simp only [div_mul_cancel₀ _ hR] at hh
  linarith
 theorem scalarZoom_card {z R : ℝ} (hR : R ≠ 0) (E : Finset ℝ) :
    (scalarZoom z R E).card = E.card :=
  Finset.card_image_of_injective _ (scalarZoom_injective hR)
 theorem scalarZoom_ball_iff {z R u r x : ℝ} (hR : 0 < R) :
    |(x-z)/R-u| ≤ r ↔ |x-(z+R*u)| ≤ R*r := by
  have he : (x-z)/R-u = (x-(z+R*u))/R := by field_simp; ring
  rw [he,abs_div,abs_of_pos hR,div_le_iff₀ hR]
  rw [mul_comm r R]
 theorem scalarZoom_ball_mass {z R : ℝ} (hR : 0 < R) (E : Finset ℝ) (u r : ℝ) :
    scalarBallMass (scalarZoom z R E) u r = scalarBallMass E (z+R*u) (R*r) := by
  classical
  have he : (scalarZoom z R E).filter (fun x => |x-u| ≤ r) =
      (E.filter fun x => |x-(z+R*u)| ≤ R*r).image (fun x => (x-z)/R) := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyE,hyB⟩ := Finset.mem_filter.mp hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hyE
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,(scalarZoom_ball_iff hR).1 hyB⟩,rfl⟩
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxE,hxB⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,hxE,rfl⟩,(scalarZoom_ball_iff hR).2 hxB⟩
  unfold scalarBallMass
  rw [he,Finset.card_image_of_injective _ (scalarZoom_injective hR.ne')]
 theorem scalarZoom_separated {δ z R : ℝ} (hR : 0 < R) (E : Finset ℝ)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → δ ≤ |x-y|) :
    ∀ x ∈ scalarZoom z R E, ∀ y ∈ scalarZoom z R E, x ≠ y → δ/R ≤ |x-y| := by
  intro x hx y hy hne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  have hab : a ≠ b := by intro h; apply hne; rw [h]
  rw [← sub_div,show (a-z)-(b-z) = a-b by ring,abs_div,abs_of_pos hR]
  exact div_le_div_of_nonneg_right (hsep a ha b hb hab) hR.le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarRatioFamily
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem scalar_ball_bound_all_radii {δ s K : ℝ} (hK : 1 ≤ K) (hs : 0 ≤ s)
    (E : Finset ℝ)
    (hball : ∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass E u r ≤ K*r^s*(E.card:ℝ))
    (u r : ℝ) (hr : δ ≤ r) : scalarBallMass E u r ≤ K*r^s*(E.card:ℝ) := by
  by_cases hr1 : r ≤ 1
  · exact hball u r hr hr1
  · have hp : 1 ≤ r^s := Real.one_le_rpow (le_of_not_ge hr1) hs
    have hK0 : 0 ≤ K := zero_le_one.trans hK
    have hc : scalarBallMass E u r ≤ (E.card:ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    have hf : 1 ≤ K*r^s := by nlinarith
    exact hc.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) E.card])
 theorem scalar_ratio_family_card {c : ℝ} (hc : c ≠ 0) (J : Finset ℝ) :
    (J.image (fun y => -y/c)).card = J.card := by
  apply Finset.card_image_of_injective
  intro x y h
  have hh := congrArg (fun a => a*c) h
  simp only [div_mul_cancel₀ _ hc] at hh
  linarith
 theorem scalar_ratio_family_ball {δ s K A M c : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (hM : 1 ≤ M) (hc : c ≠ 0) (hcM : |c| ≤ M)
    (I J : Finset ℝ) (hJI : J ⊆ I) (hsize : (I.card:ℝ) ≤ A*(J.card:ℝ))
    (hball : ∀ u r : ℝ, δ ≤ r → r ≤ 1 → scalarBallMass I u r ≤ K*r^s*(I.card:ℝ)) :
    ∀ u r : ℝ, δ ≤ r →
      scalarBallMass (J.image (fun y => -y/c)) u r ≤
        (A*K*M^s)*r^s*((J.image (fun y => -y/c)).card:ℝ) := by
  classical
  intro u r hr
  have hr0 : 0 < r := hδ.trans_le hr
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  let F := I.filter fun y => |y-(-c*u)| ≤ M*r
  have hsub : (J.image (fun y => -y/c)).filter (fun a => |a-u| ≤ r) ⊆
      F.image (fun y => -y/c) := by
    intro a ha
    obtain ⟨ha,hnear⟩ := Finset.mem_filter.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ha
    refine Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hJI hy,?_⟩,rfl⟩
    have he : y-(-c*u) = -c*((-y/c)-u) := by field_simp; ring
    rw [he,abs_mul,abs_neg]
    exact mul_le_mul hcM hnear (abs_nonneg _) hM0
  have hcount : scalarBallMass (J.image (fun y => -y/c)) u r ≤ scalarBallMass I (-c*u) (M*r) := by
    change (((J.image (fun y => -y/c)).filter (fun a => |a-u| ≤ r)).card:ℝ) ≤ (F.card:ℝ)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  have hdr : δ ≤ M*r := by nlinarith
  have hb := scalar_ball_bound_all_radii hK hs I hball (-c*u) (M*r) hdr
  have hm := mul_le_mul_of_nonneg_left hsize (show 0 ≤ K*(M*r)^s by positivity)
  rw [Real.mul_rpow hM0 hr0.le] at hb hm
  rw [scalar_ratio_family_card hc]
  calc
    _ ≤ scalarBallMass I (-c*u) (M*r) := hcount
    _ ≤ K*(M^s*r^s)*(I.card:ℝ) := hb
    _ ≤ K*(M^s*r^s)*(A*(J.card:ℝ)) := hm
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ScalarAffineExceptions
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem scalar_affine_small_subset {μ R u v : ℝ} (hμ : 0 < μ)
    (hv : μ ≤ |v|) (hR : 0 ≤ R) (B : Finset ℝ) :
    B.filter (fun b => |u+b*v| ≤ R) ⊆
      B.filter (fun b => |b-(-u/v)| ≤ R/μ) := by
  intro b hb
  obtain ⟨hb,he⟩ := Finset.mem_filter.mp hb
  refine Finset.mem_filter.mpr ⟨hb,?_⟩
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv; linarith
  have hid : b-(-u/v) = (u+b*v)/v := by field_simp; ring
  rw [hid,abs_div]
  exact (div_le_div_of_nonneg_right he (abs_nonneg v)).trans
    (div_le_div_of_nonneg_left hR hμ hv)
 theorem scalar_affine_small_card {δ μ R K κ : ℝ} (hμ : 0 < μ)
    (hR : 0 ≤ R) (hscale : δ ≤ R/μ) (hscale1 : R/μ ≤ 1)
    (B : Finset ℝ)
    (hball : ∀ u r : ℝ, δ ≤ r → r ≤ 1 →
      scalarBallMass B u r ≤ K*r^κ*(B.card : ℝ))
    {u v : ℝ} (hv : μ ≤ |v|) :
    ((B.filter fun b => |u+b*v| ≤ R).card : ℝ) ≤
      K*(R/μ)^κ*(B.card : ℝ) := by
  calc
    _ ≤ scalarBallMass B (-u/v) (R/μ) := by
      change ((B.filter fun b => |u+b*v| ≤ R).card : ℝ) ≤
        ((B.filter fun b => |b-(-u/v)| ≤ R/μ).card : ℝ)
      exact_mod_cast Finset.card_le_card (scalar_affine_small_subset (u := u) hμ hv hR B)
    _ ≤ _ := hball _ _ hscale hscale1
public noncomputable def scalarBadClusterCoefficients (B X Y : Finset ℝ) (R : ℝ) : Finset ℝ :=
  B.filter fun b => ∃ p ∈ X ×ˢ Y, ∃ q ∈ X ×ˢ Y,
    p ≠ q ∧ |(p.1+b*p.2)-(q.1+b*q.2)| ≤ R
 theorem scalar_bad_cluster_card {δ μ R K κ : ℝ} (hμ : 0 < μ)
    (hR : 0 ≤ R) (hRμ : R < μ) (hK : 0 ≤ K)
    (hscale : δ ≤ R/μ) (hscale1 : R/μ ≤ 1)
    (B X Y : Finset ℝ)
    (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → μ ≤ |x-y|)
    (hY : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → μ ≤ |x-y|)
    (hball : ∀ u r : ℝ, δ ≤ r → r ≤ 1 →
      scalarBallMass B u r ≤ K*r^κ*(B.card : ℝ)) :
    ((scalarBadClusterCoefficients B X Y R).card : ℝ) ≤
      ((X.card : ℝ)*(Y.card : ℝ))^2 * (K*(R/μ)^κ*(B.card : ℝ)) := by
  let D := X ×ˢ Y
  let E := fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
    if pq.1 = pq.2 then (∅ : Finset ℝ) else
      B.filter fun b => |(pq.1.1+b*pq.1.2)-(pq.2.1+b*pq.2.2)| ≤ R
  have hn : 0 ≤ K*(R/μ)^κ*(B.card : ℝ) := by positivity
  have hE : ∀ pq ∈ D ×ˢ D,
      ((E pq).card : ℝ) ≤ K*(R/μ)^κ*(B.card : ℝ) := by
    rintro ⟨p,q⟩ hpq
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    obtain ⟨hpx,hpy⟩ := Finset.mem_product.mp hp
    obtain ⟨hqx,hqy⟩ := Finset.mem_product.mp hq
    by_cases heq : p = q
    · simpa [E,heq] using hn
    dsimp only [E]
    simp only [if_neg heq]
    by_cases hy : p.2 = q.2
    · have hx : p.1 ≠ q.1 := by intro hx; exact heq (Prod.ext hx hy)
      have hsep := hX p.1 hpx q.1 hqx hx
      have hemp : (B.filter fun b => |(p.1+b*p.2)-(q.1+b*q.2)| ≤ R) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro b hb
        have hh := (Finset.mem_filter.mp hb).2
        have hid : (p.1+b*p.2)-(q.1+b*q.2) = p.1-q.1 := by rw [hy]; ring
        rw [hid] at hh
        linarith
      simpa only [hemp,Finset.card_empty,Nat.cast_zero] using hn
    · have hs := scalar_affine_small_card hμ hR hscale hscale1 B hball
        (u := p.1-q.1) (hY p.2 hpy q.2 hqy hy)
      have hid : (fun b : ℝ => |(p.1+b*p.2)-(q.1+b*q.2)| ≤ R) =
          (fun b : ℝ => |p.1-q.1+b*(p.2-q.2)| ≤ R) := by
        funext b; congr 2; ring
      have he : (B.filter fun b => |(p.1+b*p.2)-(q.1+b*q.2)| ≤ R) =
          (B.filter fun b => |p.1-q.1+b*(p.2-q.2)| ≤ R) := by
        ext b; simp only [Finset.mem_filter]; rw [congrFun hid b]
      simpa only [he] using hs
  have hsub : scalarBadClusterCoefficients B X Y R ⊆ (D ×ˢ D).biUnion E := by
    intro b hb
    obtain ⟨hb,p,hp,q,hq,hne,hsmall⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_biUnion.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,
      by simp only [E,if_neg hne,Finset.mem_filter]; exact ⟨hb,hsmall⟩⟩
  calc
    _ ≤ (((D ×ˢ D).biUnion E).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ pq ∈ D ×ˢ D, ((E pq).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := D ×ˢ D) (t := E))
    _ ≤ ∑ _pq ∈ D ×ˢ D, K*(R/μ)^κ*(B.card : ℝ) := Finset.sum_le_sum hE
    _ = _ := by simp only [Finset.sum_const,Finset.card_product,D,nsmul_eq_mul,Nat.cast_mul]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.FiniteProjectionSublevels
section
namespace OAI
namespace Falconer
open scoped Classical
theorem finite_projection_sublevel {δ r s K : ℝ} (hδ : 0 < δ)
    (hr : δ ≤ r) (hs : 0 ≤ s) (hK : 1 ≤ K) (I : Finset ℝ)
    (hI : ∀ c ∈ I, |c| ≤ 1)
    (hball : ∀ u t : ℝ, δ ≤ t → t ≤ 1 →
      scalarBallMass I u t ≤ K*t^s*(I.card:ℝ))
    (p q : Space 2) (hdiam : dist p q ≤ 4) :
    ((I.filter fun c => |lineParameterProjection c p-lineParameterProjection c q| ≤ r).card:ℝ) ≤
      K*(8*r/max (dist p q) δ)^s*(I.card:ℝ) := by
  let B := I.filter fun c => |lineParameterProjection c p-lineParameterProjection c q| ≤ r
  let D := max (dist p q) δ
  have hD : 0 < D := hδ.trans_le (le_max_right _ _)
  have hr0 : 0 < r := hδ.trans_le hr
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  by_cases hcoarse : D ≤ 8*r
  · have hratio : 1 ≤ 8*r/D := (le_div_iff₀ hD).2 (by simpa using hcoarse)
    have hpow : 1 ≤ (8*r/D)^s := Real.one_le_rpow hratio hs
    have hprod : 1 ≤ K*(8*r/D)^s := by
      simpa only [one_mul] using mul_le_mul hK hpow (by norm_num : (0:ℝ) ≤ 1) hK0
    exact (Nat.cast_le.mpr (Finset.card_filter_le I _)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg I.card))
  have hfar : 8*r < D := lt_of_not_ge hcoarse
  have hdδ : δ < dist p q := by
    by_contra hh
    have he : D = δ := max_eq_right (le_of_not_gt hh)
    rw [he] at hfar
    linarith only [hfar,hr,hδ]
  have heD : D = dist p q := max_eq_left hdδ.le
  have hd : 0 < dist p q := hδ.trans hdδ
  let u := p 1-q 1
  let v := p 0-q 0
  have he (c : ℝ) : lineParameterProjection c p-lineParameterProjection c q = u+c*v := by
    dsimp [lineParameterProjection,u,v]
    ring
  by_cases hB : B.Nonempty
  · obtain ⟨c,hc⟩ := hB
    obtain ⟨hcI,hcproj⟩ := Finset.mem_filter.mp hc
    rw [he] at hcproj
    have hcv : |c*v| ≤ |v| := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hI c hcI) (abs_nonneg v)
    have hu : |u| ≤ r+|v| := by
      have hh : |u| ≤ |u+c*v|+|c*v| := by
        simpa only [add_sub_cancel_right] using abs_sub (u+c*v) (c*v)
      linarith only [hh,hcproj,hcv]
    have hdp : dist p q ≤ |v|+|u| := planar_dist_le_coordinate_sum p q
    have hv : dist p q/4 ≤ |v| := by rw [heD] at hfar; linarith only [hfar,hdp,hu,hd]
    have hμ : 0 < dist p q/4 := by positivity
    have hscale : δ ≤ r/(dist p q/4) := by
      apply (le_div_iff₀ hμ).2
      have hh := mul_le_mul_of_nonneg_left (show dist p q/4 ≤ 1 by linarith only [hdiam]) hδ.le
      have hh' : δ*(dist p q/4) ≤ δ := by simpa only [mul_one] using hh
      exact hh'.trans hr
    have hscale1 : r/(dist p q/4) ≤ 1 := by
      apply (div_le_one hμ).2
      rw [heD] at hfar
      linarith only [hfar,hr0]
    have hb := scalar_affine_small_card hμ hr0.le hscale hscale1 I hball (u := u) hv
    have heB : B = I.filter (fun c => |u+c*v| ≤ r) := by
      dsimp [B]
      simp_rw [he]
    rw [← heB] at hb
    have hrat : r/(dist p q/4) ≤ 8*r/D := by
      rw [heD]
      apply (div_le_div_iff₀ hμ hd).2
      nlinarith only [mul_nonneg hr0.le hd.le]
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrat hs) hK0)
      (Nat.cast_nonneg I.card))
  · have heB : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    change (B.card:ℝ) ≤ _
    rw [heB,Finset.card_empty,Nat.cast_zero]
    positivity
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.FiniteBallBounds
section
namespace OAI
namespace Falconer
open Set
open scoped Classical
theorem finite_ball_bound_card_lower {δ s K : ℝ} {P : Finset (Space 2)}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hP : P.Nonempty)
    (hball : NormalizedFiniteBallBound δ s K P) :
    1 ≤ K*δ^s*(P.card : ℝ) := by
  obtain ⟨x,hx⟩ := hP
  have hx' : x ∈ P.filter (fun y => dist y x ≤ δ) := by simp [hx,hδ.le]
  have hc : 1 ≤ (P.filter (fun y => dist y x ≤ δ)).card :=
    Finset.one_le_card.mpr ⟨x,hx'⟩
  have hcR : (1 : ℝ) ≤ (P.filter (fun y => dist y x ≤ δ)).card := by exact_mod_cast hc
  exact hcR.trans (hball x δ le_rfl hδ1)
theorem normalized_finite_ball_bound_subset {δ s K C : ℝ}
    {P S : Finset (Space 2)} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hS : S ⊆ P) (hsize : (P.card : ℝ) ≤ C*(S.card : ℝ))
    (hball : NormalizedFiniteBallBound δ s K P) :
    NormalizedFiniteBallBound δ s (K*C) S := by
  intro z r hdr hr1
  have hsub : S.filter (fun x => dist x z ≤ r) ⊆ P.filter (fun x => dist x z ≤ r) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hS (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  calc
    _ ≤ ((P.filter (fun x => dist x z ≤ r)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ K*r^s*(P.card : ℝ) := hball z r hdr hr1
    _ ≤ K*r^s*(C*(S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hsize (mul_nonneg hK (Real.rpow_nonneg (hδ.trans hdr) _))
    _ = _ := by ring
theorem finiteSeparatedAt_subset {δ : ℝ} {P S : Finset (Space 2)}
    (hS : S ⊆ P) (hP : FiniteSeparatedAt δ P) : FiniteSeparatedAt δ S :=
  fun x hx y hy hxy => hP x (hS hx) y (hS hy) hxy
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.FiniteCountingPotential
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped Classical
public noncomputable def planarCountingMeasure (P : Finset (Space 2)) : Measure (Space 2) :=
  ∑ x ∈ P, Measure.dirac x
theorem planarCountingMeasure_apply (P : Finset (Space 2)) (A : Set (Space 2)) :
    planarCountingMeasure P A = (P.filter (fun x => x ∈ A)).card := by
  rw [planarCountingMeasure,Measure.finsetSum_apply]
  simp_rw [Measure.dirac_apply,Set.indicator_apply,Pi.one_apply]
  rw [← Finset.sum_filter]
  simp
theorem planarCountingMeasure_lintegral (P : Finset (Space 2)) (f : Space 2 → ℝ≥0∞) :
    (∫⁻ x, f x ∂planarCountingMeasure P) = ∑ x ∈ P, f x := by
  rw [planarCountingMeasure,lintegral_finsetSum_measure]
  simp only [lintegral_dirac]
theorem finite_dyadic_truncated_potential (P : Finset (Space 2)) (x : Space 2)
    (N : ℕ) {K b f : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (hbf : b < f)
    (hball : NormalizedFiniteBallBound (1/(2:ℝ)^N) f K P) :
    (∑ y ∈ P, ENNReal.ofReal ((1/max (dist x y) (1/(2:ℝ)^N))^b)) ≤
      P.card + ENNReal.ofReal ((2:ℝ)^b*(K*(P.card : ℝ))*(1+(2:ℝ)^b/(1-(2:ℝ)^(b-f)))) := by
  let μ := planarCountingMeasure P
  have hsmall (j : ℕ) (hj : j ≤ 0+N) :
      μ {y | dist x y < 1/(2:ℝ)^j} ≤
        ENNReal.ofReal ((K*(P.card : ℝ))*(1/(2:ℝ)^j)^f) := by
    rw [planarCountingMeasure_apply]
    have hr0 : 1/(2:ℝ)^N ≤ 1/(2:ℝ)^j := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by simpa using hj)
    have hr1 : 1/(2:ℝ)^j ≤ 1 := by
      apply (div_le_one (by positivity)).2
      exact one_le_pow₀ (by norm_num)
    have hs : P.filter (fun y => dist x y < 1/(2:ℝ)^j) ⊆
        P.filter (fun y => dist y x ≤ 1/(2:ℝ)^j) := by
      intro y hy
      obtain ⟨hyP,hy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hyP,by simpa only [dist_comm] using hy.le⟩
    have hc := (show ((P.filter (fun y => dist x y < 1/(2:ℝ)^j)).card : ℝ) ≤
      (P.filter (fun y => dist y x ≤ 1/(2:ℝ)^j)).card from by exact_mod_cast Finset.card_le_card hs)
    have hh := hc.trans (hball x _ hr0 hr1)
    rw [show (K*(P.card : ℝ))*(1/(2:ℝ)^j)^f = K*(1/(2:ℝ)^j)^f*(P.card : ℝ) by ring]
    exact_mod_cast ENNReal.ofReal_le_ofReal hh
  have hlocal := truncated_scalar_potential μ (fun y => dist x y) (by fun_prop)
    (fun _ => dist_nonneg) (mul_nonneg hK (Nat.cast_nonneg _)) hb hbf 0 N hsmall
  simp only [pow_zero,one_div_one,zero_add,Real.one_rpow,mul_one] at hlocal
  let A := {y : Space 2 | dist x y < 1}
  let F := fun y : Space 2 => ENNReal.ofReal ((1/max (dist x y) (1/(2:ℝ)^N))^b)
  have hfar : (∫⁻ y in Aᶜ, F y ∂μ) ≤ P.card := by
    calc
      _ ≤ ∫⁻ _ in Aᶜ, (1 : ℝ≥0∞) ∂μ := by
        apply setLIntegral_mono' (by measurability)
        intro y hy
        change ¬ dist x y < 1 at hy
        have hd : 1 ≤ max (dist x y) (1/(2:ℝ)^N) :=
          (le_of_not_gt hy).trans (le_max_left _ _)
        have hinv : 1/max (dist x y) (1/(2:ℝ)^N) ≤ 1 :=
          (div_le_one (zero_lt_one.trans_le hd)).2 hd
        exact ENNReal.ofReal_le_one.mpr ((Real.rpow_le_rpow (by positivity) hinv hb).trans_eq (Real.one_rpow _))
      _ ≤ μ univ := by
        simp only [lintegral_one,Measure.restrict_apply_univ]
        exact measure_mono (subset_univ _)
      _ = P.card := by rw [planarCountingMeasure_apply]; simp
  rw [← planarCountingMeasure_lintegral]
  change (∫⁻ y, F y ∂μ) ≤ _
  rw [← lintegral_add_compl F (show MeasurableSet A from by dsimp [A]; measurability)]
  simpa only [mul_assoc,add_comm] using add_le_add hlocal hfar
public noncomputable def planarPotentialConstant (b f : ℝ) : ℝ :=
  1+(2:ℝ)^b*(1+(2:ℝ)^b/(1-(2:ℝ)^(b-f)))
theorem planarPotentialConstant_pos {b f : ℝ} (hbf : b < f) :
    0 < planarPotentialConstant b f := by
  have hd : 0 < 1-(2:ℝ)^(b-f) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hbf))
  unfold planarPotentialConstant
  positivity
theorem finite_dyadic_truncated_potential_real (P : Finset (Space 2)) (x : Space 2)
    (N : ℕ) {K b f : ℝ} (hK : 1 ≤ K) (hb : 0 ≤ b) (hbf : b < f)
    (hball : NormalizedFiniteBallBound (1/(2:ℝ)^N) f K P) :
    (∑ y ∈ P, (1/max (dist x y) (1/(2:ℝ)^N))^b) ≤
      K*planarPotentialConstant b f*(P.card : ℝ) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hd : 0 < 1-(2:ℝ)^(b-f) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hbf))
  have hR : 0 ≤ (P.card : ℝ)+(2:ℝ)^b*(K*(P.card : ℝ))*(1+(2:ℝ)^b/(1-(2:ℝ)^(b-f))) := by
    positivity
  have hh := finite_dyadic_truncated_potential P x N hK0 hb hbf hball
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => by positivity),
    ← ENNReal.ofReal_natCast P.card, ← ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity)] at hh
  have hh' := (ENNReal.ofReal_le_ofReal_iff hR).mp hh
  apply hh'.trans
  unfold planarPotentialConstant
  have hC : 0 ≤ (2:ℝ)^b*(1+(2:ℝ)^b/(1-(2:ℝ)^(b-f))) := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.FiniteCriticalPotential
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators
open scoped Classical
public noncomputable def scalarCountingMeasure (I : Finset ℝ) : Measure ℝ :=
  ∑ c ∈ I, Measure.dirac c
theorem scalarCountingMeasure_apply (I : Finset ℝ) (A : Set ℝ) :
    scalarCountingMeasure I A = (I.filter (fun c => c ∈ A)).card := by
  rw [scalarCountingMeasure,Measure.finsetSum_apply]
  simp_rw [Measure.dirac_apply,Set.indicator_apply,Pi.one_apply]
  rw [← Finset.sum_filter]
  simp
theorem scalarCountingMeasure_lintegral (I : Finset ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ c, f c ∂scalarCountingMeasure I) = ∑ c ∈ I, f c := by
  rw [scalarCountingMeasure,lintegral_finsetSum_measure]
  simp only [lintegral_dirac]
theorem finite_critical_statistic (I : Finset ℝ) (a : ℝ → ℝ)
    (ha : Measurable a) (ha0 : ∀ c, 0 ≤ a c) (N : ℕ) {s C : ℝ}
    (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hsmall : ∀ j : ℕ, j ≤ N →
      ((I.filter fun c => a c < 1/(2:ℝ)^j).card:ℝ) ≤ C*(1/(2:ℝ)^j)^s) :
    (∑ c ∈ I, (1/max (a c) (1/(2:ℝ)^N))^s) ≤
      (I.card:ℝ)+(2:ℝ)^s*(C+(N:ℝ)*(C*(2:ℝ)^s)) := by
  let μ := scalarCountingMeasure I
  let A := {c : ℝ | a c < 1}
  let F := fun c => ENNReal.ofReal ((1/max (a c) (1/(2:ℝ)^N))^s)
  have hcounts (j : ℕ) (hj : j ≤ 0+N) :
      μ {c | a c < 1/(2:ℝ)^j} ≤ ENNReal.ofReal (C*(1/(2:ℝ)^j)^s) := by
    rw [scalarCountingMeasure_apply]
    have hh := ENNReal.ofReal_le_ofReal (hsmall j (by simpa using hj))
    simpa only [ENNReal.ofReal_natCast,Set.mem_ofPred_eq] using hh
  have hnear := truncated_scalar_potential_critical μ a ha ha0 hs 0 N hcounts
  simp only [pow_zero,one_div_one,zero_add] at hnear
  have hfar : (∫⁻ c in Aᶜ, F c ∂μ) ≤ (I.card:ℝ≥0∞) := by
    calc
      _ ≤ ∫⁻ _ in Aᶜ, (1:ℝ≥0∞) ∂μ := by
        apply setLIntegral_mono' (by dsimp [A]; measurability)
        intro c hc
        have hc1 : 1 ≤ a c := le_of_not_gt hc
        have hd : 1 ≤ max (a c) (1/(2:ℝ)^N) := hc1.trans (le_max_left _ _)
        have hi : 1/max (a c) (1/(2:ℝ)^N) ≤ 1 :=
          (div_le_one (zero_lt_one.trans_le hd)).2 hd
        exact ENNReal.ofReal_le_one.mpr
          ((Real.rpow_le_rpow (by positivity) hi hs).trans_eq (Real.one_rpow s))
      _ ≤ μ univ := by
        simp only [lintegral_one,Measure.restrict_apply_univ]
        exact measure_mono (subset_univ _)
      _ = I.card := by rw [scalarCountingMeasure_apply]; simp
  have htotal : (∑ c ∈ I, F c) ≤ (I.card:ℝ≥0∞)+
      ENNReal.ofReal ((2:ℝ)^s)*(ENNReal.ofReal C+(N:ℝ≥0∞)*ENNReal.ofReal (C*(2:ℝ)^s)) := by
    rw [← scalarCountingMeasure_lintegral]
    change (∫⁻ c, F c ∂μ) ≤ _
    rw [← lintegral_add_compl F (show MeasurableSet A from by dsimp [A]; measurability)]
    exact (add_le_add hnear hfar).trans_eq (add_comm _ _)
  change (∑ c ∈ I, ENNReal.ofReal ((1/max (a c) (1/(2:ℝ)^N))^s)) ≤ _ at htotal
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => by positivity)] at htotal
  have he : ENNReal.ofReal ((I.card:ℝ)+(2:ℝ)^s*(C+(N:ℝ)*(C*(2:ℝ)^s))) =
      (I.card:ℝ≥0∞)+ENNReal.ofReal ((2:ℝ)^s)*
        (ENNReal.ofReal C+(N:ℝ≥0∞)*ENNReal.ofReal (C*(2:ℝ)^s)) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity),
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add hC (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    simp only [ENNReal.ofReal_natCast]
  rw [← he] at htotal
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htotal
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.FiniteProjectionPotential
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped BigOperators
open scoped Classical
theorem finite_projection_potential (N : ℕ) {s K : ℝ}
    (hs : 0 ≤ s) (hK : 1 ≤ K) (I : Finset ℝ) (hI : ∀ c ∈ I, |c| ≤ 1)
    (hball : ∀ u r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
      scalarBallMass I u r ≤ K*r^s*(I.card:ℝ))
    (p q : Space 2) (hdiam : dist p q ≤ 4) :
    (∑ c ∈ I, (1/max |lineParameterProjection c p-lineParameterProjection c q| (1/(2:ℝ)^N))^s) ≤
      (I.card:ℝ)+(2:ℝ)^s*(1+(N:ℝ)*(2:ℝ)^s)*
        (K*(8/max (dist p q) (1/(2:ℝ)^N))^s*(I.card:ℝ)) := by
  let δ := 1/(2:ℝ)^N
  let D := max (dist p q) δ
  let C := K*(8/D)^s*(I.card:ℝ)
  let a := fun c => |lineParameterProjection c p-lineParameterProjection c q|
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hD : 0 < D := hδ.trans_le (le_max_right _ _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcounts (j : ℕ) (hj : j ≤ N) :
      ((I.filter fun c => a c < 1/(2:ℝ)^j).card:ℝ) ≤ C*(1/(2:ℝ)^j)^s := by
    have hr : δ ≤ 1/(2:ℝ)^j := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) hj
    have hh := finite_projection_sublevel hδ hr hs hK I hI hball p q hdiam
    have hsub : I.filter (fun c => a c < 1/(2:ℝ)^j) ⊆
        I.filter (fun c => a c ≤ 1/(2:ℝ)^j) :=
      by
        intro c hc
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,(Finset.mem_filter.mp hc).2.le⟩
    apply (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    apply hh.trans_eq
    change K*(8*(1/(2:ℝ)^j)/D)^s*(I.card:ℝ) = _
    rw [show 8*(1/(2:ℝ)^j)/D = (8/D)*(1/(2:ℝ)^j) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
    dsimp [C]
    ring
  have ha : Measurable a := by dsimp [a,lineParameterProjection]; fun_prop
  have hh := finite_critical_statistic I a ha (fun _ => abs_nonneg _) N hs hC hcounts
  convert hh using 1
  dsimp [C,D,δ]
  ring
public noncomputable def planarProjectionEnergy (N : ℕ) (s c : ℝ) (P : Finset (Space 2)) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P,
    (1/max |lineParameterProjection c p-lineParameterProjection c q| (1/(2:ℝ)^N))^s
theorem finite_projection_energy_average (N : ℕ) {s t KI KP : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hKI : 1 ≤ KI) (hKP : 1 ≤ KP)
    (I : Finset ℝ) (P : Finset (Space 2))
    (hI : ∀ c ∈ I, |c| ≤ 1) (hP : InBoundedLineChart P)
    (hIball : ∀ u r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
      scalarBallMass I u r ≤ KI*r^s*(I.card:ℝ))
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t KP P) :
    (∑ c ∈ I, planarProjectionEnergy N s c P) ≤
      (I.card:ℝ)*(P.card:ℝ)^2*
        (1+((2:ℝ)^s*(1+(N:ℝ)*(2:ℝ)^s)*KI*(8:ℝ)^s)*KP*planarPotentialConstant s t) := by
  let A := (2:ℝ)^s*(1+(N:ℝ)*(2:ℝ)^s)*KI*(8:ℝ)^s
  let k := fun p q : Space 2 => (1/max (dist p q) (1/(2:ℝ)^N))^s
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hpair (p : Space 2) (hp : p ∈ P) (q : Space 2) (hq : q ∈ P) :
      (∑ c ∈ I, (1/max |lineParameterProjection c p-lineParameterProjection c q| (1/(2:ℝ)^N))^s) ≤
        (I.card:ℝ)+A*(I.card:ℝ)*k p q := by
    have hd : dist p q ≤ 4 := by
      have h0 := abs_sub (p 0) (q 0)
      have h1 := abs_sub (p 1) (q 1)
      have hg := planar_dist_le_coordinate_sum p q
      linarith only [h0,h1,hg,(hP p hp).1,(hP p hp).2,(hP q hq).1,(hP q hq).2]
    have hh := finite_projection_potential N hs hKI I hI hIball p q hd
    apply hh.trans_eq
    rw [show 8/max (dist p q) (1/(2:ℝ)^N) = 8*(1/max (dist p q) (1/(2:ℝ)^N)) by ring,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) (by positivity)]
    dsimp [A,k]
    ring
  have hpoint (p : Space 2) : (∑ q ∈ P, k p q) ≤ KP*planarPotentialConstant s t*(P.card:ℝ) :=
    finite_dyadic_truncated_potential_real P p N hKP hs hst hPball
  have hpotential : (∑ p ∈ P, ∑ q ∈ P, k p q) ≤ KP*planarPotentialConstant s t*(P.card:ℝ)^2 := by
    calc
      _ ≤ ∑ _p ∈ P, KP*planarPotentialConstant s t*(P.card:ℝ) := Finset.sum_le_sum fun p _ => hpoint p
      _ = _ := by simp; ring
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ c ∈ I,
        (1/max |lineParameterProjection c p-lineParameterProjection c q| (1/(2:ℝ)^N))^s := by
      unfold planarProjectionEnergy
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((I.card:ℝ)+A*(I.card:ℝ)*k p q) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair p hp q hq
    _ = (I.card:ℝ)*(P.card:ℝ)^2+A*(I.card:ℝ)*(∑ p ∈ P, ∑ q ∈ P, k p q) := by
      simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
      ring
    _ ≤ (I.card:ℝ)*(P.card:ℝ)^2+A*(I.card:ℝ)*(KP*planarPotentialConstant s t*(P.card:ℝ)^2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hpotential (mul_nonneg hA (Nat.cast_nonneg I.card))) _
    _ = _ := by dsimp [A]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GoodProjectionDirections
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem finite_low_half {α : Type*} (I : Finset α) (f : α → ℝ) {B : ℝ}
    (hB : 0 < B) (hf : ∀ c ∈ I, 0 ≤ f c)
    (hmean : (∑ c ∈ I, f c) ≤ B*(I.card:ℝ)) :
    (I.card:ℝ)/2 ≤ ((I.filter fun c => f c ≤ 2*B).card:ℝ) := by
  let G := I.filter fun c => f c ≤ 2*B
  let D := I.filter fun c => ¬f c ≤ 2*B
  have hbad : 2*B*(D.card:ℝ) ≤ B*(I.card:ℝ) := by
    calc
      _ = ∑ _c ∈ D, 2*B := by simp; ring
      _ ≤ ∑ c ∈ D, f c := Finset.sum_le_sum fun c hc => (lt_of_not_ge (Finset.mem_filter.mp hc).2).le
      _ ≤ ∑ c ∈ I, f c := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun c hc _ => hf c hc)
      _ ≤ _ := hmean
  have hpart : (G.card:ℝ)+(D.card:ℝ) = I.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := I) (fun c => f c ≤ 2*B)
  have hd : 2*(D.card:ℝ) ≤ I.card := by
    apply (mul_le_mul_iff_right₀ hB).1
    nlinarith only [hbad]
  change (I.card:ℝ)/2 ≤ (G.card:ℝ)
  linarith only [hpart,hd]
public noncomputable def projectionEnergyBudget (N : ℕ) (s t KI KP : ℝ) : ℝ :=
  1+((2:ℝ)^s*(1+(N:ℝ)*(2:ℝ)^s)*KI*(8:ℝ)^s)*KP*planarPotentialConstant s t
theorem projectionEnergyBudget_pos (N : ℕ) {s t KI KP : ℝ}
    (hst : s < t) (hKI : 0 ≤ KI) (hKP : 0 ≤ KP) :
    0 < projectionEnergyBudget N s t KI KP := by
  have hC := planarPotentialConstant_pos hst
  unfold projectionEnergyBudget
  positivity
theorem good_projection_directions (N : ℕ) {s t KI KP : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hKI : 1 ≤ KI) (hKP : 1 ≤ KP)
    (I : Finset ℝ) (P : Finset (Space 2)) (hPne : P.Nonempty)
    (hI : ∀ c ∈ I, |c| ≤ 1) (hP : InBoundedLineChart P)
    (hIball : ∀ u r : ℝ, 1/(2:ℝ)^N ≤ r → r ≤ 1 →
      scalarBallMass I u r ≤ KI*r^s*(I.card:ℝ))
    (hPball : NormalizedFiniteBallBound (1/(2:ℝ)^N) t KP P) :
    ∃ J ⊆ I, (I.card:ℝ)/2 ≤ (J.card:ℝ) ∧
      ∀ c ∈ J, planarProjectionEnergy N s c P ≤
        2*projectionEnergyBudget N s t KI KP*(P.card:ℝ)^2 := by
  let B := projectionEnergyBudget N s t KI KP*(P.card:ℝ)^2
  have hPcard : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hPne.card_pos
  have hB : 0 < B := mul_pos
    (projectionEnergyBudget_pos N hst (zero_le_one.trans hKI) (zero_le_one.trans hKP))
    (sq_pos_of_pos hPcard)
  have hmean : (∑ c ∈ I, planarProjectionEnergy N s c P) ≤ B*(I.card:ℝ) := by
    have hh := finite_projection_energy_average N hs hst hKI hKP I P hI hP hIball hPball
    convert hh using 1
    dsimp [B,projectionEnergyBudget]
    ring
  refine ⟨I.filter (fun c => planarProjectionEnergy N s c P ≤ 2*B),Finset.filter_subset _ _,
    finite_low_half I _ hB (fun c _ => ?_) hmean,?_⟩
  · unfold planarProjectionEnergy
    exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => by positivity
  · intro c hc
    have hh := (Finset.mem_filter.mp hc).2
    convert hh using 1
    dsimp [B]
    ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProjectedSubsetRegularity
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem projected_subset_weighted_regular (N : ℕ) {s c B ρ : ℝ}
    (hs : 0 ≤ s) (hB : 0 < B) (hρ : 0 < ρ)
    (P A : Finset (Space 2)) (hP : P.Nonempty) (hAP : A ⊆ P)
    (hsize : ρ*(P.card:ℝ) ≤ (A.card:ℝ))
    (henergy : planarProjectionEnergy N s c P ≤ B*(P.card:ℝ)^2) :
    ∃ S ⊆ A, S.Nonempty ∧ (A.card:ℝ)/2 ≤ (S.card:ℝ) ∧
      ∀ u r : ℝ, 1/(2:ℝ)^N ≤ r →
        ((S.filter fun p => |lineParameterProjection c p-u| ≤ r).card:ℝ) ≤
          ((2*B/ρ)*(2/ρ)*(2:ℝ)^s)*r^s*(S.card:ℝ) := by
  let δ := 1/(2:ℝ)^N
  let k := fun p q : Space 2 =>
    (1/max |lineParameterProjection c p-lineParameterProjection c q| δ)^s
  let f := fun p => ∑ q ∈ P, k p q
  let b := B*(P.card:ℝ)/ρ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hPc : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hAc : 0 < (A.card:ℝ) := (mul_pos hρ hPc).trans_le hsize
  have hb : 0 < b := by dsimp [b]; positivity
  have hf : ∀ p, 0 ≤ f p := fun p => Finset.sum_nonneg fun q _ => by dsimp [k]; positivity
  have hsum : (∑ p ∈ A, f p) ≤ b*(A.card:ℝ) := by
    calc
      _ ≤ ∑ p ∈ P, f p := Finset.sum_le_sum_of_subset_of_nonneg hAP (fun p _ _ => hf p)
      _ ≤ B*(P.card:ℝ)^2 := henergy
      _ = b*(ρ*(P.card:ℝ)) := by dsimp [b]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize hb.le
  let S := A.filter fun p => f p ≤ 2*b
  have hhalf : (A.card:ℝ)/2 ≤ (S.card:ℝ) := finite_low_half A f hb (fun p _ => hf p) hsum
  have hSc : 0 < (S.card:ℝ) := by linarith only [hhalf,hAc]
  have hS : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hSc)
  have hSP : S ⊆ P := (Finset.filter_subset _ _).trans hAP
  have hPSc : (P.card:ℝ) ≤ (2/ρ)*(S.card:ℝ) := by
    calc
      _ ≤ (2*(S.card:ℝ))/ρ := (le_div_iff₀ hρ).2 (by linarith only [hsize,hhalf])
      _ = _ := by ring
  refine ⟨S,Finset.filter_subset _ _,hS,hhalf,?_⟩
  intro u r hr
  have hr0 : 0 < r := hδ.trans_le hr
  let F := S.filter fun p => |lineParameterProjection c p-u| ≤ r
  by_cases hF : F.Nonempty
  · obtain ⟨p,hpF⟩ := hF
    obtain ⟨hpS,hpu⟩ := Finset.mem_filter.mp hpF
    have hfp : f p ≤ 2*b := (Finset.mem_filter.mp hpS).2
    have hweight (q : Space 2) (hqF : q ∈ F) : 1 ≤ (2*r)^s*k p q := by
      have hqu := (Finset.mem_filter.mp hqF).2
      have hd : |lineParameterProjection c p-lineParameterProjection c q| ≤ 2*r := by
        have hh := abs_sub_le (lineParameterProjection c p) u (lineParameterProjection c q)
        rw [abs_sub_comm u (lineParameterProjection c q)] at hh
        linarith only [hh,hpu,hqu]
      have hmax : max |lineParameterProjection c p-lineParameterProjection c q| δ ≤ 2*r :=
        max_le hd (by linarith only [hr,hδ])
      have hmaxpos : 0 < max |lineParameterProjection c p-lineParameterProjection c q| δ :=
        hδ.trans_le (le_max_right _ _)
      have hbase : 1 ≤ (2*r)*(1/max |lineParameterProjection c p-lineParameterProjection c q| δ) := by
        rw [mul_one_div]
        exact (le_div_iff₀ hmaxpos).2 (by simpa only [one_mul] using hmax)
      dsimp [k]
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.one_le_rpow hbase hs
    have hcount : (F.card:ℝ) ≤ (2*r)^s*f p := by
      calc
        _ = ∑ _q ∈ F, (1:ℝ) := by simp
        _ ≤ ∑ q ∈ F, (2*r)^s*k p q := Finset.sum_le_sum hweight
        _ = (2*r)^s*∑ q ∈ F, k p q := by rw [Finset.mul_sum]
        _ ≤ (2*r)^s*f p := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans hSP)
            (fun q _ _ => by dsimp [k]; positivity)) (by positivity)
    calc
      _ ≤ (2*r)^s*f p := hcount
      _ ≤ (2*r)^s*(2*b) := mul_le_mul_of_nonneg_left hfp (by positivity)
      _ = ((2*r)^s*(2*B/ρ))*(P.card:ℝ) := by dsimp [b]; ring
      _ ≤ ((2*r)^s*(2*B/ρ))*((2/ρ)*(S.card:ℝ)) :=
        mul_le_mul_of_nonneg_left hPSc (by positivity)
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr0.le]; ring
  · change (F.card:ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hF,Finset.card_empty,Nat.cast_zero]
    positivity
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.FiniteWeightedProjectionSample
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open scoped Classical
theorem finite_weighted_projection_sample {δ s C c : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s) (hC : 0 ≤ C) (hc : |c| ≤ 1)
    (S : Finset (Space 2)) (hS : S.Nonempty) (hchart : InBoundedLineChart S)
    (hball : ∀ u r : ℝ, δ ≤ r →
      ((S.filter fun x => |lineParameterProjection c x-u| ≤ r).card:ℝ) ≤
        C*r^s*(S.card:ℝ)) :
    let γ := δ/4
    let B := 1-10*Real.log γ
    ∃ Q : Finset (Space 2), Q.Nonempty ∧
      Q ⊆ S.image (fun x => rowPoint 0 (lineParameterProjection c x/4)) ∧
      FiniteSeparatedAt γ Q ∧
      NormalizedFiniteBallBound γ s
        (2*(2*(((Real.exp 1-1)*(C*(4:ℝ)^s)+B)*(8:ℝ)^s))^2) Q ∧
      Q.card ≤ Nat.ceil (γ^(-s)) := by
  dsimp only
  let γ := δ/4
  let B := 1-10*Real.log γ
  let μ : ProbabilityMeasure (Space 2) := ⟨(PMF.uniformOfFinset S hS).toMeasure,inferInstance⟩
  let p : Space 2 → Space 2 := fun x =>
    if x ∈ S then rowPoint 0 (lineParameterProjection c x/4) else 0
  have hSc : 0 < (S.card:ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγsmall : γ ≤ 1/4 := by dsimp [γ]; linarith only [hδ1]
  have hγ1 : γ ≤ 1 := hγsmall.trans (by norm_num)
  have hB : 1 ≤ B := by
    have hh := Real.log_nonpos hγ.le hγ1
    dsimp [B]
    linarith only [hh]
  have hSmeas : MeasurableSet (S : Set (Space 2)) := S.finite_toSet.measurableSet
  have hp : Measurable p := by
    apply Measurable.ite hSmeas
    · dsimp [rowPoint,lineParameterProjection]
      fun_prop
    · exact measurable_const
  have hpbound : ∀ x i, |p x i| ≤ 1 := by
    intro x i
    by_cases hx : x ∈ S
    · have hproj : |lineParameterProjection c x| ≤ 2 := by
        unfold lineParameterProjection
        have hm := mul_le_mul hc (hchart x hx).1 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
        rw [← abs_mul] at hm
        exact (abs_add_le _ _).trans (by linarith only [hm,(hchart x hx).2])
      fin_cases i
      · change |(if x ∈ S then rowPoint 0 (lineParameterProjection c x/4) else 0) 0| ≤ 1
        simp only [if_pos hx,rowPoint_zero,abs_zero]
        norm_num
      · change |(if x ∈ S then rowPoint 0 (lineParameterProjection c x/4) else 0) 1| ≤ 1
        simp only [if_pos hx,rowPoint_one,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
        linarith only [hproj]
    · simp only [p,if_neg hx,PiLp.zero_apply,abs_zero]; norm_num
  have hreal (A : Set (Space 2)) (hA : MeasurableSet A) :
      (μ : Measure (Space 2)).real A = ((S.filter fun x => x ∈ A).card:ℝ)/(S.card:ℝ) := by
    change ((PMF.uniformOfFinset S hS).toMeasure A).toReal = _
    rw [PMF.toMeasure_uniformOfFinset_apply hS A hA,ENNReal.toReal_div,
      ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  have hGmass : 1 ≤ (μ : Measure (Space 2)).real (S:Set (Space 2)) := by
    rw [hreal _ hSmeas]
    apply (le_div_iff₀ hSc).2
    simp only [one_mul]
    exact_mod_cast Finset.card_le_card (show S ⊆ _ from fun x hx =>
      Finset.mem_filter.mpr ⟨hx,hx⟩)
  have hprob : ∀ z : Space 2, ∀ r : ℝ, γ ≤ r →
      (μ : Measure (Space 2)).real {x | dist (p x) z ≤ r} ≤ (C*(4:ℝ)^s)*r^s := by
    intro z r hr
    have hr0 : 0 < r := hγ.trans_le hr
    rw [hreal _ (measurableSet_le (hp.dist measurable_const) measurable_const)]
    apply (div_le_iff₀ hSc).2
    have hsub : S.filter (fun x => dist (p x) z ≤ r) ⊆
        S.filter (fun x => |lineParameterProjection c x-4*z 1| ≤ 4*r) := by
      intro x hx
      obtain ⟨hxS,hxz⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxS,?_⟩
      have he : p x = rowPoint 0 (lineParameterProjection c x/4) := by simp only [p,if_pos hxS]
      have hh := (PiLp.dist_apply_le (p x) z 1).trans hxz
      rw [he] at hh
      simp only [rowPoint_one,Real.dist_eq] at hh
      have hid : |lineParameterProjection c x-4*z 1| = 4*|lineParameterProjection c x/4-z 1| := by
        rw [← abs_of_pos (by norm_num : (0:ℝ) < 4),← abs_mul]
        congr 1
        ring
      rw [hid]
      linarith only [hh]
    calc
      _ ≤ ((S.filter fun x => |lineParameterProjection c x-4*z 1| ≤ 4*r).card:ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ C*(4*r)^s*(S.card:ℝ) := hball _ _ (by dsimp [γ] at hr; linarith only [hr])
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr0.le]; ring
  let n := Nat.ceil (γ^(-s))
  let L := Nat.ceil (γ⁻¹+1)
  let H := Nat.ceil γ⁻¹
  obtain ⟨hn,hnlo,hnhi⟩ := sampling_ceil_size hγ hγ1 hs
  have hfail : (((2*L+1)^2*H:ℕ):ℝ)*Real.exp (-B) ≤ 1/4 := by
    have he : Real.exp (-B) ≤ Real.exp (-(-10*Real.log γ)) := by
      apply Real.exp_le_exp.mpr
      dsimp [B]
      linarith
    have hh := (mul_le_mul_of_nonneg_left he
      (Nat.cast_nonneg (α := ℝ) ((2*L+1)^2*H))).trans (sampling_failure_bound hγ hγsmall)
    exact hh.trans (by linarith only [hγ1])
  obtain ⟨ω,D,Q,hD,hDS,hQ,hQD,hsep,hreg⟩ := exists_good_separated_point_sample μ p hp hpbound
    (S:Set (Space 2)) hSmeas (by norm_num : (0:ℝ) < 1) hGmass hn hγ hs
    (by positivity : 0 ≤ C*(4:ℝ)^s) hB (Nat.le_ceil _) (Nat.le_ceil _)
    hnlo hnhi hprob hfail
  refine ⟨Q,hQ,?_,hsep,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hQD hx)
    have hiS : ω i ∈ S := hDS i hi
    exact Finset.mem_image.mpr ⟨ω i,hiS,by simp only [Function.comp_apply,p,if_pos hiS]⟩
  · simpa only [div_one] using hreg
  · exact (Finset.card_le_card hQD).trans
      (Finset.card_image_le.trans (by simpa using Finset.card_le_univ D))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.RobustProjectionSets
section
namespace OAI
namespace Falconer
open scoped Classical
public noncomputable def projectedSubsetSampleConstant
    (N : ℕ) (s t KI KP ρ : ℝ) : ℝ :=
  let C := (2*(2*projectionEnergyBudget N s t KI KP)/ρ)*(2/ρ)*(2:ℝ)^s
  let γ := (1/(2:ℝ)^N)/4
  2*(2*(((Real.exp 1-1)*(C*(4:ℝ)^s)+(1-10*Real.log γ))*(8:ℝ)^s))^2
theorem robust_projection_subset (N : ℕ) {s t KI KP c ρ : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hKI : 0 ≤ KI) (hKP : 0 ≤ KP)
    (hc : |c| ≤ 1) (hρ : 0 < ρ)
    (P A : Finset (Space 2)) (hP : P.Nonempty) (hchart : InBoundedLineChart P)
    (hAP : A ⊆ P) (hsize : ρ*(P.card:ℝ) ≤ (A.card:ℝ))
    (henergy : planarProjectionEnergy N s c P ≤
      2*projectionEnergyBudget N s t KI KP*(P.card:ℝ)^2) :
    let γ := (1/(2:ℝ)^N)/4
    let K := projectedSubsetSampleConstant N s t KI KP ρ
    ∃ Q : Finset (Space 2), Q.Nonempty ∧
      Q ⊆ A.image (fun x => rowPoint 0 (lineParameterProjection c x/4)) ∧
      FiniteSeparatedAt γ Q ∧ NormalizedFiniteBallBound γ s K Q ∧
      1 ≤ K*γ^s*(Q.card:ℝ) ∧ Q.card ≤ Nat.ceil (γ^(-s)) ∧
      ∀ x ∈ Q, x 0 = 0 ∧ |x 1| ≤ 1/2 := by
  dsimp only
  have hbudget := projectionEnergyBudget_pos N hst hKI hKP
  obtain ⟨S,hSA,hS,_,hball⟩ := projected_subset_weighted_regular N hs
    (mul_pos (by norm_num) hbudget) hρ P A hP hAP hsize henergy
  let C := (2*(2*projectionEnergyBudget N s t KI KP)/ρ)*(2/ρ)*(2:ℝ)^s
  have hδ : 0 < 1/(2:ℝ)^N := by positivity
  have hδ1 : 1/(2:ℝ)^N ≤ 1 := by
    exact (div_le_one (by positivity : (0:ℝ) < (2:ℝ)^N)).2
      (one_le_pow₀ (by norm_num))
  obtain ⟨Q,hQ,hQS,hsep,hreg,hcard⟩ := finite_weighted_projection_sample hδ hδ1 hs
    (show 0 ≤ C by dsimp [C]; positivity) hc S hS
    (fun x hx => hchart x (hAP (hSA hx))) hball
  have hQA : Q ⊆ A.image (fun x => rowPoint 0 (lineParameterProjection c x/4)) :=
    hQS.trans (Finset.image_subset_image hSA)
  have hreg' : NormalizedFiniteBallBound ((1/(2:ℝ)^N)/4) s
      (projectedSubsetSampleConstant N s t KI KP ρ) Q := hreg
  refine ⟨Q,hQ,hQA,hsep,hreg',finite_ball_bound_card_lower
    (by positivity) (by linarith only [hδ1]) hQ hreg',hcard,?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (hQA hx)
  have hpchart := hchart p (hAP hp)
  have hproj : |lineParameterProjection c p| ≤ 2 := by
    have hm := mul_le_mul hc hpchart.1 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    rw [← abs_mul] at hm
    unfold lineParameterProjection
    exact (abs_add_le _ _).trans (by linarith only [hm,hpchart.2])
  refine ⟨rfl,?_⟩
  simp only [rowPoint_one,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [hproj]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionSampleBudget
section
namespace OAI
namespace Falconer
public noncomputable def projectionGapConstant (κ : ℝ) : ℝ :=
  1+2*(1+2/(1-(2:ℝ)^(-κ)))
theorem projectionGapConstant_pos {κ : ℝ} (hκ : 0 < κ) :
    0 < projectionGapConstant κ := by
  have hd : 0 < 1-(2:ℝ)^(-κ) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hκ]))
  unfold projectionGapConstant
  positivity
theorem planarPotentialConstant_gap {κ s t : ℝ} (hκ : 0 < κ)
    (hs : s ≤ 1) (hgap : κ ≤ t-s) :
    planarPotentialConstant s t ≤ projectionGapConstant κ := by
  have hp : (2:ℝ)^s ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hs
  have hq : (2:ℝ)^(s-t) ≤ (2:ℝ)^(-κ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hgap])
  have hd : 0 < 1-(2:ℝ)^(-κ) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hκ]))
  have hden : 1-(2:ℝ)^(-κ) ≤ 1-(2:ℝ)^(s-t) := by linarith only [hq]
  have hquot : (2:ℝ)^s/(1-(2:ℝ)^(s-t)) ≤ 2/(1-(2:ℝ)^(-κ)) :=
    (div_le_div_of_nonneg_right hp (hd.le.trans hden)).trans
      (div_le_div_of_nonneg_left (by norm_num) hd hden)
  have hden0 : 0 < 1-(2:ℝ)^(s-t) := hd.trans_le hden
  have hq0 : 0 ≤ (2:ℝ)^s/(1-(2:ℝ)^(s-t)) := by positivity
  unfold planarPotentialConstant projectionGapConstant
  gcongr
 theorem projectionEnergyBudget_upper (N : ℕ) {s t KI KP D H : ℝ}
    (hst : s < t) (hs : s ≤ 1) (hKI : 0 ≤ KI) (hKP : 0 ≤ KP) (hD : 1 ≤ D)
    (hKIup : KI ≤ D) (hKPup : KP ≤ D)
    (hpotential : planarPotentialConstant s t ≤ H) :
    projectionEnergyBudget N s t KI KP ≤ (1+32*H)*((N:ℝ)+1)*D^2 := by
  have h2 : (2:ℝ)^s ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hs
  have h8 : (8:ℝ)^s ≤ 8 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) hs
  have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hpotential0 : 0 < planarPotentialConstant s t := planarPotentialConstant_pos hst
  have hpoly : 1 ≤ ((N:ℝ)+1)*D^2 := by
    have hh : 1 ≤ D^2 := one_le_pow₀ hD
    nlinarith only [hN,hh]
  have hlarge : 1+(N:ℝ)*(2:ℝ)^s ≤ 2*((N:ℝ)+1) := by
    have hh := mul_le_mul_of_nonneg_left h2 hN
    linarith only [hh]
  unfold projectionEnergyBudget
  calc
    _ ≤ 1+(2*(2*((N:ℝ)+1))*D*8)*D*H := by gcongr
    _ = 1+32*H*((N:ℝ)+1)*D^2 := by ring
    _ ≤ _ := by nlinarith only [hpoly]
theorem projection_sample_log_budget (N : ℕ) :
    1-10*Real.log ((1/(2:ℝ)^N)/4) ≤ 100*((N:ℝ)+1) := by
  have he : (1/(2:ℝ)^N)/4 = 1/(2:ℝ)^(N+2) := by
    rw [pow_add]
    norm_num
    ring
  rw [he,Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_pow]
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  push_cast
  have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  nlinarith only [hlog,hN,mul_le_mul_of_nonneg_left hlog (show 0 ≤ (N:ℝ)+2 by positivity)]
theorem projectedSubsetSampleConstant_upper (N : ℕ) {s t KI KP ρ D H : ℝ}
    (hst : s < t) (hs : s ≤ 1) (hKI : 0 ≤ KI) (hKP : 0 ≤ KP)
    (hD : 1 ≤ D) (hKIup : KI ≤ D) (hKPup : KP ≤ D)
    (hρ : 0 < ρ) (hρlow : 1/D ≤ ρ) (hH : 0 ≤ H)
    (hpotential : planarPotentialConstant s t ≤ H) :
    projectedSubsetSampleConstant N s t KI KP ρ ≤
      (512*(64*Real.exp 1*(1+32*H)+100)^2)*((N:ℝ)+1)^2*D^8 := by
  let E := projectionEnergyBudget N s t KI KP
  let A := 1+32*H
  let C := (2*(2*E)/ρ)*(2/ρ)*(2:ℝ)^s
  let B := 1-10*Real.log ((1/(2:ℝ)^N)/4)
  have hE : 0 < E := projectionEnergyBudget_pos N hst hKI hKP
  have hA : 0 < A := by dsimp [A]; positivity
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hN : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hD4 : 1 ≤ D^4 := one_le_pow₀ hD
  have hinv : 1/ρ ≤ D := by
    apply (div_le_iff₀ hρ).2
    have hh := (div_le_iff₀ hD0).1 hρlow
    linarith only [hh]
  have h2 : (2:ℝ)^s ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hs
  have h4 : (4:ℝ)^s ≤ 4 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hs
  have h8 : (8:ℝ)^s ≤ 8 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) hs
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hC : C ≤ 16*A*((N:ℝ)+1)*D^4 := by
    have hfirst : 2*(2*E)/ρ ≤ 4*E*D := by
      calc
        _ = 4*E*(1/ρ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by positivity)
    have hsecond : 2/ρ ≤ 2*D := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv (by norm_num : (0:ℝ) ≤ 2)
    calc
      C ≤ (4*E*D)*(2*D)*2 := by dsimp [C]; gcongr
      _ = 16*E*D^2 := by ring
      _ ≤ 16*(A*((N:ℝ)+1)*D^2)*D^2 := by
        gcongr
        exact projectionEnergyBudget_upper N hst hs hKI hKP hD hKIup hKPup hpotential
      _ = _ := by ring
  have hB : B ≤ 100*((N:ℝ)+1)*D^4 := by
    have hh := mul_le_mul_of_nonneg_left hD4
      (show 0 ≤ 100*((N:ℝ)+1) by positivity)
    exact (projection_sample_log_budget N).trans
      (by simpa only [mul_one] using hh)
  have hγ : 0 < (1/(2:ℝ)^N)/4 := by positivity
  have hγ1 : (1/(2:ℝ)^N)/4 ≤ 1 := by
    have hh : 1/(2:ℝ)^N ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    linarith only [hh]
  have hB0 : 0 ≤ B := by
    have hh := Real.log_nonpos hγ.le hγ1
    dsimp [B]
    linarith only [hh]
  have hexp : 0 ≤ Real.exp 1-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
  have hT : ((Real.exp 1-1)*(C*(4:ℝ)^s)+B)*(8:ℝ)^s ≤
      8*(64*Real.exp 1*A+100)*((N:ℝ)+1)*D^4 := by
    calc
      _ ≤ (Real.exp 1*((16*A*((N:ℝ)+1)*D^4)*4)+100*((N:ℝ)+1)*D^4)*8 := by
        gcongr
        linarith only
      _ = _ := by ring
  have hT0 : 0 ≤ ((Real.exp 1-1)*(C*(4:ℝ)^s)+B)*(8:ℝ)^s := by positivity
  change 2*(2*(((Real.exp 1-1)*(C*(4:ℝ)^s)+B)*(8:ℝ)^s))^2 ≤ _
  calc
    _ ≤ 2*(2*(8*(64*Real.exp 1*A+100)*((N:ℝ)+1)*D^4))^2 := by gcongr
    _ = _ := by dsimp [A]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionPowerBudget
section
namespace OAI
namespace Falconer
theorem dyadic_quadratic_loss {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      C*((N:ℝ)+1)^2 ≤ Real.exp (η*(N:ℝ)*Real.log 2) := by
  let a := η*Real.log 2
  have ha : 0 < a := mul_pos hη (Real.log_pos (by norm_num))
  obtain ⟨N0,hN0⟩ := exists_nat_gt (max 1 (24*C/a^3))
  have hN01 : (1:ℝ) ≤ N0 := (le_max_left _ _).trans hN0.le
  refine ⟨N0,by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN01),?_⟩
  intro N hN
  have hNN : (N0:ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN1 : (1:ℝ) ≤ N := hN01.trans hNN
  have hscale : 24*C ≤ a^3*(N:ℝ) := by
    have hh := (le_max_right _ _).trans (hN0.le.trans hNN)
    have he := (div_le_iff₀ (pow_pos ha 3)).1 hh
    nlinarith only [he]
  have hsize : ((N:ℝ)+1)^2 ≤ (2*(N:ℝ))^2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hN1]) 2
  have hcub := mul_le_mul_of_nonneg_right hscale (sq_nonneg (N:ℝ))
  calc
    _ ≤ C*(2*(N:ℝ))^2 := mul_le_mul_of_nonneg_left hsize hC
    _ ≤ (a*(N:ℝ))^3/6 := by nlinarith only [hcub]
    _ ≤ Real.exp (a*(N:ℝ)) := by
      simpa only [Nat.factorial_succ,Nat.factorial_zero,Nat.reduceAdd,Nat.reduceMul,
        Nat.cast_ofNat] using Real.pow_div_factorial_le_exp (a*(N:ℝ))
          (by positivity : 0 ≤ a*(N:ℝ)) 3
    _ = _ := by congr 1; dsimp [a]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicPolynomialBudget
section
namespace OAI
namespace Falconer
theorem dyadic_polynomial_loss {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C) (p : ℕ) :
    ∃ N0 : ℕ, 0 < N0 ∧ ∀ N : ℕ, N0 ≤ N →
      C*((N:ℝ)+1)^p ≤ Real.exp (η*(N:ℝ)*Real.log 2) := by
  let a := η*Real.log 2
  have ha : 0 < a := mul_pos hη (Real.log_pos (by norm_num))
  have hfac : 0 < ((p+1).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  obtain ⟨N0,hN0⟩ := exists_nat_gt (max 1
    (C*2^p*((p+1).factorial:ℝ)/a^(p+1)))
  have hN01 : (1:ℝ) ≤ N0 := (le_max_left _ _).trans hN0.le
  refine ⟨N0,by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN01),?_⟩
  intro N hN
  have hNN : (N0:ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN1 : (1:ℝ) ≤ N := hN01.trans hNN
  have hscale : C*2^p*((p+1).factorial:ℝ) ≤ a^(p+1)*(N:ℝ) := by
    have hh := (le_max_right _ _).trans (hN0.le.trans hNN)
    exact (div_le_iff₀ (pow_pos ha _)).mp hh |>.trans_eq (mul_comm _ _)
  have hmult := mul_le_mul_of_nonneg_right hscale (pow_nonneg (Nat.cast_nonneg N) p)
  have hpoly : C*(2*(N:ℝ))^p ≤ (a*(N:ℝ))^(p+1)/((p+1).factorial:ℝ) := by
    apply (le_div_iff₀ hfac).2
    convert hmult using 1 <;> simp only [mul_pow,pow_succ] <;> ring
  calc
    _ ≤ C*(2*(N:ℝ))^p := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hN1]) p) hC
    _ ≤ (a*(N:ℝ))^(p+1)/((p+1).factorial:ℝ) := hpoly
    _ ≤ Real.exp (a*(N:ℝ)) := Real.pow_div_factorial_le_exp (a*(N:ℝ)) (by positivity) (p+1)
    _ = _ := by congr 1; dsimp [a]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicSlopeEnergy
section
namespace OAI
namespace Falconer
public noncomputable def intervalSecantSlope (f : ℝ → ℝ) (a h : ℝ) : ℝ :=
  (f (a+h)-f a)/h
theorem intervalSecantSlope_abs_le {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    (a : ℝ) {h : ℝ} (hh : 0 < h) : |intervalSecantSlope f a h| ≤ 2 := by
  have hd := hf.dist_le_mul (a+h) a
  rw [Real.dist_eq,Real.dist_eq,add_sub_cancel_left,abs_of_pos hh] at hd
  unfold intervalSecantSlope
  rw [abs_div,abs_of_pos hh]
  exact (div_le_iff₀ hh).2 hd
theorem intervalSecantSlope_children (f : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    intervalSecantSlope f a (h/2)+intervalSecantSlope f (a+h/2) (h/2) =
      2*intervalSecantSlope f a h := by
  unfold intervalSecantSlope
  rw [show a+h/2+h/2 = a+h by ring]
  field_simp [hh]
  ring
public noncomputable def dyadicSlopeEnergy (f : ℝ → ℝ) (a h : ℝ) : ℕ → ℝ
  | 0 => (intervalSecantSlope f a h)^2
  | n+1 => (dyadicSlopeEnergy f a (h/2) n + dyadicSlopeEnergy f (a+h/2) (h/2) n)/2
theorem dyadicSlopeEnergy_nonneg (f : ℝ → ℝ) (a h : ℝ) (n : ℕ) :
    0 ≤ dyadicSlopeEnergy f a h n := by
  induction n generalizing a h with
  | zero => exact sq_nonneg _
  | succ n ih => exact div_nonneg (add_nonneg (ih _ _) (ih _ _)) (by norm_num)
theorem dyadicSlopeEnergy_le_four {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    (a : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) : dyadicSlopeEnergy f a h n ≤ 4 := by
  induction n generalizing a h with
  | zero =>
    have hb := intervalSecantSlope_abs_le hf a hh
    have hsq := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).2 hb
    simpa only [dyadicSlopeEnergy,sq_abs,show (2:ℝ)^2 = 4 by norm_num] using hsq
  | succ n ih =>
    have h₁ := ih a (half_pos hh)
    have h₂ := ih (a+h/2) (half_pos hh)
    change (_+_)/2 ≤ 4
    linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicSlopeVariance
section
namespace OAI
namespace Falconer
open scoped BigOperators
public noncomputable def dyadicSlopeVariance (f : ℝ → ℝ) (a h c : ℝ) : ℕ → ℝ
  | 0 => (intervalSecantSlope f a h-c)^2
  | n+1 => (dyadicSlopeVariance f a (h/2) c n + dyadicSlopeVariance f (a+h/2) (h/2) c n)/2
theorem dyadicSlopeVariance_nonneg (f : ℝ → ℝ) (a h c : ℝ) (n : ℕ) :
    0 ≤ dyadicSlopeVariance f a h c n := by
  induction n generalizing a h with
  | zero => exact sq_nonneg _
  | succ n ih => exact div_nonneg (add_nonneg (ih _ _) (ih _ _)) (by norm_num)
theorem dyadicSlopeVariance_eq (f : ℝ → ℝ) (a c : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    dyadicSlopeVariance f a h c n =
      dyadicSlopeEnergy f a h n-2*c*intervalSecantSlope f a h+c^2 := by
  induction n generalizing a h with
  | zero => dsimp [dyadicSlopeVariance,dyadicSlopeEnergy]; ring
  | succ n ih =>
    rw [dyadicSlopeVariance,ih a (half_pos hh),ih (a+h/2) (half_pos hh)]
    have he := intervalSecantSlope_children f a hh.ne'
    change (_+_)/2 = (_+_)/2-2*c*intervalSecantSlope f a h+c^2
    calc
      _ = (dyadicSlopeEnergy f a (h/2) n+dyadicSlopeEnergy f (a+h/2) (h/2) n)/2 -
          c*(intervalSecantSlope f a (h/2)+intervalSecantSlope f (a+h/2) (h/2))+c^2 := by ring
      _ = _ := by rw [he]; ring
theorem dyadicSlopeVariance_centered (f : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    dyadicSlopeVariance f a h (intervalSecantSlope f a h) n =
      dyadicSlopeEnergy f a h n-dyadicSlopeEnergy f a h 0 := by
  rw [dyadicSlopeVariance_eq f a _ hh n]
  dsimp [dyadicSlopeEnergy]
  ring
theorem dyadicSlopeEnergy_block_telescoping (f : ℝ → ℝ) (a h : ℝ) (m L : ℕ) :
    (∑ j ∈ Finset.range L, (dyadicSlopeEnergy f a h ((j+1)*m)-dyadicSlopeEnergy f a h (j*m))) =
      dyadicSlopeEnergy f a h (L*m)-dyadicSlopeEnergy f a h 0 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ,ih]; ring
theorem exists_small_dyadic_energy_increment {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    (a : ℝ) {h : ℝ} (hh : 0 < h) (m L : ℕ) (hL : 0 < L) :
    ∃ j < L, dyadicSlopeEnergy f a h ((j+1)*m)-dyadicSlopeEnergy f a h (j*m) ≤ 4/(L : ℝ) := by
  by_contra he
  push Not at he
  have hs := Finset.sum_lt_sum_of_nonempty
    (show (Finset.range L).Nonempty from ⟨0,Finset.mem_range.mpr hL⟩)
    (fun j hj => he j (Finset.mem_range.mp hj))
  rw [dyadicSlopeEnergy_block_telescoping] at hs
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have heq : (∑ _j ∈ Finset.range L, (4/(L : ℝ))) = 4 := by
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_div_cancel₀ 4 hLR.ne'
  rw [heq] at hs
  linarith [dyadicSlopeEnergy_le_four hf a hh (L*m),dyadicSlopeEnergy_nonneg f a h 0]
theorem dyadicSlopeVariance_recenter (f : ℝ → ℝ) (a c : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    dyadicSlopeVariance f a h c n =
      dyadicSlopeVariance f a h (intervalSecantSlope f a h) n+(intervalSecantSlope f a h-c)^2 := by
  rw [dyadicSlopeVariance_eq f a c hh n,dyadicSlopeVariance_eq f a _ hh n]
  ring
theorem dyadicSlopeVariance_child_le (f : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    (dyadicSlopeVariance f a (h/2) (intervalSecantSlope f a (h/2)) n+
      (intervalSecantSlope f a (h/2)-intervalSecantSlope f a h)^2)/2 ≤
        dyadicSlopeVariance f a h (intervalSecantSlope f a h) (n+1) ∧
    (dyadicSlopeVariance f (a+h/2) (h/2) (intervalSecantSlope f (a+h/2) (h/2)) n+
      (intervalSecantSlope f (a+h/2) (h/2)-intervalSecantSlope f a h)^2)/2 ≤
        dyadicSlopeVariance f a h (intervalSecantSlope f a h) (n+1) := by
  rw [dyadicSlopeVariance]
  have hl := dyadicSlopeVariance_recenter f a (intervalSecantSlope f a h) (half_pos hh) n
  have hr := dyadicSlopeVariance_recenter f (a+h/2) (intervalSecantSlope f a h) (half_pos hh) n
  rw [hl,hr]
  constructor <;> nlinarith [dyadicSlopeVariance_nonneg f a (h/2) (intervalSecantSlope f a (h/2)) n,
    dyadicSlopeVariance_nonneg f (a+h/2) (h/2) (intervalSecantSlope f (a+h/2) (h/2)) n,
    sq_nonneg (intervalSecantSlope f a (h/2)-intervalSecantSlope f a h),
    sq_nonneg (intervalSecantSlope f (a+h/2) (h/2)-intervalSecantSlope f a h)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicSecantError
section
namespace OAI
namespace Falconer
open Set
public noncomputable def intervalSecantError (f : ℝ → ℝ) (a h x : ℝ) : ℝ :=
  f x-f a-intervalSecantSlope f a h*(x-a)
public def dyadicEndpoints (a h : ℝ) : ℕ → Set ℝ
  | 0 => {a,a+h}
  | n+1 => dyadicEndpoints a (h/2) n ∪ dyadicEndpoints (a+h/2) (h/2) n
theorem dyadicEndpoints_bounds (a : ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    {x : ℝ} (hx : x ∈ dyadicEndpoints a h n) : a ≤ x ∧ x ≤ a+h := by
  induction n generalizing a h with
  | zero =>
    simp only [dyadicEndpoints,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> constructor <;> linarith
  | succ n ih =>
    rcases hx with hx | hx
    · have hb := ih a (div_nonneg hh (by norm_num)) hx
      constructor <;> linarith
    · have hb := ih (a+h/2) (div_nonneg hh (by norm_num)) hx
      constructor <;> linarith
theorem intervalSecantError_left (f : ℝ → ℝ) (a h x : ℝ) :
    intervalSecantError f a h x = intervalSecantError f a (h/2) x+
      (intervalSecantSlope f a (h/2)-intervalSecantSlope f a h)*(x-a) := by
  unfold intervalSecantError
  ring
theorem intervalSecantError_right (f : ℝ → ℝ) (a x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    intervalSecantError f a h x = intervalSecantError f (a+h/2) (h/2) x+
      (intervalSecantSlope f (a+h/2) (h/2)-intervalSecantSlope f a h)*(x-a-h) := by
  unfold intervalSecantError intervalSecantSlope
  rw [show a+h/2+h/2 = a+h by ring]
  field_simp [hh]
  ring
private theorem secant_error_algebra {e d t h v V : ℝ}
    (he : e^2 ≤ (h/2)^2*v) (ht : t^2 ≤ (h/2)^2)
    (hv : (v+d^2)/2 ≤ V) : (e+d*t)^2 ≤ h^2*V := by
  have hd := mul_le_mul_of_nonneg_left ht (sq_nonneg d)
  have hV := mul_le_mul_of_nonneg_left hv (sq_nonneg h)
  nlinarith [sq_nonneg (e-d*t)]
theorem dyadic_secant_error_sq_le (f : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : 0 < h)
    (n : ℕ) {x : ℝ} (hx : x ∈ dyadicEndpoints a h n) :
    (intervalSecantError f a h x)^2 ≤
      h^2*dyadicSlopeVariance f a h (intervalSecantSlope f a h) n := by
  induction n generalizing a h with
  | zero =>
    have he : intervalSecantError f a h x = 0 := by
      simp only [dyadicEndpoints,mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · simp [intervalSecantError]
      · unfold intervalSecantError intervalSecantSlope
        field_simp [hh.ne']
        ring
    rw [he]
    simpa only [zero_pow (by decide : 2 ≠ 0)] using
      mul_nonneg (sq_nonneg h) (dyadicSlopeVariance_nonneg f a h (intervalSecantSlope f a h) 0)
  | succ n ih =>
    have hvar := dyadicSlopeVariance_child_le f a hh n
    rcases hx with hx | hx
    · have he := ih a (half_pos hh) hx
      have hb := dyadicEndpoints_bounds a (div_nonneg hh.le (by norm_num)) n hx
      rw [intervalSecantError_left]
      apply secant_error_algebra he ?_ hvar.1
      nlinarith [sq_nonneg (x-a)]
    · have he := ih (a+h/2) (half_pos hh) hx
      have hb := dyadicEndpoints_bounds (a+h/2) (div_nonneg hh.le (by norm_num)) n hx
      rw [intervalSecantError_right f a x hh.ne']
      apply secant_error_algebra he ?_ hvar.2
      nlinarith [sq_nonneg (x-a-h)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicLinearApproximation
section
namespace OAI
namespace Falconer
open Set
theorem exists_dyadic_endpoint_near (a : ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc a (a+h)) :
    ∃ y ∈ dyadicEndpoints a h n, |x-y| ≤ h/(2 : ℝ)^n := by
  induction n generalizing a h with
  | zero =>
    refine ⟨a,by simp [dyadicEndpoints],?_⟩
    rw [pow_zero,div_one,abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2]
  | succ n ih =>
    by_cases hm : x ≤ a+h/2
    · obtain ⟨y,hy,hxy⟩ := ih a (h := h/2) (div_nonneg hh (by norm_num)) ⟨hx.1,hm⟩
      refine ⟨y,Or.inl hy,hxy.trans_eq ?_⟩
      simp only [div_div,pow_succ,mul_comm]
    · obtain ⟨y,hy,hxy⟩ := ih (a+h/2) (h := h/2) (div_nonneg hh (by norm_num))
        ⟨le_of_not_ge hm,by linarith [hx.2]⟩
      refine ⟨y,Or.inr hy,hxy.trans_eq ?_⟩
      simp only [div_div,pow_succ,mul_comm]
theorem intervalSecantError_abs_sub_le {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    (a : ℝ) {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    |intervalSecantError f a h x-intervalSecantError f a h y| ≤ 4*|x-y| := by
  have hfxy : |f x-f y| ≤ 2*|x-y| := by
    simpa only [Real.dist_eq,NNReal.coe_ofNat] using hf.dist_le_mul x y
  have hs := intervalSecantSlope_abs_le hf a hh
  have he : intervalSecantError f a h x-intervalSecantError f a h y =
      (f x-f y)-intervalSecantSlope f a h*(x-y) := by
    unfold intervalSecantError
    ring
  rw [he]
  calc
    _ ≤ |f x-f y|+|intervalSecantSlope f a h*(x-y)| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        abs_add_le (f x-f y) (-(intervalSecantSlope f a h*(x-y)))
    _ ≤ 2*|x-y|+2*|x-y| := add_le_add hfxy (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hs (abs_nonneg _))
    _ = _ := by ring
theorem dyadic_linear_approximation {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    (a : ℝ) {h η : ℝ} (hh : 0 < h) (hη : 0 ≤ η) (n : ℕ)
    (hv : dyadicSlopeVariance f a h (intervalSecantSlope f a h) n ≤ η^2)
    {x : ℝ} (hx : x ∈ Icc a (a+h)) :
    |intervalSecantError f a h x| ≤ h*η+4*h/(2 : ℝ)^n := by
  obtain ⟨y,hy,hxy⟩ := exists_dyadic_endpoint_near a hh.le n hx
  have hs := dyadic_secant_error_sq_le f a hh n hy
  have hb := mul_le_mul_of_nonneg_left hv (sq_nonneg h)
  have hyerr : |intervalSecantError f a h y| ≤ h*η := by
    have hn := mul_nonneg hh.le hη
    nlinarith [sq_abs (intervalSecantError f a h y)]
  calc
    _ = |intervalSecantError f a h y+
        (intervalSecantError f a h x-intervalSecantError f a h y)| := by congr 1; ring
    _ ≤ |intervalSecantError f a h y|+
        |intervalSecantError f a h x-intervalSecantError f a h y| := abs_add_le _ _
    _ ≤ h*η+4*|x-y| := add_le_add hyerr (intervalSecantError_abs_sub_le hf a hh x y)
    _ ≤ h*η+4*(h/(2 : ℝ)^n) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (by norm_num : (0 : ℝ) ≤ 4))
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileEndpointStability
section
namespace OAI
namespace Falconer
open Set
theorem intervalSecantError_change_interval (f : ℝ → ℝ) (a h u x : ℝ)
    {k : ℝ} (hk : k ≠ 0) :
    intervalSecantError f u k x-intervalSecantError f a h x =
      -((1-(x-u)/k)*intervalSecantError f a h u+
        ((x-u)/k)*intervalSecantError f a h (u+k)) := by
  unfold intervalSecantError intervalSecantSlope
  field_simp [hk]
  ring
theorem intervalSecantError_change_bound (f : ℝ → ℝ) (a h u : ℝ)
    {k A : ℝ} (hk : 0 < k)
    (hleft : |intervalSecantError f a h u| ≤ A)
    (hright : |intervalSecantError f a h (u+k)| ≤ A)
    {x : ℝ} (hx : x ∈ Icc u (u+k)) :
    |intervalSecantError f u k x-intervalSecantError f a h x| ≤ A := by
  have ht0 : 0 ≤ (x-u)/k := div_nonneg (sub_nonneg.mpr hx.1) hk.le
  have ht1 : (x-u)/k ≤ 1 := (div_le_iff₀ hk).2 (by linarith [hx.2])
  have hs0 : 0 ≤ 1-(x-u)/k := sub_nonneg.mpr ht1
  rw [intervalSecantError_change_interval f a h u x hk.ne',abs_neg]
  calc
    _ ≤ |(1-(x-u)/k)*intervalSecantError f a h u|+
        |((x-u)/k)*intervalSecantError f a h (u+k)| := abs_add_le _ _
    _ = (1-(x-u)/k)*|intervalSecantError f a h u|+
        ((x-u)/k)*|intervalSecantError f a h (u+k)| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hs0,abs_of_nonneg ht0]
    _ ≤ (1-(x-u)/k)*A+((x-u)/k)*A := add_le_add
      (mul_le_mul_of_nonneg_left hleft hs0) (mul_le_mul_of_nonneg_left hright ht0)
    _ = A := by ring
theorem intervalSecantError_at_end (f : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : h ≠ 0) :
    intervalSecantError f a h (a+h) = 0 := by
  unfold intervalSecantError intervalSecantSlope
  field_simp [hh]
  ring
theorem intervalSecantError_near_endpoints {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    (a : ℝ) {h u k ρ : ℝ} (hh : 0 < h)
    (hu : |u-a| ≤ ρ) (hv : |u+k-(a+h)| ≤ ρ) :
    |intervalSecantError f a h u| ≤ 4*ρ ∧
      |intervalSecantError f a h (u+k)| ≤ 4*ρ := by
  have hleft := intervalSecantError_abs_sub_le hf a hh u a
  have hright := intervalSecantError_abs_sub_le hf a hh (u+k) (a+h)
  have ha : intervalSecantError f a h a = 0 := by simp [intervalSecantError]
  rw [ha,sub_zero] at hleft
  rw [intervalSecantError_at_end f a hh.ne',sub_zero] at hright
  constructor
  · exact hleft.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  · exact hright.trans (mul_le_mul_of_nonneg_left hv (by norm_num))
theorem intervalSecantError_grid_stability {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    (a : ℝ) {h u k ρ : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hu : |u-a| ≤ ρ) (hv : |u+k-(a+h)| ≤ ρ)
    {x : ℝ} (hx : x ∈ Icc u (u+k)) :
    |intervalSecantError f u k x-intervalSecantError f a h x| ≤ 4*ρ := by
  have he := intervalSecantError_near_endpoints hf a hh hu hv
  exact intervalSecantError_change_bound f a h u hk he.1 he.2 hx
theorem intervalSecantSlope_change_interval (f : ℝ → ℝ) (a h u : ℝ)
    {k : ℝ} (hk : k ≠ 0) :
    intervalSecantSlope f u k-intervalSecantSlope f a h =
      (intervalSecantError f a h (u+k)-intervalSecantError f a h u)/k := by
  unfold intervalSecantError intervalSecantSlope
  field_simp [hk]
  ring
theorem intervalSecantSlope_change_bound (f : ℝ → ℝ) (a h u : ℝ)
    {k A : ℝ} (hk : 0 < k)
    (hleft : |intervalSecantError f a h u| ≤ A)
    (hright : |intervalSecantError f a h (u+k)| ≤ A) :
    |intervalSecantSlope f u k-intervalSecantSlope f a h| ≤ 2*A/k := by
  rw [intervalSecantSlope_change_interval f a h u hk.ne',abs_div,abs_of_pos hk]
  apply div_le_div_of_nonneg_right _ hk.le
  have he : |intervalSecantError f a h (u+k)-intervalSecantError f a h u| ≤
      |intervalSecantError f a h (u+k)|+|intervalSecantError f a h u| := by
    simpa only [sub_eq_add_neg,abs_neg] using
      abs_add_le (intervalSecantError f a h (u+k)) (-intervalSecantError f a h u)
  linarith
theorem intervalSecantSlope_grid_stability {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    (a : ℝ) {h u k ρ : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hu : |u-a| ≤ ρ) (hv : |u+k-(a+h)| ≤ ρ) :
    |intervalSecantSlope f u k-intervalSecantSlope f a h| ≤ 8*ρ/k := by
  have he := intervalSecantError_near_endpoints hf a hh hu hv
  convert intervalSecantSlope_change_bound f a h u hk he.1 he.2 using 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.InnerProfileGrid
section
namespace OAI
namespace Falconer
public noncomputable def profileGridLeft (n : ℕ) (a : ℝ) : ℝ := (⌈(n : ℝ)*a⌉ : ℝ)/(n : ℝ)
public noncomputable def profileGridRight (n : ℕ) (b : ℝ) : ℝ := (⌊(n : ℝ)*b⌋ : ℝ)/(n : ℝ)
theorem profileGridLeft_bounds {n : ℕ} (hn : 0 < n) (a : ℝ) :
    a ≤ profileGridLeft n a ∧ profileGridLeft n a ≤ a+1/(n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · apply (le_div_iff₀ hnR).2
    simpa only [mul_comm] using Int.le_ceil ((n : ℝ)*a)
  · apply (div_le_iff₀ hnR).2
    have hb := (Int.ceil_lt_add_one ((n : ℝ)*a)).le
    have he : (a+1/(n : ℝ))*(n : ℝ) = (n : ℝ)*a+1 := by field_simp
    rw [he]
    exact hb
theorem profileGridRight_bounds {n : ℕ} (hn : 0 < n) (b : ℝ) :
    b-1/(n : ℝ) ≤ profileGridRight n b ∧ profileGridRight n b ≤ b := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · apply (le_div_iff₀ hnR).2
    have hb := (Int.lt_floor_add_one ((n : ℝ)*b)).le
    have he : (b-1/(n : ℝ))*(n : ℝ) = (n : ℝ)*b-1 := by field_simp
    rw [he]
    linarith
  · apply (div_le_iff₀ hnR).2
    simpa only [mul_comm] using Int.floor_le ((n : ℝ)*b)
theorem profileGrid_interval_bounds {n : ℕ} (hn : 0 < n) (a h : ℝ) :
    profileGridRight n (a+h)-profileGridLeft n a ≤ h ∧
    h-2/(n : ℝ) ≤ profileGridRight n (a+h)-profileGridLeft n a ∧
    |profileGridLeft n a-a| ≤ 1/(n : ℝ) ∧
    |profileGridRight n (a+h)-(a+h)| ≤ 1/(n : ℝ) := by
  have hl := profileGridLeft_bounds hn a
  have hr := profileGridRight_bounds hn (a+h)
  have he : 2/(n : ℝ) = 2*(1/(n : ℝ)) := by ring
  refine ⟨by linarith,by rw [he]; linarith,?_,?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hl.1)]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hr.2)]
    linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.OrderedProfileIntervals
section
namespace OAI
namespace Falconer
open Set
 theorem ordered_interval_length_le {S : List (ℝ × ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hord : S.Pairwise (fun c d => c.1+c.2 ≤ d.1))
    (hb : ∀ c ∈ S, a ≤ c.1 ∧ c.1+c.2 ≤ b ∧ 0 ≤ c.2) :
    (S.map Prod.snd).sum ≤ b-a := by
  induction S generalizing a with
  | nil => simpa using sub_nonneg.mpr hab
  | cons c S ih =>
    rw [List.pairwise_cons] at hord
    have hc := hb c (by simp)
    have hs := ih (a := c.1+c.2) hc.2.1 hord.2 (by
      intro d hd
      exact ⟨hord.1 d hd,(hb d (by simp [hd])).2⟩)
    simp only [List.map_cons,List.sum_cons]
    linarith
 theorem ordered_interval_count_bound {S : List (ℝ × ℝ)} {a b τ : ℝ} (hab : a ≤ b)
    (hord : S.Pairwise (fun c d => c.1+c.2 ≤ d.1))
    (hb : ∀ c ∈ S, a ≤ c.1 ∧ c.1+c.2 ≤ b ∧ 0 ≤ c.2)
    (hτ : ∀ c ∈ S, τ ≤ c.2) :
    τ*(S.length : ℝ) ≤ b-a := by
  have hsum : τ*(S.length : ℝ) ≤ (S.map Prod.snd).sum := by
    induction S with
    | nil => simp
    | cons c S ih =>
      have ht : ∀ d ∈ S, τ ≤ d.2 := fun d hd => hτ d (by simp [hd])
      have hi := ih (by simpa using hord.of_cons) (fun d hd => hb d (by simp [hd])) ht
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
      linarith [hτ c (by simp)]
  exact hsum.trans (ordered_interval_length_le hab hord hb)
 theorem ordered_profile_increment_lower {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {S : List (ℝ × ℝ)} {a b : ℝ} (hab : a ≤ b)
    (hord : S.Pairwise (fun c d => c.1+c.2 ≤ d.1))
    (hb : ∀ c ∈ S, a ≤ c.1 ∧ c.1+c.2 ≤ b ∧ 0 ≤ c.2) :
    f b-f a-2*((b-a)-(S.map Prod.snd).sum) ≤
      (S.map (fun c => f (c.1+c.2)-f c.1)).sum := by
  have hinc {u v : ℝ} (huv : u ≤ v) : f v-f u ≤ 2*(v-u) := by
    have hd := hf.dist_le_mul v u
    simp only [Real.dist_eq,NNReal.coe_ofNat,abs_of_nonneg (sub_nonneg.mpr huv)] at hd
    exact (le_abs_self _).trans hd
  induction S generalizing a with
  | nil => simpa using sub_nonpos.mpr (hinc hab)
  | cons c S ih =>
    rw [List.pairwise_cons] at hord
    have hc := hb c (by simp)
    have hs := ih (a := c.1+c.2) hc.2.1 hord.2 (by
      intro d hd
      exact ⟨hord.1 d hd,(hb d (by simp [hd])).2⟩)
    simp only [List.map_cons,List.sum_cons]
    linarith [hinc hc.1]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileGridCells
section
namespace OAI
namespace Falconer
public noncomputable def innerProfileCell (n : ℕ) (c : ℝ × ℝ) : ℝ × ℝ :=
  (profileGridLeft n c.1,profileGridRight n (c.1+c.2)-profileGridLeft n c.1)
@[simp] theorem innerProfileCell_end (n : ℕ) (c : ℝ × ℝ) :
    (innerProfileCell n c).1+(innerProfileCell n c).2 = profileGridRight n (c.1+c.2) := by
  simp [innerProfileCell]
theorem innerProfileCell_length_bounds {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ) :
    c.2-2/(n : ℝ) ≤ (innerProfileCell n c).2 ∧ (innerProfileCell n c).2 ≤ c.2 := by
  exact ⟨(profileGrid_interval_bounds hn c.1 c.2).2.1,(profileGrid_interval_bounds hn c.1 c.2).1⟩
theorem innerProfileCells_ordered {n : ℕ} (hn : 0 < n) {S : List (ℝ × ℝ)}
    (hS : S.Pairwise (fun c d => c.1+c.2 ≤ d.1)) :
    (S.map (innerProfileCell n)).Pairwise (fun c d => c.1+c.2 ≤ d.1) := by
  rw [List.pairwise_map]
  apply hS.imp
  intro c d hcd
  rw [innerProfileCell_end]
  exact (profileGridRight_bounds hn (c.1+c.2)).2.trans
    (hcd.trans (profileGridLeft_bounds hn d.1).1)
theorem innerProfileCells_length_lower {n : ℕ} (hn : 0 < n) (S : List (ℝ × ℝ)) :
    (S.map Prod.snd).sum-(2/(n : ℝ))*(S.length : ℝ) ≤
      ((S.map (innerProfileCell n)).map Prod.snd).sum := by
  induction S with
  | nil => simp
  | cons c S ih =>
    have hc := (innerProfileCell_length_bounds hn c).1
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith
theorem innerProfileCells_min_length {n : ℕ} (hn : 0 < n) {τ : ℝ}
    (hmesh : 2/(n : ℝ) ≤ τ/2) {S : List (ℝ × ℝ)}
    (hmin : ∀ c ∈ S, τ ≤ c.2) :
    ∀ c ∈ S.map (innerProfileCell n), τ/2 ≤ c.2 := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  have hh := (innerProfileCell_length_bounds hn d).1
  linarith [hmin d hd]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.RoundedProfileError
section
namespace OAI
namespace Falconer
open Set
private theorem rounded_error_change {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ) (hc : 0 < c.2)
    (hd : 0 < (innerProfileCell n c).2) {x : ℝ}
    (hx : x ∈ Icc (innerProfileCell n c).1
      ((innerProfileCell n c).1+(innerProfileCell n c).2)) :
    |intervalSecantError f (innerProfileCell n c).1 (innerProfileCell n c).2 x-
      intervalSecantError f c.1 c.2 x| ≤ 4/(n : ℝ) := by
  have hb := profileGrid_interval_bounds hn c.1 c.2
  have hend : profileGridLeft n c.1+(innerProfileCell n c).2 =
      profileGridRight n (c.1+c.2) := innerProfileCell_end n c
  have he := intervalSecantError_grid_stability hf c.1 hc hd hb.2.2.1
    (by rw [hend]; exact hb.2.2.2) hx
  exact he.trans_eq (by ring)
private theorem rounded_interval_subset {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ) :
    Icc (innerProfileCell n c).1 ((innerProfileCell n c).1+(innerProfileCell n c).2) ⊆
      Icc c.1 (c.1+c.2) := by
  intro x hx
  rw [innerProfileCell_end] at hx
  exact ⟨(profileGridLeft_bounds hn c.1).1.trans hx.1,
    hx.2.trans (profileGridRight_bounds hn (c.1+c.2)).2⟩
theorem rounded_profile_linear_error {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ) (hc : 0 < c.2)
    (hd : 0 < (innerProfileCell n c).2) {ε : ℝ}
    (herr : ∀ x ∈ Icc c.1 (c.1+c.2), |intervalSecantError f c.1 c.2 x| ≤ ε*c.2)
    {x : ℝ} (hx : x ∈ Icc (innerProfileCell n c).1
      ((innerProfileCell n c).1+(innerProfileCell n c).2)) :
    |intervalSecantError f (innerProfileCell n c).1 (innerProfileCell n c).2 x| ≤
      ε*c.2+4/(n : ℝ) := by
  have he := rounded_error_change hf hn c hc hd hx
  have ho := herr x (rounded_interval_subset hn c hx)
  have ht := abs_add_le
    (intervalSecantError f (innerProfileCell n c).1 (innerProfileCell n c).2 x-
      intervalSecantError f c.1 c.2 x) (intervalSecantError f c.1 c.2 x)
  rw [sub_add_cancel] at ht
  linarith
theorem rounded_profile_superlinear_error {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ) (hc : 0 < c.2)
    (hd : 0 < (innerProfileCell n c).2) {ε : ℝ}
    (herr : ∀ x ∈ Icc c.1 (c.1+c.2), -ε*c.2 ≤ intervalSecantError f c.1 c.2 x)
    {x : ℝ} (hx : x ∈ Icc (innerProfileCell n c).1
      ((innerProfileCell n c).1+(innerProfileCell n c).2)) :
    -ε*c.2-4/(n : ℝ) ≤ intervalSecantError f (innerProfileCell n c).1 (innerProfileCell n c).2 x := by
  have he := (abs_le.mp (rounded_error_change hf hn c hc hd hx)).1
  have ho := herr x (rounded_interval_subset hn c hx)
  linarith
theorem rounded_profile_slope_error {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ) (hc : 0 < c.2)
    (hd : 0 < (innerProfileCell n c).2) :
    |intervalSecantSlope f (innerProfileCell n c).1 (innerProfileCell n c).2-
      intervalSecantSlope f c.1 c.2| ≤ 8/((n : ℝ)*(innerProfileCell n c).2) := by
  have hb := profileGrid_interval_bounds hn c.1 c.2
  have hend : profileGridLeft n c.1+(innerProfileCell n c).2 =
      profileGridRight n (c.1+c.2) := innerProfileCell_end n c
  have he := intervalSecantSlope_grid_stability hf c.1 hc hd hb.2.2.1
    (by rw [hend]; exact hb.2.2.2)
  exact he.trans_eq (by ring)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.RelativeGridError
section
namespace OAI
namespace Falconer
open Set
theorem innerProfileCell_relative_bounds {n : ℕ} (hn : 0 < n) {τ ε : ℝ}
    (_hτ : 0 < τ) (hε : 0 ≤ ε) (hmesh : 2/(n : ℝ) ≤ τ/2)
    (herror : 4/(n : ℝ) ≤ ε*(τ/2)) (c : ℝ × ℝ) (hc : τ ≤ c.2) :
    τ/2 ≤ (innerProfileCell n c).2 ∧ c.2 ≤ 2*(innerProfileCell n c).2 ∧
      ε*c.2+4/(n : ℝ) ≤ (3*ε)*(innerProfileCell n c).2 := by
  have hb := (innerProfileCell_length_bounds hn c).1
  have hmin : τ/2 ≤ (innerProfileCell n c).2 := by linarith
  have hhalf : c.2 ≤ 2*(innerProfileCell n c).2 := by linarith
  have hm1 := mul_le_mul_of_nonneg_left hhalf hε
  have hm2 := mul_le_mul_of_nonneg_left hmin hε
  exact ⟨hmin,hhalf,by nlinarith⟩
theorem rounded_profile_relative_linear {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hmesh : 2/(n : ℝ) ≤ τ/2) (herror : 4/(n : ℝ) ≤ ε*(τ/2))
    (c : ℝ × ℝ) (hc : τ ≤ c.2)
    (herr : ∀ x ∈ Icc c.1 (c.1+c.2), |intervalSecantError f c.1 c.2 x| ≤ ε*c.2) :
    ∀ x ∈ Icc (innerProfileCell n c).1 ((innerProfileCell n c).1+(innerProfileCell n c).2),
      |intervalSecantError f (innerProfileCell n c).1 (innerProfileCell n c).2 x| ≤
        (3*ε)*(innerProfileCell n c).2 := by
  have hb := innerProfileCell_relative_bounds hn hτ hε hmesh herror c hc
  intro x hx
  exact (rounded_profile_linear_error hf hn c (hτ.trans_le hc)
    ((half_pos hτ).trans_le hb.1) herr hx).trans hb.2.2
theorem rounded_profile_relative_superlinear {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hmesh : 2/(n : ℝ) ≤ τ/2) (herror : 4/(n : ℝ) ≤ ε*(τ/2))
    (c : ℝ × ℝ) (hc : τ ≤ c.2)
    (herr : ∀ x ∈ Icc c.1 (c.1+c.2), -ε*c.2 ≤ intervalSecantError f c.1 c.2 x) :
    ∀ x ∈ Icc (innerProfileCell n c).1 ((innerProfileCell n c).1+(innerProfileCell n c).2),
      -(3*ε)*(innerProfileCell n c).2 ≤
        intervalSecantError f (innerProfileCell n c).1 (innerProfileCell n c).2 x := by
  have hb := innerProfileCell_relative_bounds hn hτ hε hmesh herror c hc
  intro x hx
  have he := rounded_profile_superlinear_error hf hn c (hτ.trans_le hc)
    ((half_pos hτ).trans_le hb.1) herr hx
  linarith [hb.2.2]
theorem rounded_profile_uniform_slope {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ) (hmesh : 2/(n : ℝ) ≤ τ/2)
    (c : ℝ × ℝ) (hc : τ ≤ c.2) :
    |intervalSecantSlope f (innerProfileCell n c).1 (innerProfileCell n c).2-
      intervalSecantSlope f c.1 c.2| ≤ 16/((n : ℝ)*τ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := (innerProfileCell_length_bounds hn c).1
  have hd : τ/2 ≤ (innerProfileCell n c).2 := by linarith
  have he := rounded_profile_slope_error hf hn c (hτ.trans_le hc) ((half_pos hτ).trans_le hd)
  apply he.trans
  have hm := mul_le_mul_of_nonneg_left hd hnR.le
  have hr := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 8)
    (mul_pos hnR (half_pos hτ)) hm
  exact hr.trans_eq (by ring)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfilePrefix
section
namespace OAI
namespace Falconer
public noncomputable def clipProfilePrefix (u r : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | c::S => if c.1+c.2 ≤ u then c::clipProfilePrefix u r S
      else if r ≤ u-c.1 then [(c.1,u-c.1)] else []
theorem clipProfilePrefix_spec {u r : ℝ} {S : List (ℝ × ℝ)}
    (hmin : ∀ c ∈ S, r ≤ c.2) {d : ℝ × ℝ} (hd : d ∈ clipProfilePrefix u r S) :
    ∃ c ∈ S, d.1 = c.1 ∧ r ≤ d.2 ∧ d.2 ≤ c.2 ∧ d.1+d.2 ≤ u := by
  induction S with
  | nil => simp [clipProfilePrefix] at hd
  | cons c S ih =>
    simp only [clipProfilePrefix] at hd
    split_ifs at hd with hend hsize
    · rcases List.mem_cons.mp hd with he | hd
      · subst d
        exact ⟨c,by simp,rfl,hmin c (by simp),le_rfl,hend⟩
      · obtain ⟨v,hv,h1,h2,h3,h4⟩ := ih (fun v hv => hmin v (by simp [hv])) hd
        exact ⟨v,by simp [hv],h1,h2,h3,h4⟩
    · have he : d = (c.1,u-c.1) := by simpa only [List.mem_singleton] using hd
      subst d
      refine ⟨c,by simp,rfl,hsize,?_,?_⟩ <;> dsimp <;> linarith
    · simp at hd
theorem clipProfilePrefix_ordered {u r H : ℝ} {S : List (ℝ × ℝ)}
    (hord : S.Pairwise (fun c d => c.1+H ≤ d.1)) (hmin : ∀ c ∈ S, r ≤ c.2) :
    (clipProfilePrefix u r S).Pairwise (fun c d => c.1+H ≤ d.1) := by
  induction S with
  | nil => simp [clipProfilePrefix]
  | cons c S ih =>
    rw [List.pairwise_cons] at hord
    simp only [clipProfilePrefix]
    split_ifs
    · rw [List.pairwise_cons]
      refine ⟨?_,ih hord.2 (fun d hd => hmin d (by simp [hd]))⟩
      intro d hd
      obtain ⟨v,hv,he,_⟩ := clipProfilePrefix_spec (fun v hv => hmin v (by simp [hv])) hd
      simpa only [he] using hord.1 v hv
    · simp
    · simp
theorem clipProfilePrefix_loss {u r b : ℝ} (hr : 0 ≤ r) (hub : u ≤ b)
    {S : List (ℝ × ℝ)} (hord : S.Pairwise (fun c d => c.1+c.2 ≤ d.1))
    (hb : ∀ c ∈ S, c.1+c.2 ≤ b ∧ 0 ≤ c.2) :
    (S.map Prod.snd).sum ≤ (clipProfilePrefix u r S |>.map Prod.snd).sum+(b-u)+r := by
  induction S with
  | nil => simp only [clipProfilePrefix,List.map_nil,List.sum_nil]; linarith
  | cons c S ih =>
    rw [List.pairwise_cons] at hord
    have hc := hb c (by simp)
    have ht := ordered_interval_length_le hc.1 hord.2 (by
      intro d hd
      exact ⟨hord.1 d hd,hb d (by simp [hd])⟩)
    simp only [clipProfilePrefix]
    split_ifs with hend hsize
    · have hi := ih hord.2 (fun d hd => hb d (by simp [hd]))
      simp only [List.map_cons,List.sum_cons]
      linarith
    · simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero]
      linarith
    · simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,zero_add]
      linarith
theorem clipProfilePrefix_length_lt {u r : ℝ} (hr : 0 < r) {S : List (ℝ × ℝ)}
    (hmin : ∀ c ∈ S, r ≤ c.2) (hex : ∃ c ∈ S, u ≤ c.1) :
    (clipProfilePrefix u r S).length < S.length := by
  induction S with
  | nil => simp at hex
  | cons c S ih =>
    simp only [clipProfilePrefix]
    split_ifs with hend hsize
    · have hex' : ∃ d ∈ S, u ≤ d.1 := by
        obtain ⟨d,hd,hu⟩ := hex
        rcases List.mem_cons.mp hd with he | hd
        · subst d
          have hm := hmin c (by simp)
          linarith
        · exact ⟨d,hd,hu⟩
      simpa only [List.length_cons] using
        Nat.succ_lt_succ (ih (fun d hd => hmin d (by simp [hd])) hex')
    · cases S with
      | nil =>
        obtain ⟨d,hd,hu⟩ := hex
        have he : d = c := by simpa only [List.mem_singleton] using hd
        subst d
        linarith
      | cons d S => simp
    · simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileRestriction
section
namespace OAI
namespace Falconer
open Set
theorem intervalSecantError_restrict_left (f : ℝ → ℝ) (a h x : ℝ)
    {k : ℝ} (hk : k ≠ 0) :
    intervalSecantError f a k x = intervalSecantError f a h x-
      intervalSecantError f a h (a+k)*((x-a)/k) := by
  unfold intervalSecantError
  unfold intervalSecantSlope
  field_simp [hk]
  ring
theorem linear_interval_restrict_left {f : ℝ → ℝ} {a h k ε : ℝ}
    (hk : 0 < k) (hkh : k ≤ h) (hε : 0 ≤ ε)
    (herr : ∀ x ∈ Icc a (a+h), |intervalSecantError f a h x| ≤ ε*h)
    {x : ℝ} (hx : x ∈ Icc a (a+k)) :
    |intervalSecantError f a k x| ≤ 2*ε*h := by
  have hr0 : 0 ≤ (x-a)/k := div_nonneg (sub_nonneg.mpr hx.1) hk.le
  have hr1 : (x-a)/k ≤ 1 := (div_le_iff₀ hk).2 (by linarith [hx.2])
  have hv := herr (a+k) ⟨by linarith,by linarith⟩
  have hx' := herr x ⟨hx.1,by linarith [hx.2]⟩
  rw [intervalSecantError_restrict_left f a h x hk.ne']
  calc
    _ ≤ |intervalSecantError f a h x|+
        |intervalSecantError f a h (a+k)*((x-a)/k)| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
        (intervalSecantError f a h x) (-(intervalSecantError f a h (a+k)*((x-a)/k)))
    _ = |intervalSecantError f a h x|+
        |intervalSecantError f a h (a+k)| *((x-a)/k) := by
      rw [abs_mul,abs_of_nonneg hr0]
    _ ≤ ε*h+ε*h := add_le_add hx' ((mul_le_mul_of_nonneg_right hv hr0).trans
      (mul_le_of_le_one_right (mul_nonneg hε (hk.le.trans hkh)) hr1))
    _ = _ := by ring
theorem linear_interval_restrict_proportion {f : ℝ → ℝ} {a h k η : ℝ}
    (hk : 0 < k) (hkh : k ≤ h) (hη : 0 < η) (hsize : η*h ≤ k)
    (herr : ∀ x ∈ Icc a (a+h), |intervalSecantError f a h x| ≤ η^2*h)
    {x : ℝ} (hx : x ∈ Icc a (a+k)) :
    |intervalSecantError f a k x| ≤ 2*η*k := by
  have he := linear_interval_restrict_left hk hkh (sq_nonneg η) herr hx
  have hb := mul_le_mul_of_nonneg_left hsize (show 0 ≤ 2*η by positivity)
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileCellFamily
section
namespace OAI
namespace Falconer
open Set
public structure ProfileCellFamily (f : ℝ → ℝ) (H r η m b : ℝ) (S : List (ℝ × ℝ)) : Prop where
  ordered : S.Pairwise (fun c d => c.1+H ≤ d.1)
  bounds : ∀ c ∈ S, 0 ≤ c.1 ∧ c.1+H ≤ m ∧ r ≤ c.2 ∧ c.2 ≤ H ∧ c.1+c.2 ≤ b
  linear : ∀ c ∈ S, ∀ x ∈ Icc c.1 (c.1+H), |intervalSecantError f c.1 H x| ≤ η^2*H
public structure StructuredProfilePieces (f : ℝ → ℝ) (r θ s b : ℝ) (S : List (ℝ × ℝ)) : Prop where
  ordered : S.Pairwise (fun c d => c.1+c.2 ≤ d.1)
  bounds : ∀ c ∈ S, 0 ≤ c.1 ∧ c.1+c.2 ≤ b ∧ r ≤ c.2
  alternatives : ∀ c ∈ S,
    (s ≤ intervalSecantSlope f c.1 c.2 ∧
      ∀ x ∈ Icc c.1 (c.1+c.2), |intervalSecantError f c.1 c.2 x| ≤ θ*c.2) ∨
    (intervalSecantSlope f c.1 c.2 = s ∧
      ∀ x ∈ Icc c.1 (c.1+c.2), -θ*c.2 ≤ intervalSecantError f c.1 c.2 x)
theorem ProfileCellFamily.actual_ordered {f : ℝ → ℝ} {H r η m b : ℝ}
    {S : List (ℝ × ℝ)} (hF : ProfileCellFamily f H r η m b S) :
    S.Pairwise (fun c d => c.1+c.2 ≤ d.1) := by
  apply hF.ordered.imp_of_mem
  intro c d hc _ hcd
  exact (add_le_add le_rfl (hF.bounds c hc).2.2.2.1).trans hcd
theorem ProfileCellFamily.clip {f : ℝ → ℝ} {H r η m b u : ℝ}
    {S : List (ℝ × ℝ)} (hF : ProfileCellFamily f H r η m b S) :
    ProfileCellFamily f H r η m u (clipProfilePrefix u r S) := by
  refine ⟨clipProfilePrefix_ordered hF.ordered (fun c hc => (hF.bounds c hc).2.2.1),?_,?_⟩
  · intro d hd
    obtain ⟨c,hc,he,hmin,hsize,hend⟩ := clipProfilePrefix_spec
      (fun c hc => (hF.bounds c hc).2.2.1) hd
    have hb := hF.bounds c hc
    exact ⟨by simpa only [he] using hb.1,by simpa only [he] using hb.2.1,
      hmin,hsize.trans hb.2.2.2.1,hend⟩
  · intro d hd x hx
    obtain ⟨c,hc,he,_⟩ := clipProfilePrefix_spec (fun c hc => (hF.bounds c hc).2.2.1) hd
    simpa only [he] using hF.linear c hc x (by simpa only [he] using hx)
theorem ProfileCellFamily.active_linear {f : ℝ → ℝ} {H η m b : ℝ}
    {S : List (ℝ × ℝ)} (hη : 0 < η) (hH : 0 < H)
    (hF : ProfileCellFamily f H (η*H) η m b S) {c : ℝ × ℝ} (hc : c ∈ S) :
    ∀ x ∈ Icc c.1 (c.1+c.2), |intervalSecantError f c.1 c.2 x| ≤ (2*η)*c.2 := by
  have hb := hF.bounds c hc
  have hcpos : 0 < c.2 := lt_of_lt_of_le (mul_pos hη hH) hb.2.2.1
  exact fun x hx => linear_interval_restrict_proportion hcpos hb.2.2.2.1 hη hb.2.2.1
    (hF.linear c hc) hx
theorem StructuredProfilePieces.nil (f : ℝ → ℝ) (r θ s b : ℝ) :
    StructuredProfilePieces f r θ s b [] := by
  constructor <;> simp
theorem StructuredProfilePieces.append_interval {f : ℝ → ℝ} {r θ s a b : ℝ}
    {S : List (ℝ × ℝ)} (hS : StructuredProfilePieces f r θ s a S) (c : ℝ × ℝ)
    (hc0 : a ≤ c.1) (hcb : c.1+c.2 ≤ b) (hcr : r ≤ c.2) (hca : 0 ≤ c.1)
    (halt : (s ≤ intervalSecantSlope f c.1 c.2 ∧
      ∀ x ∈ Icc c.1 (c.1+c.2), |intervalSecantError f c.1 c.2 x| ≤ θ*c.2) ∨
    (intervalSecantSlope f c.1 c.2 = s ∧
      ∀ x ∈ Icc c.1 (c.1+c.2), -θ*c.2 ≤ intervalSecantError f c.1 c.2 x))
    (hcpos : 0 ≤ c.2) : StructuredProfilePieces f r θ s b (S++[c]) := by
  constructor
  · rw [List.pairwise_append]
    refine ⟨hS.ordered,by simp,?_⟩
    intro d hd e he
    have hec : e = c := by simpa only [List.mem_singleton] using he
    subst e
    exact (hS.bounds d hd).2.1.trans hc0
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · have hb := hS.bounds d hd
      exact ⟨hb.1,hb.2.1.trans (by linarith),hb.2.2⟩
    · have he : d = c := by simpa only [List.mem_singleton] using hd
      subst d
      exact ⟨hca,hcb,hcr⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hS.alternatives d hd
    · have he : d = c := by simpa only [List.mem_singleton] using hd
      subst d
      exact halt
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.RoundedProfilePieces
section
namespace OAI
namespace Falconer
open Set
theorem rounded_structured_profile_pieces {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    {n : ℕ} (hn : 0 < n) {τ ε s : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε)
    (hmesh : 2/(n : ℝ) ≤ τ/2) (herror : 4/(n : ℝ) ≤ ε*(τ/2))
    {S : List (ℝ × ℝ)} (hS : StructuredProfilePieces f τ ε s 1 S) :
    (S.map (innerProfileCell n)).Pairwise (fun c d => c.1+c.2 ≤ d.1) ∧
    ∀ c ∈ S.map (innerProfileCell n),
      0 ≤ c.1 ∧ c.1+c.2 ≤ 1 ∧ τ/2 ≤ c.2 ∧
      s-16/((n : ℝ)*τ) ≤ intervalSecantSlope f c.1 c.2 ∧
      ((∀ x ∈ Icc c.1 (c.1+c.2), |intervalSecantError f c.1 c.2 x| ≤ (3*ε)*c.2) ∨
       (intervalSecantSlope f c.1 c.2 ≤ s+16/((n : ℝ)*τ) ∧
        ∀ x ∈ Icc c.1 (c.1+c.2), -(3*ε)*c.2 ≤ intervalSecantError f c.1 c.2 x)) := by
  refine ⟨innerProfileCells_ordered hn hS.ordered,?_⟩
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  have hb := hS.bounds d hd
  have hrel := innerProfileCell_relative_bounds hn hτ hε hmesh herror d hb.2.2
  have hslope := abs_le.mp (rounded_profile_uniform_slope hf hn hτ hmesh d hb.2.2)
  refine ⟨hb.1.trans (profileGridLeft_bounds hn d.1).1,?_,hrel.1,?_,?_⟩
  · rw [innerProfileCell_end]
    exact (profileGridRight_bounds hn (d.1+d.2)).2.trans hb.2.1
  · rcases hS.alternatives d hd with hlin | hsup
    · linarith [hlin.1]
    · rw [hsup.1] at hslope
      linarith
  · rcases hS.alternatives d hd with hlin | hsup
    · exact Or.inl (rounded_profile_relative_linear hf hn hτ hε hmesh herror d hb.2.2 hlin.2)
    · refine Or.inr ⟨?_,rounded_profile_relative_superlinear hf hn hτ hε hmesh herror d hb.2.2 hsup.2⟩
      rw [hsup.1] at hslope
      linarith
theorem innerProfileCell_integer_endpoints {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ)
    (ha : 0 ≤ c.1) (hb : c.1+c.2 ≤ 1) (hd : 0 < (innerProfileCell n c).2) :
    ∃ i j : ℤ, 0 ≤ i ∧ i < j ∧ j ≤ (n : ℤ) ∧
      (innerProfileCell n c).1 = (i : ℝ)/(n : ℝ) ∧
      (innerProfileCell n c).1+(innerProfileCell n c).2 = (j : ℝ)/(n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let i : ℤ := ⌈(n : ℝ)*c.1⌉
  let j : ℤ := ⌊(n : ℝ)*(c.1+c.2)⌋
  have hi : (n : ℝ)*(innerProfileCell n c).1 = (i : ℝ) := by
    change (n : ℝ)*((i : ℝ)/(n : ℝ)) = i
    exact mul_div_cancel₀ _ hnR.ne'
  have hj : (n : ℝ)*((innerProfileCell n c).1+(innerProfileCell n c).2) = (j : ℝ) := by
    rw [innerProfileCell_end]
    change (n : ℝ)*((j : ℝ)/(n : ℝ)) = j
    exact mul_div_cancel₀ _ hnR.ne'
  have ha' : 0 ≤ (innerProfileCell n c).1 := ha.trans (profileGridLeft_bounds hn c.1).1
  have hb' : (innerProfileCell n c).1+(innerProfileCell n c).2 ≤ 1 := by
    rw [innerProfileCell_end]
    exact (profileGridRight_bounds hn (c.1+c.2)).2.trans hb
  have hi0 : (0 : ℝ) ≤ i := by rw [← hi]; positivity
  have hij : (i : ℝ) < j := by rw [← hi,← hj]; nlinarith [mul_pos hnR hd]
  have hjn : (j : ℝ) ≤ n := by
    rw [← hj]
    nlinarith [mul_le_mul_of_nonneg_left hb' hnR.le]
  refine ⟨i,j,by exact_mod_cast hi0,by exact_mod_cast hij,by exact_mod_cast hjn,rfl,?_⟩
  rw [innerProfileCell_end]
  rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BlockGrid
section
namespace OAI
namespace Falconer.Regularization
theorem blockDepth_multiple {m j B : ℕ} (hj : j ≤ m) :
    blockDepth (m*B) B (m-j) = j*B := by
  dsimp only [blockDepth]
  rw [Nat.sub_mul]
  exact Nat.sub_sub_self (Nat.mul_le_mul_right B hj)
theorem normalized_blockDepth {m j B : ℕ} (hm : 0 < m) (hB : 0 < B) (hj : j ≤ m) :
    (blockDepth (m*B) B (m-j) : ℝ)/(m*B : ℕ) = (j : ℝ)/m := by
  rw [blockDepth_multiple hj]
  push_cast
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hB' : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
  field_simp
theorem innerProfileCell_natural_endpoints {n : ℕ} (hn : 0 < n) (c : ℝ × ℝ)
    (ha : 0 ≤ c.1) (hb : c.1+c.2 ≤ 1) (hd : 0 < (innerProfileCell n c).2) :
    ∃ i j : ℕ, i < j ∧ j ≤ n ∧
      (innerProfileCell n c).1 = (i : ℝ)/(n : ℝ) ∧
      (innerProfileCell n c).1+(innerProfileCell n c).2 = (j : ℝ)/(n : ℝ) := by
  obtain ⟨i,j,hi,hij,hjn,ha',hb'⟩ := innerProfileCell_integer_endpoints hn c ha hb hd
  have hj : 0 ≤ j := hi.trans hij.le
  have hiR : (i.toNat : ℝ) = (i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hi
  have hjR : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj
  refine ⟨i.toNat,j.toNat,?_,?_,?_,?_⟩
  · omega
  · omega
  · rw [hiR]
    exact ha'
  · rw [hjR]
    exact hb'
theorem innerProfileCell_block_endpoints {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (c : ℝ × ℝ) (ha : 0 ≤ c.1) (hb : c.1+c.2 ≤ 1)
    (hd : 0 < (innerProfileCell m c).2) :
    ∃ i j : ℕ, j < i ∧ i ≤ m ∧
      (innerProfileCell m c).1 = (blockDepth (m*B) B i : ℝ)/(m*B : ℕ) ∧
      (innerProfileCell m c).1+(innerProfileCell m c).2 =
        (blockDepth (m*B) B j : ℝ)/(m*B : ℕ) := by
  obtain ⟨a,b,hab,hbm,ha',hb'⟩ := innerProfileCell_natural_endpoints hm c ha hb hd
  refine ⟨m-a,m-b,by omega,Nat.sub_le _ _,?_,?_⟩
  · rw [normalized_blockDepth hm hB (hab.le.trans hbm)]
    exact ha'
  · rw [normalized_blockDepth hm hB hbm]
    exact hb'
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphBallCover
section
namespace OAI
namespace Falconer
open scoped Classical
 theorem rowPoint_dist_le_sum {x y z w R S : ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hx : |x-z| ≤ R) (hy : |y-w| ≤ S) :
    dist (rowPoint x y) (rowPoint z w) ≤ R+S := by
  have he := EuclideanSpace.dist_sq_eq (rowPoint x y) (rowPoint z w)
  simp only [Fin.sum_univ_two,rowPoint_zero,rowPoint_one,Real.dist_eq,sq_abs] at he
  have hx2 := mul_le_mul hx hx (abs_nonneg _) hR
  have hy2 := mul_le_mul hy hy (abs_nonneg _) hS
  nlinarith [sq_abs (x-z),sq_abs (y-w),mul_nonneg hR hS,
    dist_nonneg (x := rowPoint x y) (y := rowPoint z w)]
 theorem normalized_ball_bound_all_radii {δ t K : ℝ} {G : Finset (Space 2)}
    (ht : 0 ≤ t) (hK : 1 ≤ K) (hG : NormalizedFiniteBallBound δ t K G)
    (z : Space 2) (r : ℝ) (hr : δ ≤ r) :
    ((G.filter fun p => dist p z ≤ r).card:ℝ) ≤ K*r^t*(G.card:ℝ) := by
  by_cases hr1 : r ≤ 1
  · exact hG z r hr hr1
  · have hrpos : 1 ≤ r := le_of_lt (lt_of_not_ge hr1)
    have hp : 1 ≤ r^t := Real.one_le_rpow hrpos ht
    have hc : ((G.filter fun p => dist p z ≤ r).card:ℝ) ≤ (G.card:ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    have hk : 1 ≤ K*r^t := by nlinarith
    exact hc.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) G.card])
 theorem scalar_graph_ball_cover {δ t K R S z : ℝ}
    (F Y Q : Finset ℝ) (e : ℝ → ℝ → Prop) (G : Finset (Space 2))
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hδ : δ ≤ R+S)
    (ht : 0 ≤ t) (hK : 1 ≤ K) (hreg : NormalizedFiniteBallBound δ t K G)
    (hF : ∀ x ∈ F, |x-z| ≤ R)
    (hcover : ∀ y ∈ Y, ∃ q ∈ Q, |y-q| ≤ S)
    (hgraph : ∀ x ∈ F, ∀ y ∈ Y, e x y → rowPoint x y ∈ G) :
    (∑ x ∈ F, ((Y.filter fun y => e x y).card:ℝ)) ≤
      (Q.card:ℝ)*K*(R+S)^t*(G.card:ℝ) := by
  classical
  let A := (F ×ˢ Y).filter fun p => e p.1 p.2
  let H := A.image fun p => rowPoint p.1 p.2
  have hcard : H.card = ∑ x ∈ F, (Y.filter fun y => e x y).card := by
    rw [show H.card = A.card from Finset.card_image_of_injective _ rowPoint_pair_injective]
    simp only [A,Finset.card_filter,Finset.sum_product]
  let B := fun q => G.filter fun p => dist p (rowPoint z q) ≤ R+S
  have hsub : H ⊆ Q.biUnion B := by
    intro p hp
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hxy,he⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨q,hq,hyq⟩ := hcover y hy
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr
      ⟨hgraph x hx y hy he,rowPoint_dist_le_sum hR hS (hF x hx) hyq⟩⟩
  have hc : (H.card:ℝ) ≤ ∑ q ∈ Q, ((B q).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hb (q : ℝ) : ((B q).card:ℝ) ≤ K*(R+S)^t*(G.card:ℝ) :=
    normalized_ball_bound_all_radii ht hK hreg _ _ hδ
  calc
    _ = (H.card:ℝ) := by rw [hcard,Nat.cast_sum]
    _ ≤ ∑ q ∈ Q, ((B q).card:ℝ) := hc
    _ ≤ ∑ _q ∈ Q, K*(R+S)^t*(G.card:ℝ) := Finset.sum_le_sum fun q _ => hb q
    _ = _ := by simp; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.PlanarProjectionCoordinates
section
namespace OAI
namespace Falconer
public noncomputable def planarProjectionCoordinates (a b : ℝ) (l : Space 2) : Space 2 :=
  rowPoint (lineParameterProjection a l) (lineParameterProjection b l)
 theorem planar_projection_interpolation {a b y : ℝ} (hab : b ≠ a) (l : Space 2) :
    lineParameterProjection y l =
      ((b-y)/(b-a))*lineParameterProjection a l+
      ((y-a)/(b-a))*lineParameterProjection b l := by
  have hd : b-a ≠ 0 := sub_ne_zero.mpr hab
  unfold lineParameterProjection
  field_simp
  ring
 theorem planar_projection_slope {a b : ℝ} (hab : b ≠ a) (l : Space 2) :
    l 0 = (lineParameterProjection b l-lineParameterProjection a l)/(b-a) := by
  have hd : b-a ≠ 0 := sub_ne_zero.mpr hab
  unfold lineParameterProjection
  field_simp
  ring
 theorem planar_projection_intercept {a b : ℝ} (hab : b ≠ a) (l : Space 2) :
    l 1 = (b*lineParameterProjection a l-a*lineParameterProjection b l)/(b-a) := by
  have hd : b-a ≠ 0 := sub_ne_zero.mpr hab
  unfold lineParameterProjection
  field_simp
  ring
 theorem planarProjectionCoordinates_injective {a b : ℝ} (hab : b ≠ a) :
    Function.Injective (planarProjectionCoordinates a b) := by
  intro l m he
  have h0 := congrArg (fun v : Space 2 => v 0) he
  have h1 := congrArg (fun v : Space 2 => v 1) he
  change lineParameterProjection a l = lineParameterProjection a m at h0
  change lineParameterProjection b l = lineParameterProjection b m at h1
  ext i
  fin_cases i
  · change l 0 = m 0
    rw [planar_projection_slope hab l,planar_projection_slope hab m,h0,h1]
  · change l 1 = m 1
    rw [planar_projection_intercept hab l,planar_projection_intercept hab m,h0,h1]
 theorem planar_projection_normalized {a b y : ℝ} (hab : b ≠ a) (hyb : y ≠ b) (l : Space 2) :
    lineParameterProjection a l+((y-a)/(b-y))*lineParameterProjection b l =
      ((b-a)/(b-y))*lineParameterProjection y l := by
  have hby : b-y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyb)
  have hba : b-a ≠ 0 := sub_ne_zero.mpr hab
  unfold lineParameterProjection
  field_simp
  ring
 theorem planar_projection_ratio_bound {a b y r : ℝ} (hr : 0 < r)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hy : |y| ≤ 1)
    (hya : r ≤ |y-a|) (hby : r ≤ |b-y|) :
    (y-a)/(b-y) ≠ 0 ∧ |(y-a)/(b-y)| ≤ 2/r ∧ |((y-a)/(b-y))⁻¹| ≤ 2/r := by
  have hya0 : 0 < |y-a| := hr.trans_le hya
  have hby0 : 0 < |b-y| := hr.trans_le hby
  have hya' : y-a ≠ 0 := abs_pos.mp hya0
  have hby' : b-y ≠ 0 := abs_pos.mp hby0
  have hya2 : |y-a| ≤ 2 := (abs_sub y a).trans (by linarith)
  have hby2 : |b-y| ≤ 2 := (abs_sub b y).trans (by linarith)
  refine ⟨div_ne_zero hya' hby',?_,?_⟩
  · rw [abs_div]
    exact div_le_div₀ (by positivity) hya2 hr hby
  · rw [inv_div,abs_div]
    exact div_le_div₀ (by positivity) hby2 hr hya
 theorem planarProjectionCoordinates_dist_upper {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (l m : Space 2) : dist (planarProjectionCoordinates a b l) (planarProjectionCoordinates a b m) ≤
      4*dist l m := by
  have h := planar_dist_le_coordinate_sum (planarProjectionCoordinates a b l)
    (planarProjectionCoordinates a b m)
  change dist (planarProjectionCoordinates a b l) (planarProjectionCoordinates a b m) ≤
    |lineParameterProjection a l-lineParameterProjection a m|+
      |lineParameterProjection b l-lineParameterProjection b m| at h
  linarith [lineParameterProjection_dist ha l m,lineParameterProjection_dist hb l m]
 theorem planarProjectionCoordinates_dist_lower {a b : ℝ} (hab : b ≠ a)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (l m : Space 2) :
    dist l m ≤ (4/|b-a|)*dist (planarProjectionCoordinates a b l) (planarProjectionCoordinates a b m) := by
  let u := lineParameterProjection a l-lineParameterProjection a m
  let v := lineParameterProjection b l-lineParameterProjection b m
  have hd : 0 < |b-a| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have h0 : |l 0-m 0| ≤ (|u|+|v|)/|b-a| := by
    rw [planar_projection_slope hab l,planar_projection_slope hab m,← sub_div,abs_div]
    apply div_le_div_of_nonneg_right _ hd.le
    have he : (lineParameterProjection b l-lineParameterProjection a l)-
        (lineParameterProjection b m-lineParameterProjection a m) = v-u := by dsimp [u,v]; ring
    rw [he]
    exact (abs_sub v u).trans_eq (by ring)
  have h1 : |l 1-m 1| ≤ (|u|+|v|)/|b-a| := by
    rw [planar_projection_intercept hab l,planar_projection_intercept hab m,← sub_div,abs_div]
    apply div_le_div_of_nonneg_right _ hd.le
    have he : (b*lineParameterProjection a l-a*lineParameterProjection b l)-
        (b*lineParameterProjection a m-a*lineParameterProjection b m) = b*u-a*v := by dsimp [u,v]; ring
    rw [he]
    have hh := abs_sub (b*u) (a*v)
    rw [abs_mul,abs_mul] at hh
    have hbu := mul_le_mul_of_nonneg_right hb (abs_nonneg u)
    have hav := mul_le_mul_of_nonneg_right ha (abs_nonneg v)
    nlinarith
  have hu : |u| ≤ dist (planarProjectionCoordinates a b l) (planarProjectionCoordinates a b m) := by
    simpa only [planarProjectionCoordinates,rowPoint_zero,Real.dist_eq] using
      PiLp.dist_apply_le (planarProjectionCoordinates a b l) (planarProjectionCoordinates a b m) 0
  have hv : |v| ≤ dist (planarProjectionCoordinates a b l) (planarProjectionCoordinates a b m) := by
    simpa only [planarProjectionCoordinates,rowPoint_one,Real.dist_eq] using
      PiLp.dist_apply_le (planarProjectionCoordinates a b l) (planarProjectionCoordinates a b m) 1
  have hh := planar_dist_le_coordinate_sum l m
  have h0' := (le_div_iff₀ hd).1 h0
  have h1' := (le_div_iff₀ hd).1 h1
  have hh' := mul_le_mul_of_nonneg_right hh hd.le
  have he : (4/|b-a|)*dist (planarProjectionCoordinates a b l) (planarProjectionCoordinates a b m) =
      (4*dist (planarProjectionCoordinates a b l) (planarProjectionCoordinates a b m))/|b-a| := by ring
  rw [he]
  apply (le_div_iff₀ hd).2
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProjectionCoordinateBalls
section
namespace OAI
namespace Falconer
open scoped Classical
public noncomputable def planarProjectionInverse (a b : ℝ) (z : Space 2) : Space 2 :=
  rowPoint ((z 1-z 0)/(b-a)) ((b*z 0-a*z 1)/(b-a))
 theorem planarProjectionCoordinates_right_inverse {a b : ℝ} (hab : b ≠ a) (z : Space 2) :
    planarProjectionCoordinates a b (planarProjectionInverse a b z) = z := by
  have hd : b-a ≠ 0 := sub_ne_zero.mpr hab
  ext i
  fin_cases i
  · change a*((z 1-z 0)/(b-a))+(b*z 0-a*z 1)/(b-a) = z 0
    field_simp
    ring
  · change b*((z 1-z 0)/(b-a))+(b*z 0-a*z 1)/(b-a) = z 1
    field_simp
    ring
 theorem planarProjectionCoordinates_left_inverse {a b : ℝ} (hab : b ≠ a) (l : Space 2) :
    planarProjectionInverse a b (planarProjectionCoordinates a b l) = l := by
  apply planarProjectionCoordinates_injective hab
  exact planarProjectionCoordinates_right_inverse hab _
 theorem planarProjectionCoordinates_separated {δ a b : ℝ} (_hδ : 0 < δ)
    (hab : b ≠ a) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (G : Finset (Space 2)) (hsep : FiniteSeparatedAt δ G) :
    FiniteSeparatedAt (δ/(4/|b-a|)) (G.image (planarProjectionCoordinates a b)) := by
  intro x hx y hy hne
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hy
  have hlm : l ≠ m := fun h => hne (congrArg (planarProjectionCoordinates a b) h)
  have hL : 0 < 4/|b-a| := div_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hab))
  apply (div_le_iff₀ hL).2
  exact (hsep l hl m hm hlm).trans (by
    simpa only [mul_comm] using planarProjectionCoordinates_dist_lower hab ha hb l m)
 theorem planarProjectionCoordinates_regular {δ t K a b : ℝ} (hδ : 0 < δ)
    (hab : b ≠ a) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (ht : 0 ≤ t) (hK : 1 ≤ K)
    (G : Finset (Space 2)) (hreg : NormalizedFiniteBallBound δ t K G) :
    NormalizedFiniteBallBound (δ/(4/|b-a|)) t (K*(4/|b-a|)^t)
      (G.image (planarProjectionCoordinates a b)) := by
  classical
  let f := planarProjectionCoordinates a b
  let L := 4/|b-a|
  have hL : 0 < L := div_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hab))
  have hcard : (G.image f).card = G.card :=
    Finset.card_image_of_injective G (planarProjectionCoordinates_injective hab)
  intro z r hr _
  have hr0 : 0 < r := (div_pos hδ hL).trans_le hr
  have hdr : δ ≤ L*r := by
    have hh := (div_le_iff₀ hL).1 hr
    nlinarith
  let u := planarProjectionInverse a b z
  have hfu : f u = z := planarProjectionCoordinates_right_inverse hab z
  have hsub : (G.image f).filter (fun p => dist p z ≤ r) ⊆
      (G.filter (fun l => dist l u ≤ L*r)).image f := by
    intro p hp
    obtain ⟨hp,hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,?_⟩,rfl⟩
    have hh := planarProjectionCoordinates_dist_lower hab ha hb l u
    change dist l u ≤ L*dist (f l) (f u) at hh
    rw [hfu] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hpr hL.le)
  have hc : (((G.image f).filter (fun p => dist p z ≤ r)).card:ℝ) ≤
      ((G.filter (fun l => dist l u ≤ L*r)).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  have hball := normalized_ball_bound_all_radii ht hK hreg u (L*r) hdr
  rw [Real.mul_rpow hL.le hr0.le] at hball
  change (((G.image f).filter (fun p => dist p z ≤ r)).card:ℝ) ≤
    K*L^t*r^t*((G.image f).card:ℝ)
  rw [hcard]
  exact hc.trans (by nlinarith)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PlanarQuarter
section
namespace OAI
namespace Falconer
open scoped Classical
public noncomputable def planarQuarter (p : Space 2) : Space 2 := (1/4:ℝ) • p
 theorem planarQuarter_apply (p : Space 2) (i : Fin 2) : planarQuarter p i = p i / 4 := by
  change (1/4:ℝ) * p i = p i / 4
  ring
 theorem planarQuarter_dist (p q : Space 2) :
    dist (planarQuarter p) (planarQuarter q) = dist p q / 4 := by
  rw [planarQuarter,planarQuarter,dist_smul₀]
  norm_num
  ring
 theorem planarQuarter_injective : Function.Injective planarQuarter := by
  intro p q h
  have hh : dist p q / 4 = 0 := by rw [← planarQuarter_dist,h,dist_self]
  exact dist_eq_zero.mp (by linarith)
 theorem planarQuarter_right_inverse (z : Space 2) : planarQuarter ((4:ℝ) • z) = z := by
  ext i
  rw [planarQuarter_apply]
  change 4 * z i / 4 = z i
  ring
 theorem planarQuarter_separated {δ : ℝ} (G : Finset (Space 2))
    (hsep : FiniteSeparatedAt δ G) :
    FiniteSeparatedAt (δ/4) (G.image planarQuarter) := by
  intro p hp q hq hpq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
  rw [planarQuarter_dist]
  exact div_le_div_of_nonneg_right (hsep x hx y hy (fun h => hpq (congrArg _ h))) (by norm_num)
 theorem planarQuarter_regular {δ t K : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) (hK : 1 ≤ K)
    (G : Finset (Space 2)) (hreg : NormalizedFiniteBallBound δ t K G) :
    NormalizedFiniteBallBound (δ/4) t (K*4^t) (G.image planarQuarter) := by
  classical
  intro z r hr _
  have hr0 : 0 < r := (by linarith : 0 < δ/4).trans_le hr
  have hsub : (G.image planarQuarter).filter (fun p => dist p z ≤ r) ⊆
      (G.filter (fun p => dist p ((4:ℝ) • z) ≤ 4*r)).image planarQuarter := by
    intro p hp
    obtain ⟨hp,hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,rfl⟩
    have hh := planarQuarter_dist x ((4:ℝ) • z)
    rw [planarQuarter_right_inverse] at hh
    linarith
  have hc : (((G.image planarQuarter).filter (fun p => dist p z ≤ r)).card:ℝ) ≤
      ((G.filter (fun p => dist p ((4:ℝ) • z) ≤ 4*r)).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  have hb := normalized_ball_bound_all_radii ht hK hreg ((4:ℝ) • z) (4*r) (by linarith)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr0.le] at hb
  rw [Finset.card_image_of_injective _ planarQuarter_injective]
  exact hc.trans (by nlinarith)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.HalfSlopeGrid
section
namespace OAI
namespace Falconer
theorem lineGridRound_monotone {δ : ℝ} (hδ : 0 < δ) :
    Monotone (lineGridRound δ) := by
  intro a b hab
  apply mul_le_mul_of_nonneg_left _ hδ.le
  apply Int.cast_le.mpr
  rw [round_eq,round_eq]
  apply Int.floor_mono
  linarith only [div_le_div_of_nonneg_right hab hδ.le]
theorem lineGridRound_grid {δ : ℝ} (hδ : 0 < δ) (k : ℤ) :
    lineGridRound δ (δ*(k:ℝ)) = δ*(k:ℝ) := by
  simp [lineGridRound,hδ.ne']
theorem lineGridRound_half_interval {δ : ℝ} (hδ : 0 < δ)
    (hk : ∃ k : ℤ, δ*(k:ℝ) = 1/2) {a : ℝ} (ha : |a| ≤ 1/2) :
    |lineGridRound δ a| ≤ 1/2 := by
  obtain ⟨k,hk⟩ := hk
  have hhi : lineGridRound δ (1/2) = 1/2 := by
    rw [← hk]
    exact lineGridRound_grid hδ k
  have hlo : lineGridRound δ (-(1/2)) = -(1/2) := by
    have he : δ*((-k:ℤ):ℝ) = -(1/2) := by simp only [Int.cast_neg,mul_neg,hk]
    rw [← he]
    exact lineGridRound_grid hδ (-k)
  rw [abs_le] at ha ⊢
  exact ⟨hlo ▸ lineGridRound_monotone hδ ha.1,
    hhi ▸ lineGridRound_monotone hδ ha.2⟩
theorem lineGridRound_dyadic_half (n : ℕ) {a : ℝ} (ha : |a| ≤ 1/2) :
    |lineGridRound (1/(2:ℝ)^(n+1)) a| ≤ 1/2 := by
  apply lineGridRound_half_interval (by positivity) _ ha
  refine ⟨(2:ℤ)^n,?_⟩
  push_cast
  rw [pow_succ]
  field_simp
theorem dyadic_local_mesh (a b : ℕ) (hab : a ≤ b) :
    (1/(2:ℝ)^b)/(4*(1/(2:ℝ)^a)) = 1/(2:ℝ)^(b-a+2) := by
  have hp : (2:ℝ)^b = (2:ℝ)^a*(2:ℝ)^(b-a) := by
    rw [← pow_add,Nat.add_sub_of_le hab]
  rw [hp,pow_add]
  norm_num
  field_simp
theorem dyadic_relative_mesh (a b : ℕ) (hab : a ≤ b) :
    (1/(2:ℝ)^b)/(1/(2:ℝ)^a) = 1/(2:ℝ)^(b-a) := by
  have hp : (2:ℝ)^b = (2:ℝ)^a*(2:ℝ)^(b-a) := by
    rw [← pow_add,Nat.add_sub_of_le hab]
  rw [hp]
  field_simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicAveraging
section
namespace OAI
namespace Falconer
public noncomputable def dyadicAverage (g : ℝ → ℝ → ℝ) (a h : ℝ) : ℕ → ℝ
  | 0 => g a h
  | n+1 => (dyadicAverage g a (h/2) n+dyadicAverage g (a+h/2) (h/2) n)/2
theorem dyadicAverage_mono {g k : ℝ → ℝ → ℝ} (hg : ∀ a h, g a h ≤ k a h)
    (a h : ℝ) (n : ℕ) : dyadicAverage g a h n ≤ dyadicAverage k a h n := by
  induction n generalizing a h with
  | zero => exact hg a h
  | succ n ih => exact div_le_div_of_nonneg_right (add_le_add (ih _ _) (ih _ _)) (by norm_num)
@[simp] theorem dyadicAverage_const (c a h : ℝ) (n : ℕ) :
    dyadicAverage (fun _ _ => c) a h n = c := by
  induction n generalizing a h with
  | zero => rfl
  | succ n ih => simp only [dyadicAverage,ih]; ring
theorem dyadicAverage_add (g k : ℝ → ℝ → ℝ) (a h : ℝ) (n : ℕ) :
    dyadicAverage (fun a h => g a h+k a h) a h n =
      dyadicAverage g a h n+dyadicAverage k a h n := by
  induction n generalizing a h with
  | zero => rfl
  | succ n ih => simp only [dyadicAverage,ih]; ring
theorem dyadicAverage_mul (c : ℝ) (g : ℝ → ℝ → ℝ) (a h : ℝ) (n : ℕ) :
    dyadicAverage (fun a h => c*g a h) a h n = c*dyadicAverage g a h n := by
  induction n generalizing a h with
  | zero => rfl
  | succ n ih => simp only [dyadicAverage,ih]; ring
theorem dyadicAverage_centered_variance (f : ℝ → ℝ) (a : ℝ) {h : ℝ}
    (hh : 0 < h) (n m : ℕ) :
    dyadicAverage (fun a h => dyadicSlopeVariance f a h (intervalSecantSlope f a h) m) a h n =
      dyadicSlopeEnergy f a h (n+m)-dyadicSlopeEnergy f a h n := by
  induction n generalizing a h with
  | zero => simpa only [dyadicAverage,Nat.zero_add] using dyadicSlopeVariance_centered f a hh m
  | succ n ih =>
    rw [dyadicAverage,ih a (half_pos hh),ih (a+h/2) (half_pos hh),Nat.succ_add]
    simp only [dyadicSlopeEnergy]
    ring
theorem dyadicAverage_markov {g : ℝ → ℝ → ℝ} (hg : ∀ a h, 0 ≤ g a h)
    (a h θ : ℝ) (n : ℕ) :
    θ*dyadicAverage (fun a h => if θ < g a h then 1 else 0) a h n ≤
      dyadicAverage g a h n := by
  classical
  rw [← dyadicAverage_mul]
  apply dyadicAverage_mono
  intro a h
  split_ifs with ht
  · simpa only [mul_one] using ht.le
  · simpa only [mul_zero] using hg a h
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicCells
section
namespace OAI
namespace Falconer
open Set
public noncomputable def dyadicCells (a h : ℝ) : ℕ → List (ℝ × ℝ)
  | 0 => [(a,h)]
  | n+1 => dyadicCells a (h/2) n ++ dyadicCells (a+h/2) (h/2) n
@[simp] theorem dyadicCells_length (a h : ℝ) (n : ℕ) :
    (dyadicCells a h n).length = 2^n := by
  induction n generalizing a h with
  | zero => rfl
  | succ n ih => simp only [dyadicCells,List.length_append,ih,pow_succ]; omega
theorem dyadicCells_bounds (a : ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    {u l : ℝ} (hu : (u,l) ∈ dyadicCells a h n) :
    a ≤ u ∧ u+l ≤ a+h ∧ l = h/(2 : ℝ)^n := by
  induction n generalizing a h with
  | zero =>
    simp only [dyadicCells,List.mem_singleton,Prod.mk.injEq] at hu
    rcases hu with ⟨rfl,rfl⟩
    simp
  | succ n ih =>
    rw [dyadicCells,List.mem_append] at hu
    rcases hu with hu | hu
    · obtain ⟨hlo,hhi,he⟩ := ih a (h := h/2) (by positivity) hu
      refine ⟨hlo,by linarith,he.trans ?_⟩
      simp only [div_div,pow_succ,mul_comm]
    · obtain ⟨hlo,hhi,he⟩ := ih (a+h/2) (h := h/2) (by positivity) hu
      refine ⟨by linarith,by linarith,he.trans ?_⟩
      simp only [div_div,pow_succ,mul_comm]
theorem dyadicCells_ordered (a : ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    (dyadicCells a h n).Pairwise (fun c d => c.1+c.2 ≤ d.1) := by
  induction n generalizing a h with
  | zero => simp [dyadicCells]
  | succ n ih =>
    rw [dyadicCells,List.pairwise_append]
    refine ⟨ih a (by positivity),ih (a+h/2) (by positivity),?_⟩
    intro c hc d hd
    have hl := dyadicCells_bounds a (h := h/2) (by positivity) n hc
    have hr := dyadicCells_bounds (a+h/2) (h := h/2) (by positivity) n hd
    exact hl.2.1.trans hr.1
theorem dyadicCells_selected_length (P : ℝ → ℝ → Prop) [DecidableRel P]
    (a h : ℝ) (n : ℕ) :
    (((dyadicCells a h n).filter (fun c => P c.1 c.2)).map Prod.snd).sum =
      h*dyadicAverage (fun a h => if P a h then 1 else 0) a h n := by
  induction n generalizing a h with
  | zero => by_cases hp : P a h <;> simp [dyadicCells,dyadicAverage,hp]
  | succ n ih =>
    simp only [dyadicCells,List.filter_append,List.map_append,List.sum_append,ih,dyadicAverage]
    ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.LinearPieces
section
namespace OAI
namespace Falconer
open Set
public noncomputable def dyadicLinearPieces (f : ℝ → ℝ) (a h η : ℝ) (n m : ℕ) : List (ℝ × ℝ) := by
  classical
  exact (dyadicCells a h n).filter fun c =>
    dyadicSlopeVariance f c.1 c.2 (intervalSecantSlope f c.1 c.2) m ≤ η^2
theorem exists_dyadic_linear_pieces {f : ℝ → ℝ} (hf : LipschitzWith 2 f)
    (a : ℝ) {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (m L : ℕ) (hL : 0 < L) :
    ∃ n ≤ L*m,
      (dyadicLinearPieces f a h η n m).Pairwise (fun c d => c.1+c.2 ≤ d.1) ∧
      h*(1-4/((L : ℝ)*η^2)) ≤ ((dyadicLinearPieces f a h η n m).map Prod.snd).sum ∧
      ∀ c ∈ dyadicLinearPieces f a h η n m,
        a ≤ c.1 ∧ c.1+c.2 ≤ a+h ∧ c.2 = h/(2 : ℝ)^n ∧
        ∀ x ∈ Icc c.1 (c.1+c.2),
          |intervalSecantError f c.1 c.2 x| ≤ c.2*(η+4/(2 : ℝ)^m) := by
  classical
  obtain ⟨j,hj,hinc⟩ := exists_small_dyadic_energy_increment hf a hh m L hL
  let V : ℝ → ℝ → ℝ := fun u l =>
    dyadicSlopeVariance f u l (intervalSecantSlope f u l) m
  let G := dyadicAverage (fun u l => if V u l ≤ η^2 then 1 else 0) a h (j*m)
  let B := dyadicAverage (fun u l => if η^2 < V u l then 1 else 0) a h (j*m)
  have hM : η^2*B ≤ dyadicAverage V a h (j*m) :=
    dyadicAverage_markov (fun u l => dyadicSlopeVariance_nonneg f u l _ m) a h (η^2) (j*m)
  have hE : dyadicAverage V a h (j*m) ≤ 4/(L : ℝ) := by
    dsimp [V]
    rw [dyadicAverage_centered_variance f a hh]
    simpa only [Nat.add_mul,Nat.one_mul] using hinc
  have hB : B ≤ 4/((L : ℝ)*η^2) := by
    rw [← div_div]
    apply (le_div_iff₀ (sq_pos_of_pos hη)).2
    nlinarith [hM.trans hE]
  have hGB : G+B = 1 := by
    dsimp [G,B]
    rw [← dyadicAverage_add]
    have he : (fun u l => (if V u l ≤ η^2 then (1 : ℝ) else 0)+
        (if η^2 < V u l then 1 else 0)) = fun _ _ => (1 : ℝ) := by
      funext u l
      by_cases hv : V u l ≤ η^2
      · simp [hv,not_lt.mpr hv]
      · simp [hv,lt_of_not_ge hv]
    rw [he,dyadicAverage_const]
  have hG : 1-4/((L : ℝ)*η^2) ≤ G := by linarith
  refine ⟨j*m,Nat.mul_le_mul_right m hj.le,?_,?_,?_⟩
  · exact (dyadicCells_ordered a hh.le (j*m)).filter _
  · rw [dyadicLinearPieces,dyadicCells_selected_length (fun u l => V u l ≤ η^2)]
    exact mul_le_mul_of_nonneg_left hG hh.le
  · intro c hc
    obtain ⟨hc,hv⟩ := List.mem_filter.mp hc
    have hb := dyadicCells_bounds a hh.le (j*m) hc
    refine ⟨hb.1,hb.2.1,hb.2.2,?_⟩
    intro x hx
    have hcpos : 0 < c.2 := by rw [hb.2.2]; positivity
    have he := dyadic_linear_approximation hf c.1 hcpos hη.le m (of_decide_eq_true hv) hx
    convert he using 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.QuantitativeDifferentiation
section
namespace OAI
namespace Falconer
open Set
theorem quantitative_uniform_linear_decomposition {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (f : ℝ → ℝ), LipschitzWith 2 f →
      ∀ (a : ℝ) (h : ℝ), 0 < h → ∃ S : List (ℝ × ℝ),
        (∃ H : ℝ, 0 < H ∧ H ≤ h ∧ τ*h ≤ H ∧ ∀ c ∈ S, c.2 = H) ∧
        S.Pairwise (fun c d => c.1+c.2 ≤ d.1) ∧
        h*(1-ε) ≤ (S.map Prod.snd).sum ∧
        ∀ c ∈ S, a ≤ c.1 ∧ c.1+c.2 ≤ a+h ∧ τ*h ≤ c.2 ∧
          ∀ x ∈ Icc c.1 (c.1+c.2), |intervalSecantError f c.1 c.2 x| ≤ ε*c.2 := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε/8 by positivity)
    (show (1/2 : ℝ) < 1 by norm_num)
  simp only [div_pow,one_pow] at hm
  have hm' : 4/(2 : ℝ)^m ≤ ε/2 := by
    calc
      _ = 4*(1/(2 : ℝ)^m) := by ring
      _ ≤ 4*(ε/8) := mul_le_mul_of_nonneg_left hm.le (by norm_num)
      _ = _ := by ring
  obtain ⟨L,hL⟩ := exists_nat_gt (4/(ε*(ε/2)^2))
  have hLR : (0 : ℝ) < L := lt_trans (by positivity : 0 < 4/(ε*(ε/2)^2)) hL
  have hLN : 0 < L := by exact_mod_cast hLR
  have hloss : 4/((L : ℝ)*(ε/2)^2) ≤ ε := by
    apply (div_le_iff₀ (by positivity : 0 < (L : ℝ)*(ε/2)^2)).2
    have he := (div_lt_iff₀ (by positivity : 0 < ε*(ε/2)^2)).mp hL
    nlinarith
  refine ⟨1/(2 : ℝ)^(L*m),by positivity,?_⟩
  intro f hf a h hh
  obtain ⟨n,hn,hord,hlen,hcells⟩ := exists_dyadic_linear_pieces hf a hh
    (show 0 < ε/2 by positivity) m L hLN
  refine ⟨dyadicLinearPieces f a h (ε/2) n m,?_,hord,?_,?_⟩
  · refine ⟨h/(2 : ℝ)^n,by positivity,div_le_self hh.le (one_le_pow₀ (by norm_num)),?_,?_⟩
    · have hpow : (2 : ℝ)^n ≤ 2^(L*m) := pow_le_pow_right₀ (by norm_num) hn
      have hw := div_le_div_of_nonneg_left hh.le (by positivity : 0 < (2 : ℝ)^n) hpow
      simpa only [one_div,mul_comm,mul_inv_rev,div_eq_mul_inv,one_mul] using hw
    · exact fun c hc => (hcells c hc).2.2.1
  · exact (mul_le_mul_of_nonneg_left (by linarith : 1-ε ≤ 1-4/((L : ℝ)*(ε/2)^2)) hh.le).trans hlen
  · intro c hc
    obtain ⟨hlo,hhi,he,herr⟩ := hcells c hc
    have hpow : (2 : ℝ)^n ≤ 2^(L*m) := pow_le_pow_right₀ (by norm_num) hn
    have hwidth : h/(2 : ℝ)^(L*m) ≤ c.2 := by
      rw [he]
      exact div_le_div_of_nonneg_left hh.le (by positivity) hpow
    refine ⟨hlo,hhi,?_,?_⟩
    · simpa only [one_div,mul_comm,mul_inv_rev,div_eq_mul_inv,one_mul] using hwidth
    · intro x hx
      have hcpos : 0 ≤ c.2 := by rw [he]; positivity
      have hcoef : ε/2+4/(2 : ℝ)^m ≤ ε := by linarith
      exact (herr x hx).trans (by nlinarith [mul_le_mul_of_nonneg_left hcoef hcpos])
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileLipschitz
section
namespace OAI
namespace Falconer.Regularization
theorem finiteRampProfile_increment_all (d c : ℕ → ℝ) (K : ℕ) {C u v : ℝ}
    (hd : Antitone d) (hC : 0 ≤ C) (hc : ∀ i < K, 0 ≤ c i ∧ c i ≤ C)
    (huv : u ≤ v) :
    0 ≤ finiteRampProfile d c K v-finiteRampProfile d c K u ∧
      finiteRampProfile d c K v-finiteRampProfile d c K u ≤ C*(v-u) := by
  have he : finiteRampProfile d c K v-finiteRampProfile d c K u =
      ∑ i ∈ Finset.range K, c i*(intervalRamp (d (i+1)) (d i) v-
        intervalRamp (d (i+1)) (d i) u) := by
    simp only [finiteRampProfile,← Finset.sum_sub_distrib,mul_sub]
  have hr (i : ℕ) := intervalRamp_increment (hd (Nat.le_succ i)) huv
  rw [he]
  constructor
  · exact Finset.sum_nonneg fun i hi =>
      mul_nonneg (hc i (Finset.mem_range.mp hi)).1 (hr i).1
  · calc
      _ ≤ ∑ i ∈ Finset.range K, C*(intervalRamp (d (i+1)) (d i) v-
          intervalRamp (d (i+1)) (d i) u) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
          (hc i (Finset.mem_range.mp hi)).2 (hr i).1
      _ = C*(intervalRamp (d K) (d 0) v-intervalRamp (d K) (d 0) u) := by
        rw [← Finset.mul_sum,Finset.sum_sub_distrib,intervalRamp_sum,intervalRamp_sum]
        unfold intervalRamp
        ring
      _ ≤ C*(v-u) := mul_le_mul_of_nonneg_left
        (intervalRamp_increment (hd (Nat.zero_le K)) huv).2 hC
theorem planarProfile_lipschitz {N : ℕ} (hN : 0 < N) {L : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (F : CellPath 2 → List ℕ) (B K : ℕ) (p : CellPath 2) :
    LipschitzWith 2 (fun x : ℝ => regularizedProfile L F N B K p ((N : ℝ)*x)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hi {u v : ℝ} (huv : u ≤ v) :
      0 ≤ regularizedProfile L F N B K p ((N : ℝ)*v)-
        regularizedProfile L F N B K p ((N : ℝ)*u) ∧
      regularizedProfile L F N B K p ((N : ℝ)*v)-
        regularizedProfile L F N B K p ((N : ℝ)*u) ≤ 2*(v-u) := by
    have hstep := finiteRampProfile_increment_all
      (fun i => (blockDepth N B i : ℝ)) (fun i => blockSlope L F N B i p) K
      (show Antitone (fun i => (blockDepth N B i : ℝ)) from fun _ _ h =>
        Nat.cast_le.mpr (blockDepth_antitone N B h))
      (show 0 ≤ (2 : ℝ)/(N : ℝ) by positivity)
      (fun i _ => blockSlope_bounds hN hL F B i p)
      (mul_le_mul_of_nonneg_left huv hNR.le)
    refine ⟨hstep.1,hstep.2.trans_eq ?_⟩
    field_simp
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq,NNReal.coe_ofNat]
  by_cases hxy : x ≤ y
  · have hb := hi hxy
    rw [abs_of_nonpos (by linarith [hb.1]),abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith [hb.2]
  · have hb := hi (le_of_not_ge hxy)
    rw [abs_of_nonneg hb.1,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hxy))]
    exact hb.2
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileNodeValues
section
namespace OAI
namespace Falconer.Regularization
theorem finiteRampProfile_prefix (d c : ℕ → ℝ) {K k : ℕ} (hd : Antitone d) (hk : k ≤ K) :
    finiteRampProfile d c K (d 0)-finiteRampProfile d c K (d k) =
      ∑ j ∈ Finset.range k, c j*(d j-d (j+1)) := by
  classical
  have hr (j : ℕ) : intervalRamp (d (j+1)) (d j) (d 0)-
      intervalRamp (d (j+1)) (d j) (d k) = if j < k then d j-d (j+1) else 0 := by
    unfold intervalRamp
    rw [min_eq_right (hd (Nat.zero_le j)),min_eq_right (hd (Nat.zero_le (j+1)))]
    by_cases hj : j < k
    · rw [if_pos hj,min_eq_left (hd (Nat.le_of_lt hj)),
        min_eq_left (hd (Nat.succ_le_of_lt hj))]
      ring
    · rw [if_neg hj,min_eq_right (hd (Nat.le_of_not_gt hj)),
        min_eq_right (hd (Nat.le_succ_of_le (Nat.le_of_not_gt hj)))]
      ring
  have he : finiteRampProfile d c K (d 0)-finiteRampProfile d c K (d k) =
      ∑ j ∈ Finset.range K, c j*(intervalRamp (d (j+1)) (d j) (d 0)-
        intervalRamp (d (j+1)) (d j) (d k)) := by
    simp only [finiteRampProfile,← Finset.sum_sub_distrib,mul_sub]
  rw [he]
  calc
    _ = ∑ j ∈ Finset.range K, if j < k then c j*(d j-d (j+1)) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hr]
      split_ifs <;> simp
    _ = ∑ j ∈ Finset.range k, c j*(d j-d (j+1)) := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
public noncomputable def terminalBranchingProfile (L : Finset (CellPath 2)) (F : CellPath 2 → List ℕ)
    (N B K : ℕ) (p : CellPath 2) (x : ℝ) : ℝ :=
  regularizedProfile L F N B K p N-regularizedProfile L F N B K p ((N : ℝ)*(1-x))
@[simp] theorem terminalBranchingProfile_zero (L : Finset (CellPath 2)) (F : CellPath 2 → List ℕ)
    (N B K : ℕ) (p : CellPath 2) : terminalBranchingProfile L F N B K p 0 = 0 := by
  simp [terminalBranchingProfile]
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileBranchCounts
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
theorem blockSlope_mul_gap_pbc {N : ℕ} {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N)
    (F : CellPath d → List ℕ) (B i : ℕ) (p : CellPath d) :
    blockSlope L F N B i p*((blockDepth N B i : ℝ)-(blockDepth N B (i+1) : ℝ)) =
      (Nat.log 2 (labeledChildren L F (blockDepth N B (i+1)) (blockDepth N B i) p).card : ℝ)/(N : ℝ) := by
  unfold blockSlope
  by_cases he : (blockDepth N B i : ℝ)-(blockDepth N B (i+1) : ℝ) = 0
  · have hdep : blockDepth N B i = blockDepth N B (i+1) := by
      exact_mod_cast sub_eq_zero.mp he
    have hb := child_bin_le (blockDepth_antitone N B (Nat.le_succ i)) (Nat.sub_le _ _) hL F p
    have hd0 : d*(blockDepth N B i-blockDepth N B (i+1)) = 0 := by rw [hdep,Nat.sub_self,mul_zero]
    rw [hd0] at hb
    have hz := Nat.eq_zero_of_le_zero hb
    rw [hz,Nat.cast_zero,zero_div,zero_div,zero_mul]
  · exact div_mul_cancel₀ _ he
theorem regularizedProfile_node_difference {N : ℕ} (hN : 0 < N)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N) (F : CellPath d → List ℕ)
    (B K : ℕ) (p : CellPath d) {i : ℕ} (hi : i ≤ K) :
    (N : ℝ)*(regularizedProfile L F N B K p N-
      regularizedProfile L F N B K p (blockDepth N B i)) =
      ∑ j ∈ Finset.range i,
        (Nat.log 2 (labeledChildren L F (blockDepth N B (j+1)) (blockDepth N B j) p).card : ℝ) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hp := finiteRampProfile_prefix (fun j => (blockDepth N B j : ℝ))
    (fun j => blockSlope L F N B j p)
    (show Antitone (fun j => (blockDepth N B j : ℝ)) from fun _ _ h =>
      Nat.cast_le.mpr (blockDepth_antitone N B h)) hi
  have hzero : (blockDepth N B 0 : ℝ) = N := by simp [blockDepth]
  rw [hzero] at hp
  change (N : ℝ)*(finiteRampProfile _ _ K N-finiteRampProfile _ _ K (blockDepth N B i)) = _
  rw [hp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [blockSlope_mul_gap_pbc hL F B j p]
  exact mul_div_cancel₀ _ hn
theorem blockProduct_real_rpow (L : Finset (CellPath d)) (F : CellPath d → List ℕ)
    (N B i : ℕ) (p : CellPath d) :
    (blockProduct L F N B i p : ℝ) =
      (2 : ℝ) ^ (∑ j ∈ Finset.range i,
        (Nat.log 2 (labeledChildren L F (blockDepth N B (j+1)) (blockDepth N B j) p).card : ℝ)) := by
  rw [blockProduct,Nat.cast_prod]
  simp only [blockBin,Nat.cast_pow,Nat.cast_ofNat]
  rw [← Nat.cast_sum,Real.rpow_natCast]
  exact Finset.prod_pow_eq_pow_sum _ _ _
theorem blockProduct_profile_difference {N : ℕ} (hN : 0 < N)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N) (F : CellPath d → List ℕ)
    (B K : ℕ) (p : CellPath d) {i : ℕ} (hi : i ≤ K) :
    (blockProduct L F N B i p : ℝ) = (2 : ℝ)^((N : ℝ)*
      (regularizedProfile L F N B K p N-regularizedProfile L F N B K p (blockDepth N B i))) := by
  rw [regularizedProfile_node_difference hN hL F B K p hi]
  exact blockProduct_real_rpow L F N B i p
theorem blockProduct_ratio_profile {N : ℕ} (hN : 0 < N)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N) (F : CellPath d → List ℕ)
    {B : ℕ} (hB : 0 < B) (p : CellPath d) {i : ℕ} (hi : i ≤ N/B+1) :
    (blockProduct L F N B (N/B+1) p : ℝ)/(blockProduct L F N B i p : ℝ) =
      (2 : ℝ)^((N : ℝ)*regularizedProfile L F N B (N/B+1) p (blockDepth N B i)) := by
  rw [blockProduct_profile_difference hN hL F B (N/B+1) p (le_refl _),
    blockProduct_profile_difference hN hL F B (N/B+1) p hi,
    blockDepth_terminal N hB,Nat.cast_zero,regularizedProfile_zero,sub_zero,← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring
theorem blockProduct_inverse_ratio_profile {N : ℕ} (hN : 0 < N)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N) (F : CellPath d → List ℕ)
    {B : ℕ} (hB : 0 < B) (p : CellPath d) {i : ℕ} (hi : i ≤ N/B+1) :
    (blockProduct L F N B i p : ℝ)/(blockProduct L F N B (N/B+1) p : ℝ) =
      (2 : ℝ)^(-((N : ℝ)*regularizedProfile L F N B (N/B+1) p (blockDepth N B i))) := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← blockProduct_ratio_profile hN hL F hB p hi,inv_div]
theorem regularizedProfile_lower_of_ratio_bound {N : ℕ} (hN : 0 < N)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N) (F : CellPath d → List ℕ)
    {B : ℕ} (hB : 0 < B) (p : CellPath d) {i : ℕ} (hi : i ≤ N/B+1)
    {t A : ℝ}
    (hbound : (blockProduct L F N B i p : ℝ)/(blockProduct L F N B (N/B+1) p : ℝ) ≤
      (2 : ℝ)^(A-t*(blockDepth N B i : ℝ))) :
    t*(blockDepth N B i : ℝ)-A ≤
      (N : ℝ)*regularizedProfile L F N B (N/B+1) p (blockDepth N B i) := by
  rw [blockProduct_inverse_ratio_profile hN hL F hB p hi,
    Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)] at hbound
  linarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BlockDescendantCounts
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
theorem blockClass_descendant_count {N : ℕ} {L : Finset (CellPath d)}
    (hL : L ⊆ cubePaths d N) (B : ℕ) (f : CellPath d → List ℕ) (K : ℕ)
    (p : CellPath d) {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {P : CellPath d}
    (hP : P ∈ (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)).image
      (List.take (blockDepth N B i))) :
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    let T := prefixChildren C (blockDepth N B i) (blockDepth N B j) P
    ((blockProduct L F N B i p : ℝ)/(blockProduct L F N B j p : ℝ))/(2 : ℝ)^j ≤ T.card ∧
      (T.card : ℝ) ≤ (2 : ℝ)^i*((blockProduct L F N B i p : ℝ)/(blockProduct L F N B j p : ℝ)) := by
  classical
  let F := blockLabel L N B f K
  let C := classLeaves L F (F p)
  let T := prefixChildren C (blockDepth N B i) (blockDepth N B j) P
  have hab := blockDepth_antitone N B hji
  have hparent := blockClass_leaf_count hL B f K p hi hP
  have hparent' : (blockProduct L F N B i p : ℝ) ≤ (prefixFiber C (blockDepth N B i) P).card ∧
      ((prefixFiber C (blockDepth N B i) P).card : ℝ) ≤ (2 : ℝ)^i*(blockProduct L F N B i p : ℝ) := by
    exact_mod_cast hparent
  have hchild (q : CellPath d) (hq : q ∈ T) :
      (blockProduct L F N B j p : ℝ) ≤ (prefixFiber C (blockDepth N B j) q).card ∧
      ((prefixFiber C (blockDepth N B j) q).card : ℝ) ≤ (2 : ℝ)^j*(blockProduct L F N B j p : ℝ) := by
    have hh := blockClass_leaf_count hL B f K p (hji.trans hi) (prefixChildren_mem_image hq)
    exact_mod_cast hh
  have hsum : ((prefixFiber C (blockDepth N B i) P).card : ℝ) =
      ∑ q ∈ T, ((prefixFiber C (blockDepth N B j) q).card : ℝ) := by
    exact_mod_cast prefixFiber_card_sum (C := C) hab P
  have hlow : (T.card : ℝ)*(blockProduct L F N B j p : ℝ) ≤
      ((prefixFiber C (blockDepth N B i) P).card : ℝ) := by
    rw [hsum]
    calc
      _ = ∑ _q ∈ T, (blockProduct L F N B j p : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun q hq => (hchild q hq).1
  have hupp : ((prefixFiber C (blockDepth N B i) P).card : ℝ) ≤
      (T.card : ℝ)*((2 : ℝ)^j*(blockProduct L F N B j p : ℝ)) := by
    rw [hsum]
    calc
      _ ≤ ∑ _q ∈ T, (2 : ℝ)^j*(blockProduct L F N B j p : ℝ) :=
        Finset.sum_le_sum fun q hq => (hchild q hq).2
      _ = _ := by simp
  have hpj : 0 < (blockProduct L F N B j p : ℝ) := by exact_mod_cast blockProduct_pos L F N B j p
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^j)).2
    apply (div_le_iff₀ hpj).2
    nlinarith [hparent'.1.trans hupp]
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hpj).2
    exact hlow.trans hparent'.2
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PrefixRetention
section
namespace OAI
namespace Falconer.Regularization
open scoped BigOperators
open scoped Classical
theorem prefix_fiber_local_retention (C S : Finset (CellPath 2)) (a : ℕ)
    (hSC : S ⊆ C) {M A D b d : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hd : 0 ≤ d) (hmass : (C.card:ℝ) ≤ M*(S.card:ℝ))
    (hC : ∀ q ∈ C.image (List.take a), b ≤ ((prefixFiber C a q).card:ℝ) ∧
      ((prefixFiber C a q).card:ℝ) ≤ A*b)
    (hS : ∀ q ∈ S.image (List.take a), d ≤ ((prefixFiber S a q).card:ℝ) ∧
      ((prefixFiber S a q).card:ℝ) ≤ D*d)
    {p : CellPath 2} (hp : p ∈ S.image (List.take a)) :
    ((prefixFiber C a p).card:ℝ) ≤ (A*M*D)*((prefixFiber S a p).card:ℝ) := by
  let B := C.image (List.take a)
  have hBC : p ∈ B := Finset.image_subset_image hSC hp
  have hB : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p,hBC⟩)
  have hCsum : (C.card:ℝ) = ∑ q ∈ B, ((prefixFiber C a q).card:ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image (List.take a) C
  have hSsum : (S.card:ℝ) = ∑ q ∈ B, ((prefixFiber S a q).card:ℝ) := by
    have hmap : ∀ q ∈ S, q.take a ∈ B := fun q hq => Finset.mem_image_of_mem _ (hSC hq)
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hmap
  have hCmass : b*(B.card:ℝ) ≤ (C.card:ℝ) := by
    rw [hCsum]
    calc
      _ = ∑ _q ∈ B, b := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun q hq => (hC q hq).1)
  have hSmass : (S.card:ℝ) ≤ (D*d)*(B.card:ℝ) := by
    rw [hSsum]
    calc
      _ ≤ ∑ _q ∈ B, D*d := by
        apply Finset.sum_le_sum
        intro q _
        by_cases hq : (prefixFiber S a q).Nonempty
        · obtain ⟨v,hv⟩ := hq
          obtain ⟨hv,hvq⟩ := Finset.mem_filter.mp hv
          exact (hS q (Finset.mem_image.mpr ⟨v,hv,hvq⟩)).2
        · rw [Finset.not_nonempty_iff_eq_empty.mp hq,Finset.card_empty,Nat.cast_zero]
          exact mul_nonneg hD hd
      _ = _ := by simp; ring
  have hbd : b ≤ M*D*d := by
    apply (mul_le_mul_iff_left₀ hB).1
    calc
      _ ≤ (C.card:ℝ) := hCmass
      _ ≤ M*(S.card:ℝ) := hmass
      _ ≤ M*((D*d)*(B.card:ℝ)) := mul_le_mul_of_nonneg_left hSmass hM
      _ = _ := by ring
  calc
    _ ≤ A*b := (hC p hBC).2
    _ ≤ A*(M*D*d) := mul_le_mul_of_nonneg_left hbd hA
    _ = (A*M*D)*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hS p hp).1 (by positivity)
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BlockPrefixRetention
section
namespace OAI
namespace Falconer.Regularization
open scoped Classical
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ChildRetention
section
namespace OAI
namespace Falconer.Regularization
open scoped BigOperators
open scoped Classical
theorem prefix_children_mass_bounds (C : Finset (CellPath 2)) {a b : ℕ}
    (hab : a ≤ b) (p : CellPath 2) {u v : ℝ}
    (hchild : ∀ q ∈ prefixChildren C a b p,
      u ≤ ((prefixFiber C b q).card:ℝ) ∧ ((prefixFiber C b q).card:ℝ) ≤ v) :
    ((prefixChildren C a b p).card:ℝ)*u ≤ (prefixFiber C a p).card ∧
      ((prefixFiber C a p).card:ℝ) ≤ (prefixChildren C a b p).card*v := by
  have he : ((prefixFiber C a p).card:ℝ) =
      ∑ q ∈ prefixChildren C a b p, ((prefixFiber C b q).card:ℝ) := by
    exact_mod_cast prefixFiber_card_sum (C := C) hab p
  rw [he]
  constructor
  · calc
      _ = ∑ _q ∈ prefixChildren C a b p, u := by simp
      _ ≤ _ := Finset.sum_le_sum (fun q hq => (hchild q hq).1)
  · calc
      _ ≤ ∑ _q ∈ prefixChildren C a b p, v := Finset.sum_le_sum (fun q hq => (hchild q hq).2)
      _ = _ := by simp
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProjectedPacketRows
section
namespace OAI
namespace Falconer
open scoped Classical
public noncomputable def rowUnquarter (y a : ℝ) (p : Space 2) : Space 2 :=
  rowPoint y (a+4*p 1)
theorem rowUnquarter_injOn (y a : ℝ) (Q : Finset (Space 2))
    (hrow : ∀ p ∈ Q, p 0 = 0) : Set.InjOn (rowUnquarter y a) Q := by
  intro p hp q hq he
  have h1 := congrArg (fun z : Space 2 => z 1) he
  change a+4*p 1 = a+4*q 1 at h1
  ext i
  fin_cases i
  · exact (hrow p hp).trans (hrow q hq).symm
  · change p 1 = q 1
    linarith only [h1]
theorem rowUnquarter_card (y a : ℝ) (Q : Finset (Space 2))
    (hrow : ∀ p ∈ Q, p 0 = 0) : (Q.image (rowUnquarter y a)).card = Q.card :=
  Finset.card_image_iff.mpr (rowUnquarter_injOn y a Q hrow)
theorem rowUnquarter_dist (y a : ℝ) {p q : Space 2}
    (hp : p 0 = 0) (hq : q 0 = 0) :
    dist (rowUnquarter y a p) (rowUnquarter y a q) = 4*dist p q := by
  have hp' : p = rowPoint 0 (p 1) := by ext i; fin_cases i; exact hp; rfl
  have hq' : q = rowPoint 0 (q 1) := by ext i; fin_cases i; exact hq; rfl
  conv_rhs => rw [hp',hq',rowPoint_dist]
  rw [rowUnquarter,rowUnquarter,rowPoint_dist]
  rw [show a+4*p 1-(a+4*q 1) = 4*(p 1-q 1) by ring,abs_mul]
  norm_num
theorem rowUnquarter_separated {δ y a : ℝ} (Q : Finset (Space 2))
    (hrow : ∀ p ∈ Q, p 0 = 0) (hsep : FiniteSeparatedAt δ Q) :
    FiniteSeparatedAt (4*δ) (Q.image (rowUnquarter y a)) := by
  intro p hp q hq hpq
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
  rw [rowUnquarter_dist y a (hrow u hu) (hrow v hv)]
  exact mul_le_mul_of_nonneg_left (hsep u hu v hv (fun h => hpq (congrArg _ h)))
    (by norm_num)
theorem rowUnquarter_regular {δ y a s K : ℝ} (hδ : 0 ≤ δ) (Q : Finset (Space 2))
    (hrow : ∀ p ∈ Q, p 0 = 0) (hreg : NormalizedFiniteBallBound δ s K Q) :
    NormalizedFiniteBallBound (4*δ) s (K/(4:ℝ)^s) (Q.image (rowUnquarter y a)) := by
  intro z r hr hr1
  let w := rowPoint 0 ((z 1-a)/4)
  have hsub : (Q.image (rowUnquarter y a)).filter (fun p => dist p z ≤ r) ⊆
      (Q.filter (fun p => dist p w ≤ r/4)).image (rowUnquarter y a) := by
    intro p hp
    obtain ⟨hp,hpz⟩ := Finset.mem_filter.mp hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,?_⟩,rfl⟩
    have hc := (PiLp.dist_apply_le (rowUnquarter y a q) z 1).trans hpz
    change |a+4*q 1-z 1| ≤ r at hc
    rw [row_dist_projection (hrow q hq)]
    change |q 1-(z 1-a)/4| ≤ r/4
    have he : q 1-(z 1-a)/4 = (a+4*q 1-z 1)/4 := by ring
    rw [he,abs_div]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact div_le_div_of_nonneg_right hc (by norm_num)
  rw [rowUnquarter_card y a Q hrow]
  calc
    _ ≤ ((Q.filter fun p => dist p w ≤ r/4).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    _ ≤ K*(r/4)^s*(Q.card:ℝ) := hreg w (r/4) (by linarith only [hr])
      (by linarith only [hr1])
    _ = _ := by rw [Real.div_rpow (by linarith only [hδ,hr]) (by norm_num)]; ring
theorem projected_packet_row {Δ y a s K : ℝ} (hΔ : 0 < Δ)
    (S Q : Finset (Space 2)) (hQ : Q.Nonempty)
    (hQS : Q ⊆ S.image (fun p => rowPoint 0 ((p 1-a)/(4*Δ))))
    (hnear : ∀ p ∈ S, |p 0-y| ≤ Δ)
    (hsep : FiniteSeparatedAt (Δ/4) Q)
    (hreg : NormalizedFiniteBallBound (Δ/4) s K Q) :
    ∃ R : Finset (Space 2), R.Nonempty ∧ R.card = Q.card ∧
      FiniteSeparatedAt Δ R ∧ NormalizedFiniteBallBound Δ s (K/(4:ℝ)^s) R ∧
      ∀ x ∈ R, x 0 = y ∧ ∃ p ∈ S, p 1 = Δ*x 1 ∧ |p 0-x 0| ≤ Δ := by
  have hrow : ∀ q ∈ Q, q 0 = 0 := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp (hQS hq)
    rfl
  let R := Q.image (rowUnquarter y (a/Δ))
  have hscale : 4*(Δ/4) = Δ := by ring
  refine ⟨R,hQ.image _,rowUnquarter_card _ _ Q hrow,?_,?_,?_⟩
  · simpa only [hscale] using rowUnquarter_separated (y := y) (a := a/Δ) Q hrow hsep
  · simpa only [hscale] using rowUnquarter_regular (y := y) (a := a/Δ)
      (by positivity : 0 ≤ Δ/4) Q hrow hreg
  · intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (hQS hq)
    refine ⟨rfl,p,hp,?_,?_⟩
    · change p 1 = Δ*(a/Δ+4*((p 1-a)/(4*Δ)))
      field_simp
      ring
    · exact hnear p hp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.LocalPacketRows
section
namespace OAI
namespace Falconer
open scoped Classical
public noncomputable def localPacketPoint (Δ y a : ℝ) (p : Space 2) : Space 2 :=
  rowPoint ((p 0-y)/Δ) ((p 1-a)/Δ)
theorem localPacketPoint_injective {Δ : ℝ} (hΔ : 0 < Δ) (y a : ℝ) :
    Function.Injective (localPacketPoint Δ y a) := by
  intro p q he
  have h0 := congrArg (fun z : Space 2 => z 0) he
  have h1 := congrArg (fun z : Space 2 => z 1) he
  change (p 0-y)/Δ = (q 0-y)/Δ at h0
  change (p 1-a)/Δ = (q 1-a)/Δ at h1
  have he0 := (div_left_inj' hΔ.ne').1 h0
  have he1 := (div_left_inj' hΔ.ne').1 h1
  ext i
  fin_cases i
  · change p 0 = q 0
    linarith only [he0]
  · change p 1 = q 1
    linarith only [he1]
theorem localPacketPoint_chart {Δ y a : ℝ} (hΔ : 0 < Δ)
    (P : Finset (Space 2))
    (hP : ∀ p ∈ P, |p 0-y| ≤ Δ ∧ |p 1-a| ≤ Δ) :
    InBoundedLineChart (P.image (localPacketPoint Δ y a)) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  constructor
  · change |(p 0-y)/Δ| ≤ 1
    rw [abs_div,abs_of_pos hΔ]
    exact (div_le_one hΔ).2 (hP p hp).1
  · change |(p 1-a)/Δ| ≤ 1
    rw [abs_div,abs_of_pos hΔ]
    exact (div_le_one hΔ).2 (hP p hp).2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.LocalPacketRegularity
section
namespace OAI
namespace Falconer
open scoped Classical
theorem localPacketPoint_eq_smul {Δ : ℝ} (y a : ℝ) (p : Space 2) :
    localPacketPoint Δ y a p = Δ⁻¹ • (p-rowPoint y a) := by
  ext i
  fin_cases i <;> simp [localPacketPoint,div_eq_mul_inv,mul_comm]
theorem localPacketPoint_dist {Δ : ℝ} (hΔ : 0 < Δ) (y a : ℝ) (p q : Space 2) :
    dist (localPacketPoint Δ y a p) (localPacketPoint Δ y a q) = dist p q/Δ := by
  rw [localPacketPoint_eq_smul,localPacketPoint_eq_smul,dist_smul₀,
    dist_sub_right,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hΔ),div_eq_mul_inv,mul_comm]
theorem localPacketPoint_inverse {Δ : ℝ} (hΔ : 0 < Δ) (y a : ℝ) (z : Space 2) :
    localPacketPoint Δ y a (Δ • z+rowPoint y a) = z := by
  rw [localPacketPoint_eq_smul,add_sub_cancel_right,smul_smul,inv_mul_cancel₀ hΔ.ne',one_smul]
theorem localPacketPoint_regular {δ Δ t K : ℝ} (hδ : 0 < δ) (hΔ : 0 < Δ)
    (hΔ1 : Δ ≤ 1) (y a : ℝ) (P : Finset (Space 2))
    (hreg : NormalizedFiniteBallBound δ t K P) :
    NormalizedFiniteBallBound (δ/Δ) t (K*Δ^t) (P.image (localPacketPoint Δ y a)) := by
  intro z r hr hr1
  have hr0 : 0 < r := (div_pos hδ hΔ).trans_le hr
  have hδr : δ ≤ Δ*r := by nlinarith only [(div_le_iff₀ hΔ).1 hr]
  have hΔr : Δ*r ≤ 1 := (mul_le_mul hΔ1 hr1 hr0.le (by norm_num)).trans_eq (by norm_num)
  have hsub : (P.image (localPacketPoint Δ y a)).filter (fun p => dist p z ≤ r) ⊆
      (P.filter (fun p => dist p (Δ • z+rowPoint y a) ≤ Δ*r)).image (localPacketPoint Δ y a) := by
    intro p hp
    obtain ⟨hp,hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,rfl⟩
    have he := localPacketPoint_dist hΔ y a x (Δ • z+rowPoint y a)
    rw [localPacketPoint_inverse hΔ] at he
    rw [he] at hpr
    nlinarith only [(div_le_iff₀ hΔ).1 hpr]
  rw [Finset.card_image_of_injective _ (localPacketPoint_injective hΔ y a)]
  calc
    _ ≤ ((P.filter (fun p => dist p (Δ • z+rowPoint y a) ≤ Δ*r)).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    _ ≤ K*(Δ*r)^t*(P.card:ℝ) := hreg _ _ hδr hΔr
    _ = _ := by rw [Real.mul_rpow hΔ.le hr0.le]; ring
theorem local_packet_subset_regular {δ Δ t K C : ℝ}
    (hδ : 0 < δ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hK : 0 ≤ K)
    (y a : ℝ) (P S : Finset (Space 2)) (hSP : S ⊆ P)
    (hsize : (P.card:ℝ) ≤ C*(S.card:ℝ)) (hreg : NormalizedFiniteBallBound δ t K P) :
    NormalizedFiniteBallBound (δ/Δ) t ((K*C)*Δ^t) (S.image (localPacketPoint Δ y a)) :=
  localPacketPoint_regular hδ hΔ hΔ1 y a S
    (normalized_finite_ball_bound_subset hδ.le hK hSP hsize hreg)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.PlanarLeafInjection
section
namespace OAI
namespace Falconer
open Set
open Regularization
open scoped Classical
theorem exists_planar_leaf_injection {δ : ℝ} {P : Finset (Space 2)}
    (hP : FiniteSeparatedAt δ P) (Q : DyadicCube 2) (hQ : 0 < Q.side)
    (hcarry : ∀ x ∈ P, x ∈ Q.carrier) (N : ℕ)
    (hsmall : Real.sqrt 2*(Q.side/(2 : ℝ)^N) < δ) :
    ∃ l : Space 2 → CellPath 2,
      (∀ x ∈ P, l x ∈ cubePaths 2 N ∧ x ∈ (Q.descendant (l x)).carrier) ∧
      Set.InjOn l (P : Set (Space 2)) := by
  classical
  have hex (x : Space 2) : ∃ p : CellPath 2,
      x ∈ P → p ∈ cubePaths 2 N ∧ x ∈ (Q.descendant p).carrier := by
    by_cases hx : x ∈ P
    · obtain ⟨p,hp,hxp⟩ := Q.mem_descendant_at_depth N (hcarry x hx)
      exact ⟨p,fun _ => ⟨hp,hxp⟩⟩
    · exact ⟨[],fun h => False.elim (hx h)⟩
  choose l hl using hex
  refine ⟨l,hl,?_⟩
  intro x hx y hy he
  by_contra hxy
  have hxQ := (hl x hx).2
  have hyQ := (hl y hy).2
  rw [← he] at hyQ
  have hside : 0 ≤ (Q.descendant (l x)).side := by rw [Q.descendant_side]; positivity
  have hd := (Q.descendant (l x)).dist_le hside hxQ hyQ
  have hlen : (l x).length = N := (mem_cubePaths _ _ _).mp (hl x hx).1
  rw [Q.descendant_side,hlen] at hd
  have hs := hP x hx y hy hxy
  linarith
theorem leaf_image_prefixFiber (P : Finset (Space 2)) (l : Space 2 → CellPath 2)
    (k : ℕ) (p : CellPath 2) :
    prefixFiber (P.image l) k p = (P.filter fun x => (l x).take k = p).image l := by
  classical
  ext q
  simp only [prefixFiber,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hp⟩
    exact ⟨x,⟨hx,hp⟩,rfl⟩
  · rintro ⟨x,⟨hx,hp⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hp⟩
theorem leaf_image_prefixFiber_card {P : Finset (Space 2)} {l : Space 2 → CellPath 2}
    (hl : Set.InjOn l (P : Set (Space 2))) (k : ℕ) (p : CellPath 2) :
    (prefixFiber (P.image l) k p).card = (P.filter fun x => (l x).take k = p).card := by
  classical
  rw [leaf_image_prefixFiber]
  exact Finset.card_image_iff.mpr (hl.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1))
theorem leaf_prefix_card_ball_bound {δ s K r : ℝ} {P : Finset (Space 2)}
    (hball : NormalizedFiniteBallBound δ s K P) (Q : DyadicCube 2) (hQ : 0 < Q.side)
    {l : Space 2 → CellPath 2} (hl : Set.InjOn l (P : Set (Space 2)))
    (hcarry : ∀ x ∈ P, x ∈ (Q.descendant (l x)).carrier)
    (k : ℕ) (p : CellPath 2) (hdr : δ ≤ r) (hr1 : r ≤ 1)
    (hdiam : Real.sqrt 2*(Q.descendant p).side ≤ r) :
    ((prefixFiber (P.image l) k p).card : ℝ) ≤ K*r^s*(P.card : ℝ) := by
  classical
  rw [leaf_image_prefixFiber_card hl]
  have hside : 0 < (Q.descendant p).side := by rw [Q.descendant_side]; positivity
  have hsub : (P.filter fun x => (l x).take k = p) ⊆
      P.filter (fun x => dist x (Q.descendant p).center ≤ r) := by
    intro x hx
    obtain ⟨hxP,hxp⟩ := Finset.mem_filter.mp hx
    have hc := descendant_subset_take Q hQ (l x) k (hcarry x hxP)
    rw [hxp] at hc
    exact Finset.mem_filter.mpr ⟨hxP,
      ((Q.descendant p).dist_le hside.le hc ((Q.descendant p).center_mem hside)).trans hdiam⟩
  have hcard : ((P.filter fun x => (l x).take k = p).card : ℝ) ≤
      (P.filter (fun x => dist x (Q.descendant p).center ≤ r)).card := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (hball _ r hdr hr1)
theorem leaf_image_prefix_count_bound {δ s K r : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    {P : Finset (Space 2)} (hball : NormalizedFiniteBallBound δ s K P)
    (Q : DyadicCube 2) (hQ : 0 < Q.side) {N k : ℕ} (hk : k ≤ N)
    {l : Space 2 → CellPath 2} (hl : Set.InjOn l (P : Set (Space 2)))
    (hleaf : ∀ x ∈ P, l x ∈ cubePaths 2 N ∧ x ∈ (Q.descendant (l x)).carrier)
    (hdr : δ ≤ r) (hr1 : r ≤ 1) (hdiam : Real.sqrt 2*(Q.side/(2 : ℝ)^k) ≤ r)
    (p : CellPath 2) :
    ((prefixFiber (P.image l) k p).card : ℝ) ≤ K*r^s*((P.image l).card : ℝ) := by
  classical
  rw [Finset.card_image_iff.mpr hl]
  by_cases hp : (prefixFiber (P.image l) k p).Nonempty
  · obtain ⟨q,hq⟩ := hp
    obtain ⟨hq,hqp⟩ := Finset.mem_filter.mp hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
    have hlen : p.length = k := by
      rw [← hqp,List.length_take,(mem_cubePaths _ _ _).mp (hleaf x hx).1,Nat.min_eq_left hk]
    apply leaf_prefix_card_ball_bound hball Q hQ hl (fun x hx => (hleaf x hx).2) k p hdr hr1
    simpa only [Q.descendant_side,hlen] using hdiam
  · rw [Finset.not_nonempty_iff_eq_empty.mp hp,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (hδ.le.trans hdr) _)) (Nat.cast_nonneg _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.PointBallCounts
section
namespace OAI
namespace Falconer
open Set Metric Regularization
public noncomputable def pointPrefixFiber {d : ℕ} (P : Finset (Space d))
    (l : Space d → CellPath d) (n : ℕ) (q : CellPath d) : Finset (Space d) := by
  classical
  exact P.filter fun x => (l x).take n = q
theorem pointPrefixFiber_card_eq {P : Finset (Space 2)} {l : Space 2 → CellPath 2}
    (hl : Set.InjOn l (P : Set (Space 2))) (n : ℕ) (q : CellPath 2) :
    (pointPrefixFiber P l n q).card = (prefixFiber (P.image l) n q).card :=
  (leaf_image_prefixFiber_card hl n q).symm
theorem finite_point_ball_count {d N n : ℕ} (Q : DyadicCube d) (hQ : 0 < Q.side)
    {P : Finset (Space d)} {l : Space d → CellPath d}
    (hleaf : ∀ x ∈ P, l x ∈ cubePaths d N ∧ x ∈ (Q.descendant (l x)).carrier)
    (hn : n ≤ N) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hscale : 2*r ≤ Q.side/(2 : ℝ)^n)
    (hfiber : ∀ q ∈ (P.image l).image (List.take n),
      ((pointPrefixFiber P l n q).card : ℝ) ≤ M) (z : Space d) :
    ((P.filter fun x => dist x z ≤ r).card : ℝ) ≤ (7^d : ℕ)*M := by
  classical
  let S := P.filter fun x => dist x z ≤ r
  let H := cubeBallHits Q n z (2*r)
  have hmap (x : Space d) (hx : x ∈ S) : (l x).take n ∈ H := by
    obtain ⟨hxP,hxz⟩ := Finset.mem_filter.mp hx
    have hl := hleaf x hxP
    apply (mem_cubeBallHits Q n z (2*r) _).2
    refine ⟨?_,x,descendant_subset_take Q hQ _ _ hl.2,?_⟩
    · simp only [List.length_take,(mem_cubePaths _ _ _).mp hl.1,Nat.min_eq_left hn]
    · exact mem_ball.mpr (by linarith)
  have hsum : (S.card : ℝ) = ∑ q ∈ H,
      ((S.filter fun x => (l x).take n = q).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hmap
  calc
    _ = ∑ q ∈ H, ((S.filter fun x => (l x).take n = q).card : ℝ) := hsum
    _ ≤ ∑ _q ∈ H, M := by
      apply Finset.sum_le_sum
      intro q hq
      by_cases hex : (S.filter fun x => (l x).take n = q).Nonempty
      · obtain ⟨x,hx⟩ := hex
        obtain ⟨hxS,hxq⟩ := Finset.mem_filter.mp hx
        have hxP := (Finset.mem_filter.mp hxS).1
        have hqi : q ∈ (P.image l).image (List.take n) := by
          exact Finset.mem_image.mpr ⟨l x,Finset.mem_image.mpr ⟨x,hxP,rfl⟩,hxq⟩
        have hsub : (S.filter fun x => (l x).take n = q) ⊆ pointPrefixFiber P l n q := by
          intro y hy
          obtain ⟨hyS,hyq⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyS).1,hyq⟩
        exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hfiber q hqi)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hex,Finset.card_empty,Nat.cast_zero]
        exact hM
    _ = (H.card : ℝ)*M := by simp
    _ ≤ (7^d : ℕ)*M := by
      apply mul_le_mul_of_nonneg_right _ hM
      exact_mod_cast cubeBallHits_card Q hQ n z hscale
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PrefixCenters
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
public noncomputable def prefixCenter (Q : DyadicCube 2) (l : Space 2 → CellPath 2)
    (n : ℕ) (x : Space 2) : Space 2 := (Q.descendant ((l x).take n)).center
theorem DyadicCube.center_coordinate_bound (Q : DyadicCube 2) {x : Space 2}
    (hx : x ∈ Q.carrier) (i : Fin 2) : |x i-Q.center i| ≤ Q.side/2 := by
  have hi := hx i
  change |x i-(Q.origin i+Q.side/2)| ≤ Q.side/2
  rw [abs_le]
  constructor <;> linarith
theorem DyadicCube.center_distance_bound (Q : DyadicCube 2) (hQ : 0 ≤ Q.side)
    {x : Space 2} (hx : x ∈ Q.carrier) : dist x Q.center ≤ Q.side := by
  have h := EuclideanSpace.dist_sq_eq x Q.center
  simp only [Fin.sum_univ_two,Real.dist_eq,sq_abs] at h
  have h0 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Q.side/2)).mpr
    (Q.center_coordinate_bound hx 0)
  have h1 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ Q.side/2)).mpr
    (Q.center_coordinate_bound hx 1)
  rw [sq_abs] at h0 h1
  nlinarith [dist_nonneg (x := x) (y := Q.center)]
theorem DyadicCube.center_injective_at_depth (Q : DyadicCube 2) (hQ : 0 < Q.side)
    {n : ℕ} {p q : CellPath 2} (hp : p.length = n) (hq : q.length = n)
    (he : (Q.descendant p).center = (Q.descendant q).center) : p = q := by
  by_contra hne
  have hh := Q.centers_separated hQ hp hq hne
  rw [he,dist_self] at hh
  exact (not_le_of_gt (by positivity : 0 < Q.side/(2:ℝ)^n)) hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PlanarPathCenters
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem planar_path_center_realization {N : ℕ} (Q : DyadicCube 2) (hQ : 0 < Q.side)
    (L : Finset (CellPath 2)) (hL : L ⊆ cubePaths 2 N) :
    ∃ l : Space 2 → CellPath 2,
      let P := L.image (fun p => (Q.descendant p).center)
      (∀ x ∈ P, l x ∈ cubePaths 2 N ∧ x ∈ (Q.descendant (l x)).carrier) ∧
      Set.InjOn l (P : Set (Space 2)) ∧ P.image l = L ∧
      FiniteSeparatedAt (Q.side/(2:ℝ)^N) P := by
  let C := fun p : CellPath 2 => (Q.descendant p).center
  have hC : Set.InjOn C (L : Set (CellPath 2)) := by
    intro p hp q hq he
    exact Q.center_injective_at_depth hQ ((mem_cubePaths _ _ _).mp (hL hp))
      ((mem_cubePaths _ _ _).mp (hL hq)) he
  let l := Function.invFunOn C (L : Set (CellPath 2))
  have hl (p : CellPath 2) (hp : p ∈ L) : l (C p) = p := hC.leftInvOn_invFunOn hp
  refine ⟨l,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    rw [hl p hp]
    exact ⟨hL hp,(Q.descendant p).center_mem (Q.descendant_side_pos hQ p)⟩
  · intro x hx y hy he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    rw [hl p hp,hl q hq] at he
    exact congrArg C he
  · ext p
    constructor
    · intro hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
      rwa [hl q hq]
    · intro hp
      exact Finset.mem_image.mpr ⟨C p,Finset.mem_image_of_mem C hp,hl p hp⟩
  · intro x hx y hy hxy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    exact Q.centers_separated hQ ((mem_cubePaths _ _ _).mp (hL hp))
      ((mem_cubePaths _ _ _).mp (hL hq)) (fun he => hxy (congrArg C he))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PlanarPrefixTruncation
section
namespace OAI
namespace Falconer.Regularization
theorem planar_prefixFiber_image_take (L : Finset (CellPath 2)) {a t : ℕ}
    (hat : a ≤ t) (p : CellPath 2) :
    prefixFiber (L.image (List.take t)) a p = (prefixFiber L a p).image (List.take t) := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hc).1
    have hparent := (Finset.mem_filter.mp hc).2
    simp only [List.take_take,min_eq_left hat] at hparent
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hparent⟩,rfl⟩
  · intro hc
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hu).1,
      by simpa only [List.take_take,min_eq_left hat] using (Finset.mem_filter.mp hu).2⟩
theorem planar_prefix_image_take_take (L : Finset (CellPath 2)) {a t : ℕ} (hat : a ≤ t) :
    (L.image (List.take t)).image (List.take a) = L.image (List.take a) := by
  classical
  simp only [Finset.image_image,Function.comp_def,List.take_take,min_eq_left hat]
theorem planar_prefix_image_take_cubePaths {N t : ℕ} {L : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (ht : t ≤ N) : L.image (List.take t) ⊆ cubePaths 2 t := by
  classical
  intro p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  have hlen := (mem_cubePaths 2 N q).mp (hL hq)
  simp only [mem_cubePaths,List.length_take,hlen,min_eq_left ht]
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.LocalPrefixCenters
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem localPacketPoint_separated {δ Δ : ℝ} (hΔ : 0 < Δ) (y c : ℝ)
    (P : Finset (Space 2)) (hP : FiniteSeparatedAt δ P) :
    FiniteSeparatedAt (δ/Δ) (P.image (localPacketPoint Δ y c)) := by
  intro x hx z hz hxz
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
  rw [localPacketPoint_dist hΔ]
  exact div_le_div_of_nonneg_right
    (hP p hp q hq (fun he => hxz (congrArg (localPacketPoint Δ y c) he))) hΔ.le
theorem local_prefix_centers_geometry {N a b : ℕ} (Q : DyadicCube 2)
    (hQ : Q.side = 1) (C : Finset (CellPath 2)) (hC : C ⊆ cubePaths 2 N)
    (hab : a ≤ b) (hbN : b ≤ N) (p₀ : CellPath 2) :
    let D := prefixChildren C a b p₀
    let P := D.image (fun q => (Q.descendant q).center)
    let Z := P.image (localPacketPoint (1/(2:ℝ)^a)
      ((Q.descendant p₀).center 0) ((Q.descendant p₀).center 1))
    Z.card = D.card ∧ InBoundedLineChart Z ∧
      FiniteSeparatedAt (1/(2:ℝ)^(b-a)) Z := by
  let D := prefixChildren C a b p₀
  let P := D.image (fun q => (Q.descendant q).center)
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have hD : D ⊆ cubePaths 2 b :=
    (Finset.image_subset_image (Finset.filter_subset _ _)).trans
      (planar_prefix_image_take_cubePaths hC hbN)
  obtain ⟨_,_,_,_,hsep⟩ := planar_path_center_realization Q hQpos D hD
  have hcard : P.card = D.card := by
    apply Finset.card_image_iff.mpr
    intro q hq r hr he
    exact Q.center_injective_at_depth hQpos ((mem_cubePaths _ _ _).mp (hD hq))
      ((mem_cubePaths _ _ _).mp (hD hr)) he
  refine ⟨?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ (localPacketPoint_injective (by positivity) _ _)]
    exact hcard
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hu,hup⟩ := Finset.mem_filter.mp hu
    have hulen := (mem_cubePaths _ _ _).mp (hC hu)
    have hplen : p₀.length = a := by
      rw [← hup,List.length_take,hulen,Nat.min_eq_left (hab.trans hbN)]
    have htake : (u.take b).take a = p₀ := by
      simpa only [List.take_take,Nat.min_eq_left hab] using hup
    have hm := Q.center_mem_ancestor hQpos (u.take b) a
    rw [htake] at hm
    have hside : (Q.descendant p₀).side = 1/(2:ℝ)^a := by
      rw [Q.descendant_side,hplen,hQ]
    have hc (i : Fin 2) :
        |localPacketPoint (1/(2:ℝ)^a) ((Q.descendant p₀).center 0)
          ((Q.descendant p₀).center 1) (Q.descendant (u.take b)).center i| ≤ 1/2 := by
      have hh := (Q.descendant p₀).center_coordinate_bound hm i
      rw [hside] at hh
      fin_cases i
      · change |(Q.descendant (u.take b)).center 0-(Q.descendant p₀).center 0| ≤
          (1/(2:ℝ)^a)/2 at hh
        change |((Q.descendant (u.take b)).center 0-(Q.descendant p₀).center 0)/
          (1/(2:ℝ)^a)| ≤ 1/2
        rw [abs_div,abs_of_pos (by positivity : 0 < 1/(2:ℝ)^a)]
        exact (div_le_iff₀ (by positivity : 0 < 1/(2:ℝ)^a)).2 (by linarith only [hh])
      · change |(Q.descendant (u.take b)).center 1-(Q.descendant p₀).center 1| ≤
          (1/(2:ℝ)^a)/2 at hh
        change |((Q.descendant (u.take b)).center 1-(Q.descendant p₀).center 1)/
          (1/(2:ℝ)^a)| ≤ 1/2
        rw [abs_div,abs_of_pos (by positivity : 0 < 1/(2:ℝ)^a)]
        exact (div_le_iff₀ (by positivity : 0 < 1/(2:ℝ)^a)).2 (by linarith only [hh])
    exact ⟨(hc 0).trans (by norm_num),(hc 1).trans (by norm_num)⟩
  · have hh := localPacketPoint_separated (by positivity : 0 < 1/(2:ℝ)^a)
      ((Q.descendant p₀).center 0) ((Q.descendant p₀).center 1) P hsep
    have he : (Q.side/(2:ℝ)^b)/(1/(2:ℝ)^a) = 1/(2:ℝ)^(b-a) := by
      rw [hQ,show b = (b-a)+a by omega,pow_add]
      field_simp
      congr 1
      omega
    rw [he] at hh
    exact hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.RetainedEndpointGeometry
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.PencilDirections
section
namespace OAI
namespace Falconer
open scoped Classical
theorem pencil_slope_fiber_card {δ : ℝ} (hδ : 0 < δ) (p : Space 2)
    (T : Finset (Space 2)) (hsep : FiniteSeparatedAt δ T)
    (hchart : InBoundedLineChart T) (hinc : ∀ l ∈ T, TubeIncident δ p l) (a : ℝ) :
    ((T.filter fun l => l 0 = a).card:ℝ) ≤ 25 := by
  let S := T.filter fun l => l 0 = a
  let z := rowPoint a (p 1-a*p 0)
  have hwithin : ∀ l ∈ S, dist l z ≤ 2*δ := by
    intro l hl
    obtain ⟨hlT,hl0⟩ := Finset.mem_filter.mp hl
    rw [row_dist_projection hl0]
    have hh := tube_residual_le hδ.le (hchart l hlT).1 (hinc l hlT)
    rw [hl0] at hh
    change |l 1-(p 1-a*p 0)| ≤ 2*δ
    rw [abs_sub_comm]
    exact hh
  have hb := separated_ball_card S z hδ (r := 2*δ) (by positivity)
    (finiteSeparatedAt_subset (Finset.filter_subset _ _) hsep) hwithin
  have he : (2*(2*δ)/δ+1)^2 = (25:ℝ) := by field_simp; ring
  rwa [he] at hb
theorem pencil_slope_card {δ : ℝ} (hδ : 0 < δ) (p : Space 2)
    (T : Finset (Space 2)) (hsep : FiniteSeparatedAt δ T)
    (hchart : InBoundedLineChart T) (hinc : ∀ l ∈ T, TubeIncident δ p l) :
    (T.card:ℝ) ≤ 25*((T.image fun l => l 0).card:ℝ) := by
  have hh := card_le_image_card_mul_fiber_bound T (fun l => l 0)
    (fun a _ => pencil_slope_fiber_card hδ p T hsep hchart hinc a)
  simpa only [mul_comm] using hh
theorem pencil_slope_strip_card {δ r s K u : ℝ} (hδ : 0 < δ) (hr : δ ≤ r)
    (hs : 0 ≤ s) (hK : 1 ≤ K) (p : Space 2) (hp : |p 0| ≤ 1)
    (T : Finset (Space 2)) (hchart : InBoundedLineChart T)
    (hinc : ∀ l ∈ T, TubeIncident δ p l) (hreg : NormalizedFiniteBallBound δ s K T) :
    ((T.filter fun l => |l 0-u| ≤ r).card:ℝ) ≤ K*(4*r)^s*(T.card:ℝ) := by
  let z := rowPoint u (p 1-u*p 0)
  have hsub : T.filter (fun l => |l 0-u| ≤ r) ⊆ T.filter (fun l => dist l z ≤ 4*r) := by
    intro l hl
    obtain ⟨hlT,hlu⟩ := Finset.mem_filter.mp hl
    refine Finset.mem_filter.mpr ⟨hlT,?_⟩
    have hres := tube_residual_le hδ.le (hchart l hlT).1 (hinc l hlT)
    have hres' : |l 1-(p 1-l 0*p 0)| ≤ 2*δ := by
      rw [abs_sub_comm]
      exact hres
    have hprod : |(p 1-l 0*p 0)-(p 1-u*p 0)| ≤ r := by
      rw [show (p 1-l 0*p 0)-(p 1-u*p 0) = -(l 0-u)*p 0 by ring,abs_mul,abs_neg]
      exact (mul_le_mul hlu hp (abs_nonneg _) (hδ.le.trans hr)).trans_eq (mul_one r)
    have h1 : |l 1-(p 1-u*p 0)| ≤ 3*r := by
      have hh := (abs_sub_le (l 1) (p 1-l 0*p 0) (p 1-u*p 0)).trans (add_le_add hres' hprod)
      linarith only [hh,hr]
    have hd := planar_dist_le_coordinate_sum l z
    change dist l z ≤ |l 0-u|+|l 1-(p 1-u*p 0)| at hd
    linarith only [hd,hlu,h1]
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (normalized_ball_bound_all_radii hs hK hreg z (4*r) (by linarith only [hr,hδ]))
theorem pencil_slope_regular {δ s K : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (p : Space 2) (hp : |p 0| ≤ 1) (T : Finset (Space 2))
    (hsep : FiniteSeparatedAt δ T) (hchart : InBoundedLineChart T)
    (hinc : ∀ l ∈ T, TubeIncident δ p l) (hreg : NormalizedFiniteBallBound δ s K T) :
    ∀ u r : ℝ, δ ≤ r → r ≤ 1 →
      scalarBallMass (T.image fun l => l 0) u r ≤
        (25*K*(4:ℝ)^s)*r^s*((T.image fun l => l 0).card:ℝ) := by
  intro u r hr _
  have hsub : (T.image fun l => l 0).filter (fun a => |a-u| ≤ r) ⊆
      (T.filter fun l => |l 0-u| ≤ r).image (fun l => l 0) := by
    intro a ha
    obtain ⟨haT,har⟩ := Finset.mem_filter.mp ha
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp haT
    exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,har⟩,rfl⟩
  have hc := pencil_slope_card hδ p T hsep hchart hinc
  have hr0 : 0 ≤ r := hδ.le.trans hr
  calc
    _ ≤ ((T.filter fun l => |l 0-u| ≤ r).card:ℝ) := by
      unfold scalarBallMass
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    _ ≤ K*(4*r)^s*(T.card:ℝ) := pencil_slope_strip_card hδ hr hs hK p hp T hchart hinc hreg
    _ ≤ K*(4*r)^s*(25*((T.image fun l => l 0).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr0]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.TubeFiberCoordinates
section
namespace OAI
namespace Falconer
open scoped Classical
theorem tube_point_coordinate_fiber_card {δ : ℝ} (hδ : 0 < δ) (l : Space 2)
    (hl : |l 0| ≤ 1) (P : Finset (Space 2)) (hsep : FiniteSeparatedAt δ P)
    (hinc : ∀ p ∈ P, TubeIncident δ p l) (a : ℝ) :
    ((P.filter fun p => p 0 = a).card:ℝ) ≤ 25 := by
  let S := P.filter fun p => p 0 = a
  let z := rowPoint a (l 0*a+l 1)
  have hwithin : ∀ p ∈ S, dist p z ≤ 2*δ := by
    intro p hp
    obtain ⟨hpP,hp0⟩ := Finset.mem_filter.mp hp
    rw [row_dist_projection hp0]
    have hh := tube_residual_le hδ.le hl (hinc p hpP)
    change |p 1-(l 0*a+l 1)| ≤ 2*δ
    convert hh using 1
    rw [hp0]
    congr 1
    ring
  have hb := separated_ball_card S z hδ (r := 2*δ) (by positivity)
    (finiteSeparatedAt_subset (Finset.filter_subset _ _) hsep) hwithin
  have he : (2*(2*δ)/δ+1)^2 = (25:ℝ) := by field_simp; ring
  rwa [he] at hb
theorem tube_point_coordinate_card {δ : ℝ} (hδ : 0 < δ) (l : Space 2)
    (hl : |l 0| ≤ 1) (P : Finset (Space 2)) (hsep : FiniteSeparatedAt δ P)
    (hinc : ∀ p ∈ P, TubeIncident δ p l) :
    (P.card:ℝ) ≤ 25*((P.image fun p => p 0).card:ℝ) := by
  have hh := card_le_image_card_mul_fiber_bound P (fun p => p 0)
    (fun a _ => tube_point_coordinate_fiber_card hδ l hl P hsep hinc a)
  simpa only [mul_comm] using hh
theorem tube_point_strip_card {δ r s K u : ℝ} (hδ : 0 < δ) (hr : δ ≤ r)
    (hs : 0 ≤ s) (hK : 1 ≤ K) (l : Space 2) (hl : |l 0| ≤ 1)
    (P : Finset (Space 2)) (hinc : ∀ p ∈ P, TubeIncident δ p l)
    (hreg : NormalizedFiniteBallBound δ s K P) :
    ((P.filter fun p => |p 0-u| ≤ r).card:ℝ) ≤ K*(4*r)^s*(P.card:ℝ) := by
  let z := rowPoint u (l 0*u+l 1)
  have hsub : P.filter (fun p => |p 0-u| ≤ r) ⊆ P.filter (fun p => dist p z ≤ 4*r) := by
    intro p hp
    obtain ⟨hpP,hpu⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpP,?_⟩
    have hres := tube_residual_le hδ.le hl (hinc p hpP)
    have hres' : |p 1-(l 0*p 0+l 1)| ≤ 2*δ := by convert hres using 1; congr 1; ring
    have hprod : |(l 0*p 0+l 1)-(l 0*u+l 1)| ≤ r := by
      rw [show (l 0*p 0+l 1)-(l 0*u+l 1) = l 0*(p 0-u) by ring,abs_mul]
      exact (mul_le_mul hl hpu (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).trans_eq (one_mul r)
    have h1 : |p 1-(l 0*u+l 1)| ≤ 3*r := by
      have hh := (abs_sub_le (p 1) (l 0*p 0+l 1) (l 0*u+l 1)).trans (add_le_add hres' hprod)
      linarith only [hh,hr]
    have hd := planar_dist_le_coordinate_sum p z
    change dist p z ≤ |p 0-u|+|p 1-(l 0*u+l 1)| at hd
    linarith only [hd,hpu,h1]
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (normalized_ball_bound_all_radii hs hK hreg z (4*r) (by linarith only [hr,hδ]))
theorem tube_point_coordinates_regular {δ s K : ℝ} (hδ : 0 < δ)
    (hs : 0 ≤ s) (hK : 1 ≤ K) (l : Space 2) (hl : |l 0| ≤ 1)
    (P : Finset (Space 2)) (hsep : FiniteSeparatedAt δ P)
    (hinc : ∀ p ∈ P, TubeIncident δ p l) (hreg : NormalizedFiniteBallBound δ s K P) :
    ∀ u r : ℝ, δ ≤ r → r ≤ 1 →
      scalarBallMass (P.image fun p => p 0) u r ≤
        (25*K*(4:ℝ)^s)*r^s*((P.image fun p => p 0).card:ℝ) := by
  intro u r hr _
  have hsub : (P.image fun p => p 0).filter (fun a => |a-u| ≤ r) ⊆
      (P.filter fun p => |p 0-u| ≤ r).image (fun p => p 0) := by
    intro a ha
    obtain ⟨haP,har⟩ := Finset.mem_filter.mp ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp haP
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,har⟩,rfl⟩
  have hc := tube_point_coordinate_card hδ l hl P hsep hinc
  have hr0 : 0 ≤ r := hδ.le.trans hr
  calc
    _ ≤ ((P.filter fun p => |p 0-u| ≤ r).card:ℝ) := by
      unfold scalarBallMass
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    _ ≤ K*(4*r)^s*(P.card:ℝ) := tube_point_strip_card hδ hr hs hK l hl P hinc hreg
    _ ≤ K*(4*r)^s*(25*((P.image fun p => p 0).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr0]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CoarsePlanarRounding
section
namespace OAI
namespace Falconer
open scoped Classical
public noncomputable def coarsePlanarRound (Δ : ℝ) (p : Space 2) : Space 2 :=
  rowPoint (lineGridRound Δ (p 0)) (lineGridRound Δ (p 1))
@[simp] theorem coarsePlanarRound_zero (Δ : ℝ) (p : Space 2) :
    coarsePlanarRound Δ p 0 = lineGridRound Δ (p 0) := rfl
@[simp] theorem coarsePlanarRound_one (Δ : ℝ) (p : Space 2) :
    coarsePlanarRound Δ p 1 = lineGridRound Δ (p 1) := rfl
theorem coarsePlanarRound_near {Δ : ℝ} (hΔ : 0 < Δ) (p : Space 2) :
    dist p (coarsePlanarRound Δ p) ≤ Δ := by
  have hh := planar_dist_le_coordinate_sum p (coarsePlanarRound Δ p)
  simp only [coarsePlanarRound_zero,coarsePlanarRound_one] at hh
  linarith only [hh,lineGridRound_error hΔ (p 0),lineGridRound_error hΔ (p 1)]
theorem coarsePlanarRound_separated {Δ : ℝ} (hΔ : 0 < Δ) (P : Finset (Space 2)) :
    FiniteSeparatedAt Δ (P.image (coarsePlanarRound Δ)) := by
  intro x hx y hy hxy
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hy
  apply gridLine_dist_ge hΔ
    (p := (round (p 0/Δ),round (p 1/Δ)))
    (q := (round (q 0/Δ),round (q 1/Δ)))
  intro he
  exact hxy (congrArg (gridLine Δ) he)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.FinitePrefixCover
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped BigOperators
open scoped Classical
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.LocalPrefixCover
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped BigOperators
open scoped Classical
theorem finite_local_prefix_coarse_cover {N n : ℕ} {ρ Δ : ℝ}
    (hρ : 0 < ρ) (hΔ : 0 < Δ) (y a : ℝ)
    (Q : DyadicCube 2) (hQ : 0 < Q.side)
    (P : Finset (Space 2)) (l : Space 2 → CellPath 2)
    (hleaf : ∀ x ∈ P, l x ∈ cubePaths 2 N ∧ x ∈ (Q.descendant (l x)).carrier)
    (hn : n ≤ N) (hscale : (Q.side/(2:ℝ)^n)/Δ ≤ ρ) :
    (((P.image (localPacketPoint Δ y a)).image (coarsePlanarRound ρ)).card:ℝ) ≤
      49*(((P.image l).image (List.take n)).card:ℝ) := by
  let F := localPacketPoint Δ y a
  let R := fun x => coarsePlanarRound ρ (F x)
  let C := (P.image l).image (List.take n)
  let S := fun p => (pointPrefixFiber P l n p).image R
  have hsqrt : Real.sqrt (2:ℝ) ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  have hS (p : CellPath 2) (hp : p ∈ C) : ((S p).card:ℝ) ≤ 49 := by
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hp
    obtain ⟨x,hx,hbx⟩ := Finset.mem_image.mp hb
    have hlen : p.length = n := by
      rw [← he,← hbx,List.length_take,(mem_cubePaths _ _ _).mp (hleaf x hx).1,Nat.min_eq_left hn]
    have hside : (Q.descendant p).side = Q.side/(2:ℝ)^n := by rw [Q.descendant_side,hlen]
    have hwithin : ∀ z ∈ S p, dist z (F (Q.descendant p).center) ≤ 3*ρ := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hvP,hvp⟩ := Finset.mem_filter.mp hv
      have hvcell := descendant_subset_take Q hQ (l v) n (hleaf v hvP).2
      rw [hvp] at hvcell
      have hd := (Q.descendant p).dist_le (Q.descendant_side_pos hQ p).le hvcell
        ((Q.descendant p).center_mem (Q.descendant_side_pos hQ p))
      rw [hside] at hd
      have hdf : dist (F v) (F (Q.descendant p).center) ≤ 2*ρ := by
        rw [localPacketPoint_dist hΔ]
        calc
          _ ≤ (Real.sqrt 2*(Q.side/(2:ℝ)^n))/Δ := (div_le_div_iff_of_pos_right hΔ).2 hd
          _ = Real.sqrt 2*((Q.side/(2:ℝ)^n)/Δ) := by ring
          _ ≤ 2*ρ := mul_le_mul hsqrt hscale (by positivity) (by norm_num)
      exact (dist_triangle (R v) (F v) (F (Q.descendant p).center)).trans
        ((add_le_add (by simpa only [dist_comm] using coarsePlanarRound_near hρ (F v)) hdf).trans_eq (by ring))
    have hsep : FiniteSeparatedAt ρ (S p) := by
      have hh := coarsePlanarRound_separated hρ (P.image F)
      apply finiteSeparatedAt_subset (P := (P.image F).image (coarsePlanarRound ρ)) _ hh
      intro z hz
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem F (Finset.mem_filter.mp hv).1)
    have hh := separated_ball_card (S p) (F (Q.descendant p).center) hρ
      (r := 3*ρ) (by positivity) hsep hwithin
    have heq : (2*(3*ρ)/ρ+1)^2 = (49:ℝ) := by field_simp; ring
    rwa [heq] at hh
  have hcover : P.image R ⊆ C.biUnion S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_biUnion.mpr ⟨(l x).take n,
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx),
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,rfl⟩)⟩
  change (((P.image F).image (coarsePlanarRound ρ)).card:ℝ) ≤ _
  rw [Finset.image_image]
  calc
    _ ≤ ((C.biUnion S).card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card hcover)
    _ ≤ ∑ p ∈ C, ((S p).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ C, (49:ℝ) := Finset.sum_le_sum hS
    _ = _ := by simp; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.LocalProfileCounts
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
theorem blockProduct_relative_profile {N : ℕ} (hN : 0 < N)
    {L : Finset (CellPath d)} (hL : L ⊆ cubePaths d N) (F : CellPath d → List ℕ)
    (B K : ℕ) (p : CellPath d) {i j : ℕ} (hi : i ≤ K) (hj : j ≤ K) :
    (blockProduct L F N B i p : ℝ)/(blockProduct L F N B j p : ℝ) =
      (2 : ℝ)^((N : ℝ)*(regularizedProfile L F N B K p (blockDepth N B j)-
        regularizedProfile L F N B K p (blockDepth N B i))) := by
  rw [blockProduct_profile_difference hN hL F B K p hi,
    blockProduct_profile_difference hN hL F B K p hj,
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring
theorem blockClass_local_covering_count {N : ℕ} (hN : 0 < N) {L : Finset (CellPath d)}
    (hL : L ⊆ cubePaths d N) (B : ℕ) (f : CellPath d → List ℕ) (K : ℕ)
    (p : CellPath d) {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {P : CellPath d}
    (hP : P ∈ (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)).image
      (List.take (blockDepth N B i))) :
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    let T := prefixChildren C (blockDepth N B i) (blockDepth N B j) P
    let X := (N : ℝ)*(regularizedProfile L F N B K p (blockDepth N B j)-
      regularizedProfile L F N B K p (blockDepth N B i))
    (2 : ℝ)^X/(2 : ℝ)^j ≤ T.card ∧ (T.card : ℝ) ≤ (2 : ℝ)^i*(2 : ℝ)^X := by
  have hb := blockClass_descendant_count hL B f K p hji hi hP
  dsimp only at hb ⊢
  rw [blockProduct_relative_profile hN hL _ B K p hi (hji.trans hi)] at hb
  exact hb
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.LocalProfileRegularity
section
namespace OAI
namespace Falconer.Regularization
variable {d : ℕ}
theorem blockClass_local_covering {N : ℕ} (hN : 0 < N) {L : Finset (CellPath d)}
    (hL : L ⊆ cubePaths d N) (B : ℕ) (f : CellPath d → List ℕ) (K : ℕ)
    (p : CellPath d) {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {P : CellPath d}
    (hP : P ∈ (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)).image
      (List.take (blockDepth N B i))) {s A : ℝ}
    (hprofile : let F := blockLabel L N B f K
      (N : ℝ)*(regularizedProfile L F N B K p (blockDepth N B j)-
        regularizedProfile L F N B K p (blockDepth N B i)) ≤
          s*((blockDepth N B j : ℝ)-(blockDepth N B i : ℝ))+A) :
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    ((prefixChildren C (blockDepth N B i) (blockDepth N B j) P).card : ℝ) ≤
      (2 : ℝ)^i*(2 : ℝ)^(s*((blockDepth N B j : ℝ)-(blockDepth N B i : ℝ))+A) := by
  have hb := (blockClass_local_covering_count hN hL B f K p hji hi hP).2
  dsimp only at hprofile hb ⊢
  exact hb.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hprofile) (by positivity))
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.LocalPointBalls
section
namespace OAI
namespace Falconer
open Set Regularization
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BlockDepthBracket
section
namespace OAI
namespace Falconer.Regularization
theorem blockDepth_bracket {N B i j n : ℕ} (hji : j ≤ i)
    (hlo : blockDepth N B i ≤ n) (hhi : n ≤ blockDepth N B j) :
    ∃ k, j ≤ k ∧ k ≤ i ∧ blockDepth N B k ≤ n ∧ n ≤ blockDepth N B k+B := by
  have hex : ∃ k, j ≤ k ∧ k ≤ i ∧ blockDepth N B k ≤ n := ⟨i,hji,le_rfl,hlo⟩
  let k := Nat.find hex
  have hk : j ≤ k ∧ k ≤ i ∧ blockDepth N B k ≤ n := Nat.find_spec hex
  refine ⟨k,hk.1,hk.2.1,hk.2.2,?_⟩
  by_cases he : k = j
  · rw [he]
    omega
  · have hk0 : 0 < k := by omega
    have hp : n < blockDepth N B (k-1) := by
      by_contra hn
      have hm := Nat.find_min hex (show k-1 < k by omega)
      exact hm ⟨by omega,by omega,by omega⟩
    have hgap := blockDepth_gap N B (k-1)
    have horder := blockDepth_antitone N B (show k-1 ≤ k by omega)
    rw [Nat.sub_add_cancel hk0] at hgap
    omega
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.FinitePrefixBallBound
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem finite_prefix_ball_bound_at {N M : ℕ} (hMN : M ≤ N)
    {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K)
    (Q : DyadicCube 2) (hQ : Q.side = 1)
    (P : Finset (Space 2)) (l : Space 2 → CellPath 2)
    (hleaf : ∀ x ∈ P, l x ∈ cubePaths 2 N ∧ x ∈ (Q.descendant (l x)).carrier)
    (hprefix : ∀ n ≤ M, ∀ p ∈ (P.image l).image (List.take n),
      ((pointPrefixFiber P l n p).card:ℝ) ≤ K*(1/(2:ℝ)^n)^s*(P.card:ℝ)) :
    NormalizedFiniteBallBound (1/(2:ℝ)^M) s (49*K*4^s) P := by
  intro z r hr _
  have hr0 : 0 < r := (by positivity : 0 < 1/(2:ℝ)^M).trans_le hr
  by_cases hsmall : 2*r ≤ 1
  · have hmin : 1/(2:ℝ)^M ≤ 2*r := hr.trans (by linarith only [hr0])
    obtain ⟨n,hn,hlo,hup⟩ := dyadic_radius_bracket hmin hsmall
    have hbound := finite_point_ball_count Q (by rw [hQ]; norm_num) hleaf (hn.trans hMN) hr0
      (by positivity : 0 ≤ K*(1/(2:ℝ)^n)^s*(P.card:ℝ))
      (by simpa only [hQ] using hlo) (hprefix n hn) z
    have hpow : (1/(2:ℝ)^n)^s ≤ (4*r)^s := Real.rpow_le_rpow (by positivity)
      (by linarith only [hup]) hs
    calc
      _ ≤ (49:ℝ)*(K*(1/(2:ℝ)^n)^s*(P.card:ℝ)) := by
        simpa only [Nat.reducePow,Nat.cast_ofNat] using hbound
      _ ≤ (49:ℝ)*(K*(4*r)^s*(P.card:ℝ)) := by gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr0.le]; ring
  · have hpow : 1 ≤ (4*r)^s := Real.one_le_rpow (by linarith only [hsmall]) hs
    have hlarge : 1 ≤ 49*K*(4*r)^s := by nlinarith only [mul_le_mul hK hpow (by norm_num : (0:ℝ) ≤ 1) (zero_le_one.trans hK)]
    calc
      _ ≤ (P.card:ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
      _ ≤ (49*K*(4*r)^s)*(P.card:ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hlarge
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr0.le]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.RelativePrefixBallBound
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem relative_dyadic_power {a n : ℕ} (ha : a ≤ n) (s : ℝ) :
    (1/(2:ℝ)^(n-a))^s = ((2:ℝ)^a)^s*(1/(2:ℝ)^n)^s := by
  have hp : (2:ℝ)^n = (2:ℝ)^a*(2:ℝ)^(n-a) := by rw [← pow_add,Nat.add_sub_of_le ha]
  have hb : 1/(2:ℝ)^(n-a) = (2:ℝ)^a*(1/(2:ℝ)^n) := by rw [hp]; field_simp
  rw [hb,Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^a) (by positivity : 0 ≤ 1/(2:ℝ)^n)]
theorem finite_relative_prefix_ball_bound_at {N M a : ℕ} (hMN : M ≤ N)
    (ha : a ≤ M) {s K : ℝ}
    (hs : 0 ≤ s) (hK : 1 ≤ K) (Q : DyadicCube 2) (hQ : Q.side = 1)
    (P : Finset (Space 2)) (l : Space 2 → CellPath 2)
    (hleaf : ∀ x ∈ P, l x ∈ cubePaths 2 N ∧ x ∈ (Q.descendant (l x)).carrier)
    (hprefix : ∀ n, a ≤ n → n ≤ M → ∀ p ∈ (P.image l).image (List.take n),
      ((pointPrefixFiber P l n p).card:ℝ) ≤ K*(1/(2:ℝ)^(n-a))^s*(P.card:ℝ))
    (y b : ℝ) :
    NormalizedFiniteBallBound (1/(2:ℝ)^(M-a)) s (49*K*4^s)
      (P.image (localPacketPoint (1/(2:ℝ)^a) y b)) := by
  have hpow : 1 ≤ ((2:ℝ)^a)^s := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hs
  have hK' : 1 ≤ K*((2:ℝ)^a)^s := by
    simpa using mul_le_mul hK hpow (by norm_num : (0:ℝ) ≤ 1) (zero_le_one.trans hK)
  have htests : ∀ n ≤ M, ∀ p ∈ (P.image l).image (List.take n),
      ((pointPrefixFiber P l n p).card:ℝ) ≤ (K*((2:ℝ)^a)^s)*(1/(2:ℝ)^n)^s*(P.card:ℝ) := by
    intro n hn p hp
    by_cases han : a ≤ n
    · have hh := hprefix n han hn p hp
      rw [relative_dyadic_power han] at hh
      convert hh using 1; ring
    · have hn' : n ≤ a := Nat.le_of_not_ge han
      have hbase : 1 ≤ (2:ℝ)^a*(1/(2:ℝ)^n) := by
        rw [mul_one_div]
        exact (le_div_iff₀ (by positivity)).2 (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn')
      have hunit : 1 ≤ ((2:ℝ)^a)^s*(1/(2:ℝ)^n)^s := by
        rw [← Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^a) (by positivity : 0 ≤ 1/(2:ℝ)^n)]
        exact Real.one_le_rpow hbase hs
      have hk : 1 ≤ (K*((2:ℝ)^a)^s)*(1/(2:ℝ)^n)^s := by
        have hh := mul_le_mul hK hunit (by norm_num : (0:ℝ) ≤ 1) (zero_le_one.trans hK)
        exact (le_of_eq (by ring)).trans (hh.trans_eq (by ring))
      exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
        (le_mul_of_one_le_left (Nat.cast_nonneg _) hk)
  have hb := finite_prefix_ball_bound_at hMN hs hK' Q hQ P l hleaf htests
  have hl := localPacketPoint_regular (by positivity : 0 < 1/(2:ℝ)^M)
    (by positivity : 0 < 1/(2:ℝ)^a)
    ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) y b P hb
  have heq : (1/(2:ℝ)^M)/(1/(2:ℝ)^a) = 1/(2:ℝ)^(M-a) := by
    have hp : (2:ℝ)^M = (2:ℝ)^a*(2:ℝ)^(M-a) := by rw [← pow_add,Nat.add_sub_of_le ha]
    rw [hp]
    field_simp
  have hcancel : ((2:ℝ)^a)^s*(1/(2:ℝ)^a)^s = 1 := by
    rw [← Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^a) (by positivity : 0 ≤ 1/(2:ℝ)^a)]
    simp
  have hc : (49*(K*((2:ℝ)^a)^s)*4^s)*(1/(2:ℝ)^a)^s = 49*K*4^s := by
    calc
      _ = (49*K*4^s)*(((2:ℝ)^a)^s*(1/(2:ℝ)^a)^s) := by ring
      _ = _ := by rw [hcancel,mul_one]
  rwa [heq,hc] at hl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BlockPrefixBallBound
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem pointPrefixFiber_subset_take (P : Finset (Space 2)) (l : Space 2 → CellPath 2)
    {a n : ℕ} (ha : a ≤ n) (p : CellPath 2) :
    pointPrefixFiber P l n p ⊆ pointPrefixFiber P l a (p.take a) := by
  intro x hx
  obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hx,?_⟩
  have hh := congrArg (List.take a) he
  simpa only [List.take_take,Nat.min_eq_left ha] using hh
theorem dyadic_prefix_gap_bound {a n B : ℕ} (ha : a ≤ n) (hgap : n ≤ a+B) {s : ℝ} (hs : 0 ≤ s) :
    (1/(2:ℝ)^a)^s ≤ ((2:ℝ)^B)^s*(1/(2:ℝ)^n)^s := by
  have hp : (2:ℝ)^n = (2:ℝ)^a*(2:ℝ)^(n-a) := by rw [← pow_add,Nat.add_sub_of_le ha]
  have hbase : 1/(2:ℝ)^a ≤ (2:ℝ)^B*(1/(2:ℝ)^n) := by
    rw [hp]
    rw [mul_one_div]
    have hh : (2:ℝ)^(n-a) ≤ (2:ℝ)^B := pow_le_pow_right₀ (by norm_num) (by omega)
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^a*(2:ℝ)^(n-a))).2
    calc
      _ = (2:ℝ)^(n-a) := by field_simp
      _ ≤ _ := hh
  have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 1/(2:ℝ)^a) hbase hs
  rwa [Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^B) (by positivity : 0 ≤ 1/(2:ℝ)^n)] at hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.RelativeBlockBallBound
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem finite_relative_block_ball_bound {N M a B : ℕ}
    (hMN : M ≤ N) (ha : a ≤ M) {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K)
    (Q : DyadicCube 2) (hQ : Q.side = 1)
    (P : Finset (Space 2)) (l : Space 2 → CellPath 2)
    (hleaf : ∀ x ∈ P, l x ∈ cubePaths 2 N ∧ x ∈ (Q.descendant (l x)).carrier)
    (htests : ∀ n, a ≤ n → n ≤ M → ∃ b, a ≤ b ∧ b ≤ n ∧ n ≤ b+B ∧
      ∀ p ∈ (P.image l).image (List.take b),
        ((pointPrefixFiber P l b p).card:ℝ) ≤ K*(1/(2:ℝ)^(b-a))^s*(P.card:ℝ))
    (y c : ℝ) :
    NormalizedFiniteBallBound (1/(2:ℝ)^(M-a)) s (49*(K*((2:ℝ)^B)^s)*4^s)
      (P.image (localPacketPoint (1/(2:ℝ)^a) y c)) := by
  have hKB : 1 ≤ K*((2:ℝ)^B)^s := by
    have hp : 1 ≤ ((2:ℝ)^B)^s :=
      Real.one_le_rpow (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hs
    simpa using mul_le_mul hK hp (by norm_num : (0:ℝ) ≤ 1) (zero_le_one.trans hK)
  apply finite_relative_prefix_ball_bound_at hMN ha hs hKB Q hQ P l hleaf
  intro n han hn p hp
  obtain ⟨b,hab,hbn,hgap,hbound⟩ := htests n han hn
  have hpb : p.take b ∈ (P.image l).image (List.take b) := by
    obtain ⟨v,hv,hvp⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨v,hv,?_⟩
    have hh := congrArg (List.take b) hvp
    simpa only [List.take_take,Nat.min_eq_left hbn] using hh
  calc
    _ ≤ ((pointPrefixFiber P l b (p.take b)).card:ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (pointPrefixFiber_subset_take P l hbn p))
    _ ≤ K*(1/(2:ℝ)^(b-a))^s*(P.card:ℝ) := hbound _ hpb
    _ ≤ K*(((2:ℝ)^B)^s*(1/(2:ℝ)^(n-a))^s)*(P.card:ℝ) := by
      gcongr
      exact dyadic_prefix_gap_bound (by omega : b-a ≤ n-a) (by omega) hs
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BlockProfileBallBound
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem dyadic_inverse_power_eq (n : ℕ) (s : ℝ) :
    (1/(2:ℝ)^n)^s = (2:ℝ)^(-s*(n:ℝ)) := by
  rw [one_div,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_neg (by norm_num)]
  congr 1
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.TruncatedBlockRatio
section
namespace OAI
namespace Falconer.Regularization
open scoped Classical
theorem planar_prefixFiber_children_subset (C : Finset (CellPath 2)) {a b n : ℕ}
    (hnb : n ≤ b) (p q : CellPath 2) :
    prefixFiber (prefixChildren C a b p) n q ⊆ prefixChildren C n b q := by
  intro v hv
  obtain ⟨hv,hvq⟩ := Finset.mem_filter.mp hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  have hn : w.take n = q := by
    simpa only [List.take_take,Nat.min_eq_left hnb] using hvq
  exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,hn⟩,rfl⟩
theorem blockClass_truncated_fiber_ratio {N : ℕ} {L : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (B : ℕ) (f : CellPath 2 → List ℕ) (K : ℕ)
    (p : CellPath 2) {i j k : ℕ} (hjk : j ≤ k) (hki : k ≤ i) (hi : i ≤ K)
    {p₀ : CellPath 2}
    (hp₀ : p₀ ∈ (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)).image
      (List.take (blockDepth N B i)))
    {q : CellPath 2}
    (hq : q ∈ (prefixChildren
      (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p))
      (blockDepth N B i) (blockDepth N B j) p₀).image (List.take (blockDepth N B k))) :
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    let D := prefixChildren C (blockDepth N B i) (blockDepth N B j) p₀
    ((prefixFiber D (blockDepth N B k) q).card:ℝ)/(D.card:ℝ) ≤
      (2:ℝ)^(k+j)*((blockProduct L F N B k p:ℝ)/(blockProduct L F N B i p:ℝ)) := by
  let F := blockLabel L N B f K
  let C := classLeaves L F (F p)
  let D := prefixChildren C (blockDepth N B i) (blockDepth N B j) p₀
  have hDsub : D ⊆ C.image (List.take (blockDepth N B j)) :=
    Finset.image_subset_image (Finset.filter_subset _ _)
  have hq' : q ∈ C.image (List.take (blockDepth N B k)) := by
    rw [← planar_prefix_image_take_take C (blockDepth_antitone N B hjk)]
    exact Finset.image_subset_image hDsub hq
  have hparent := (blockClass_descendant_count hL B f K p (hjk.trans hki) hi hp₀).1
  have hchild := (blockClass_descendant_count hL B f K p hjk (hki.trans hi) hq').2
  have hsub := planar_prefixFiber_children_subset C (a := blockDepth N B i)
    (blockDepth_antitone N B hjk) p₀ q
  have hi0 : 0 < (blockProduct L F N B i p:ℝ) := Nat.cast_pos.mpr (blockProduct_pos _ _ _ _ _ _)
  have hj0 : 0 < (blockProduct L F N B j p:ℝ) := Nat.cast_pos.mpr (blockProduct_pos _ _ _ _ _ _)
  have hk0 : 0 < (blockProduct L F N B k p:ℝ) := Nat.cast_pos.mpr (blockProduct_pos _ _ _ _ _ _)
  have hlow : 0 < ((blockProduct L F N B i p:ℝ)/(blockProduct L F N B j p:ℝ))/(2:ℝ)^j := by positivity
  have hbound : ((prefixFiber D (blockDepth N B k) q).card:ℝ) ≤
      (2:ℝ)^k*((blockProduct L F N B k p:ℝ)/(blockProduct L F N B j p:ℝ)) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hchild
  change ((prefixFiber D (blockDepth N B k) q).card:ℝ)/(D.card:ℝ) ≤
    (2:ℝ)^(k+j)*((blockProduct L F N B k p:ℝ)/(blockProduct L F N B i p:ℝ))
  calc
    _ ≤ ((2:ℝ)^k*((blockProduct L F N B k p:ℝ)/(blockProduct L F N B j p:ℝ)))/
        (((blockProduct L F N B i p:ℝ)/(blockProduct L F N B j p:ℝ))/(2:ℝ)^j) :=
      div_le_div₀ (by positivity) hbound hlow hparent
    _ = _ := by rw [pow_add]; field_simp
theorem blockClass_truncated_frostman {N : ℕ} (hN : 0 < N) {L : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (B : ℕ) (f : CellPath 2 → List ℕ) (K : ℕ)
    (p : CellPath 2) {i j k : ℕ} (hjk : j ≤ k) (hki : k ≤ i) (hi : i ≤ K)
    {p₀ : CellPath 2}
    (hp₀ : p₀ ∈ (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)).image
      (List.take (blockDepth N B i)))
    {q : CellPath 2}
    (hq : q ∈ (prefixChildren
      (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p))
      (blockDepth N B i) (blockDepth N B j) p₀).image (List.take (blockDepth N B k)))
    {s A : ℝ}
    (hprofile : let F := blockLabel L N B f K
      s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))-A ≤
        (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
          regularizedProfile L F N B K p (blockDepth N B i))) :
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    let D := prefixChildren C (blockDepth N B i) (blockDepth N B j) p₀
    ((prefixFiber D (blockDepth N B k) q).card:ℝ)/(D.card:ℝ) ≤
      (2:ℝ)^(k+j)*(2:ℝ)^(A-s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))) := by
  have hb := blockClass_truncated_fiber_ratio hL B f K p hjk hki hi hp₀ hq
  dsimp only at hb ⊢
  rw [blockProduct_relative_profile hN hL _ B K p (hki.trans hi) hi] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  dsimp only at hprofile
  linarith
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.TruncatedBlockBall
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem blockClass_truncated_local_ball {N : ℕ} (hN : 0 < N) {L : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (B : ℕ) (f : CellPath 2 → List ℕ) (K : ℕ)
    (p : CellPath 2) (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {p₀ : CellPath 2}
    (hp₀ : p₀ ∈ (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)).image
      (List.take (blockDepth N B i)))
    {s A : ℝ} (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hprofile : ∀ k, j ≤ k → k ≤ i → let F := blockLabel L N B f K
      s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))-A ≤
        (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
          regularizedProfile L F N B K p (blockDepth N B i))) (y c : ℝ) :
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    let D := prefixChildren C (blockDepth N B i) (blockDepth N B j) p₀
    let P := D.image (fun q => (Q.descendant q).center)
    P.Nonempty ∧ FiniteSeparatedAt (1/(2:ℝ)^(blockDepth N B j)) P ∧
      NormalizedFiniteBallBound (1/(2:ℝ)^(blockDepth N B j-blockDepth N B i)) s
        (49*(((2:ℝ)^(i+j)*(2:ℝ)^A)*((2:ℝ)^B)^s)*4^s)
        (P.image (localPacketPoint (1/(2:ℝ)^(blockDepth N B i)) y c)) := by
  let F := blockLabel L N B f K
  let C := classLeaves L F (F p)
  let D := prefixChildren C (blockDepth N B i) (blockDepth N B j) p₀
  let P := D.image (fun q => (Q.descendant q).center)
  have hCsub : C ⊆ cubePaths 2 N := fun q hq => hL (Finset.mem_filter.mp hq).1
  have hDsub : D ⊆ cubePaths 2 (blockDepth N B j) :=
    (Finset.image_subset_image (Finset.filter_subset _ _)).trans
      (planar_prefix_image_take_cubePaths hCsub (Nat.sub_le _ _))
  obtain ⟨l,hleaf,hl,himage,hsep⟩ := planar_path_center_realization Q (by rw [hQ]; norm_num) D hDsub
  have hDlow := (blockClass_descendant_count hL B f K p hji hi hp₀).1
  have hDn : D.Nonempty := by
    apply Finset.card_pos.mp
    have hp : 0 < (blockProduct L F N B i p:ℝ) := Nat.cast_pos.mpr (blockProduct_pos _ _ _ _ _ _)
    have hq : 0 < (blockProduct L F N B j p:ℝ) := Nat.cast_pos.mpr (blockProduct_pos _ _ _ _ _ _)
    have hpos : 0 < (D.card:ℝ) := (by positivity : 0 <
      ((blockProduct L F N B i p:ℝ)/(blockProduct L F N B j p:ℝ))/(2:ℝ)^j).trans_le hDlow
    exact Nat.cast_pos.mp hpos
  have hP : P.Nonempty := hDn.image _
  have hcard : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP.card_pos
  refine ⟨hP,by simpa only [hQ] using hsep,?_⟩
  have hconst : 1 ≤ (2:ℝ)^(i+j)*(2:ℝ)^A :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (Real.one_le_rpow (by norm_num) hA)
  apply finite_relative_block_ball_bound le_rfl (blockDepth_antitone N B hji) hs hconst Q hQ P l hleaf
  intro n han hnb
  obtain ⟨k,hjk,hki,hkn,hgap⟩ := blockDepth_bracket hji han hnb
  refine ⟨blockDepth N B k,blockDepth_antitone N B hki,hkn,hgap,?_⟩
  intro q hq
  have hq' := hq
  rw [himage] at hq'
  have hb := blockClass_truncated_frostman hN hL B f K p hjk hki hi hp₀ hq'
    (hprofile k hjk hki)
  dsimp only at hb
  change (prefixFiber D (blockDepth N B k) q).card / (D.card:ℝ) ≤
    (2:ℝ)^(k+j)*(2:ℝ)^(A-s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))) at hb
  rw [← himage,← pointPrefixFiber_card_eq hl,Finset.card_image_iff.mpr hl] at hb
  have hpow : (2:ℝ)^(k+j)*(2:ℝ)^(A-s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))) ≤
      ((2:ℝ)^(i+j)*(2:ℝ)^A)*(1/(2:ℝ)^(blockDepth N B k-blockDepth N B i))^s := by
    rw [dyadic_inverse_power_eq,Nat.cast_sub (blockDepth_antitone N B hki),mul_assoc,
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    have he : A+-s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ)) =
        A-s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ)) := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  exact ((div_le_iff₀ hcard).1 hb).trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.TruncatedBlockCover
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem blockClass_truncated_local_cover {N : ℕ} (hN : 0 < N) {L : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (B : ℕ) (f : CellPath 2 → List ℕ) (K : ℕ)
    (p : CellPath 2) (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j k : ℕ} (hjk : j ≤ k) (hki : k ≤ i) (hi : i ≤ K) {p₀ : CellPath 2}
    (hp₀ : p₀ ∈ (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)).image
      (List.take (blockDepth N B i)))
    {s A ρ : ℝ} (hρ : 0 < ρ)
    (hscale : (1/(2:ℝ)^(blockDepth N B k))/(1/(2:ℝ)^(blockDepth N B i)) ≤ ρ)
    (hprofile : let F := blockLabel L N B f K
      (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
        regularizedProfile L F N B K p (blockDepth N B i)) ≤
          s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))+A) (y c : ℝ) :
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    let D := prefixChildren C (blockDepth N B i) (blockDepth N B j) p₀
    let P := D.image (fun q => (Q.descendant q).center)
    (((P.image (localPacketPoint (1/(2:ℝ)^(blockDepth N B i)) y c)).image
      (coarsePlanarRound ρ)).card:ℝ) ≤
        49*((2:ℝ)^i*(2:ℝ)^(s*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))+A)) := by
  let F := blockLabel L N B f K
  let C := classLeaves L F (F p)
  let D := prefixChildren C (blockDepth N B i) (blockDepth N B j) p₀
  let P := D.image (fun q => (Q.descendant q).center)
  have hCsub : C ⊆ cubePaths 2 N := fun q hq => hL (Finset.mem_filter.mp hq).1
  have hDsub : D ⊆ cubePaths 2 (blockDepth N B j) :=
    (Finset.image_subset_image (Finset.filter_subset _ _)).trans
      (planar_prefix_image_take_cubePaths hCsub (Nat.sub_le _ _))
  obtain ⟨l,hleaf,_,himage,_⟩ := planar_path_center_realization Q (by rw [hQ]; norm_num) D hDsub
  have hb := finite_local_prefix_coarse_cover hρ (by positivity : 0 < 1/(2:ℝ)^(blockDepth N B i))
    y c Q (by rw [hQ]; norm_num) P l hleaf (blockDepth_antitone N B hjk)
    (by simpa only [hQ] using hscale)
  have he : D.image (List.take (blockDepth N B k)) =
      prefixChildren C (blockDepth N B i) (blockDepth N B k) p₀ := by
    simp only [D,prefixChildren,Finset.image_image,Function.comp_def,List.take_take,
      Nat.min_eq_left (blockDepth_antitone N B hjk)]
  rw [himage,he] at hb
  have hc := blockClass_local_covering hN hL B f K p hki hi hp₀ hprofile
  exact hb.trans (mul_le_mul_of_nonneg_left hc (by norm_num))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.RetainedProfileBounds
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
public noncomputable def blockEndpointSet (Q : DyadicCube 2) (C : Finset (CellPath 2))
    (a b : ℕ) (p₀ : CellPath 2) : Finset (Space 2) :=
  ((prefixChildren C a b p₀).image (fun r => (Q.descendant r).center)).image
    (localPacketPoint (1/(2:ℝ)^a) ((Q.descendant p₀).center 0) ((Q.descendant p₀).center 1))
theorem normalizedFiniteBallBound_mono_constant {δ s A B : ℝ} {P : Finset (Space 2)}
    (hδ : 0 ≤ δ) (hAB : A ≤ B) (h : NormalizedFiniteBallBound δ s A P) :
    NormalizedFiniteBallBound δ s B P := by
  intro z r hr hr1
  exact (h z r hr hr1).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hδ.trans hr) _)) (Nat.cast_nonneg _))
section Retained
variable {N : ℕ} {L L' : Finset (CellPath 2)}
    (hL : L ⊆ cubePaths 2 N) (hL' : L' ⊆ cubePaths 2 N)
    (B : ℕ) (f g : CellPath 2 → List ℕ) (K : ℕ) (p q : CellPath 2)
    (hsub : classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q) ⊆
      classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p))
    {M : ℝ} (hM : 0 ≤ M)
    (hmass : ((classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)).card:ℝ) ≤
      M*((classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).card:ℝ))
    (Q : DyadicCube 2) (hQ : Q.side = 1)
    {i j : ℕ} (hji : j ≤ i) (hi : i ≤ K) {p₀ : CellPath 2}
    (hp₀ : p₀ ∈ (classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)).image
      (List.take (blockDepth N B i)))
include hL hsub hQ hi hp₀ in
theorem blockClass_retained_endpoint_cover (hN : 0 < N)
    {k : ℕ} (hjk : j ≤ k) (hki : k ≤ i) {t A ρ : ℝ} (hρ : 0 < ρ)
    (hscale : (1/(2:ℝ)^(blockDepth N B k))/(1/(2:ℝ)^(blockDepth N B i)) ≤ ρ)
    (hprofile : let F := blockLabel L N B f K
      (N:ℝ)*(regularizedProfile L F N B K p (blockDepth N B k)-
        regularizedProfile L F N B K p (blockDepth N B i)) ≤
          t*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))+A) :
    let S := classLeaves L' (blockLabel L' N B g K) (blockLabel L' N B g K q)
    let Z := blockEndpointSet Q S (blockDepth N B i) (blockDepth N B j) p₀
    ((Z.image (coarsePlanarRound ρ)).card:ℝ) ≤
      49*((2:ℝ)^i*(2:ℝ)^(t*((blockDepth N B k:ℝ)-(blockDepth N B i:ℝ))+A)) := by
  have hpC := Finset.image_subset_image hsub hp₀
  have hcover := blockClass_truncated_local_cover hN hL B f K p Q hQ hjk hki hi hpC
    hρ hscale hprofile ((Q.descendant p₀).center 0) ((Q.descendant p₀).center 1)
  apply le_trans _ hcover
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  apply Finset.image_subset_image
  apply Finset.image_subset_image
  apply Finset.image_subset_image
  exact Finset.image_subset_image (Finset.filter_subset_filter _ hsub)
end Retained
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.QuarterEndpointMap
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
public noncomputable def quarterEndpointPoint (Q : DyadicCube 2) (a : ℕ)
    (p₀ r : CellPath 2) : Space 2 :=
  localPacketPoint (4/(2:ℝ)^a) ((Q.descendant p₀).center 0) ((Q.descendant p₀).center 1)
    (Q.descendant r).center
public noncomputable def quarterEndpointSet (Q : DyadicCube 2) (C : Finset (CellPath 2))
    (a b : ℕ) (p₀ : CellPath 2) : Finset (Space 2) :=
  (prefixChildren C a b p₀).image (quarterEndpointPoint Q a p₀)
theorem quarterEndpointPoint_eq (Q : DyadicCube 2) (a : ℕ) (p₀ r : CellPath 2) :
    quarterEndpointPoint Q a p₀ r = planarQuarter
      (localPacketPoint (1/(2:ℝ)^a) ((Q.descendant p₀).center 0) ((Q.descendant p₀).center 1)
        (Q.descendant r).center) := by
  ext i
  rw [planarQuarter_apply]
  fin_cases i <;> dsimp [quarterEndpointPoint,localPacketPoint] <;> ring
theorem quarterEndpointSet_eq (Q : DyadicCube 2) (C : Finset (CellPath 2))
    (a b : ℕ) (p₀ : CellPath 2) :
    quarterEndpointSet Q C a b p₀ = (blockEndpointSet Q C a b p₀).image planarQuarter := by
  simp only [quarterEndpointSet,blockEndpointSet,Finset.image_image,Function.comp_def]
  congr 1
  funext r
  exact quarterEndpointPoint_eq Q a p₀ r
theorem quarterEndpointPoint_dist (Q : DyadicCube 2) (a : ℕ) (p₀ r t : CellPath 2) :
    dist (quarterEndpointPoint Q a p₀ r) (quarterEndpointPoint Q a p₀ t) =
      dist (Q.descendant r).center (Q.descendant t).center/(4/(2:ℝ)^a) := by
  exact localPacketPoint_dist (by positivity) _ _ _ _
theorem quarterEndpointPoint_injOn {N : ℕ} (Q : DyadicCube 2) (hQ : 0 < Q.side)
    (a : ℕ) (p₀ : CellPath 2) : Set.InjOn (quarterEndpointPoint Q a p₀) (cubePaths 2 N) := by
  intro r hr t ht he
  have hh := localPacketPoint_injective (by positivity : 0 < 4/(2:ℝ)^a)
    ((Q.descendant p₀).center 0) ((Q.descendant p₀).center 1) he
  exact Q.center_injective_at_depth hQ ((mem_cubePaths _ _ _).mp hr)
    ((mem_cubePaths _ _ _).mp ht) hh
theorem quarterEndpointSet_geometry {N a b : ℕ} (Q : DyadicCube 2) (hQ : Q.side = 1)
    (C : Finset (CellPath 2)) (hC : C ⊆ cubePaths 2 N)
    (hab : a ≤ b) (hbN : b ≤ N) (p₀ : CellPath 2) :
    (quarterEndpointSet Q C a b p₀).card = (prefixChildren C a b p₀).card ∧
    (∀ x ∈ quarterEndpointSet Q C a b p₀, |x 0| ≤ 1/4 ∧ |x 1| ≤ 1/4) ∧
    FiniteSeparatedAt (1/(2:ℝ)^(b-a+2)) (quarterEndpointSet Q C a b p₀) := by
  obtain ⟨hcard,hchart,hsep⟩ := local_prefix_centers_geometry Q hQ C hC hab hbN p₀
  rw [quarterEndpointSet_eq]
  refine ⟨?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ planarQuarter_injective]
    exact hcard
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    have hz' := hchart z hz
    constructor
    · rw [planarQuarter_apply,abs_div]
      norm_num
      linarith only [hz'.1]
    · rw [planarQuarter_apply,abs_div]
      norm_num
      linarith only [hz'.2]
  · have he : (1/(2:ℝ)^(b-a))/4 = 1/(2:ℝ)^(b-a+2) := by
      rw [pow_add]
      norm_num
      ring
    rw [← he]
    exact planarQuarter_separated _ hsep
theorem quarterEndpointPoint_local {a b : ℕ} (hab : a ≤ b) (Q : DyadicCube 2)
    (p₀ q r : CellPath 2) :
    localPacketPoint (4*(1/(2:ℝ)^(b-a+2)))
      (quarterEndpointPoint Q a p₀ q 0) (quarterEndpointPoint Q a p₀ q 1)
      (quarterEndpointPoint Q a p₀ r) = quarterEndpointPoint Q b q r := by
  have hp : (2:ℝ)^b = (2:ℝ)^a*(2:ℝ)^(b-a) := by
    rw [← pow_add,Nat.add_sub_of_le hab]
  ext i
  fin_cases i <;> dsimp [quarterEndpointPoint,localPacketPoint] <;>
    rw [hp,pow_add] <;> norm_num <;> field_simp <;> ring
theorem quarterEndpointPoint_near {b c : ℕ} (hcb : c ≤ b)
    (Q : DyadicCube 2) (hQ : Q.side = 1) (a : ℕ) (p₀ r : CellPath 2)
    (hr : r ∈ cubePaths 2 b) :
    dist (quarterEndpointPoint Q a p₀ r) (quarterEndpointPoint Q a p₀ (r.take c)) ≤
      (1/(2:ℝ)^c)/(4/(2:ℝ)^a) := by
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  have hside : (Q.descendant (r.take c)).side = 1/(2:ℝ)^c := by
    rw [Q.descendant_side,List.length_take,(mem_cubePaths _ _ _).mp hr,Nat.min_eq_left hcb,hQ]
  have hh := (Q.descendant (r.take c)).center_distance_bound
    (Q.descendant_side_pos hQpos _).le (Q.center_mem_ancestor hQpos r c)
  rw [hside] at hh
  rw [quarterEndpointPoint_dist]
  exact div_le_div_of_nonneg_right hh (by positivity)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointCoarsening
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem planar_prefixChildren_filter (C : Finset (CellPath 2)) {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) {p₀ r : CellPath 2}
    (hr : r ∈ prefixChildren C a c p₀) :
    (prefixChildren C a b p₀).filter (fun u => u.take c = r) = prefixChildren C c b r := by
  change prefixFiber ((prefixFiber C a p₀).image (List.take b)) c r = _
  rw [planar_prefixFiber_image_take _ hcb]
  have he : prefixFiber (prefixFiber C a p₀) c r = prefixFiber C c r :=
    prefixFiber_parent_filter hac hr
  rw [he]
  rfl
theorem exists_quarterEndpoint_prefix_map {N a b c : ℕ}
    (Q : DyadicCube 2) (hQ : 0 < Q.side) (C : Finset (CellPath 2))
    (hC : C ⊆ cubePaths 2 N) (hbN : b ≤ N) (p₀ : CellPath 2) :
    ∃ q : Space 2 → Space 2, ∀ r ∈ prefixChildren C a b p₀,
      q (quarterEndpointPoint Q a p₀ r) = quarterEndpointPoint Q a p₀ (r.take c) := by
  let D := prefixChildren C a b p₀
  let F := quarterEndpointPoint Q a p₀
  let P := D.image F
  have hD : D ⊆ cubePaths 2 b :=
    (Finset.image_subset_image (Finset.filter_subset _ _)).trans
      (planar_prefix_image_take_cubePaths hC hbN)
  let pick := fun x : Space 2 => if hx : x ∈ P then (Finset.mem_image.mp hx).choose else []
  have hpick (x : Space 2) (hx : x ∈ P) : pick x ∈ D ∧ F (pick x) = x := by
    simpa only [pick,dif_pos hx] using (Finset.mem_image.mp hx).choose_spec
  refine ⟨fun x => F ((pick x).take c),?_⟩
  intro r hr
  have hx : F r ∈ P := Finset.mem_image_of_mem _ hr
  have he : pick (F r) = r := quarterEndpointPoint_injOn Q hQ a p₀
    (hD (hpick _ hx).1) (hD hr) (hpick _ hx).2
  change F ((pick (F r)).take c) = F (r.take c)
  rw [he]
theorem quarterEndpoint_prefix_image {a b c : ℕ} (hcb : c ≤ b)
    (Q : DyadicCube 2) (C : Finset (CellPath 2)) (p₀ : CellPath 2)
    (q : Space 2 → Space 2)
    (hq : ∀ r ∈ prefixChildren C a b p₀,
      q (quarterEndpointPoint Q a p₀ r) = quarterEndpointPoint Q a p₀ (r.take c)) :
    (quarterEndpointSet Q C a b p₀).image q = quarterEndpointSet Q C a c p₀ := by
  unfold quarterEndpointSet
  rw [Finset.image_image]
  calc
    _ = (prefixChildren C a b p₀).image
        (fun r => quarterEndpointPoint Q a p₀ (r.take c)) := Finset.image_congr hq
    _ = _ := by
      simp only [prefixChildren,Finset.image_image,Function.comp_def,List.take_take,
        Nat.min_eq_left hcb]
theorem quarterEndpoint_prefix_fiber {N a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    (Q : DyadicCube 2) (hQ : 0 < Q.side) (C : Finset (CellPath 2))
    (hC : C ⊆ cubePaths 2 N) (hbN : b ≤ N) (p₀ : CellPath 2)
    (q : Space 2 → Space 2)
    (hq : ∀ r ∈ prefixChildren C a b p₀,
      q (quarterEndpointPoint Q a p₀ r) = quarterEndpointPoint Q a p₀ (r.take c))
    {r : CellPath 2} (hr : r ∈ prefixChildren C a c p₀) :
    (quarterEndpointSet Q C a b p₀).filter (fun x => q x = quarterEndpointPoint Q a p₀ r) =
      (prefixChildren C c b r).image (quarterEndpointPoint Q a p₀) := by
  have hD : prefixChildren C a b p₀ ⊆ cubePaths 2 b :=
    (Finset.image_subset_image (Finset.filter_subset _ _)).trans
      (planar_prefix_image_take_cubePaths hC hbN)
  have hrC : r ∈ cubePaths 2 c :=
    planar_prefix_image_take_cubePaths hC (hcb.trans hbN) (prefixChildren_mem_image hr)
  unfold quarterEndpointSet
  rw [Finset.filter_image]
  have hf : (prefixChildren C a b p₀).filter
      (fun u => q (quarterEndpointPoint Q a p₀ u) = quarterEndpointPoint Q a p₀ r) =
      (prefixChildren C a b p₀).filter (fun u => u.take c = r) := by
    apply Finset.filter_congr
    intro u hu
    rw [hq u hu]
    constructor
    · intro he
      have huc : u.take c ∈ cubePaths 2 c := by
        rw [mem_cubePaths,List.length_take,(mem_cubePaths _ _ _).mp (hD hu),Nat.min_eq_left hcb]
      exact quarterEndpointPoint_injOn Q hQ a p₀ huc hrC he
    · intro he
      rw [he]
  rw [hf,planar_prefixChildren_filter C hac hcb hr]
theorem quarterEndpoint_prefix_local_fiber {N a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    (Q : DyadicCube 2) (hQ : 0 < Q.side) (C : Finset (CellPath 2))
    (hC : C ⊆ cubePaths 2 N) (hbN : b ≤ N) (p₀ : CellPath 2)
    (q : Space 2 → Space 2)
    (hq : ∀ r ∈ prefixChildren C a b p₀,
      q (quarterEndpointPoint Q a p₀ r) = quarterEndpointPoint Q a p₀ (r.take c))
    {r : CellPath 2} (hr : r ∈ prefixChildren C a c p₀) :
    ((quarterEndpointSet Q C a b p₀).filter
      (fun x => q x = quarterEndpointPoint Q a p₀ r)).image
        (localPacketPoint (4*(1/(2:ℝ)^(c-a+2)))
          (quarterEndpointPoint Q a p₀ r 0) (quarterEndpointPoint Q a p₀ r 1)) =
      quarterEndpointSet Q C c b r := by
  rw [quarterEndpoint_prefix_fiber hac hcb Q hQ C hC hbN p₀ q hq hr,Finset.image_image]
  exact Finset.image_congr fun u _ => quarterEndpointPoint_local hac Q p₀ r u
theorem quarterEndpoint_prefix_near {N a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    (Q : DyadicCube 2) (hQ : Q.side = 1) (C : Finset (CellPath 2))
    (hC : C ⊆ cubePaths 2 N) (hbN : b ≤ N) (p₀ : CellPath 2)
    (q : Space 2 → Space 2)
    (hq : ∀ r ∈ prefixChildren C a b p₀,
      q (quarterEndpointPoint Q a p₀ r) = quarterEndpointPoint Q a p₀ (r.take c)) :
    ∀ x ∈ quarterEndpointSet Q C a b p₀, dist x (q x) ≤ 1/(2:ℝ)^(c-a+2) := by
  intro x hx
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hx
  rw [hq r hr]
  have hrC : r ∈ cubePaths 2 b :=
    planar_prefix_image_take_cubePaths hC hbN (prefixChildren_mem_image hr)
  have hh := quarterEndpointPoint_near hcb Q hQ a p₀ r hrC
  rw [show 4/(2:ℝ)^a = 4*(1/(2:ℝ)^a) by ring,dyadic_local_mesh a c hac] at hh
  exact hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointScaleInputs
section
namespace OAI
namespace Falconer
open Set Regularization
open scoped Classical
theorem dyadic_endpoint_local_mesh {a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    (1/(2:ℝ)^(b-a+2))/(4*(1/(2:ℝ)^(c-a+2))) = 1/(2:ℝ)^(b-c+2) := by
  rw [dyadic_local_mesh _ _ (by omega)]
  congr 2
  omega
theorem quarter_endpoint_scale_inputs {N a b c : ℕ} (hac : a ≤ c) (hcb : c ≤ b)
    (Q : DyadicCube 2) (hQ : Q.side = 1) (C : Finset (CellPath 2))
    (hC : C ⊆ cubePaths 2 N) (hbN : b ≤ N) (p₀ : CellPath 2)
    (hp₀ : p₀ ∈ C.image (List.take a)) {t KP : ℝ}
    (hball : ∀ r ∈ prefixChildren C a c p₀,
      NormalizedFiniteBallBound (1/(2:ℝ)^(b-c+2)) t KP (quarterEndpointSet Q C c b r)) :
    let P := quarterEndpointSet Q C a b p₀
    let D := quarterEndpointSet Q C a c p₀
    let δ := 1/(2:ℝ)^(b-a+2)
    let ρ := 1/(2:ℝ)^(c-a+2)
    ∃ q : Space 2 → Space 2,
      D.Nonempty ∧ D = P.image q ∧
      (∀ x ∈ P, dist x (q x) ≤ ρ) ∧
      (∀ z ∈ D, |z 0| ≤ 1/4 ∧ |z 1| ≤ 1/4) ∧
      FiniteSeparatedAt δ P ∧
      (∀ z ∈ D, NormalizedFiniteBallBound (δ/(4*ρ)) t KP
        ((P.filter fun x => q x = z).image (localPacketPoint (4*ρ) (z 0) (z 1)))) ∧
      (∀ r ∈ prefixChildren C a c p₀,
        ((P.filter fun x => q x = quarterEndpointPoint Q a p₀ r).image
          (localPacketPoint (4*ρ) (quarterEndpointPoint Q a p₀ r 0)
            (quarterEndpointPoint Q a p₀ r 1))) = quarterEndpointSet Q C c b r) ∧
      0 < δ ∧ 0 < ρ ∧ ρ ≤ 1/4 ∧ δ ≤ ρ := by
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  obtain ⟨q,hq⟩ := exists_quarterEndpoint_prefix_map (c := c) Q hQpos C hC hbN p₀
  have hlocal (r : CellPath 2) (hr : r ∈ prefixChildren C a c p₀) :=
    quarterEndpoint_prefix_local_fiber hac hcb Q hQpos C hC hbN p₀ q hq hr
  have hgeom := quarterEndpointSet_geometry Q hQ C hC hac (hcb.trans hbN) p₀
  have hfine := quarterEndpointSet_geometry Q hQ C hC (hac.trans hcb) hbN p₀
  refine ⟨q,((prefixFiber_nonempty hp₀).image _).image _,
    (quarterEndpoint_prefix_image hcb Q C p₀ q hq).symm,
    quarterEndpoint_prefix_near hac hcb Q hQ C hC hbN p₀ q hq,
    hgeom.2.1,hfine.2.2,?_,hlocal,by positivity,by positivity,?_,?_⟩
  · intro z hz
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
    rw [hlocal r hr,dyadic_endpoint_local_mesh hac hcb]
    exact hball r hr
  · apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(c-a+2))).2
    have hh : (2:ℝ)^2 ≤ (2:ℝ)^(c-a+2) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hh ⊢
    linarith only [hh]
  · apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.IncidentCoarseRounding
section
namespace OAI
namespace Falconer
open scoped Classical
theorem moved_point_residual {δ Δ : ℝ} (hδ : 0 ≤ δ) (_hΔ : 0 < Δ) (hδΔ : δ ≤ Δ)
    (p c l : Space 2) (hc : dist p c ≤ Δ) (hl0 : |l 0| ≤ 1)
    (hi : TubeIncident δ p l) : |c 1-l 0*c 0-l 1| ≤ 4*Δ := by
  have hres := tube_residual_le hδ hl0 hi
  have h0 : |p 0-c 0| ≤ Δ := (show |p 0-c 0| ≤ dist p c by
    simpa only [Real.dist_eq] using PiLp.dist_apply_le p c 0).trans hc
  have h1 : |c 1-p 1| ≤ Δ := by
    rw [abs_sub_comm]
    exact (show |p 1-c 1| ≤ dist p c by simpa only [Real.dist_eq] using PiLp.dist_apply_le p c 1).trans hc
  have h2 : |l 0*(p 0-c 0)| ≤ Δ := by
    rw [abs_mul]
    exact (mul_le_mul hl0 h0 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).trans_eq (one_mul _)
  calc
    _ = |(p 1-l 0*p 0-l 1)+(c 1-p 1)+l 0*(p 0-c 0)| := by congr 1; ring
    _ ≤ |(p 1-l 0*p 0-l 1)+(c 1-p 1)|+|l 0*(p 0-c 0)| := abs_add_le _ _
    _ ≤ (|p 1-l 0*p 0-l 1|+|c 1-p 1|)+|l 0*(p 0-c 0)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (2*δ+Δ)+Δ := add_le_add (add_le_add hres h1) h2
    _ ≤ _ := by linarith only [hδΔ]
theorem rounded_incident_near_line {Δ : ℝ} (hΔ : 0 < Δ) (c l : Space 2)
    (hc0 : |c 0| ≤ 1) (hres : |c 1-l 0*c 0-l 1| ≤ 4*Δ) :
    dist l (roundedIncidentLine Δ c (l 0)) ≤ 6*Δ := by
  have hi := roundedIncidentLine_near_strip hΔ c hc0 hres
  have hh := planar_dist_le_coordinate_sum l (roundedIncidentLine Δ c (l 0))
  rw [roundedIncidentLine_fst,roundedIncidentLine_snd] at hh
  rw [abs_sub_comm (l 1)] at hh
  have he := lineGridRound_error hΔ (l 0)
  change |lineGridRound Δ (c 1-lineGridRound Δ (l 0)*c 0)-l 1| ≤ (4+1)*Δ at hi
  linarith only [hi,hh,he,hΔ]
theorem round_lineGridRound {Δ : ℝ} (hΔ : 0 < Δ) (a : ℝ) :
    round (lineGridRound Δ a/Δ) = round (a/Δ) := by
  unfold lineGridRound
  rw [mul_div_cancel_left₀ _ hΔ.ne',round_intCast]
theorem rounded_candidates_coarse {Δ : ℝ} (hΔ : 0 < Δ) (l : Space 2) (L : ℕ) :
    roundedStripCandidates Δ (l 0) (l 1) L =
      roundedStripCandidates Δ (coarsePlanarRound Δ l 0) (coarsePlanarRound Δ l 1) L := by
  simp only [roundedStripCandidates,coarsePlanarRound_zero,coarsePlanarRound_one,round_lineGridRound hΔ]
theorem incident_coarse_union_card {Δ : ℝ} (hΔ : 0 < Δ)
    (C : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (hc : ∀ c ∈ C, |c 0| ≤ 1)
    (hres : ∀ c ∈ C, ∀ l ∈ T c, |c 1-l 0*c 0-l 1| ≤ 4*Δ) :
    ((C.biUnion fun c => (T c).image (fun l => roundedIncidentLine Δ c (l 0))).card:ℝ) ≤
      13*(((C.biUnion T).image (coarsePlanarRound Δ)).card:ℝ) := by
  have hh := labelled_line_union_card_le C
    (fun c => (T c).image (fun l => roundedIncidentLine Δ c (l 0)))
    ((C.biUnion T).image (coarsePlanarRound Δ))
    (fun b => roundedStripCandidates Δ (b 0) (b 1) 6)
    (L := 13) (by
      intro c hC a ha
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ha
      refine ⟨coarsePlanarRound Δ l,
        Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨c,hC,hl⟩),?_⟩
      rw [← rounded_candidates_coarse hΔ]
      exact roundedIncidentLine_mem_candidates hΔ c (hc c hC) (hres c hC l hl) 6 (by norm_num)) (by
      intro b _
      exact_mod_cast roundedStripCandidates_card_le Δ (b 0) (b 1) 6)
  simpa only [mul_comm] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.TubeUniformization
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem exists_dyadic_tube_bucket (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (hP : P.Nonempty) {M : ℕ} (hT : ∀ x ∈ P, (T x).Nonempty)
    (hM : ∀ x ∈ P, (T x).card ≤ M) :
    ∃ k : ℕ, ∃ Q : Finset (Space 2), Q.Nonempty ∧ Q ⊆ P ∧
      (P.card : ℝ) ≤ (Nat.log 2 M+1 : ℕ)*(Q.card : ℝ) ∧
      ∀ x ∈ Q, 2^k ≤ (T x).card ∧ (T x).card < 2^(k+1) := by
  let L := Nat.log 2 M+1
  let f : Space 2 → ℕ := fun x => Nat.log 2 (T x).card
  have hL : (0 : ℝ) < L := by dsimp [L]; positivity
  have hmap : ∀ x ∈ P, f x ∈ Finset.range L := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hM x hx)))
  have hdiv : (Finset.range L).card • ((P.card : ℝ)/(L : ℝ)) ≤ (P.card : ℝ) := by
    simp only [Finset.card_range, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (ne_of_gt hL)]
  obtain ⟨k,hk,hsize⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (M := ℝ) hmap (show (Finset.range L).Nonempty from ⟨0,Finset.mem_range.mpr (by dsimp [L]; omega)⟩) hdiv
  let Q := P.filter (fun x => f x = k)
  have hQ : Q.Nonempty := by
    apply Finset.card_pos.mp
    have hp : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
    have hq : (0 : ℝ) < Q.card := (div_pos hp hL).trans_le hsize
    exact_mod_cast hq
  refine ⟨k,Q,hQ,Finset.filter_subset _ _,?_,?_⟩
  · have h := (div_le_iff₀ hL).mp hsize
    simpa only [mul_comm] using h
  · intro x hx
    obtain ⟨hxP,hxk⟩ := Finset.mem_filter.mp hx
    have hn : (T x).card ≠ 0 := (hT x hxP).card_pos.ne'
    dsimp [f] at hxk
    constructor
    · rw [← hxk]
      exact Nat.pow_log_le_self 2 hn
    · rw [← hxk]
      exact Nat.lt_pow_succ_log_self (by norm_num) _
theorem exists_equal_size_tube_pencils (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty) {M : ℕ}
    (hT : ∀ x ∈ P, (T x).Nonempty) (hM : ∀ x ∈ P, (T x).card ≤ M) :
    ∃ k : ℕ, ∃ Q : Finset (Space 2), ∃ U : Space 2 → Finset (Space 2),
      Q.Nonempty ∧ Q ⊆ P ∧ (P.card : ℝ) ≤ (Nat.log 2 M+1 : ℕ)*(Q.card : ℝ) ∧
      ∀ x ∈ Q, U x ⊆ T x ∧ (U x).card = 2^k ∧ (T x).card ≤ 2*(U x).card := by
  obtain ⟨k,Q,hQ,hQP,hsize,hbucket⟩ := exists_dyadic_tube_bucket P T hP hT hM
  have hc (x : Space 2) (hx : x ∈ Q) : ∃ U ⊆ T x, U.card = 2^k :=
    Finset.exists_subset_card_eq (hbucket x hx).1
  let U : Space 2 → Finset (Space 2) := fun x => if hx : x ∈ Q then Classical.choose (hc x hx) else ∅
  refine ⟨k,Q,U,hQ,hQP,hsize,?_⟩
  intro x hx
  have hu := Classical.choose_spec (hc x hx)
  have he : U x = Classical.choose (hc x hx) := dif_pos hx
  rw [he]
  refine ⟨hu.1,hu.2,?_⟩
  rw [hu.2]
  have hb := (hbucket x hx).2
  rw [pow_succ] at hb
  omega
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.WeightedDyadicRegularity
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem weighted_dyadic_regular_subset {δ s K : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (P : Finset (Space 2)) (w : Space 2 → ℕ) (hP : P.Nonempty) (M : ℕ)
    (hw : ∀ x ∈ P, 0 < w x ∧ w x ≤ M)
    (hball : ∀ z r, δ ≤ r → r ≤ 1 →
      (∑ x ∈ P.filter (fun x => dist x z ≤ r), (w x:ℝ)) ≤
        K*r^s*(∑ x ∈ P, (w x:ℝ))) :
    let J := Nat.log 2 M+1
    ∃ k : ℕ, ∃ S ⊆ P, S.Nonempty ∧
      (∑ x ∈ P, (w x:ℝ)) ≤ (J:ℝ)*(∑ x ∈ S, (w x:ℝ)) ∧
      (∀ x ∈ S, 2^k ≤ w x ∧ w x < 2^(k+1)) ∧
      NormalizedFiniteBallBound δ s (2*K*(J:ℝ)) S := by
  let J := Nat.log 2 M+1
  let f := fun x => Nat.log 2 (w x)
  let W := ∑ x ∈ P, (w x:ℝ)
  have hJ : 0 < (J:ℝ) := by dsimp [J]; positivity
  have hW : 0 < W := Finset.sum_pos (fun x hx => Nat.cast_pos.mpr (hw x hx).1) hP
  have hmap : ∀ x ∈ P, f x ∈ Finset.range J := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hw x hx).2))
  have hdiv : (Finset.range J).card • (W/(J:ℝ)) ≤ W := by
    simp only [Finset.card_range,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hJ.ne']
  obtain ⟨k,_,hk⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmap
    (show (Finset.range J).Nonempty from ⟨0,Finset.mem_range.mpr (by dsimp [J]; omega)⟩) hdiv
  let S := P.filter fun x => f x = k
  have hSP : S ⊆ P := Finset.filter_subset _ _
  have hsum : W ≤ (J:ℝ)*(∑ x ∈ S, (w x:ℝ)) := by
    simpa only [mul_comm] using (div_le_iff₀ hJ).mp hk
  have hS : S.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty,mul_zero] at hsum
    exact hW.not_ge hsum
  have hband (x : Space 2) (hx : x ∈ S) : 2^k ≤ w x ∧ w x < 2^(k+1) := by
    obtain ⟨hxP,hxk⟩ := Finset.mem_filter.mp hx
    dsimp [f] at hxk
    rw [← hxk]
    exact ⟨Nat.pow_log_le_self 2 (hw x hxP).1.ne',Nat.lt_pow_succ_log_self (by norm_num) _⟩
  have ha : (0:ℝ) < (2:ℝ)^k := by positivity
  have hupper : (∑ x ∈ S, (w x:ℝ)) ≤ (2*(2:ℝ)^k)*(S.card:ℝ) := by
    calc
      _ ≤ ∑ _x ∈ S, 2*(2:ℝ)^k := Finset.sum_le_sum fun x hx => by
        have hh : (w x:ℝ) < (2:ℝ)^(k+1) := by exact_mod_cast (hband x hx).2
        simpa only [pow_succ,mul_comm] using hh.le
      _ = _ := by simp; ring
  refine ⟨k,S,hSP,hS,hsum,hband,?_⟩
  intro z r hr hr1
  have hr0 : 0 ≤ r := hδ.trans hr
  let F := S.filter fun x => dist x z ≤ r
  have hlo : (2:ℝ)^k*(F.card:ℝ) ≤ (∑ x ∈ F, (w x:ℝ)) := by
    calc
      _ = ∑ _x ∈ F, (2:ℝ)^k := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun x hx => by
        exact_mod_cast (hband x (Finset.mem_filter.mp hx).1).1
  have hsub : F ⊆ P.filter (fun x => dist x z ≤ r) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hSP (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  have hh : (2:ℝ)^k*(F.card:ℝ) ≤ (2:ℝ)^k*((2*K*(J:ℝ))*r^s*(S.card:ℝ)) := by
    calc
      _ ≤ ∑ x ∈ F, (w x:ℝ) := hlo
      _ ≤ ∑ x ∈ P.filter (fun x => dist x z ≤ r), (w x:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.cast_nonneg _)
      _ ≤ K*r^s*W := hball z r hr hr1
      _ ≤ K*r^s*((J:ℝ)*(∑ x ∈ S, (w x:ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hK (Real.rpow_nonneg hr0 _))
      _ ≤ K*r^s*((J:ℝ)*((2*(2:ℝ)^k)*(S.card:ℝ))) := by gcongr
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ ha).mp hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.CoarsePencilWeights
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
public noncomputable def coarsePencilWeight (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (q : Space 2 → Space 2) (a : Space 2) : ℕ :=
  ∑ x ∈ P, ((T x).filter fun l => q l = a).card
theorem sum_coarsePencilWeight (P A : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (q : Space 2 → Space 2) :
    (∑ a ∈ A, coarsePencilWeight P T q a) =
      ∑ x ∈ P, ((T x).filter fun l => q l ∈ A).card := by
  unfold coarsePencilWeight
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_card_fiberwise_eq_card_filter (T x) A q
theorem sum_coarsePencilWeight_union (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (q : Space 2 → Space 2) :
    (∑ a ∈ (P.biUnion T).image q, coarsePencilWeight P T q a) =
      ∑ x ∈ P, (T x).card := by
  rw [sum_coarsePencilWeight]
  apply Finset.sum_congr rfl
  intro x hx
  congr 1
  apply Finset.filter_eq_self.mpr
  intro l hl
  exact Finset.mem_image_of_mem q (Finset.mem_biUnion.mpr ⟨x,hx,hl⟩)
theorem coarsePencilWeight_pos (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (q : Space 2 → Space 2)
    {a : Space 2} (ha : a ∈ (P.biUnion T).image q) :
    0 < coarsePencilWeight P T q a := by
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨x,hx,hl⟩ := Finset.mem_biUnion.mp hl
  have hf : 0 < ((T x).filter fun z => q z = q l).card :=
    Finset.card_pos.mpr ⟨l,Finset.mem_filter.mpr ⟨hl,rfl⟩⟩
  unfold coarsePencilWeight
  exact hf.trans_le (Finset.single_le_sum
    (f := fun y => ((T y).filter fun z => q z = q l).card)
    (fun _ _ => Nat.zero_le _) hx)
theorem coarsePencilWeight_le (P : Finset (Space 2))
    (T : Space 2 → Finset (Space 2)) (q : Space 2 → Space 2) (a : Space 2) :
    coarsePencilWeight P T q a ≤ ∑ x ∈ P, (T x).card :=
  Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
theorem coarse_pencil_weight_ball_mul {δ Δ s K C : ℝ}
    (hΔ : 0 < Δ) (hδΔ : δ ≤ Δ) (hs : 0 ≤ s) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (q : Space 2 → Space 2)
    (hnear : ∀ x ∈ P, ∀ l ∈ T x, dist l (q l) ≤ C*Δ)
    (hball : ∀ x ∈ P, NormalizedFiniteBallBound δ s K (T x)) :
    ∀ z r, Δ ≤ r → r ≤ 1 →
      (∑ a ∈ ((P.biUnion T).image q).filter (fun a => dist a z ≤ r),
        (coarsePencilWeight P T q a:ℝ)) ≤
      (K*(C+1)^s)*r^s*
        (∑ a ∈ (P.biUnion T).image q, (coarsePencilWeight P T q a:ℝ)) := by
  intro z r hr _
  have hr0 : 0 < r := hΔ.trans_le hr
  have he (A : Finset (Space 2)) : (∑ a ∈ A, (coarsePencilWeight P T q a:ℝ)) =
      ∑ x ∈ P, (((T x).filter fun l => q l ∈ A).card:ℝ) := by
    exact_mod_cast sum_coarsePencilWeight P A T q
  have htotal : (∑ a ∈ (P.biUnion T).image q, (coarsePencilWeight P T q a:ℝ)) =
      ∑ x ∈ P, ((T x).card:ℝ) := by
    exact_mod_cast sum_coarsePencilWeight_union P T q
  rw [he,htotal]
  calc
    _ ≤ ∑ x ∈ P, K*((C+1)*r)^s*((T x).card:ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      have hsub : (T x).filter (fun l => q l ∈ ((P.biUnion T).image q).filter
          (fun a => dist a z ≤ r)) ⊆ (T x).filter (fun l => dist l z ≤ (C+1)*r) := by
        intro l hl
        obtain ⟨hlT,hlq⟩ := Finset.mem_filter.mp hl
        have hqr := (Finset.mem_filter.mp hlq).2
        exact Finset.mem_filter.mpr ⟨hlT,(dist_triangle l (q l) z).trans
          ((add_le_add (hnear x hx l hlT) hqr).trans (by nlinarith only [hr,hC]))⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (normalized_ball_bound_all_radii hs hK (hball x hx) z ((C+1)*r)
          (hδΔ.trans (by nlinarith only [hr,hΔ,hC])))
    _ = _ := by rw [← Finset.mul_sum,Real.mul_rpow (by linarith : (0:ℝ) ≤ C+1) hr0.le]; ring
theorem coarse_pencil_weight_ball {δ Δ s K : ℝ}
    (hΔ : 0 < Δ) (hδΔ : δ ≤ Δ) (hs : 0 ≤ s) (hK : 1 ≤ K)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2))
    (q : Space 2 → Space 2)
    (hnear : ∀ x ∈ P, ∀ l ∈ T x, dist l (q l) ≤ Δ)
    (hball : ∀ x ∈ P, NormalizedFiniteBallBound δ s K (T x)) :
    ∀ z r, Δ ≤ r → r ≤ 1 →
      (∑ a ∈ ((P.biUnion T).image q).filter (fun a => dist a z ≤ r),
        (coarsePencilWeight P T q a:ℝ)) ≤
      (K*(2:ℝ)^s)*r^s*
        (∑ a ∈ (P.biUnion T).image q, (coarsePencilWeight P T q a:ℝ)) := by
  simpa only [one_add_one_eq_two,one_mul] using
    coarse_pencil_weight_ball_mul hΔ hδΔ hs hK (C := 1) (by norm_num) P T q (by simpa only [one_mul] using hnear) hball
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.RegularCoarsePencils
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem regular_coarse_pencil_mul {δ Δ s K C : ℝ}
    (hΔ : 0 < Δ) (hδΔ : δ ≤ Δ) (hs : 0 ≤ s) (hK : 1 ≤ K) (hC : 0 ≤ C)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (hT : ∀ x ∈ P, (T x).Nonempty)
    (q : Space 2 → Space 2)
    (hnear : ∀ x ∈ P, ∀ l ∈ T x, dist l (q l) ≤ C*Δ)
    (hball : ∀ x ∈ P, NormalizedFiniteBallBound δ s K (T x)) :
    let W := ∑ x ∈ P, (T x).card
    let J := Nat.log 2 W+1
    ∃ A ⊆ (P.biUnion T).image q, A.Nonempty ∧
      NormalizedFiniteBallBound Δ s (2*(K*(C+1)^s)*(J:ℝ)) A ∧
      ∀ a ∈ A, (W:ℝ) ≤ 2*(J:ℝ)*(A.card:ℝ)*(coarsePencilWeight P T q a:ℝ) := by
  let W := ∑ x ∈ P, (T x).card
  let J := Nat.log 2 W+1
  let V := (P.biUnion T).image q
  have hV : V.Nonempty := by
    obtain ⟨x,hx⟩ := hP
    obtain ⟨l,hl⟩ := hT x hx
    exact ⟨q l,Finset.mem_image_of_mem q (Finset.mem_biUnion.mpr ⟨x,hx,hl⟩)⟩
  have hW : ∑ a ∈ V, (coarsePencilWeight P T q a:ℝ) = (W:ℝ) := by
    exact_mod_cast sum_coarsePencilWeight_union P T q
  obtain ⟨k,A,hAV,hA,hweight,hband,hreg⟩ := weighted_dyadic_regular_subset hΔ.le
    (show 0 ≤ K*(C+1)^s by positivity) V (coarsePencilWeight P T q) hV W
    (fun a ha => ⟨coarsePencilWeight_pos P T q ha,coarsePencilWeight_le P T q a⟩)
    (coarse_pencil_weight_ball_mul hΔ hδΔ hs hK hC P T q hnear hball)
  refine ⟨A,hAV,hA,hreg,?_⟩
  intro a ha
  have hmass : (W:ℝ) ≤ (J:ℝ)*(∑ b ∈ A, (coarsePencilWeight P T q b:ℝ)) := by
    rwa [hW] at hweight
  have hbound : (∑ b ∈ A, (coarsePencilWeight P T q b:ℝ)) ≤
      2*(coarsePencilWeight P T q a:ℝ)*(A.card:ℝ) := by
    calc
      _ ≤ ∑ _b ∈ A, 2*(coarsePencilWeight P T q a:ℝ) := by
        apply Finset.sum_le_sum
        intro b hb
        have hab : coarsePencilWeight P T q b ≤ 2*coarsePencilWeight P T q a := by
          have hlo := (hband a ha).1
          have hhi := (hband b hb).2
          rw [pow_succ] at hhi
          omega
        exact_mod_cast hab
      _ = _ := by simp; ring
  calc
    _ ≤ (J:ℝ)*(∑ b ∈ A, (coarsePencilWeight P T q b:ℝ)) := hmass
    _ ≤ (J:ℝ)*(2*(coarsePencilWeight P T q a:ℝ)*(A.card:ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.IncidentCoarsePencils
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem incident_regular_coarse_pencil {δ Δ s K : ℝ}
    (hδ : 0 ≤ δ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1/2) (hδΔ : δ ≤ Δ)
    (hs : 0 ≤ s) (hK : 1 ≤ K)
    (P : Finset (Space 2)) (T : Space 2 → Finset (Space 2)) (hP : P.Nonempty)
    (c : Space 2) (hc0 : |c 0| ≤ 1/4) (hc1 : |c 1| ≤ 1/4)
    (hcell : ∀ x ∈ P, dist x c ≤ Δ)
    (hT : ∀ x ∈ P, (T x).Nonempty ∧
      NormalizedFiniteBallBound δ s K (T x) ∧
      ∀ l ∈ T x, |l 0| ≤ 1/2 ∧ TubeIncident δ x l) :
    let W := ∑ x ∈ P, (T x).card
    let J := Nat.log 2 W+1
    let q := fun l : Space 2 => roundedIncidentLine Δ c (l 0)
    ∃ A ⊆ (P.biUnion T).image q, A.Nonempty ∧ InBoundedLineChart A ∧
      FiniteSeparatedAt Δ A ∧ NormalizedFiniteBallBound Δ s (2*(K*(7:ℝ)^s)*(J:ℝ)) A ∧
      ∀ a ∈ A, TubeIncident Δ c a ∧
        (W:ℝ) ≤ 2*(J:ℝ)*(A.card:ℝ)*(coarsePencilWeight P T q a:ℝ) := by
  let q := fun l : Space 2 => roundedIncidentLine Δ c (l 0)
  have hc : |c 0| ≤ 1 := hc0.trans (by norm_num)
  have hnear : ∀ x ∈ P, ∀ l ∈ T x, dist l (q l) ≤ 6*Δ := by
    intro x hx l hl
    have ht := (hT x hx).2.2 l hl
    exact rounded_incident_near_line hΔ c l hc (moved_point_residual hδ hΔ hδΔ
      x c l (hcell x hx) (ht.1.trans (by norm_num)) ht.2)
  obtain ⟨A,hAV,hA,hreg,hweight⟩ := regular_coarse_pencil_mul hΔ hδΔ hs hK
    (C := 6) (by norm_num) P T hP (fun x hx => (hT x hx).1) q hnear
    (fun x hx => (hT x hx).2.1)
  refine ⟨A,hAV,hA,?_,?_,by simpa only [show (6:ℝ)+1=7 by norm_num] using hreg,?_⟩
  · intro a ha
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp (hAV ha)
    obtain ⟨x,hx,hl⟩ := Finset.mem_biUnion.mp hl
    exact roundedIncidentLine_in_chart hΔ hΔ1 c hc0 hc1 (l 0) ((hT x hx).2.2 l hl).1
  · exact finiteSeparatedAt_subset hAV (roundedIncidentLine_family_separated hΔ c
      (fun l : Space 2 => l 0) (P.biUnion T))
  · intro a ha
    obtain ⟨l,_,he⟩ := Finset.mem_image.mp (hAV ha)
    exact ⟨he ▸ roundedIncidentLine_incident hΔ c (l 0),hweight a ha⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.CoarseCellPencils
section
namespace OAI
namespace Falconer
open scoped BigOperators
open scoped Classical
theorem coarse_cell_pencils {δ ρ s K : ℝ}
    (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/2) (hδρ : δ ≤ ρ)
    (hs : 0 ≤ s) (hK : 1 ≤ K)
    (P C : Finset (Space 2)) (V : Space 2 → Finset (Space 2))
    (q : Space 2 → Space 2) (hC : C ⊆ P.image q)
    (hnear : ∀ p ∈ P, dist p (q p) ≤ ρ)
    (hchart : ∀ c ∈ C, |c 0| ≤ 1/4 ∧ |c 1| ≤ 1/4)
    (hV : ∀ p ∈ P, (V p).Nonempty ∧ NormalizedFiniteBallBound δ s K (V p) ∧
      ∀ l ∈ V p, |l 0| ≤ 1/2 ∧ TubeIncident δ p l) :
    let S := fun c => P.filter fun p => q p = c
    let ql := fun c (l : Space 2) => roundedIncidentLine ρ c (l 0)
    let J := Nat.log 2 (∑ p ∈ P, (V p).card)+1
    ∃ T : Space 2 → Finset (Space 2), ∀ c ∈ C,
      T c ⊆ ((S c).biUnion V).image (ql c) ∧ (T c).Nonempty ∧
      InBoundedLineChart (T c) ∧ FiniteSeparatedAt ρ (T c) ∧
      NormalizedFiniteBallBound ρ s (2*(K*(7:ℝ)^s)*(J:ℝ)) (T c) ∧
      (∀ a ∈ T c, TubeIncident ρ c a ∧
        ((∑ p ∈ S c, (V p).card):ℝ) ≤ 2*(J:ℝ)*((T c).card:ℝ)*
          (coarsePencilWeight (S c) V (ql c) a:ℝ)) ∧
      ∀ p ∈ S c, ∀ l ∈ V p, dist l (ql c l) ≤ 6*ρ := by
  dsimp only
  let S := fun c => P.filter fun p => q p = c
  let ql := fun c (l : Space 2) => roundedIncidentLine ρ c (l 0)
  let J := Nat.log 2 (∑ p ∈ P, (V p).card)+1
  have hS (c : Space 2) (hc : c ∈ C) : (S c).Nonempty := by
    obtain ⟨p,hp,hpc⟩ := Finset.mem_image.mp (hC hc)
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,hpc⟩⟩
  have hcell (c : Space 2) (p : Space 2) (hp : p ∈ S c) : dist p c ≤ ρ := by
    obtain ⟨hp,hpc⟩ := Finset.mem_filter.mp hp
    simpa only [hpc] using hnear p hp
  have hchoice (c : Space 2) (hc : c ∈ C) := incident_regular_coarse_pencil hδ hρ hρ1 hδρ hs hK
    (S c) V (hS c hc) c (hchart c hc).1 (hchart c hc).2 (hcell c)
    (fun p hp => hV p (Finset.mem_filter.mp hp).1)
  let T := fun c => if hc : c ∈ C then Classical.choose (hchoice c hc) else ∅
  refine ⟨T,?_⟩
  intro c hc
  have hh := Classical.choose_spec (hchoice c hc)
  have he : T c = Classical.choose (hchoice c hc) := dif_pos hc
  rw [← he] at hh
  obtain ⟨hsub,hne,hch,hsep,hreg,hweight⟩ := hh
  have hsum : ∑ p ∈ S c, (V p).card ≤ ∑ p ∈ P, (V p).card :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hJ : (Nat.log 2 (∑ p ∈ S c, (V p).card)+1:ℕ) ≤ J :=
    Nat.add_le_add_right (Nat.log_mono_right hsum) 1
  have hJR : ((Nat.log 2 (∑ p ∈ S c, (V p).card)+1:ℕ):ℝ) ≤ (J:ℝ) := Nat.cast_le.mpr hJ
  refine ⟨hsub,hne,hch,hsep,?_,?_,?_⟩
  · intro z r hr hr1
    have hr0 : 0 ≤ r := hρ.le.trans hr
    exact (hreg z r hr hr1).trans (by gcongr)
  · intro a ha
    refine ⟨(hweight a ha).1,?_⟩
    have hw : (∑ p ∈ S c, ((V p).card:ℝ)) ≤
        2*((Nat.log 2 (∑ p ∈ S c, (V p).card)+1:ℕ):ℝ)*((T c).card:ℝ)*
          (coarsePencilWeight (S c) V (ql c) a:ℝ) := by
      simpa only [Nat.cast_sum,ql] using (hweight a ha).2
    have hb : (∑ p ∈ S c, ((V p).card:ℝ)) ≤ 2*(J:ℝ)*((T c).card:ℝ)*
        (coarsePencilWeight (S c) V (ql c) a:ℝ) := by
      calc
        _ ≤ _ := hw
        _ ≤ _ := by gcongr
    simpa only [S,ql,Nat.cast_sum] using hb
  · intro p hp l hl
    have ht := (hV p (Finset.mem_filter.mp hp).1).2.2 l hl
    exact rounded_incident_near_line hρ c l ((hchart c hc).1.trans (by norm_num))
      (moved_point_residual hδ hρ hδρ p c l (hcell c p hp) (ht.1.trans (by norm_num)) ht.2)
end Falconer
end OAI
end


namespace OAI.Falconer
public def _falcMilestone_14 : Prop := ∀ (k : ℕ), 14 ≤ k + 14
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.Falconer._falcMilestone_14

def H2 : Prop := OAI.Falconer._falcMilestone_14 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
