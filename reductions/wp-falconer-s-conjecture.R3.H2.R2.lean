import OMAReductions.R_wp_falconer_s_conjecture_R3
import Mathlib

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


section _OaiLpCompat
open _root_.MeasureTheory
open scoped ENNReal

public lemma _oai_eLpNorm_eq_lintegral_rpow_enorm_toReal {α ε : Type*} [MeasurableSpace α]
    [TopologicalSpace ε] [ENorm ε] {μ : Measure α} {p : ℝ≥0∞} {f : α → ε}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (_hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ = (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
  MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp

public lemma _oai_eLpNorm_one_eq_lintegral_enorm {α ε : Type*} [MeasurableSpace α]
    [TopologicalSpace ε] [ENorm ε] {μ : Measure α} {f : α → ε}
    (_hf : AEStronglyMeasurable f μ) :
    eLpNorm f 1 μ = ∫⁻ x, ‖f x‖ₑ ∂μ :=
  MeasureTheory.eLpNorm_one_eq_lintegral_enorm

public lemma _oai_eLpNorm_congr_norm_ae {α F G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → F} {g : α → G} (_hf : AEStronglyMeasurable f μ) (_hg : AEStronglyMeasurable g μ)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) :
    eLpNorm f p μ = eLpNorm g p μ :=
  MeasureTheory.eLpNorm_congr_norm_ae hfg

public lemma _oai_eLpNorm_mono {α F G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → F} {g : α → G} (_hf : AEStronglyMeasurable f μ)
    (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    eLpNorm f p μ ≤ eLpNorm g p μ :=
  MeasureTheory.eLpNorm_mono h

public lemma _oai_eLpNorm_mono_ae {α F G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → F} {g : α → G} (_hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    eLpNorm f p μ ≤ eLpNorm g p μ :=
  MeasureTheory.eLpNorm_mono_ae h

public lemma _oai_eLpNorm_le_of_ae_bound {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {p : ℝ≥0∞} {f : α → F} {C : ℝ}
    (_hf : AEStronglyMeasurable f μ) (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    eLpNorm f p μ ≤ μ Set.univ ^ p.toReal⁻¹ * ENNReal.ofReal C :=
  MeasureTheory.eLpNorm_le_of_ae_bound hfC

public lemma _oai_eLpNorm_mono_enorm {α ε ε' : Type*} [MeasurableSpace α]
    [TopologicalSpace ε] [ENorm ε] [ENorm ε'] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → ε} {g : α → ε'} (_hf : AEStronglyMeasurable f μ)
    (h : ∀ x, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eLpNorm f p μ ≤ eLpNorm g p μ :=
  MeasureTheory.eLpNorm_mono_enorm h

public lemma _oai_eLpNorm_mono_enorm_ae {α ε ε' : Type*} [MeasurableSpace α]
    [TopologicalSpace ε] [ENorm ε] [ENorm ε'] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → ε} {g : α → ε'} (_hf : AEStronglyMeasurable f μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eLpNorm f p μ ≤ eLpNorm g p μ :=
  MeasureTheory.eLpNorm_mono_enorm_ae h

public lemma _oai_eLpNorm_eq_eLpNorm' {α ε : Type*} [MeasurableSpace α]
    [TopologicalSpace ε] [ENorm ε] {μ : Measure α} {p : ℝ≥0∞} {f : α → ε}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (_hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ = eLpNorm' f p.toReal μ :=
  MeasureTheory.eLpNorm_eq_eLpNorm' hp0 hp

public lemma _oai_Measure_map_smul {α β R : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞]
    {μ : Measure α} {f : α → β} (c : R) (_hf : AEMeasurable f μ) :
    Measure.map f (c • μ) = c • Measure.map f μ :=
  MeasureTheory.Measure.map_smul c μ f

public lemma _oai_eLpNorm_le_of_ae_tendsto {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} {u : Filter ι}
    [Filter.NeBot u] [Filter.IsCountablyGenerated u]
    {f : ι → α → E} {g : α → E} {C : ℝ≥0∞}
    (bound : ∀ᶠ n in u, eLpNorm (f n) p μ ≤ C)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (_hg : AEStronglyMeasurable g μ)
    (h_tendsto : ∀ᵐ (x : α) ∂μ, Filter.Tendsto (f · x) u (nhds (g x))) :
    eLpNorm g p μ ≤ C :=
  MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto bound hf h_tendsto

end _OaiLpCompat


-- OAI.MeasureTheory.Falconer.Estimates.AllDimensions
section
namespace OAI
namespace Falconer
open MeasureTheory Set
open scoped ENNReal
public abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
public def distanceSet {X : Type*} [PseudoMetricSpace X] (E : Set X) : Set ℝ :=
  {r | ∃ x ∈ E, ∃ y ∈ E, dist x y = r}
public def MainTarget : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ E : Set (Space d), IsCompact E →
    (d : ℝ≥0∞) / 2 < dimH E → 0 < volume (distanceSet E)
section Geometry
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
theorem distanceSet_eq_image (E : Set X) :
    distanceSet E = (fun z : X × X => dist z.1 z.2) '' (E ×ˢ E) := by
  ext r
  constructor
  · rintro ⟨x, hx, y, hy, hr⟩
    exact ⟨(x, y), ⟨hx, hy⟩, hr⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hr⟩
    exact ⟨x, hx, y, hy, hr⟩
theorem distanceSet_isCompact {E : Set X} (hE : IsCompact E) :
    IsCompact (distanceSet E) := by
  rw [distanceSet_eq_image]
  exact (hE.prod hE).image (continuous_fst.dist continuous_snd)
theorem distanceSet_mono {E F : Set X} (h : E ⊆ F) :
    distanceSet E ⊆ distanceSet F := by
  rintro r ⟨x, hx, y, hy, hr⟩
  exact ⟨x, h hx, y, h hy, hr⟩
theorem distanceSet_image_isometry {f : X → Y} (hf : Isometry f) (E : Set X) :
    distanceSet (f '' E) = distanceSet E := by
  ext r
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hr⟩
    exact ⟨x, hx, y, hy, (hf.dist_eq x y).symm.trans hr⟩
  · rintro ⟨x, hx, y, hy, hr⟩
    exact ⟨f x, mem_image_of_mem f hx, f y, mem_image_of_mem f hy,
      (hf.dist_eq x y).trans hr⟩
theorem positive_distance_of_isometric_model {E : Set X} {F : Set Y}
    {f : Y → X} (hf : Isometry f) (hFE : f '' F ⊆ E)
    (hF : 0 < volume (distanceSet F)) : 0 < volume (distanceSet E) := by
  rw [← distanceSet_image_isometry hf F] at hF
  exact hF.trans_le (measure_mono (distanceSet_mono hFE))
end Geometry
section Measures
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
theorem positive_volume_of_carried_measure (D : Set ℝ) (τ : Measure ℝ)
    (hmass : 0 < τ univ) (hcarried : τ Dᶜ = 0) (hac : τ ≪ volume) :
    0 < volume D := by
  by_contra h
  have hzero : volume D = 0 := le_antisymm (not_lt.mp h) bot_le
  have hτ : τ D = 0 := hac hzero
  have hz := measure_union_null hτ hcarried
  have : τ univ = 0 := by simpa only [union_compl_self] using hz
  exact (ne_of_gt hmass) this
public noncomputable def distanceWeight (a : ℝ) (z : X × X) : ℝ≥0∞ :=
  ENNReal.ofReal ((dist z.1 z.2) ^ (-a))
public noncomputable def weightedDistance (a : ℝ) (π : Measure (X × X)) : Measure ℝ :=
  Measure.map (fun z => dist z.1 z.2) (π.withDensity (distanceWeight a))
theorem weightedDistance_mass (a : ℝ) (π : Measure (X × X)) :
    weightedDistance a π univ = ∫⁻ z, distanceWeight a z ∂π := by
  rw [weightedDistance, Measure.map_apply (continuous_fst.dist continuous_snd).measurable
    MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
theorem weightedDistance_mass_bounds {a : ℝ} (ha : 0 ≤ a)
    (π : Measure (X × X)) [IsProbabilityMeasure π]
    {dmin dmax : ℝ} (hmin : 0 < dmin)
    (hsep : ∀ᵐ z ∂π, dmin ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ dmax) :
    ENNReal.ofReal (dmax ^ (-a)) ≤ weightedDistance a π univ ∧
      weightedDistance a π univ ≤ ENNReal.ofReal (dmin ^ (-a)) := by
  rw [weightedDistance_mass]
  constructor
  · calc
      ENNReal.ofReal (dmax ^ (-a)) = ∫⁻ _ : X × X,
        ENNReal.ofReal (dmax ^ (-a)) ∂π := by simp
      _ ≤ ∫⁻ z, distanceWeight a z ∂π := by
        apply lintegral_mono_ae
        filter_upwards [hsep] with z hz
        apply ENNReal.ofReal_le_ofReal
        exact Real.rpow_le_rpow_of_nonpos (hmin.trans_le hz.1) hz.2 (neg_nonpos.mpr ha)
  · calc
      (∫⁻ z, distanceWeight a z ∂π) ≤ ∫⁻ _ : X × X,
          ENNReal.ofReal (dmin ^ (-a)) ∂π := by
        apply lintegral_mono_ae
        filter_upwards [hsep] with z hz
        apply ENNReal.ofReal_le_ofReal
        exact Real.rpow_le_rpow_of_nonpos hmin hz.1 (neg_nonpos.mpr ha)
      _ = ENNReal.ofReal (dmin ^ (-a)) := by simp
theorem weightedDistance_positive_finite {a : ℝ} (ha : 0 ≤ a)
    (π : Measure (X × X)) [IsProbabilityMeasure π]
    {dmin dmax : ℝ} (hmin : 0 < dmin) (hmax : 0 < dmax)
    (hsep : ∀ᵐ z ∂π, dmin ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ dmax) :
    0 < weightedDistance a π univ ∧ weightedDistance a π univ < ∞ := by
  obtain ⟨hl, hu⟩ := weightedDistance_mass_bounds ha π hmin hsep
  exact ⟨(ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hmax _)).trans_le hl,
    hu.trans_lt ENNReal.ofReal_lt_top⟩
theorem weightedDistance_carried (a : ℝ) (π : Measure (X × X))
    {E : Set X} (hE : IsCompact E) (hcarrier : π (E ×ˢ E)ᶜ = 0) :
    weightedDistance a π (distanceSet E)ᶜ = 0 := by
  rw [weightedDistance, Measure.map_apply (continuous_fst.dist continuous_snd).measurable
    (distanceSet_isCompact hE).measurableSet.compl]
  apply withDensity_absolutelyContinuous π (distanceWeight a)
  apply measure_mono_null _ hcarrier
  intro z hz hzin
  exact hz ⟨z.1, hzin.1, z.2, hzin.2, rfl⟩
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem product_carried (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set X) (hμ : μ Eᶜ = 0) (hν : ν Eᶜ = 0) :
    (μ.prod ν) (E ×ˢ E)ᶜ = 0 := by
  have hleft : (μ.prod ν) (Eᶜ ×ˢ (univ : Set X)) = 0 := by
    simp [Measure.prod_prod, hμ]
  have hright : (μ.prod ν) ((univ : Set X) ×ˢ Eᶜ) = 0 := by
    simp [Measure.prod_prod, hν]
  apply measure_mono_null _ (measure_union_null hleft hright)
  intro z hz
  by_cases hx : z.1 ∈ E
  · exact Or.inr ⟨mem_univ _, fun hy => hz ⟨hx, hy⟩⟩
  · exact Or.inl ⟨hx, mem_univ _⟩
end Measures
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SphereModel
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public abbrev Sphere (d : ℕ) := Metric.sphere (0 : Space d) 1
public noncomputable def sphereMeasure (d : ℕ) : Measure (Sphere d) :=
  (volume : Measure (Space d)).toSphere
public instance sphereMeasure_finite (d : ℕ) : IsFiniteMeasure (sphereMeasure d) := by
  unfold sphereMeasure
  infer_instance
@[simp] theorem sphere_norm {d : ℕ} (w : Sphere d) : ‖(w : Space d)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using w.property
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.StationaryInverse
section
namespace OAI
namespace Falconer
open Polynomial
open scoped BigOperators
public noncomputable def sphereStationaryConstant (n : ℕ) : ℂ :=
  ((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) *
    Complex.exp (-(Real.pi : ℂ) * n / 4 * Complex.I)
theorem sphereStationaryConstant_ne_zero (n : ℕ) :
    sphereStationaryConstant n ≠ 0 := by
  apply mul_ne_zero
  · exact_mod_cast (Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi)
      ((n : ℝ) / 2)).ne'
  · exact Complex.exp_ne_zero _
public noncomputable def sphereDirectPolynomial (n j : ℕ) : Polynomial ℂ :=
  C (sphereStationaryConstant n / ((2 * Complex.I)^j * (j.factorial : ℂ))) *
    ∏ q ∈ Finset.range j,
      (X + C ((q : ℂ) * (q+1) - (n : ℂ) * ((n : ℂ)-2) / 4))
@[simp] theorem sphereDirectPolynomial_zero (n : ℕ) :
    sphereDirectPolynomial n 0 = C (sphereStationaryConstant n) := by
  simp [sphereDirectPolynomial]
public noncomputable def sphereInversePolynomial (n : ℕ) : ℕ → Polynomial ℂ
  | 0 => C ((sphereStationaryConstant n)⁻¹)
  | j+1 => C (-(sphereStationaryConstant n)⁻¹) *
      ∑ h ∈ Finset.range (j+1),
        sphereDirectPolynomial n (h+1) * sphereInversePolynomial n (j-h)
termination_by j => j
decreasing_by omega
@[simp] theorem sphereInversePolynomial_zero (n : ℕ) :
    sphereInversePolynomial n 0 = C ((sphereStationaryConstant n)⁻¹) := by
  rw [sphereInversePolynomial]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.PublishedQuadraticStationary
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped BigOperators ContDiff
public noncomputable def quadraticJetCoefficient {n : ℕ} (j : ℕ) (a : Space n → ℂ) : ℂ :=
  sphereStationaryConstant n / ((2 * Complex.I)^j * (j.factorial : ℂ)) *
    ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j] a) 0
@[simp] theorem quadraticJetCoefficient_zero {n : ℕ} (a : Space n → ℂ) :
    quadraticJetCoefficient 0 a = sphereStationaryConstant n * a 0 := by
  simp [quadraticJetCoefficient]
public def PublishedQuadraticStationary : Prop :=
  ∀ (n J : ℕ), 2 ≤ n → 1 ≤ J → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (a : Space n → ℂ), ContDiff ℝ ∞ a →
      tsupport a ⊆ Metric.closedBall (0 : Space n) 1 →
      ∀ B : ℝ, 0 ≤ B →
        (∀ k ≤ 2*J+n+1, ∀ x, ‖iteratedFDeriv ℝ k a x‖ ≤ B) →
        ∀ Λ : ℝ, 1 ≤ Λ →
          ‖((Λ ^ ((n : ℝ)/2) : ℝ) : ℂ) *
              (∫ x : Space n, Complex.exp (-(Complex.I*(Λ : ℂ)/2)*
                (‖x‖^2 : ℝ)) * a x) -
            ∑ j ∈ Finset.range J,
              ((Λ ^ (-(j : ℝ)) : ℝ) : ℂ) * quadraticJetCoefficient j a‖ ≤
            C * Λ ^ (-(J : ℝ)) * B
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Frostman.Capacity
section
namespace OAI
namespace PlanarFalconer
public inductive CapacityTree where
  | leaf (cap : ℝ)
  | node (cap : ℝ) (t₀ t₁ t₂ t₃ : CapacityTree)
public def CapacityTree.rootCapacity : CapacityTree → ℝ
  | .leaf c => c
  | .node c _ _ _ _ => c
public def CapacityTree.nonnegative : CapacityTree → Prop
  | .leaf c => 0 ≤ c
  | .node c t₀ t₁ t₂ t₃ =>
      0 ≤ c ∧ t₀.nonnegative ∧ t₁.nonnegative ∧ t₂.nonnegative ∧ t₃.nonnegative
public noncomputable def CapacityTree.effective : CapacityTree → ℝ
  | .leaf c => c
  | .node c t₀ t₁ t₂ t₃ => min c (t₀.effective+t₁.effective+t₂.effective+t₃.effective)
public inductive CutCost : CapacityTree → ℝ → Prop where
  | root (t : CapacityTree) : CutCost t t.rootCapacity
  | children {c t₀ t₁ t₂ t₃ z₀ z₁ z₂ z₃}
      (h₀ : CutCost t₀ z₀) (h₁ : CutCost t₁ z₁)
      (h₂ : CutCost t₂ z₂) (h₃ : CutCost t₃ z₃) :
      CutCost (.node c t₀ t₁ t₂ t₃) (z₀+z₁+z₂+z₃)
theorem effective_nonnegative {t : CapacityTree} (h : t.nonnegative) :
    0 ≤ t.effective := by
  induction t with
  | leaf c => exact h
  | node c t₀ t₁ t₂ t₃ ih₀ ih₁ ih₂ ih₃ =>
    obtain ⟨hc,h₀,h₁,h₂,h₃⟩ := h
    exact le_min hc (by linarith [ih₀ h₀,ih₁ h₁,ih₂ h₂,ih₃ h₃])
theorem split_four {c₀ c₁ c₂ c₃ m : ℝ}
    (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (hm : 0 ≤ m) (htotal : m ≤ c₀+c₁+c₂+c₃) :
    ∃ m₀ m₁ m₂ m₃ : ℝ,
      (0 ≤ m₀ ∧ m₀ ≤ c₀) ∧ (0 ≤ m₁ ∧ m₁ ≤ c₁) ∧
      (0 ≤ m₂ ∧ m₂ ≤ c₂) ∧ (0 ≤ m₃ ∧ m₃ ≤ c₃) ∧
      m₀+m₁+m₂+m₃ = m := by
  let s := c₀+c₁+c₂+c₃
  by_cases hs : s = 0
  · have hm0 : m = 0 := by dsimp [s] at hs; linarith
    exact ⟨0,0,0,0,⟨le_rfl,h₀⟩,⟨le_rfl,h₁⟩,⟨le_rfl,h₂⟩,⟨le_rfl,h₃⟩,by simp [hm0]⟩
  · have hspos : 0 < s := by dsimp [s] at *; positivity
    have hb (c : ℝ) (hc : 0 ≤ c) : 0 ≤ m*c/s ∧ m*c/s ≤ c := by
      constructor
      · positivity
      · apply (div_le_iff₀ hspos).mpr
        dsimp [s]
        nlinarith
    refine ⟨m*c₀/s,m*c₁/s,m*c₂/s,m*c₃/s,hb _ h₀,hb _ h₁,hb _ h₂,hb _ h₃,?_⟩
    field_simp
    dsimp [s]
public inductive Routes : CapacityTree → ℝ → Prop where
  | leaf {c m} (hm : 0 ≤ m) (hc : m ≤ c) : Routes (.leaf c) m
  | node {c t₀ t₁ t₂ t₃ m m₀ m₁ m₂ m₃}
      (hm : 0 ≤ m) (hc : m ≤ c) (hsum : m₀+m₁+m₂+m₃=m)
      (h₀ : Routes t₀ m₀) (h₁ : Routes t₁ m₁)
      (h₂ : Routes t₂ m₂) (h₃ : Routes t₃ m₃) :
      Routes (.node c t₀ t₁ t₂ t₃) m
theorem routes_of_le_effective (t : CapacityTree) (hn : t.nonnegative)
    (m : ℝ) (hm : 0 ≤ m) (hcap : m ≤ t.effective) : Routes t m := by
  induction t generalizing m with
  | leaf c => exact Routes.leaf hm hcap
  | node c t₀ t₁ t₂ t₃ ih₀ ih₁ ih₂ ih₃ =>
    obtain ⟨hc,hn₀,hn₁,hn₂,hn₃⟩ := hn
    obtain ⟨hmcap,hmsum⟩ := le_min_iff.mp hcap
    obtain ⟨m₀,m₁,m₂,m₃,⟨hp₀,hu₀⟩,⟨hp₁,hu₁⟩,⟨hp₂,hu₂⟩,⟨hp₃,hu₃⟩,hs⟩ :=
      split_four (effective_nonnegative hn₀) (effective_nonnegative hn₁)
        (effective_nonnegative hn₂) (effective_nonnegative hn₃) hm hmsum
    exact Routes.node hm hmcap hs (ih₀ hn₀ m₀ hp₀ hu₀) (ih₁ hn₁ m₁ hp₁ hu₁)
      (ih₂ hn₂ m₂ hp₂ hu₂) (ih₃ hn₃ m₃ hp₃ hu₃)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Frostman.Content
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Metric
open scoped ENNReal NNReal
public noncomputable def hausdorffContent {X : Type*} [EMetricSpace X] (s : ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : E ⊆ ⋃ n, U n), ∑' n, (Metric.ediam (U n))^s
theorem content_le_cover {X : Type*} [EMetricSpace X] (s : ℝ) (E : Set X)
    (U : ℕ → Set X) (hU : E ⊆ ⋃ n, U n) :
    hausdorffContent s E ≤ ∑' n, (Metric.ediam (U n))^s :=
  iInf_le_of_le U (iInf_le _ hU)
theorem cover_diameter_bound {X : Type*} [EMetricSpace X] {s : ℝ} (hs : 0 < s)
    (U : ℕ → Set X) {r : ℝ≥0∞}
    (hcost : (∑' n, (Metric.ediam (U n))^s) ≤ r^s) (n : ℕ) :
    Metric.ediam (U n) ≤ r := by
  apply (ENNReal.rpow_le_rpow_iff hs).mp
  exact (ENNReal.le_tsum n).trans hcost
theorem hausdorffMeasure_zero_of_content_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {s : ℝ} (hs : 0 < s) (E : Set X) (hzero : hausdorffContent s E = 0) :
    Measure.hausdorffMeasure s E = 0 := by
  rw [Measure.hausdorffMeasure_apply]
  apply le_antisymm _ bot_le
  refine iSup_le fun r => iSup_le fun hr => ?_
  apply le_of_forall_gt
  intro ε hε
  have hrpow : 0 < r^s := by positivity
  have hc : hausdorffContent s E < min ε (r^s) := by
    rw [hzero]
    exact lt_min hε hrpow
  obtain ⟨U,hU⟩ := iInf_lt_iff.mp hc
  obtain ⟨hcover,hcost⟩ := iInf_lt_iff.mp hU
  have hdiam : ∀ n, Metric.ediam (U n) ≤ r :=
    cover_diameter_bound hs U (hcost.le.trans (min_le_right _ _))
  calc
    _ ≤ ∑' n, ⨆ _ : (U n).Nonempty, (Metric.ediam (U n))^s :=
      iInf_le_of_le U (iInf_le_of_le hcover (iInf_le _ hdiam))
    _ ≤ ∑' n, (Metric.ediam (U n))^s :=
      ENNReal.tsum_le_tsum (fun _ => iSup_le fun _ => le_rfl)
    _ < ε := hcost.trans_le (min_le_left _ _)
theorem content_positive_of_lt_dimH {X : Type*} [EMetricSpace X]
    (E : Set X) {s : ℝ≥0} (hs : 0 < s) (hd : (s : ℝ≥0∞) < dimH E) :
    0 < hausdorffContent (s : ℝ) E := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  by_contra h
  have hc : hausdorffContent (s : ℝ) E = 0 := le_antisymm (not_lt.mp h) bot_le
  have hz := hausdorffMeasure_zero_of_content_zero (by exact_mod_cast hs) E hc
  have ht := hausdorffMeasure_of_lt_dimH hd
  rw [hz] at ht
  exact ENNReal.zero_ne_top ht
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Frostman.ContentBound
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Metric
open scoped ENNReal NNReal
theorem content_le_diameter {X : Type*} [EMetricSpace X]
    {s : ℝ} (hs : 0 < s) (E : Set X) :
    hausdorffContent s E ≤ (Metric.ediam E)^s := by
  classical
  let U : ℕ → Set X := fun n => if n = 0 then E else ∅
  have hcover : E ⊆ ⋃ n, U n := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨0,by simpa [U] using hx⟩
  calc
    hausdorffContent s E ≤ ∑' n, (Metric.ediam (U n))^s := content_le_cover s E U hcover
    _ = (Metric.ediam E)^s := by
      rw [tsum_eq_single 0]
      · simp [U]
      · intro n hn
        simp [U,hn,ENNReal.zero_rpow_of_pos hs]
theorem content_finite_of_bounded {X : Type*} [MetricSpace X]
    {s : ℝ} (hs : 0 < s) {E : Set X} (hE : Bornology.IsBounded E) :
    hausdorffContent s E < ∞ :=
  (content_le_diameter hs E).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hs.le hE.ediam_ne_top))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Model
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
public abbrev Plane := EuclideanSpace ℝ (Fin 2)
public def distanceSet (E : Set Plane) : Set ℝ :=
  {r | ∃ x ∈ E, ∃ y ∈ E, dist x y = r}
public def MainTarget : Prop :=
  ∀ E : Set Plane, IsCompact E → 1 < dimH E → 0 < volume (distanceSet E)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.DistanceSet
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
theorem distanceSet_eq_image (E : Set Plane) :
    distanceSet E = (fun z : Plane × Plane => dist z.1 z.2) '' (E ×ˢ E) := by
  ext r
  constructor
  · rintro ⟨x,hx,y,hy,hr⟩
    exact ⟨(x,y), ⟨hx,hy⟩, hr⟩
  · rintro ⟨⟨x,y⟩, ⟨hx,hy⟩,hr⟩
    exact ⟨x,hx,y,hy,hr⟩
theorem distanceSet_isCompact {E : Set Plane} (hE : IsCompact E) :
    IsCompact (distanceSet E) := by
  rw [distanceSet_eq_image]
  exact (hE.prod hE).image (continuous_fst.dist continuous_snd)
theorem distanceSet_measurable {E : Set Plane} (hE : IsCompact E) :
    MeasurableSet (distanceSet E) :=
  (distanceSet_isCompact hE).measurableSet
theorem positive_volume_of_carried_absolutelyContinuous
    (D : Set ℝ) (τ : Measure ℝ) (hmass : 0 < τ univ)
    (hcarried : τ Dᶜ = 0) (hac : τ ≪ volume) : 0 < volume D := by
  by_contra h
  have hzero : volume D = 0 := le_antisymm (not_lt.mp h) bot_le
  have hτ : τ D = 0 := hac hzero
  have hz := measure_union_null hτ hcarried
  have : τ univ = 0 := by simpa only [union_compl_self] using hz
  exact (ne_of_gt hmass) this
theorem distanceSet_positive_of_measure (E : Set Plane) (τ : Measure ℝ)
    (hmass : 0 < τ univ) (hcarried : τ (distanceSet E)ᶜ = 0) (hac : τ ≪ volume) :
    0 < volume (distanceSet E) :=
  positive_volume_of_carried_absolutelyContinuous (distanceSet E) τ hmass hcarried hac
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.DyadicGeometry
section
namespace OAI
namespace PlanarFalconer
open Set Metric
public structure DyadicSquare where
  x : ℝ
  y : ℝ
  side : ℝ
public def DyadicSquare.carrier (Q : DyadicSquare) : Set Plane :=
  {z | Q.x ≤ z 0 ∧ z 0 < Q.x + Q.side ∧
       Q.y ≤ z 1 ∧ z 1 < Q.y + Q.side}
public noncomputable def DyadicSquare.child (Q : DyadicSquare) (i j : Bool) : DyadicSquare :=
  ⟨Q.x + (if i then Q.side / 2 else 0),
   Q.y + (if j then Q.side / 2 else 0), Q.side / 2⟩
theorem DyadicSquare.child_side_pos (Q : DyadicSquare) (hQ : 0 < Q.side)
    (i j : Bool) : 0 < (Q.child i j).side := by
  dsimp [child]
  positivity
theorem DyadicSquare.measurable (Q : DyadicSquare) : MeasurableSet Q.carrier := by
  have h0 : Continuous (fun z : Plane => z 0) := (EuclideanSpace.proj 0).continuous
  have h1 : Continuous (fun z : Plane => z 1) := (EuclideanSpace.proj 1).continuous
  exact (isClosed_le continuous_const h0).measurableSet.inter
    ((isOpen_lt h0 continuous_const).measurableSet.inter
    ((isClosed_le continuous_const h1).measurableSet.inter
    (isOpen_lt h1 continuous_const).measurableSet))
theorem DyadicSquare.child_subset (Q : DyadicSquare) (hQ : 0 ≤ Q.side)
    (i j : Bool) : (Q.child i j).carrier ⊆ Q.carrier := by
  have halfSide_nonneg : 0 ≤ Q.side / 2 := div_nonneg hQ (by norm_num)
  intro z hz
  cases i <;> cases j <;>
    simp only [carrier, child, Bool.false_eq_true, ↓reduceIte,
      add_zero, mem_ofPred_eq] at * <;>
    refine ⟨by linarith [halfSide_nonneg], by linarith [halfSide_nonneg],
      by linarith [halfSide_nonneg], by linarith [halfSide_nonneg]⟩
theorem DyadicSquare.cover_children (Q : DyadicSquare) :
    Q.carrier = ((Q.child false false).carrier ∪ (Q.child false true).carrier) ∪
      ((Q.child true false).carrier ∪ (Q.child true true).carrier) := by
  ext z
  simp only [carrier, child, Bool.false_eq_true, ↓reduceIte,
    add_zero, mem_ofPred_eq, mem_union]
  constructor
  · intro hz
    by_cases hx : z 0 < Q.x + Q.side / 2 <;>
      by_cases hy : z 1 < Q.y + Q.side / 2
    · exact Or.inl (Or.inl ⟨hz.1,hx,hz.2.2.1,hy⟩)
    · exact Or.inl (Or.inr ⟨hz.1,hx,by linarith,by linarith [hz.2.2.2]⟩)
    · exact Or.inr (Or.inl ⟨by linarith,by linarith [hz.2.1],hz.2.2.1,hy⟩)
    · exact Or.inr (Or.inr ⟨by linarith,by linarith [hz.2.1],
        by linarith,by linarith [hz.2.2.2]⟩)
  · intro hz
    rcases hz with (hz | hz) | (hz | hz) <;>
      refine ⟨by linarith [hz.1,hz.2.1], by linarith [hz.1,hz.2.1],
        by linarith [hz.2.2.1,hz.2.2.2], by linarith [hz.2.2.1,hz.2.2.2]⟩
theorem DyadicSquare.children_disjoint (Q : DyadicSquare)
    {i j i' j' : Bool} (h : (i,j) ≠ (i',j')) :
    Disjoint (Q.child i j).carrier (Q.child i' j').carrier := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  cases i <;> cases j <;> cases i' <;> cases j' <;>
    simp_all only [carrier, child, Bool.false_eq_true, ↓reduceIte,
      add_zero, mem_ofPred_eq, ne_eq, not_true_eq_false] <;> linarith
theorem DyadicSquare.dist_le (Q : DyadicSquare) (hQ : 0 ≤ Q.side)
    {z w : Plane} (hz : z ∈ Q.carrier) (hw : w ∈ Q.carrier) :
    dist z w ≤ 2 * Q.side := by
  have h0 : |z 0 - w 0| ≤ Q.side := by
    apply abs_le.mpr; constructor <;> linarith [hz.1,hz.2.1,hw.1,hw.2.1]
  have h1 : |z 1 - w 1| ≤ Q.side := by
    apply abs_le.mpr; constructor <;>
      linarith [hz.2.2.1,hz.2.2.2,hw.2.2.1,hw.2.2.2]
  have hs := EuclideanSpace.dist_sq_eq z w
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs] at hs
  have hs0 := sq_le_sq₀ (abs_nonneg _) hQ |>.mpr h0
  have hs1 := sq_le_sq₀ (abs_nonneg _) hQ |>.mpr h1
  rw [sq_abs] at hs0 hs1
  nlinarith [dist_nonneg (x := z) (y := w)]
theorem DyadicSquare.ediam_le (Q : DyadicSquare) (hQ : 0 ≤ Q.side) :
    ediam Q.carrier ≤ ENNReal.ofReal (2 * Q.side) := by
  apply Metric.ediam_le
  intro z hz w hw
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (Q.dist_le hQ hz hw)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Frostman.GeometricCapacity
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
public noncomputable def contentOuter {X : Type*} [EMetricSpace X]
    (s : ℝ) (hs : 0 < s) : OuterMeasure X :=
  OuterMeasure.ofFunction (fun U => (ediam U)^s)
    (by simp [ENNReal.zero_rpow_of_pos hs])
theorem contentOuter_apply {X : Type*} [EMetricSpace X]
    {s : ℝ} (hs : 0 < s) (U : Set X) :
    contentOuter s hs U = hausdorffContent s U := by
  rw [contentOuter, OuterMeasure.ofFunction_apply]
  rfl
theorem content_union_le {X : Type*} [EMetricSpace X]
    {s : ℝ} (hs : 0 < s) (U V : Set X) :
    hausdorffContent s (U ∪ V) ≤ hausdorffContent s U + hausdorffContent s V := by
  simpa only [← contentOuter_apply hs] using (measure_union_le (μ := contentOuter s hs) U V)
@[simp] theorem content_empty {X : Type*} [EMetricSpace X]
    {s : ℝ} (hs : 0 < s) : hausdorffContent s (∅ : Set X) = 0 := by
  rw [← contentOuter_apply hs]
  exact measure_empty
public noncomputable def occupiedCapacity (E : Set Plane) (s : ℝ) (Q : DyadicSquare) : ℝ := by
  classical
  exact if (E ∩ Q.carrier).Nonempty then Q.side ^ s else 0
public noncomputable def geometricTree (E : Set Plane) (s : ℝ) (Q : DyadicSquare) :
    ℕ → CapacityTree
  | 0 => .leaf (occupiedCapacity E s Q)
  | K+1 => .node (occupiedCapacity E s Q)
      (geometricTree E s (Q.child false false) K)
      (geometricTree E s (Q.child false true) K)
      (geometricTree E s (Q.child true false) K)
      (geometricTree E s (Q.child true true) K)
theorem occupiedCapacity_nonneg (E : Set Plane) (s : ℝ)
    (Q : DyadicSquare) (hQ : 0 ≤ Q.side) : 0 ≤ occupiedCapacity E s Q := by
  unfold occupiedCapacity
  split_ifs <;> positivity
theorem geometricTree_nonnegative (E : Set Plane) (s : ℝ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (K : ℕ) :
    (geometricTree E s Q K).nonnegative := by
  induction K generalizing Q with
  | zero => exact occupiedCapacity_nonneg E s Q hQ.le
  | succ K ih =>
    exact ⟨occupiedCapacity_nonneg E s Q hQ.le,
      ih _ (Q.child_side_pos hQ _ _), ih _ (Q.child_side_pos hQ _ _),
      ih _ (Q.child_side_pos hQ _ _), ih _ (Q.child_side_pos hQ _ _)⟩
theorem content_le_occupiedCapacity (E : Set Plane) {s : ℝ} (hs : 0 < s)
    (Q : DyadicSquare) (hQ : 0 < Q.side) :
    hausdorffContent s (E ∩ Q.carrier) ≤
      ENNReal.ofReal ((2 : ℝ)^s * occupiedCapacity E s Q) := by
  classical
  by_cases h : (E ∩ Q.carrier).Nonempty
  · rw [occupiedCapacity, if_pos h, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hQ.le]
    calc
      hausdorffContent s (E ∩ Q.carrier) ≤ (ediam (E ∩ Q.carrier))^s :=
        content_le_diameter hs _
      _ ≤ (ENNReal.ofReal (2 * Q.side))^s :=
        ENNReal.rpow_le_rpow ((ediam_mono inter_subset_right).trans (Q.ediam_le hQ.le)) hs.le
      _ = ENNReal.ofReal ((2 * Q.side)^s) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le]
  · rw [not_nonempty_iff_eq_empty.mp h, content_empty hs,
      occupiedCapacity, if_neg h, mul_zero, ENNReal.ofReal_zero]
theorem content_le_children (E : Set Plane) {s : ℝ} (hs : 0 < s)
    (Q : DyadicSquare) :
    hausdorffContent s (E ∩ Q.carrier) ≤
      hausdorffContent s (E ∩ (Q.child false false).carrier) +
      hausdorffContent s (E ∩ (Q.child false true).carrier) +
      hausdorffContent s (E ∩ (Q.child true false).carrier) +
      hausdorffContent s (E ∩ (Q.child true true).carrier) := by
  rw [Q.cover_children, inter_union_distrib_left,
    inter_union_distrib_left, inter_union_distrib_left]
  exact (content_union_le hs _ _).trans (by
    have h0 := content_union_le hs (E ∩ (Q.child false false).carrier)
      (E ∩ (Q.child false true).carrier)
    have h1 := content_union_le hs (E ∩ (Q.child true false).carrier)
      (E ∩ (Q.child true true).carrier)
    simpa only [add_assoc] using add_le_add h0 h1)
theorem content_le_geometric_effective (E : Set Plane) {s : ℝ} (hs : 0 < s)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (K : ℕ) :
    hausdorffContent s (E ∩ Q.carrier) ≤
      ENNReal.ofReal ((2 : ℝ)^s * (geometricTree E s Q K).effective) := by
  induction K generalizing Q with
  | zero => exact content_le_occupiedCapacity E hs Q hQ
  | succ K ih =>
    have hn (i j : Bool) := effective_nonnegative
      (geometricTree_nonnegative E s (Q.child i j) (Q.child_side_pos hQ i j) K)
    have hsum := add_le_add
      (add_le_add (add_le_add (ih _ (Q.child_side_pos hQ false false))
        (ih _ (Q.child_side_pos hQ false true)))
        (ih _ (Q.child_side_pos hQ true false)))
        (ih _ (Q.child_side_pos hQ true true))
    have hcost := (content_le_children E hs Q).trans hsum
    simp only [geometricTree, CapacityTree.effective]
    have h00 := hn false false
    have h01 := hn false true
    have h10 := hn true false
    have h11 := hn true true
    have hadd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        ENNReal.ofReal ((2 : ℝ)^s * (a+b)) =
          ENNReal.ofReal ((2 : ℝ)^s*a) + ENNReal.ofReal ((2 : ℝ)^s*b) := by
      intro a b ha hb
      rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    by_cases h : occupiedCapacity E s Q ≤
        (geometricTree E s (Q.child false false) K).effective +
        (geometricTree E s (Q.child false true) K).effective +
        (geometricTree E s (Q.child true false) K).effective +
        (geometricTree E s (Q.child true true) K).effective
    · rw [min_eq_left h]
      exact content_le_occupiedCapacity E hs Q hQ
    · rw [min_eq_right (le_of_not_ge h), hadd _ _ (by positivity) h11,
        hadd _ _ (by positivity) h10, hadd _ _ h00 h01]
      exact hcost
theorem exists_uniform_geometric_routes (E : Set Plane) (hE : IsCompact E)
    {s : ℝ≥0} (hs : 0 < s) (hd : (s : ℝ≥0∞) < dimH E)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (hEQ : E ⊆ Q.carrier) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, Routes (geometricTree E s Q K) c := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hp := content_positive_of_lt_dimH E hs hd
  have hf := content_finite_of_bounded hs' hE.isBounded
  have hF : 0 < (2 : ℝ)^(s : ℝ) := by positivity
  let c := (hausdorffContent (s : ℝ) E).toReal / (2 : ℝ)^(s : ℝ)
  have hc : 0 < c := div_pos (ENNReal.toReal_pos (ne_of_gt hp) (ne_of_lt hf)) hF
  refine ⟨c,hc,fun K => routes_of_le_effective _
    (geometricTree_nonnegative E s Q hQ K) c hc.le ?_⟩
  have hb := content_le_geometric_effective E hs' Q hQ K
  rw [inter_eq_left.mpr hEQ] at hb
  have hn := effective_nonnegative (geometricTree_nonnegative E s Q hQ K)
  have hr := ENNReal.toReal_mono (by simp :
    ENNReal.ofReal ((2 : ℝ)^(s : ℝ) * (geometricTree E s Q K).effective) ≠ ∞) hb
  rw [ENNReal.toReal_ofReal (mul_nonneg hF.le hn)] at hr
  exact (div_le_iff₀ hF).mpr (by simpa only [mul_comm] using hr)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.DyadicMeasure
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
public noncomputable def DyadicSquare.descendant (Q : DyadicSquare) :
    List (Bool × Bool) → DyadicSquare
  | [] => Q
  | (i,j) :: p => (Q.child i j).descendant p
theorem DyadicSquare.descendant_side_pos (Q : DyadicSquare) (hQ : 0 < Q.side)
    (p : List (Bool × Bool)) : 0 < (Q.descendant p).side := by
  induction p generalizing Q with
  | nil => exact hQ
  | cons a p ih => exact ih _ (Q.child_side_pos hQ a.1 a.2)
theorem DyadicSquare.descendant_subset (Q : DyadicSquare) (hQ : 0 < Q.side)
    (p : List (Bool × Bool)) : (Q.descendant p).carrier ⊆ Q.carrier := by
  induction p generalizing Q with
  | nil => exact Subset.rfl
  | cons a p ih =>
    exact (ih _ (Q.child_side_pos hQ a.1 a.2)).trans (Q.child_subset hQ.le a.1 a.2)
theorem measure_zero_of_disjoint_carrier {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {A B : Set X} (hAB : Disjoint A B) (hμ : μ Bᶜ = 0) :
    μ A = 0 :=
  measure_mono_null (fun _ hx hy => Set.disjoint_left.mp hAB hx hy) hμ
theorem four_measures_on_branch (Q : DyadicSquare)
    (μ : Bool → Bool → Measure Plane)
    (hμ : ∀ i j, μ i j (Q.child i j).carrierᶜ = 0)
    (i j : Bool) {A : Set Plane} (hA : A ⊆ (Q.child i j).carrier) :
    (μ false false + μ false true + μ true false + μ true true) A = μ i j A := by
  have hz (k l : Bool) (h : (i,j) ≠ (k,l)) : μ k l A = 0 :=
    measure_zero_of_disjoint_carrier _ ((Q.children_disjoint h).mono_left hA) (hμ k l)
  cases i <;> cases j <;>
    simp only [Measure.add_apply] <;>
    simp [hz false false, hz false true, hz true false, hz true true]
public def DyadicMassBounds (s : ℝ) (Q : DyadicSquare) (K : ℕ) (μ : Measure Plane) : Prop :=
  ∀ p : List (Bool × Bool), p.length ≤ K →
    μ (Q.descendant p).carrier ≤ ENNReal.ofReal ((Q.descendant p).side ^ s)
theorem routes_mass_bounds {t : CapacityTree} {m : ℝ} (h : Routes t m) :
    0 ≤ m ∧ m ≤ t.rootCapacity := by
  cases h with
  | leaf hm hc => exact ⟨hm,hc⟩
  | node hm hc _ _ _ _ _ => exact ⟨hm,hc⟩
theorem measure_from_geometric_routes (E : Set Plane) (s : ℝ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (K : ℕ) (m : ℝ)
    (hroute : Routes (geometricTree E s Q K) m) :
    ∃ μ : Measure Plane, μ univ = ENNReal.ofReal m ∧
      μ (E ∩ Q.carrier)ᶜ = 0 ∧ DyadicMassBounds s Q K μ := by
  classical
  induction K generalizing Q m with
  | zero =>
    have hm := (routes_mass_bounds hroute).1
    have hc : m ≤ occupiedCapacity E s Q := (routes_mass_bounds hroute).2
    by_cases h : (E ∩ Q.carrier).Nonempty
    · obtain ⟨x,hx⟩ := h
      refine ⟨ENNReal.ofReal m • Measure.dirac x, by simp, ?_, ?_⟩
      · simp [Measure.smul_apply, hx]
      · intro p hp
        have : p = [] := by cases p <;> simp_all
        subst p
        change (ENNReal.ofReal m • Measure.dirac x) Q.carrier ≤ ENNReal.ofReal (Q.side^s)
        rw [occupiedCapacity, if_pos ⟨x,hx⟩] at hc
        simpa [Measure.smul_apply, Measure.dirac_apply' _ Q.measurable, hx.2] using
          ENNReal.ofReal_le_ofReal hc
    · have hm0 : m = 0 := by rw [occupiedCapacity, if_neg h] at hc; linarith
      refine ⟨0,by simp [hm0],by simp,?_⟩
      intro p hp
      simp
  | succ K ih =>
    cases hroute with
    | node hm hc hsum hr00 hr01 hr10 hr11 =>
      obtain ⟨μ00,hm00,hc00,hb00⟩ := ih _ (Q.child_side_pos hQ false false) _ hr00
      obtain ⟨μ01,hm01,hc01,hb01⟩ := ih _ (Q.child_side_pos hQ false true) _ hr01
      obtain ⟨μ10,hm10,hc10,hb10⟩ := ih _ (Q.child_side_pos hQ true false) _ hr10
      obtain ⟨μ11,hm11,hc11,hb11⟩ := ih _ (Q.child_side_pos hQ true true) _ hr11
      let μ : Bool → Bool → Measure Plane := fun i j =>
        if i then (if j then μ11 else μ10) else (if j then μ01 else μ00)
      have hcarry : ∀ i j, μ i j (E ∩ (Q.child i j).carrier)ᶜ = 0 := by
        intro i j; cases i <;> cases j <;> assumption
      have hchild : ∀ i j, μ i j (Q.child i j).carrierᶜ = 0 := by
        intro i j
        exact measure_mono_null (compl_subset_compl.mpr inter_subset_right) (hcarry i j)
      have hparent : ∀ i j, μ i j (E ∩ Q.carrier)ᶜ = 0 := by
        intro i j
        apply measure_mono_null _ (hcarry i j)
        exact compl_subset_compl.mpr (inter_subset_inter_right E (Q.child_subset hQ.le i j))
      have hbounds : ∀ i j, DyadicMassBounds s (Q.child i j) K (μ i j) := by
        intro i j; cases i <;> cases j <;> assumption
      let ν := μ00 + μ01 + μ10 + μ11
      have hmass : ν univ = ENNReal.ofReal m := by
        simp only [ν, Measure.add_apply, hm00,hm01,hm10,hm11]
        rw [← ENNReal.ofReal_add (routes_mass_bounds hr00).1 (routes_mass_bounds hr01).1,
          ← ENNReal.ofReal_add (add_nonneg (routes_mass_bounds hr00).1
            (routes_mass_bounds hr01).1) (routes_mass_bounds hr10).1,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg (routes_mass_bounds hr00).1
            (routes_mass_bounds hr01).1) (routes_mass_bounds hr10).1)
            (routes_mass_bounds hr11).1, hsum]
      refine ⟨ν,hmass,?_,?_⟩
      · change (μ false false + μ false true + μ true false + μ true true) _ = 0
        simp only [Measure.add_apply, hparent, add_zero]
      · intro p hp
        cases p with
        | nil =>
          have hcap : occupiedCapacity E s Q ≤ Q.side^s := by
            unfold occupiedCapacity; split_ifs
            · exact le_rfl
            · positivity
          exact (measure_mono (subset_univ _)).trans (hmass ▸ ENNReal.ofReal_le_ofReal
            (hc.trans hcap))
        | cons a p =>
          change (μ false false + μ false true + μ true false + μ true true)
            ((Q.child a.1 a.2).descendant p).carrier ≤ _
          rw [four_measures_on_branch Q μ hchild a.1 a.2
            ((Q.child a.1 a.2).descendant_subset (Q.child_side_pos hQ a.1 a.2) p)]
          exact hbounds a.1 a.2 p (by simpa using Nat.le_of_succ_le_succ hp)
theorem exists_dyadic_probability_sequence (E : Set Plane) (hE : IsCompact E)
    {s : ℝ≥0} (hs : 0 < s) (hd : (s : ℝ≥0∞) < dimH E)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (hEQ : E ⊆ Q.carrier) :
    ∃ c : ℝ, 0 < c ∧ ∃ ζ : ℕ → ProbabilityMeasure Plane,
      ∀ K, (ζ K : Measure Plane) Eᶜ = 0 ∧
        ∀ p : List (Bool × Bool), p.length ≤ K →
          (ζ K : Measure Plane) (Q.descendant p).carrier ≤
            ENNReal.ofReal (c⁻¹ * (Q.descendant p).side^(s : ℝ)) := by
  classical
  obtain ⟨c,hc,hr⟩ := exists_uniform_geometric_routes E hE hs hd Q hQ hEQ
  choose μ hmass hcarry hb using fun K =>
    measure_from_geometric_routes E s Q hQ K c (hr K)
  have hprob (K : ℕ) : IsProbabilityMeasure (ENNReal.ofReal c⁻¹ • μ K) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, hmass K,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one]
  let ζ : ℕ → ProbabilityMeasure Plane := fun K => ⟨ENNReal.ofReal c⁻¹ • μ K,hprob K⟩
  refine ⟨c,hc,ζ,fun K => ⟨?_,?_⟩⟩
  · have he : μ K Eᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr inter_subset_left) (hcarry K)
    simp [ζ, Measure.smul_apply, he]
  · intro p hp
    change (ENNReal.ofReal c⁻¹ • μ K) _ ≤ _
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (hb K p hp) _
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.DyadicPacking
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
public def dyadicPaths : ℕ → Finset (List (Bool × Bool))
  | 0 => {[]}
  | n+1 => Finset.univ.biUnion fun a : Bool × Bool =>
      (dyadicPaths n).image (List.cons a)
@[simp] theorem mem_dyadicPaths (n : ℕ) (p : List (Bool × Bool)) :
    p ∈ dyadicPaths n ↔ p.length = n := by
  induction n generalizing p with
  | zero => simp [dyadicPaths]
  | succ n ih =>
    cases p with
    | nil => simp [dyadicPaths]
    | cons a p => simp [dyadicPaths, ih]
theorem DyadicSquare.descendant_side (Q : DyadicSquare) (p : List (Bool × Bool)) :
    (Q.descendant p).side = Q.side / (2 : ℝ)^p.length := by
  induction p generalizing Q with
  | nil => simp [descendant]
  | cons a p ih =>
    simp only [descendant, ih, child, List.length_cons, pow_succ]
    ring
theorem DyadicSquare.descendants_disjoint (Q : DyadicSquare) (hQ : 0 < Q.side)
    {p q : List (Bool × Bool)} (hlen : p.length = q.length) (hne : p ≠ q) :
    Disjoint (Q.descendant p).carrier (Q.descendant q).carrier := by
  induction p generalizing Q q with
  | nil =>
    have : q = [] := by cases q <;> simp_all
    exact (hne this.symm).elim
  | cons a p ih =>
    cases q with
    | nil => simp at hlen
    | cons b q =>
      by_cases hab : a = b
      · subst b
        exact ih _ (Q.child_side_pos hQ a.1 a.2) (by simpa using hlen)
          (by intro he; exact hne (he ▸ rfl))
      · exact (Q.children_disjoint hab).mono
          ((Q.child a.1 a.2).descendant_subset (Q.child_side_pos hQ a.1 a.2) p)
          ((Q.child b.1 b.2).descendant_subset (Q.child_side_pos hQ b.1 b.2) q)
theorem DyadicSquare.mem_descendant_at_depth (Q : DyadicSquare) (n : ℕ)
    {z : Plane} (hz : z ∈ Q.carrier) :
    ∃ p ∈ dyadicPaths n, z ∈ (Q.descendant p).carrier := by
  induction n generalizing Q with
  | zero => exact ⟨[],by simp, hz⟩
  | succ n ih =>
    have step (i j : Bool) (hz : z ∈ (Q.child i j).carrier) :
        ∃ p ∈ dyadicPaths (n+1), z ∈ (Q.descendant p).carrier := by
      obtain ⟨p,hp,hz⟩ := ih _ hz
      exact ⟨(i,j) :: p,by simpa using hp,hz⟩
    rw [Q.cover_children] at hz
    rcases hz with (hz | hz) | (hz | hz)
    · exact step false false hz
    · exact step false true hz
    · exact step true false hz
    · exact step true true hz
public def DyadicSquare.box (Q : DyadicSquare) : Set (ℝ × ℝ) :=
  Ico Q.x (Q.x+Q.side) ×ˢ Ico Q.y (Q.y+Q.side)
public def pairToPlane (z : ℝ × ℝ) : Plane := WithLp.toLp 2 ![z.1,z.2]
@[simp] theorem pairToPlane_mem (Q : DyadicSquare) (z : ℝ × ℝ) :
    pairToPlane z ∈ Q.carrier ↔ z ∈ Q.box := by
  simp only [pairToPlane, DyadicSquare.carrier, DyadicSquare.box,
    mem_ofPred_eq, mem_prod, mem_Ico,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  tauto
theorem DyadicSquare.box_measurable (Q : DyadicSquare) : MeasurableSet Q.box :=
  measurableSet_Ico.prod measurableSet_Ico
theorem DyadicSquare.box_area (Q : DyadicSquare) :
    (volume.prod volume) Q.box = ENNReal.ofReal Q.side * ENNReal.ofReal Q.side := by
  simp [box, Measure.prod_prod, Real.volume_Ico]
theorem DyadicSquare.boxes_disjoint (Q : DyadicSquare) (hQ : 0 < Q.side)
    {p q : List (Bool × Bool)} (hlen : p.length = q.length) (hne : p ≠ q) :
    Disjoint (Q.descendant p).box (Q.descendant q).box := by
  apply Set.disjoint_left.mpr
  intro z hp hq
  exact Set.disjoint_left.mp (Q.descendants_disjoint hQ hlen hne)
    ((pairToPlane_mem _ _).mpr hp) ((pairToPlane_mem _ _).mpr hq)
theorem plane_coordinate_dist_le (z x : Plane) (i : Fin 2) :
    |z i - x i| ≤ dist z x := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le z x i
theorem box_subset_of_meets_ball (Q : DyadicSquare) (x : Plane) {r w : ℝ}
    (hside : Q.side = w) (hr : r ≤ w)
    (hmeet : (Q.carrier ∩ ball x r).Nonempty) :
    Q.box ⊆ Icc (x 0-2*w) (x 0+2*w) ×ˢ Icc (x 1-2*w) (x 1+2*w) := by
  obtain ⟨z,hz,hball⟩ := hmeet
  have h0 := (plane_coordinate_dist_le z x 0).trans_lt hball
  have h1 := (plane_coordinate_dist_le z x 1).trans_lt hball
  have hx0 := abs_lt.mp h0
  have hx1 := abs_lt.mp h1
  intro u hu
  simp only [DyadicSquare.box, mem_prod, mem_Ico] at hu
  simp only [DyadicSquare.carrier, mem_ofPred_eq] at hz
  simp only [mem_prod, mem_Icc]
  rw [hside] at hz hu
  constructor <;> constructor <;> linarith [hu.1.1,hu.1.2,hu.2.1,hu.2.2,
    hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,hx0.1,hx0.2,hx1.1,hx1.2]
public noncomputable def cellsMeeting (Q : DyadicSquare) (n : ℕ) (x : Plane) (r : ℝ) :
    Finset (List (Bool × Bool)) := by
  classical
  exact (dyadicPaths n).filter fun p =>
    ((Q.descendant p).carrier ∩ ball x r).Nonempty
theorem dyadic_ball_card_le (Q : DyadicSquare) (hQ : 0 < Q.side)
    (n : ℕ) (x : Plane) {r : ℝ} (hr : r ≤ Q.side/(2 : ℝ)^n) :
    (cellsMeeting Q n x r).card ≤ 16 := by
  classical
  let S := (dyadicPaths n).filter fun p =>
    ((Q.descendant p).carrier ∩ ball x r).Nonempty
  let w := Q.side/(2 : ℝ)^n
  have hw : 0 < w := by dsimp [w]; positivity
  have hlen {path : List (Bool × Bool)} (hp : path ∈ S) : path.length = n :=
    (mem_dyadicPaths n path).mp (Finset.mem_filter.mp hp).1
  have hside {path : List (Bool × Bool)} (hp : path ∈ S) :
      (Q.descendant path).side = w := by
    rw [Q.descendant_side, hlen hp]
  have hdis : PairwiseDisjoint (S : Set (List (Bool × Bool)))
      (fun p => (Q.descendant p).box) := by
    intro p hp q hq hpq
    exact Q.boxes_disjoint hQ ((hlen hp).trans (hlen hq).symm) hpq
  have harea : (∑ p ∈ S, ENNReal.ofReal w * ENNReal.ofReal w) ≤
      ENNReal.ofReal (4*w) * ENNReal.ofReal (4*w) := by
    calc
      _ = ∑ p ∈ S, (volume.prod volume) (Q.descendant p).box := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [DyadicSquare.box_area, hside hp]
      _ = (volume.prod volume) (⋃ p ∈ S, (Q.descendant p).box) :=
        (measure_biUnion_finset hdis (fun p _ => (Q.descendant p).box_measurable)).symm
      _ ≤ (volume.prod volume)
          (Icc (x 0-2*w) (x 0+2*w) ×ˢ Icc (x 1-2*w) (x 1+2*w)) := by
        apply measure_mono
        intro u hu
        obtain ⟨p,hp,hu⟩ := mem_iUnion₂.mp hu
        exact box_subset_of_meets_ball _ x (hside hp) hr
          (Finset.mem_filter.mp hp).2 hu
      _ = _ := by
        rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
        congr 2 <;> ring
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) harea
  simp only [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal hw.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*w)] at hreal
  have hcard : (S.card : ℝ) ≤ 16 := by
    by_contra h
    have hpos := mul_pos (show 0 < (S.card : ℝ)-16 by linarith) (mul_pos hw hw)
    nlinarith [hreal]
  exact_mod_cast hcard
theorem dyadic_ball_measure_le (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) (hcarry : μ Q.carrierᶜ = 0)
    (s C : ℝ) (hC : 0 ≤ C) (n : ℕ)
    (hb : ∀ p : List (Bool × Bool), p.length = n →
      μ (Q.descendant p).carrier ≤ ENNReal.ofReal (C*(Q.descendant p).side^s))
    (x : Plane) {r : ℝ} (hr : r ≤ Q.side/(2 : ℝ)^n) :
    μ (ball x r) ≤ ENNReal.ofReal (16*C*(Q.side/(2 : ℝ)^n)^s) := by
  classical
  let S := (dyadicPaths n).filter fun p =>
    ((Q.descendant p).carrier ∩ ball x r).Nonempty
  have hcover : ball x r ⊆ (⋃ p ∈ S, (Q.descendant p).carrier) ∪ Q.carrierᶜ := by
    intro z hz
    by_cases hQz : z ∈ Q.carrier
    · obtain ⟨p,hp,hzp⟩ := Q.mem_descendant_at_depth n hQz
      exact Or.inl (mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,⟨z,hzp,hz⟩⟩,hzp⟩)
    · exact Or.inr hQz
  calc
    μ (ball x r) ≤ μ ((⋃ p ∈ S, (Q.descendant p).carrier) ∪ Q.carrierᶜ) := measure_mono hcover
    _ ≤ μ (⋃ p ∈ S, (Q.descendant p).carrier) + μ Q.carrierᶜ := measure_union_le _ _
    _ = μ (⋃ p ∈ S, (Q.descendant p).carrier) := by rw [hcarry, add_zero]
    _ ≤ ∑ p ∈ S, μ (Q.descendant p).carrier := measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ S, ENNReal.ofReal (C*(Q.side/(2 : ℝ)^n)^s) := by
      apply Finset.sum_le_sum
      intro p hp
      have hl := (mem_dyadicPaths n p).mp (Finset.mem_filter.mp hp).1
      simpa only [Q.descendant_side, hl] using hb p hl
    _ ≤ (16 : ℝ≥0∞) * ENNReal.ofReal (C*(Q.side/(2 : ℝ)^n)^s) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_left (by exact_mod_cast dyadic_ball_card_le Q hQ n x hr) _
    _ = _ := by
      rw [show (16 : ℝ≥0∞) = ENNReal.ofReal (16 : ℝ) by norm_num,
        ← ENNReal.ofReal_mul' (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))]
      congr 1
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.WeakLimit
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem compact_carried_probabilities (E : Set Plane) (hE : IsCompact E) :
    IsCompact {μ : ProbabilityMeasure Plane | (μ : Measure Plane) Eᶜ = 0} := by
  have compactBound := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (u := fun _ => 0) (K := fun _ => E) tendsto_const_nhds (fun _ => hE)
    (Or.inr monotone_const)
  simpa only [le_zero_iff, forall_const, ProbabilityMeasure.null_iff_toMeasure_null]
    using compactBound
theorem exists_carried_weak_subsequence (E : Set Plane) (hE : IsCompact E)
    (μ : ℕ → ProbabilityMeasure Plane) (hμ : ∀ K, (μ K : Measure Plane) Eᶜ = 0) :
    ∃ ζ : ProbabilityMeasure Plane, (ζ : Measure Plane) Eᶜ = 0 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ζ) :=
  (compact_carried_probabilities E hE).tendsto_subseq hμ
theorem weak_limit_ball_bound (μ : ℕ → ProbabilityMeasure Plane)
    (ζ : ProbabilityMeasure Plane) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : Tendsto (μ ∘ φ) atTop (𝓝 ζ))
    (x : Plane) (r : ℝ) (B : ℝ≥0∞)
    (hbound : ∀ᶠ K in atTop, (μ K : Measure Plane) (ball x r) ≤ B) :
    (ζ : Measure Plane) (ball x r) ≤ B := by
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (G := ball x r) isOpen_ball
  apply h.trans
  have hb := hφ.tendsto_atTop.eventually hbound
  exact (liminf_le_liminf hb).trans_eq (liminf_const B)
theorem frostman_of_eventual_ball_bounds (E : Set Plane) (hE : IsCompact E)
    (μ : ℕ → ProbabilityMeasure Plane) (hμ : ∀ K, (μ K : Measure Plane) Eᶜ = 0)
    (s C : ℝ)
    (hbound : ∀ x : Plane, ∀ r > 0, ∀ᶠ K in atTop,
      (μ K : Measure Plane) (ball x r) ≤ ENNReal.ofReal (C*r^s)) :
    ∃ ζ : ProbabilityMeasure Plane, (ζ : Measure Plane) Eᶜ = 0 ∧
      ∀ x : Plane, ∀ r > 0,
        (ζ : Measure Plane) (ball x r) ≤ ENNReal.ofReal (C*r^s) := by
  obtain ⟨ζ,hζ,φ,hφ,hlim⟩ := exists_carried_weak_subsequence E hE μ hμ
  exact ⟨ζ,hζ,fun x r hr => weak_limit_ball_bound μ ζ φ hφ hlim x r _ (hbound x r hr)⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Frostman.Frostman
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem exists_containing_square (E : Set Plane) (hE : IsCompact E) :
    ∃ Q : DyadicSquare, 0 < Q.side ∧ E ⊆ Q.carrier := by
  obtain ⟨R,hR,hbound⟩ := hE.isBounded.exists_pos_norm_lt
  refine ⟨⟨-R,-R,2*R⟩,by positivity,?_⟩
  intro z hz
  have h0 : |z 0| < R := (PiLp.norm_apply_le z 0).trans_lt (hbound z hz)
  have h1 : |z 1| < R := (PiLp.norm_apply_le z 1).trans_lt (hbound z hz)
  obtain ⟨h0l,h0r⟩ := abs_lt.mp h0
  obtain ⟨h1l,h1r⟩ := abs_lt.mp h1
  change -R ≤ z 0 ∧ z 0 < -R+2*R ∧ -R ≤ z 1 ∧ z 1 < -R+2*R
  exact ⟨h0l.le,by linarith,h1l.le,by linarith⟩
theorem exists_dyadic_scale {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hrL : r ≤ L) :
    ∃ n : ℕ, r ≤ L/(2 : ℝ)^n ∧ L/(2 : ℝ)^n < 2*r := by
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hr hL) ((div_le_one hL).mpr hrL)
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)
  have hh := (div_le_iff₀ hL).mp hhi
  have hl := (lt_div_iff₀ hL).mp hlo
  simp only [div_pow, one_pow, pow_succ] at hh hl
  refine ⟨n,by simpa only [one_div, mul_comm, ← div_eq_mul_inv] using hh,?_⟩
  have heq : 1/(2 : ℝ)^n*(1/2)*L = (L/(2 : ℝ)^n)/2 := by ring
  rw [heq] at hl
  linarith
theorem eventual_ball_bounds_of_dyadic (Q : DyadicSquare) (hQ : 0 < Q.side)
    (s : ℝ) (hs : 0 < s) (c : ℝ) (hc : 0 < c)
    (μ : ℕ → ProbabilityMeasure Plane)
    (hcarry : ∀ K, (μ K : Measure Plane) Q.carrierᶜ = 0)
    (hb : ∀ K, ∀ p : List (Bool × Bool), p.length ≤ K →
      (μ K : Measure Plane) (Q.descendant p).carrier ≤
        ENNReal.ofReal (c⁻¹*(Q.descendant p).side^s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Plane, ∀ r > 0, ∀ᶠ K in atTop,
      (μ K : Measure Plane) (ball x r) ≤ ENNReal.ofReal (C*r^s) := by
  let C := max (16*c⁻¹*(2 : ℝ)^s) (Q.side^s)⁻¹
  have hside : 0 < Q.side^s := Real.rpow_pos_of_pos hQ s
  have hC : 0 < C := (inv_pos.mpr hside).trans_le (le_max_right _ _)
  refine ⟨C,hC,fun x r hr => ?_⟩
  by_cases hrQ : r ≤ Q.side
  · obtain ⟨n,hrn,hnr⟩ := exists_dyadic_scale hQ hr hrQ
    filter_upwards [eventually_ge_atTop n] with K hK
    have hball := dyadic_ball_measure_le Q hQ (μ K) (hcarry K) s c⁻¹
      (by positivity) n (fun p hp => hb K p (hp ▸ hK)) x hrn
    apply hball.trans (ENNReal.ofReal_le_ofReal ?_)
    have hp := Real.rpow_le_rpow (by positivity : 0 ≤ Q.side/(2 : ℝ)^n) hnr.le hs.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le] at hp
    calc
      16*c⁻¹*(Q.side/(2 : ℝ)^n)^s ≤ 16*c⁻¹*((2 : ℝ)^s*r^s) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (16*c⁻¹*(2 : ℝ)^s)*r^s := by ring
      _ ≤ C*r^s := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · apply Filter.Eventually.of_forall
    intro K
    have hpow := Real.rpow_le_rpow hQ.le (le_of_not_ge hrQ) hs.le
    have hlarge : 1 ≤ C*r^s := by
      calc
        1 = (Q.side^s)⁻¹ * Q.side^s := (inv_mul_cancel₀ hside.ne').symm
        _ ≤ (Q.side^s)⁻¹*r^s := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ C*r^s := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    calc
      (μ K : Measure Plane) (ball x r) ≤ (μ K : Measure Plane) univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (C*r^s) := by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hlarge
theorem frostman_probability (E : Set Plane) (hE : IsCompact E)
    {s : ℝ≥0} (hs : 0 < s) (hd : (s : ℝ≥0∞) < dimH E) :
    ∃ ζ : ProbabilityMeasure Plane, (ζ : Measure Plane) Eᶜ = 0 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : Plane, ∀ r > 0,
        (ζ : Measure Plane) (ball x r) ≤ ENNReal.ofReal (C*r^(s : ℝ)) := by
  obtain ⟨Q,hQ,hEQ⟩ := exists_containing_square E hE
  obtain ⟨c,hc,μ,hμ⟩ := exists_dyadic_probability_sequence E hE hs hd Q hQ hEQ
  have hcarry : ∀ K, (μ K : Measure Plane) Q.carrierᶜ = 0 := fun K =>
    measure_mono_null (compl_subset_compl.mpr hEQ) (hμ K).1
  obtain ⟨C,hC,hball⟩ := eventual_ball_bounds_of_dyadic Q hQ s
    (by exact_mod_cast hs) c hc μ hcarry (fun K => (hμ K).2)
  obtain ⟨ζ,hζ,hbound⟩ := frostman_of_eventual_ball_bounds E hE μ (fun K => (hμ K).1) s C hball
  exact ⟨ζ,hζ,C,hC,hbound⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.Energy
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
public def BallBound (μ : Measure Plane) (s C : ℝ) : Prop :=
  ∀ x : Plane, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^s)
theorem noAtoms_of_ball_bound (μ : Measure Plane) {s C : ℝ}
    (hs : 0 < s) (hb : BallBound μ s C) : NullSingletonClass μ := by
  constructor
  intro x
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (C*r^s)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun r : ℝ => ENNReal.ofReal (C*r^s)) := ENNReal.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_rpow_const hs.le))
    simpa [Real.zero_rpow hs.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (singleton_subset_iff.mpr (mem_ball_self hr))).trans (hb x r hr)
public noncomputable def rieszPotential (μ : Measure Plane) (u : ℝ) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y, (edist x y)^(-u) ∂μ
public noncomputable def rieszEnergy (μ : Measure Plane) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, rieszPotential μ u x ∂μ
public noncomputable def energyScale (n : ℕ) : ℝ := (1/2 : ℝ)^n
public noncomputable def energyMajorantTerm (x : Plane) (u : ℝ) (n : ℕ) : Plane → ℝ≥0∞ :=
  (ball x (2*energyScale n)).indicator
    (fun _ => ENNReal.ofReal ((energyScale n/2)^(-u)))
theorem energyScale_pos (n : ℕ) : 0 < energyScale n := by
  unfold energyScale
  positivity
theorem riesz_kernel_majorant (x y : Plane) {u : ℝ} (hu : 0 < u) (hxy : x ≠ y) :
    (edist x y)^(-u) ≤ 1 + ∑' n : ℕ, energyMajorantTerm x u n y := by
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
    have hpoint : (edist x y)^(-u) ≤ energyMajorantTerm x u n y := by
      rw [heq, energyMajorantTerm, indicator_of_mem hball]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
        (div_pos (energyScale_pos n) (by norm_num)) hlo'.le (by linarith))
    rw [heq] at hpoint
    exact hpoint.trans ((ENNReal.le_tsum (f := fun index : ℕ =>
      energyMajorantTerm x u index y) n).trans (le_add_left le_rfl))
theorem energy_scale_identity (n : ℕ) (u s C : ℝ) :
    (energyScale n/2)^(-u) * (C*(2*energyScale n)^s) =
      ((1/2 : ℝ)^(-u)*C*2^s) * ((1/2 : ℝ)^(s-u))^n := by
  have ha : (0 : ℝ) < 1/2 := by norm_num
  have hn := energyScale_pos n
  have hadd : (energyScale n)^(-u)*(energyScale n)^s = (energyScale n)^(s-u) := by
    rw [← Real.rpow_add hn]
    congr 1
    ring
  have hpow : (energyScale n)^(s-u) = ((1/2 : ℝ)^(s-u))^n := by
    rw [energyScale, ← Real.rpow_natCast_mul ha.le, mul_comm,
      Real.rpow_mul_natCast ha.le]
  rw [show energyScale n/2 = energyScale n*(1/2) by ring,
    Real.mul_rpow hn.le ha.le,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn.le]
  calc
    _ = ((1/2 : ℝ)^(-u)*C*2^s) * ((energyScale n)^(-u)*(energyScale n)^s) := by ring
    _ = _ := by rw [hadd,hpow]
theorem energy_term_integral_le (μ : Measure Plane) {s C : ℝ}
    (hb : BallBound μ s C) (x : Plane) (u : ℝ) (n : ℕ) :
    (∫⁻ y, energyMajorantTerm x u n y ∂μ) ≤
      ENNReal.ofReal ((1/2 : ℝ)^(-u)*C*2^s) *
        (ENNReal.ofReal ((1/2 : ℝ)^(s-u)))^n := by
  rw [energyMajorantTerm, lintegral_indicator_const measurableSet_ball]
  calc
    _ ≤ ENNReal.ofReal ((energyScale n/2)^(-u)) *
        ENNReal.ofReal (C*(2*energyScale n)^s) :=
      mul_le_mul_right (hb x _ (mul_pos (by norm_num) (energyScale_pos n))) _
    _ = ENNReal.ofReal (((1/2 : ℝ)^(-u)*C*2^s) * ((1/2 : ℝ)^(s-u))^n) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg
        (div_nonneg (energyScale_pos n).le (by norm_num)) _), energy_scale_identity]
    _ = _ := by
      rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (by positivity)]
theorem riesz_potential_uniform_bound (μ : Measure Plane) [IsFiniteMeasure μ]
    {s C u : ℝ} (hu : 0 < u) (hus : u < s) (hb : BallBound μ s C) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ x, rieszPotential μ u x ≤ B := by
  let := noAtoms_of_ball_bound μ (hu.trans hus) hb
  let a : ℝ≥0∞ := ENNReal.ofReal ((1/2 : ℝ)^(s-u))
  let D : ℝ≥0∞ := ENNReal.ofReal ((1/2 : ℝ)^(-u)*C*2^s)
  have ha : a < 1 := by
    exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hus))
  have hsum : (∑' n : ℕ, a^n) < ∞ := tsum_geometric_lt_top.mpr ha
  refine ⟨μ univ + D * ∑' n : ℕ, a^n,
    ENNReal.add_lt_top.mpr ⟨measure_lt_top μ univ,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum⟩,?_⟩
  intro x
  have hm (n : ℕ) : Measurable (energyMajorantTerm x u n) :=
    measurable_const.indicator measurableSet_ball
  have hxy : ∀ᵐ y ∂μ, x ≠ y := by
    rw [ae_iff]
    simp
  calc
    rieszPotential μ u x ≤ ∫⁻ y, 1 + ∑' n : ℕ, energyMajorantTerm x u n y ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hxy] with y hy
      exact riesz_kernel_majorant x y hu hy
    _ = μ univ + ∑' n : ℕ, ∫⁻ y, energyMajorantTerm x u n y ∂μ := by
      rw [lintegral_add_left measurable_const, lintegral_tsum (fun n => (hm n).aemeasurable)]
      simp
    _ ≤ μ univ + ∑' n : ℕ, D*a^n :=
      add_le_add_right (ENNReal.tsum_le_tsum (fun n => energy_term_integral_le μ hb x u n)) _
    _ = _ := by rw [ENNReal.tsum_mul_left]
theorem rieszEnergy_lt_top_of_ball_bound (μ : Measure Plane) [IsFiniteMeasure μ]
    {s C u : ℝ} (hu : 0 < u) (hus : u < s) (hb : BallBound μ s C) :
    rieszEnergy μ u < ∞ := by
  obtain ⟨B,hB,hpot⟩ := riesz_potential_uniform_bound μ hu hus hb
  calc
    rieszEnergy μ u ≤ ∫⁻ _ : Plane, B ∂μ := lintegral_mono hpot
    _ = B * μ univ := lintegral_const B
    _ < ∞ := ENNReal.mul_lt_top hB (measure_lt_top μ univ)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.GaussianRepresentation
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
theorem inverse_power_gaussian_integral {d u k : ℝ}
    (hd : 0 < d) (hu : 0 < u) (hk : 0 < k) :
    d^(-u) = k^(u/2) / Real.Gamma (u/2) *
      ∫ a : ℝ in Ioi 0, a^(u/2-1) * Real.exp (-(k*a*d^2)) := by
  have hg : 0 < Real.Gamma (u/2) := Real.Gamma_pos_of_pos (by positivity)
  have hdu : 0 < d^u := Real.rpow_pos_of_pos hd _
  have hku : 0 < k^(u/2) := Real.rpow_pos_of_pos hk _
  have hp : (d^2)^(u/2) = d^u := by
    rw [← Real.rpow_natCast_mul hd.le]
    congr 1
    ring
  have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by positivity : 0 < u/2) (mul_pos hk (sq_pos_of_pos hd))
  have he : (fun a : ℝ => a^(u/2-1)*Real.exp (-(k*a*d^2))) =
      (fun a : ℝ => a^(u/2-1)*Real.exp (-((k*d^2)*a))) := by
    funext a
    congr 2
    ring
  rw [he,hi,Real.div_rpow (by norm_num) (mul_nonneg hk.le (sq_nonneg d)),
    Real.one_rpow,Real.mul_rpow hk.le (sq_nonneg d),hp,Real.rpow_neg hd.le]
  field_simp [hg.ne', hdu.ne', hku.ne']
theorem source_inverse_power_gaussian_integral {d u : ℝ} (hd : 0 < d) (hu : 0 < u) :
    d^(-u) = Real.pi^(u/2) / Real.Gamma (u/2) *
      ∫ a : ℝ in Ioi 0, a^(u/2-1) * Real.exp (-(Real.pi*a*d^2)) :=
  inverse_power_gaussian_integral hd hu Real.pi_pos
theorem gaussian_mixture_integrable {d u k : ℝ}
    (hd : 0 < d) (hu : 0 < u) (hk : 0 < k) :
    IntegrableOn (fun a : ℝ => a^(u/2-1)*Real.exp (-(k*a*d^2))) (Ioi 0) volume := by
  by_contra h
  have hi := inverse_power_gaussian_integral hd hu hk
  rw [integral_undef h,mul_zero] at hi
  exact (Real.rpow_pos_of_pos hd (-u)).ne' hi
public noncomputable def gaussianQuadratic (μ : Measure Plane) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Plane × Plane, ENNReal.ofReal (Real.exp (-(Real.pi*a*(dist z.1 z.2)^2))) ∂μ.prod μ
theorem rieszEnergy_eq_prod (μ : Measure Plane) [SFinite μ] (u : ℝ) :
    rieszEnergy μ u = ∫⁻ z : Plane × Plane, (edist z.1 z.2)^(-u) ∂μ.prod μ := by
  unfold rieszEnergy rieszPotential
  exact lintegral_lintegral (by fun_prop)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.FourierPairing
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory ProbabilityTheory ComplexConjugate
open scoped ENNReal NNReal RealInnerProductSpace
public noncomputable def reflectedMeasure (μ : Measure Plane) : Measure Plane := μ.map (fun x => -x)
public instance reflectedMeasure_finite (μ : Measure Plane) [IsFiniteMeasure μ] :
    IsFiniteMeasure (reflectedMeasure μ) := by unfold reflectedMeasure; infer_instance
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.FourierLebesgue
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory ComplexConjugate
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
public noncomputable def sourceFourier (μ : Measure V) (ξ : V) : ℂ :=
  charFun μ ((-(2 * Real.pi)) • ξ)
theorem sourceFourier_integral_swap (μ : Measure V) [IsFiniteMeasure μ]
    (f : V → ℂ) (hf : Integrable f) :
    (∫ ξ, f ξ * sourceFourier μ ξ) = ∫ x, 𝓕 f x ∂μ := by
  have hi : Integrable (fun z : V × V =>
      f z.1 * Complex.exp (⟪z.2, (-(2*Real.pi)) • z.1⟫ * Complex.I))
      (volume.prod μ) := by
    apply (hf.norm.comp_fst μ).mono
    · exact hf.aestronglyMeasurable.comp_fst.mul (by fun_prop)
    · filter_upwards with z
      simp [Complex.norm_exp]
  simp only [sourceFourier, charFun_apply, ← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [inner_smul_right, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, smul_eq_mul, real_inner_comm x ξ]
  ring_nf
theorem sourceFourier_difference (μ : Measure V) [IsFiniteMeasure μ] (ξ : V) :
    sourceFourier (μ ∗ μ.map (fun x => -x)) ξ = (‖sourceFourier μ ξ‖^2 : ℂ) := by
  have hr := charFun_map_smul (μ := μ) (-1 : ℝ) ((-(2*Real.pi)) • ξ)
  simp only [neg_one_smul, charFun_neg] at hr
  rw [sourceFourier, charFun_conv, hr, Complex.mul_conj]
  exact_mod_cast Complex.normSq_eq_norm_sq _
theorem gaussian_lebesgue_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : V => Real.exp (-b * ‖ξ‖^2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := V) (b := (b : ℂ)) hb 0 (0 : V)
  simpa [Complex.norm_exp, ← Complex.ofReal_pow] using h.norm
theorem source_gaussian_fourier {b : ℝ} (hb : 0 < b) (x : V) :
    𝓕 (fun ξ : V => (Real.exp (-b * ‖ξ‖^2) : ℂ)) x =
      ((Real.pi / b)^(Module.finrank ℝ V / 2 : ℝ) *
        Real.exp (-(Real.pi^2 / b) * ‖x‖^2) : ℝ) := by
  have he : (fun ξ : V => (Real.exp (-b * ‖ξ‖^2) : ℂ)) =
      (fun ξ : V => Complex.exp (-(b : ℂ) * ‖ξ‖^2)) := by
    funext ξ
    push_cast
    rfl
  rw [he, fourier_gaussian_innerProductSpace (b := (b : ℂ)) hb,
    Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.ofReal_cpow (by positivity)]
  push_cast
  congr 1
  congr 1
  ring
theorem gaussian_lebesgue_square (μ : Measure V) [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0 < b) :
    (∫ ξ : V, Real.exp (-b * ‖ξ‖^2) * ‖sourceFourier μ ξ‖^2) =
      (Real.pi/b)^(Module.finrank ℝ V / 2 : ℝ) *
        ∫ x, ∫ y, Real.exp (-(Real.pi^2/b) * ‖x-y‖^2) ∂μ ∂μ := by
  let ρ := μ ∗ μ.map (fun x => -x)
  have hf : Integrable (fun ξ : V => (Real.exp (-b * ‖ξ‖^2) : ℂ)) :=
    (gaussian_lebesgue_integrable (V := V) hb).ofReal
  have h := sourceFourier_integral_swap ρ _ hf
  simp only [ρ, sourceFourier_difference, source_gaussian_fourier hb] at h
  have hconv : (∫ z : V, Real.exp (-(Real.pi^2/b) * ‖z‖^2) ∂ρ) =
      ∫ x, ∫ y, Real.exp (-(Real.pi^2/b) * ‖x-y‖^2) ∂μ ∂μ := by
    rw [show ρ = μ ∗ μ.map (fun x => -x) from rfl, integral_conv]
    · apply integral_congr_ae
      filter_upwards with x
      rw [integral_map (by fun_prop) (by fun_prop)]
      simp only [sub_eq_add_neg]
    · apply (integrable_const (1 : ℝ)).mono (by fun_prop)
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_one]
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (sq_nonneg _) hb.le)) (sq_nonneg _)
  have hc : (∫ ξ : V, (Real.exp (-b * ‖ξ‖^2) * ‖sourceFourier μ ξ‖^2 : ℝ)) =
      ∫ x, (Real.pi/b)^(Module.finrank ℝ V / 2 : ℝ) *
        Real.exp (-(Real.pi^2/b) * ‖x‖^2) ∂ρ := by
    apply Complex.ofReal_injective
    simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, integral_complex_ofReal] using h
  rw [hc, integral_const_mul, hconv]
theorem source_scaled_gaussian_identity (μ : Measure V) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 < a) :
    (∫ x, ∫ y, Real.exp (-(Real.pi*a*‖x-y‖^2)) ∂μ ∂μ) =
      a^(-(Module.finrank ℝ V : ℝ)/2) *
        ∫ ξ : V, Real.exp (-Real.pi*‖ξ‖^2/a) * ‖sourceFourier μ ξ‖^2 := by
  have h := gaussian_lebesgue_square μ (div_pos Real.pi_pos ha)
  have h₁ : Real.pi / (Real.pi/a) = a := by field_simp
  have h₂ : Real.pi^2 / (Real.pi/a) = Real.pi*a := by field_simp
  rw [h₁,h₂] at h
  have he : (fun ξ : V => Real.exp (-(Real.pi/a)*‖ξ‖^2)*‖sourceFourier μ ξ‖^2) =
      (fun ξ : V => Real.exp (-Real.pi*‖ξ‖^2/a)*‖sourceFourier μ ξ‖^2) := by
    funext ξ
    congr 2
    ring
  rw [he] at h
  rw [h, neg_div, Real.rpow_neg ha.le, ← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos ha _).ne', one_mul]
  simp only [neg_mul, mul_assoc]
theorem gaussian_sourceFourier_integrable (μ : Measure V) [IsFiniteMeasure μ]
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun ξ : V => Real.exp (-b*‖ξ‖^2)*‖sourceFourier μ ξ‖^2) := by
  apply ((gaussian_lebesgue_integrable (V := V) hb).mul_const ((μ.real univ)^2)).mono
  · unfold sourceFourier
    fun_prop
  · filter_upwards with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le _) 2
theorem source_scaled_gaussian_lintegral (μ : Measure V) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 0 < a) :
    (∫⁻ z : V × V, ENNReal.ofReal (Real.exp (-(Real.pi*a*‖z.1-z.2‖^2))) ∂μ.prod μ) =
      ENNReal.ofReal (a^(-(Module.finrank ℝ V : ℝ)/2)) *
        ∫⁻ ξ : V, ENNReal.ofReal (Real.exp (-Real.pi*‖ξ‖^2/a)) *
          ENNReal.ofReal (‖sourceFourier μ ξ‖^2) := by
  have hi : Integrable (fun z : V × V => Real.exp (-(Real.pi*a*‖z.1-z.2‖^2)))
      (μ.prod μ) := by
    apply (integrable_const (1 : ℝ)).mono (by fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hf : Integrable (fun ξ : V => Real.exp (-Real.pi*‖ξ‖^2/a)*‖sourceFourier μ ξ‖^2) := by
    convert gaussian_sourceFourier_integrable μ (div_pos Real.pi_pos ha) using 1
    funext ξ
    congr 2
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by filter_upwards with z; positivity),
    integral_prod _ hi, source_scaled_gaussian_identity μ ha,
    ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hf (by filter_upwards with ξ; positivity)]
  congr 1
  apply lintegral_congr
  intro ξ
  exact ENNReal.ofReal_mul (Real.exp_pos _).le
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.MellinGaussian
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem lintegral_Ioi_inv (g : ℝ → ℝ≥0∞) :
    (∫⁻ t : ℝ in Ioi 0, g t) =
      ∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal ((a^2)⁻¹) * g a⁻¹ := by
  have him : (fun a : ℝ => a⁻¹) '' Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (inv_pos.mpr (show 0 < a from ha) : 0 < a⁻¹)
    · intro ht
      exact ⟨t⁻¹, (show 0 < t⁻¹ from inv_pos.mpr ht), inv_inv t⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul
    (f := fun a : ℝ => a⁻¹) (f' := fun a => -(a^2)⁻¹)
    measurableSet_Ioi
    (fun a ha => (hasDerivAt_inv (ne_of_gt ha)).hasDerivWithinAt)
    (fun a _ b _ hab => inv_injective hab) g
  rw [him] at h
  simpa only [abs_neg, abs_inv, abs_pow, sq_abs] using h
theorem inverse_mellin_power {a : ℝ} (ha : 0 < a) (v : ℝ) :
    (a^2)⁻¹ * (a⁻¹)^(v-1) = a^(-v-1) := by
  rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le,
    ← Real.rpow_two, ← Real.rpow_neg ha.le, ← Real.rpow_add ha]
  congr 1
  ring
theorem inverse_gaussian_mellin {v k : ℝ} (hv : 0 < v) (hk : 0 < k) :
    (∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (a^(-v-1)*Real.exp (-k/a))) =
      ENNReal.ofReal ((1/k)^v * Real.Gamma v) := by
  have hi : IntegrableOn (fun t : ℝ => t^(v-1)*Real.exp (-(k*t))) (Ioi 0) := by
    by_contra hn
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hv hk
    rw [integral_undef hn] at h
    exact (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hk) v) (Real.Gamma_pos_of_pos hv)).ne' h.symm
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t : ℝ => t^(v-1)*Real.exp (-(k*t))) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hv hk,
    ofReal_integral_eq_lintegral_ofReal hi hnon]
  conv_rhs => rw [lintegral_Ioi_inv]
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with a ha
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, inverse_mellin_power ha]
  congr 1
  congr 1
  ring_nf
theorem lintegral_Ioi_power_eq_top (v : ℝ) :
    (∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (a^v)) = ∞ := by
  by_contra hn
  have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun a : ℝ => a^v) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with a ha
    exact Real.rpow_nonneg ha.le _
  have hi := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnon).mp hn
  exact not_integrableOn_Ioi_rpow v hi
theorem source_kernel_gaussian_mixture_all {d u : ℝ} (hd : 0 ≤ d) (hu : 0 < u) :
    (ENNReal.ofReal d)^(-u) =
      ENNReal.ofReal (Real.pi^(u/2)/Real.Gamma (u/2)) *
        ∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (a^(u/2-1)) *
          ENNReal.ofReal (Real.exp (-(Real.pi*a*d^2))) := by
  rcases eq_or_lt_of_le hd with hzero | hpos
  · subst d
    simp only [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hu),
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, neg_zero, Real.exp_zero,
      ENNReal.ofReal_one, mul_one, lintegral_Ioi_power_eq_top]
    have hc : 0 < ENNReal.ofReal (Real.pi^(u/2)/Real.Gamma (u/2)) := by
      apply ENNReal.ofReal_pos.mpr
      exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
    exact (ENNReal.mul_top hc.ne').symm
  · have hi := gaussian_mixture_integrable hpos hu Real.pi_pos
    have hnon : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        (fun a : ℝ => a^(u/2-1)*Real.exp (-(Real.pi*a*d^2))) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with a ha
      exact mul_nonneg (Real.rpow_nonneg ha.le _) (Real.exp_pos _).le
    rw [ENNReal.ofReal_rpow_of_pos hpos,
      source_inverse_power_gaussian_integral hpos hu, ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hi hnon]
    congr 1
    apply lintegral_congr
    intro a
    exact ENNReal.ofReal_mul' (Real.exp_pos _).le
theorem source_mellin_coefficient {d : ℝ} (hd : 0 < d) (n u : ℝ) :
    (1/(Real.pi*d^2))^((n-u)/2) * Real.Gamma ((n-u)/2) =
      ((1/Real.pi)^((n-u)/2) * Real.Gamma ((n-u)/2)) * d^(u-n) := by
  have hp : (d^2)^((n-u)/2) = d^(n-u) := by
    rw [← Real.rpow_natCast_mul hd.le]
    congr 1
    ring
  rw [show 1/(Real.pi*d^2) = (1/Real.pi)*(d^2)⁻¹ by ring,
    Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity), hp,
    ← Real.rpow_neg hd.le]
  rw [show -(n-u) = u-n by ring]
  ring
theorem source_weight_gaussian_mixture {d : ℝ} (hd : 0 < d) {n u : ℝ} (hun : u < n) :
    (∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (a^(u/2-1)) *
      ENNReal.ofReal (a^(-n/2)) * ENNReal.ofReal (Real.exp (-Real.pi*d^2/a))) =
      ENNReal.ofReal ((1/Real.pi)^((n-u)/2) * Real.Gamma ((n-u)/2)) *
        ENNReal.ofReal (d^(u-n)) := by
  have h := inverse_gaussian_mellin (v := (n-u)/2) (k := Real.pi*d^2)
    (by linarith) (by positivity)
  rw [source_mellin_coefficient hd n u, ENNReal.ofReal_mul (by positivity)] at h
  rw [← h]
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with a ha
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _), ← Real.rpow_add ha,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _)]
  congr 2
  · congr 1
    ring
  · congr 1
    ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.FourierEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
public noncomputable def rieszEnergyOn (μ : Measure V) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : V × V, (edist z.1 z.2)^(-u) ∂μ.prod μ
public noncomputable def gaussianQuadraticOn (μ : Measure V) (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : V × V, ENNReal.ofReal (Real.exp (-(Real.pi*a*‖z.1-z.2‖^2))) ∂μ.prod μ
public noncomputable def sourceEnergyConstant (n u : ℝ) : ℝ :=
  (Real.pi^(u/2)/Real.Gamma (u/2)) *
    ((1/Real.pi)^((n-u)/2) * Real.Gamma ((n-u)/2))
theorem sourceEnergyConstant_pos {n u : ℝ} (hu : 0 < u) (hun : u < n) :
    0 < sourceEnergyConstant n u := by
  unfold sourceEnergyConstant
  apply mul_pos
  · exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))
  · exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))
theorem rieszEnergyOn_gaussian_mixture (μ : Measure V) [IsFiniteMeasure μ]
    {u : ℝ} (hu : 0 < u) :
    rieszEnergyOn μ u = ENNReal.ofReal (Real.pi^(u/2)/Real.Gamma (u/2)) *
      ∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (a^(u/2-1)) * gaussianQuadraticOn μ a := by
  let F : ℝ → V × V → ℝ≥0∞ := fun a z => ENNReal.ofReal (a^(u/2-1)) *
    ENNReal.ofReal (Real.exp (-(Real.pi*a*‖z.1-z.2‖^2)))
  calc
    rieszEnergyOn μ u = ∫⁻ z : V × V,
        ENNReal.ofReal (Real.pi^(u/2)/Real.Gamma (u/2)) *
          (∫⁻ a : ℝ in Ioi 0, F a z) ∂μ.prod μ := by
      apply lintegral_congr
      intro z
      rw [edist_dist, dist_eq_norm]
      exact source_kernel_gaussian_mixture_all (norm_nonneg _) hu
    _ = ENNReal.ofReal (Real.pi^(u/2)/Real.Gamma (u/2)) *
        ∫⁻ z : V × V, (∫⁻ a : ℝ in Ioi 0, F a z) ∂μ.prod μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.pi^(u/2)/Real.Gamma (u/2)) *
        ∫⁻ a : ℝ in Ioi 0, ∫⁻ z : V × V, F a z ∂μ.prod μ := by
      congr 1
      apply lintegral_lintegral_swap
      have hm : Measurable (fun z : (V × V) × ℝ => F z.2 z.1) := by
        dsimp [F]
        fun_prop
      exact hm.aemeasurable
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro a
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
theorem source_fourier_energy_identity
    (μ : Measure V) [IsFiniteMeasure μ] {u : ℝ}
    (hu : 0 < u) (hun : u < Module.finrank ℝ V) :
    rieszEnergyOn μ u = ENNReal.ofReal (sourceEnergyConstant (Module.finrank ℝ V) u) *
      ∫⁻ ξ : V, ENNReal.ofReal (‖sourceFourier μ ξ‖^2) *
        ENNReal.ofReal (‖ξ‖^(u-Module.finrank ℝ V)) := by
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by exact_mod_cast hu.trans hun)
  let n : ℝ := Module.finrank ℝ V
  let A : ℝ → ℝ≥0∞ := fun a => ENNReal.ofReal (a^(u/2-1)) * ENNReal.ofReal (a^(-n/2))
  let G : ℝ → V → ℝ≥0∞ := fun a ξ =>
    ENNReal.ofReal (Real.exp (-Real.pi*‖ξ‖^2/a))
  let H : V → ℝ≥0∞ := fun ξ => ENNReal.ofReal (‖sourceFourier μ ξ‖^2)
  let D : ℝ≥0∞ := ENNReal.ofReal ((1/Real.pi)^((n-u)/2) * Real.Gamma ((n-u)/2))
  have hscale : (∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (a^(u/2-1)) * gaussianQuadraticOn μ a) =
      ∫⁻ a : ℝ in Ioi 0, ∫⁻ ξ : V, A a * G a ξ * H ξ := by
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with a ha
    rw [gaussianQuadraticOn, source_scaled_gaussian_lintegral μ ha, ← mul_assoc]
    exact (lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).symm.trans
        (lintegral_congr (fun ξ => by simp only [A,G,H,n,mul_assoc]))
  have hswap : (∫⁻ a : ℝ in Ioi 0, ∫⁻ ξ : V, A a * G a ξ * H ξ) =
      ∫⁻ ξ : V, ∫⁻ a : ℝ in Ioi 0, A a * G a ξ * H ξ := by
    apply lintegral_lintegral_swap
    have hm : Measurable (fun z : ℝ × V => A z.1 * G z.1 z.2 * H z.2) := by
      dsimp [A,G,H,sourceFourier]
      fun_prop
    exact hm.aemeasurable
  have hweight : (∫⁻ ξ : V, ∫⁻ a : ℝ in Ioi 0, A a * G a ξ * H ξ) =
      D * ∫⁻ ξ : V, H ξ * ENNReal.ofReal (‖ξ‖^(u-n)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    have hne : ∀ᵐ ξ : V ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with ξ hξ
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    change (∫⁻ a : ℝ in Ioi 0, ENNReal.ofReal (a^(u/2-1)) *
      ENNReal.ofReal (a^(-n/2)) * ENNReal.ofReal (Real.exp (-Real.pi*‖ξ‖^2/a))) * H ξ = _
    rw [source_weight_gaussian_mixture (norm_pos_iff.mpr hξ) hun]
    dsimp [D,n]
    ac_rfl
  rw [rieszEnergyOn_gaussian_mixture μ hu,hscale,hswap,hweight,← mul_assoc]
  rw [sourceEnergyConstant,ENNReal.ofReal_mul (by positivity)]
theorem rieszEnergyOn_plane (μ : Measure Plane) [IsFiniteMeasure μ] (u : ℝ) :
    rieszEnergyOn μ u = rieszEnergy μ u := (rieszEnergy_eq_prod μ u).symm
theorem planar_fourier_energy_identity (μ : Measure Plane) [IsFiniteMeasure μ]
    {u : ℝ} (hu : 0 < u) (hu2 : u < 2) :
    rieszEnergy μ u = ENNReal.ofReal (sourceEnergyConstant 2 u) *
      ∫⁻ ξ : Plane, ENNReal.ofReal (‖sourceFourier μ ξ‖^2) *
        ENNReal.ofReal (‖ξ‖^(u-2)) := by
  have hn : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have h := source_fourier_energy_identity μ hu (by simpa [hn] using hu2)
  simpa only [hn, Nat.cast_ofNat, rieszEnergyOn_plane] using h
theorem line_fourier_energy_identity (μ : Measure ℝ) [IsFiniteMeasure μ]
    {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    rieszEnergyOn μ u = ENNReal.ofReal (sourceEnergyConstant 1 u) *
      ∫⁻ ξ : ℝ, ENNReal.ofReal (‖sourceFourier μ ξ‖^2) *
        ENNReal.ofReal (|ξ|^(u-1)) := by
  simpa using source_fourier_energy_identity μ hu (by simpa using hu1)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.FiberEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem density_energy_holder (μ : Measure V) [SFinite μ]
    (h : V → ℝ≥0∞) (hh : Measurable h) {p q u : ℝ} (hpq : p.HolderConjugate q)
    (hnorm : (∫⁻ x, (h x)^q ∂μ) = 1) :
    rieszEnergyOn (μ.withDensity h) u ≤ (rieszEnergyOn μ (u*p))^(1/p) := by
  let K : V × V → ℝ≥0∞ := fun z => (edist z.1 z.2)^(-u)
  let H : V × V → ℝ≥0∞ := fun z => h z.1*h z.2
  have hK : Measurable K := by dsimp [K]; fun_prop
  have hH : Measurable H := by dsimp [H]; fun_prop
  have he : rieszEnergyOn (μ.withDensity h) u = ∫⁻ z : V × V, (K*H) z ∂μ.prod μ := by
    rw [rieszEnergyOn, prod_withDensity hh hh,
      lintegral_withDensity_eq_lintegral_mul _ hH hK]
    apply lintegral_congr
    intro z
    exact mul_comm _ _
  have hp : (∫⁻ z : V × V, (K z)^p ∂μ.prod μ) = rieszEnergyOn μ (u*p) := by
    apply lintegral_congr
    intro z
    dsimp [K]
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  have hq : (∫⁻ z : V × V, (H z)^q ∂μ.prod μ) = 1 := by
    simp_rw [H, ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.nonneg]
    rw [lintegral_prod_mul (f := fun x => h x^q) (g := fun x => h x^q)
      (by fun_prop) (by fun_prop),hnorm,mul_one]
  have hb := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod μ) hpq
    hK.aemeasurable hH.aemeasurable
  simpa only [← he,hp,hq,ENNReal.one_rpow,mul_one] using hb
omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem finiteMeasure_normalized_density (μ : Measure V) [IsFiniteMeasure μ]
    (h : V → ℝ≥0∞) (hh : Measurable h) {p q : ℝ} (hpq : p.HolderConjugate q)
    (hnorm : (∫⁻ x, (h x)^q ∂μ) = 1) : IsFiniteMeasure (μ.withDensity h) := by
  have hb := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := fun _ => 1) (g := h) measurable_const.aemeasurable hh.aemeasurable
  simp only [Pi.mul_apply,one_mul,ENNReal.one_rpow,lintegral_const,hnorm,mul_one] at hb
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact hb.trans_lt (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hpq.nonneg) (measure_ne_top _ _))
theorem bounded_riesz_kernel {d D u t : ℝ} (hd : 0 ≤ d) (hD : 0 < D)
    (hdD : d ≤ D) (hu : 0 < u) (hut : u < t) :
    (ENNReal.ofReal d)^(-u) ≤ ENNReal.ofReal (D^(t-u)) * (ENNReal.ofReal d)^(-t) := by
  rcases eq_or_lt_of_le hd with hz | hp
  · subst d
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
      ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hD _)).ne']
  · rw [ENNReal.ofReal_rpow_of_pos hp, ENNReal.ofReal_rpow_of_pos hp,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hD.le _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      d^(-u) = d^(t-u)*d^(-t) := by rw [← Real.rpow_add hp]; congr 1; ring
      _ ≤ D^(t-u)*d^(-t) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hp.le hdD (sub_pos.mpr hut).le) (Real.rpow_nonneg hp.le _)
omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem bounded_riesz_energy (μ : Measure V) [SFinite μ] {D u t : ℝ}
    (hD : 0 < D) (hu : 0 < u) (hut : u < t)
    (hdiam : ∀ᵐ z : V × V ∂μ.prod μ, dist z.1 z.2 ≤ D) :
    rieszEnergyOn μ u ≤ ENNReal.ofReal (D^(t-u)) * rieszEnergyOn μ t := by
  rw [rieszEnergyOn,rieszEnergyOn,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [hdiam] with z hz
  rw [edist_dist]
  exact bounded_riesz_kernel dist_nonneg hD hz hu hut
theorem density_energy_of_diameter (μ : Measure V) [SFinite μ]
    (h : V → ℝ≥0∞) (hh : Measurable h) {D p q u t : ℝ}
    (hpq : p.HolderConjugate q) (hu : 0 < u) (hD : 0 < D) (hupt : u*p < t)
    (hnorm : (∫⁻ x, (h x)^q ∂μ) = 1)
    (hdiam : ∀ᵐ z : V × V ∂μ.prod μ, dist z.1 z.2 ≤ D) :
    rieszEnergyOn (μ.withDensity h) u ≤
      (ENNReal.ofReal (D^(t-u*p)) * rieszEnergyOn μ t)^(1/p) := by
  exact (density_energy_holder μ h hh hpq hnorm).trans
    (ENNReal.rpow_le_rpow (bounded_riesz_energy μ hD (mul_pos hu hpq.pos) hupt hdiam)
      (one_div_nonneg.mpr hpq.nonneg))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.FiberPairing
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap
theorem weighted_power_cancel {x : ℝ} (hx : 0 < x) (A B a : ℝ) :
    (A*x^a)*(B*x^(-a)) = A*B := by
  calc
    _ = (A*B)*(x^a*x^(-a)) := by ring
    _ = _ := by rw [← Real.rpow_add hx,add_neg_cancel,Real.rpow_zero,mul_one]
theorem weighted_power_square {x : ℝ} (hx : 0 ≤ x) (A a : ℝ) :
    (A*x^(a/2))^2 = A^2*x^a := by
  rw [mul_pow, ← Real.rpow_mul_natCast hx]
  congr 2
  ring
theorem line_weighted_cauchy (F G : ℝ → ℝ) (hF : Measurable F) (hG : Measurable G)
    (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x) (u : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (F x*G x)) ≤
      (∫⁻ x : ℝ, ENNReal.ofReal ((F x)^2*|x|^(1-u)))^(1/2 : ℝ) *
      (∫⁻ x : ℝ, ENNReal.ofReal ((G x)^2*|x|^(u-1)))^(1/2 : ℝ) := by
  let A : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (F x * |x|^((1-u)/2))
  let B : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (G x * |x|^((u-1)/2))
  have hA : Measurable A := by dsimp [A]; fun_prop
  have hB : Measurable B := by dsimp [B]; fun_prop
  have hprod : (∫⁻ x : ℝ, ENNReal.ofReal (F x*G x)) = ∫⁻ x : ℝ, (A*B) x := by
    apply lintegral_congr_ae
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx
    dsimp [A,B]
    rw [← ENNReal.ofReal_mul (mul_nonneg (hFn x) (Real.rpow_nonneg (abs_nonneg x) _)),
      show (u-1)/2 = -((1-u)/2) by ring,
      weighted_power_cancel (abs_pos.mpr hx)]
  have hsqA : (∫⁻ x : ℝ, A x^(2 : ℝ)) =
      ∫⁻ x : ℝ, ENNReal.ofReal ((F x)^2*|x|^(1-u)) := by
    apply lintegral_congr
    intro x
    dsimp [A]
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow
      (mul_nonneg (hFn x) (Real.rpow_nonneg (abs_nonneg x) _)),
      weighted_power_square (abs_nonneg x)]
  have hsqB : (∫⁻ x : ℝ, B x^(2 : ℝ)) =
      ∫⁻ x : ℝ, ENNReal.ofReal ((G x)^2*|x|^(u-1)) := by
    apply lintegral_congr
    intro x
    dsimp [B]
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow
      (mul_nonneg (hGn x) (Real.rpow_nonneg (abs_nonneg x) _)),
      weighted_power_square (abs_nonneg x)]
  rw [hprod, ← hsqA, ← hsqB]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    hA.aemeasurable hB.aemeasurable
theorem schwartz_measure_pairing (μ : Measure ℝ) [IsFiniteMeasure μ] (f : 𝓢(ℝ, ℂ)) :
    (∫ x, f x ∂μ) = ∫ ξ : ℝ, (𝓕⁻ f) ξ * sourceFourier μ ξ := by
  have h := sourceFourier_integral_swap μ ((𝓕⁻ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (𝓕⁻ f).integrable
  simpa only [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq] using h.symm
theorem schwartz_inverse_weight (f : 𝓢(ℝ, ℂ)) (v : ℝ) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal (‖(𝓕⁻ f) ξ‖^2 * |ξ|^v)) =
      ∫⁻ ξ : ℝ, ENNReal.ofReal (‖(𝓕 f) ξ‖^2 * |ξ|^v) := by
  have he (ξ : ℝ) : (𝓕⁻ f) ξ = (𝓕 f) (-ξ) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
    rfl
  simp_rw [he]
  simpa only [abs_neg] using lintegral_neg_eq_self (μ := volume)
    (fun ξ : ℝ => ENNReal.ofReal (‖(𝓕 f) ξ‖^2 * |ξ|^v))
theorem source_fourier_pairing (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : 𝓢(ℝ, ℂ)) {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    (ENNReal.ofReal (sourceEnergyConstant 1 u))^(1/2 : ℝ) *
        ENNReal.ofReal (‖∫ x, f x ∂μ‖) ≤
      (rieszEnergyOn μ u)^(1/2 : ℝ) *
        (∫⁻ ξ : ℝ, ENNReal.ofReal (‖(𝓕 f) ξ‖^2 * |ξ|^(1-u)))^(1/2 : ℝ) := by
  have hnorm : ENNReal.ofReal (‖∫ x, f x ∂μ‖) ≤
      ∫⁻ ξ : ℝ, ENNReal.ofReal (‖(𝓕⁻ f) ξ‖ * ‖sourceFourier μ ξ‖) := by
    rw [schwartz_measure_pairing]
    simpa only [← ofReal_norm, norm_mul] using enorm_integral_le_lintegral_enorm
      (fun ξ : ℝ => (𝓕⁻ f) ξ * sourceFourier μ ξ)
  have hcs := line_weighted_cauchy (fun ξ => ‖(𝓕⁻ f) ξ‖)
    (fun ξ => ‖sourceFourier μ ξ‖) (by fun_prop)
    (by unfold sourceFourier; fun_prop) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) u
  rw [schwartz_inverse_weight] at hcs
  have h := mul_le_mul_right (hnorm.trans hcs)
    ((ENNReal.ofReal (sourceEnergyConstant 1 u))^(1/2 : ℝ))
  rw [line_fourier_energy_identity μ hu hu1,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1/2)]
  have he : (∫⁻ ξ : ℝ, ENNReal.ofReal (‖sourceFourier μ ξ‖^2 * |ξ|^(u-1))) =
      ∫⁻ ξ : ℝ, ENNReal.ofReal (‖sourceFourier μ ξ‖^2) * ENNReal.ofReal (|ξ|^(u-1)) := by
    apply lintegral_congr
    intro ξ
    exact ENNReal.ofReal_mul (sq_nonneg _)
  rw [he] at h
  simpa only [mul_comm, mul_assoc, mul_left_comm] using h
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.FiberTrace
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal FourierTransform SchwartzMap
theorem exists_normalized_dual_density {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : X → ℝ≥0∞) (hF : Measurable F) {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (hN0 : (∫⁻ x, F x^p ∂μ) ≠ 0) (hNtop : (∫⁻ x, F x^p ∂μ) ≠ ∞) :
    ∃ h : X → ℝ≥0∞, Measurable h ∧ (∫⁻ x, h x^q ∂μ) = 1 ∧
      (∫⁻ x, F x*h x ∂μ) = (∫⁻ x, F x^p ∂μ)^(1/p) := by
  let N := ∫⁻ x, F x^p ∂μ
  let h : X → ℝ≥0∞ := fun x => F x^(p-1) * N^(-1/q)
  have hp1 : 0 < p-1 := sub_pos.mpr (Real.holderConjugate_iff.mp hpq).1
  have hc : N^(-1/q) ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hN0 hNtop
  refine ⟨h, by dsimp [h]; fun_prop, ?_, ?_⟩
  · have he (x : X) : h x^q = F x^p * N⁻¹ := by
      dsimp [h]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.nonneg,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,hpq.sub_one_mul_conj]
      rw [show (-1/q)*q = -1 by field_simp [hpq.symm.pos.ne'], ENNReal.rpow_neg_one]
    simp_rw [he]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hN0),
      ENNReal.mul_inv_cancel hN0 hNtop]
  · have he (x : X) : F x*h x = F x^p * N^(-1/q) := by
      dsimp [h]
      have hr := ENNReal.rpow_add_of_nonneg (x := F x) 1 (p-1) zero_le_one hp1.le
      rw [show (1 : ℝ)+(p-1)=p by ring, ENNReal.rpow_one] at hr
      rw [← mul_assoc, ← hr]
    simp_rw [he]
    rw [lintegral_mul_const' _ _ hc]
    change N * N^(-1/q) = N^(1/p)
    conv_lhs => lhs; rw [← ENNReal.rpow_one N]
    rw [← ENNReal.rpow_add _ _ hN0 hNtop]
    congr 1
    have ht := hpq.one_div_add_one_div
    norm_num at ht
    simp only [neg_div,one_div]
    linarith
theorem fiber_dual_test_bound (η : Measure ℝ) [IsFiniteMeasure η]
    (f : 𝓢(ℝ, ℂ)) (h : ℝ → ℝ≥0∞) (hh : Measurable h) {D p q u t : ℝ}
    (hpq : p.HolderConjugate q) (hu : 0 < u) (hu1 : u < 1)
    (hD : 0 < D) (hupt : u*p < t) (hnorm : (∫⁻ x, h x^q ∂η) = 1)
    (hdiam : ∀ᵐ z : ℝ × ℝ ∂η.prod η, dist z.1 z.2 ≤ D) :
    (ENNReal.ofReal (sourceEnergyConstant 1 u))^(1/2 : ℝ) *
      ENNReal.ofReal (‖∫ x, f x ∂η.withDensity h‖) ≤
      (ENNReal.ofReal (D^(t-u*p)) * rieszEnergyOn η t)^(1/(2*p)) *
        (∫⁻ ξ : ℝ, ENNReal.ofReal (‖(𝓕 f) ξ‖^2 * |ξ|^(1-u)))^(1/2 : ℝ) := by
  let := finiteMeasure_normalized_density η h hh hpq hnorm
  have hpair := source_fourier_pairing (η.withDensity h) f hu hu1
  have he := density_energy_of_diameter η h hh hpq hu hD hupt hnorm hdiam
  apply hpair.trans
  apply mul_le_mul_left
  have hr := ENNReal.rpow_le_rpow he (by norm_num : (0 : ℝ) ≤ 1/2)
  rw [← ENNReal.rpow_mul] at hr
  convert hr using 1
  congr 1
  ring
public noncomputable def complexSchwartz (f : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM f
theorem source_fiber_lp_bound (η : Measure ℝ) [IsFiniteMeasure η]
    (f : 𝓢(ℝ, ℝ)) (hf : ∀ x, 0 ≤ f x) {D p q u t : ℝ}
    (hpq : p.HolderConjugate q) (hu : 0 < u) (hu1 : u < 1)
    (hD : 0 < D) (hupt : u*p < t)
    (hdiam : ∀ᵐ z : ℝ × ℝ ∂η.prod η, dist z.1 z.2 ≤ D) :
    (ENNReal.ofReal (sourceEnergyConstant 1 u))^(1/2 : ℝ) *
      eLpNorm (fun x => f x) (ENNReal.ofReal p) η ≤
      (ENNReal.ofReal (D^(t-u*p)) * rieszEnergyOn η t)^(1/(2*p)) *
        (∫⁻ ξ : ℝ, ENNReal.ofReal
          (‖(𝓕 (complexSchwartz f)) ξ‖^2 * |ξ|^(1-u)))^(1/2 : ℝ) := by
  let F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  let N : ℝ≥0∞ := ∫⁻ x, F x^p ∂η
  have hnorm : eLpNorm (fun x => f x) (ENNReal.ofReal p) η = N^(1/p) := by
    rw [_oai_eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ENNReal.ofReal_pos.mpr hpq.pos).ne' ENNReal.ofReal_ne_top
        f.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpq.nonneg]
    congr 1
    apply lintegral_congr
    intro x
    rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (hf x)]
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
  · rw [hN0,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpq.pos),mul_zero]
    exact bot_le
  obtain ⟨h,hh,hq,hdual⟩ := exists_normalized_dual_density η F
    (by dsimp [F]; fun_prop) hpq hN0 hNtop
  let := finiteMeasure_normalized_density η h hh hpq hq
  have hi : Integrable (fun x => f x) (η.withDensity h) :=
    ((f.memLp_top (η.withDensity h)).mono_exponent (show (1 : ℝ≥0∞) ≤ ∞ from le_top)).integrable le_rfl
  have hnormIntegral : ENNReal.ofReal (‖∫ x, (complexSchwartz f) x ∂η.withDensity h‖) = N^(1/p) := by
    change ENNReal.ofReal (‖∫ x, (f x : ℂ) ∂η.withDensity h‖) = _
    rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg hf),
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf),
      lintegral_withDensity_eq_lintegral_mul _ hh (by fun_prop)]
    rw [← hdual]
    apply lintegral_congr
    intro x
    exact mul_comm _ _
  have hb := fiber_dual_test_bound η (complexSchwartz f) h hh hpq hu hu1 hD hupt hq hdiam
  rwa [hnormIntegral] at hb
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.BoundedDualDensity
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem exists_bounded_normalized_dual_density {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F : X → ℝ≥0∞) (hF : Measurable F) {p q : ℝ}
    (hpq : p.HolderConjugate q)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hFB : ∀ x, F x ≤ B)
    (hN0 : (∫⁻ x, F x^p ∂μ) ≠ 0) (hNtop : (∫⁻ x, F x^p ∂μ) ≠ ∞) :
    ∃ h : X → ℝ≥0∞, Measurable h ∧ (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x, h x ≤ C) ∧
      (∫⁻ x, h x^q ∂μ) = 1 ∧
      (∫⁻ x, F x*h x ∂μ) = (∫⁻ x, F x^p ∂μ)^(1/p) := by
  let N := ∫⁻ x, F x^p ∂μ
  let h : X → ℝ≥0∞ := fun x => F x^(p-1) * N^(-1/q)
  have hp1 : 0 < p-1 := sub_pos.mpr (Real.holderConjugate_iff.mp hpq).1
  have hc : N^(-1/q) ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hN0 hNtop
  refine ⟨h, by dsimp [h]; fun_prop, ?_, ?_, ?_⟩
  · refine ⟨B^(p-1) * N^(-1/q), ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp1.le hB) hc, ?_⟩
    intro x
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (hFB x) hp1.le) _
  · have he (x : X) : h x^q = F x^p * N⁻¹ := by
      dsimp [h]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.nonneg,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,hpq.sub_one_mul_conj]
      rw [show (-1/q)*q = -1 by field_simp [hpq.symm.pos.ne'], ENNReal.rpow_neg_one]
    simp_rw [he]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hN0),
      ENNReal.mul_inv_cancel hN0 hNtop]
  · have he (x : X) : F x*h x = F x^p * N^(-1/q) := by
      dsimp [h]
      have hr := ENNReal.rpow_add_of_nonneg (x := F x) 1 (p-1) zero_le_one hp1.le
      rw [show (1 : ℝ)+(p-1)=p by ring, ENNReal.rpow_one] at hr
      rw [← mul_assoc, ← hr]
    simp_rw [he]
    rw [lintegral_mul_const' _ _ hc]
    change N * N^(-1/q) = N^(1/p)
    conv_lhs => lhs; rw [← ENNReal.rpow_one N]
    rw [← ENNReal.rpow_add _ _ hN0 hNtop]
    congr 1
    have ht := hpq.one_div_add_one_div
    norm_num at ht
    simp only [neg_div,one_div]
    linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.FiniteLpIntegral
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem continuous_integral_Lp_of_le {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] (hμν : μ ≤ ν)
    {q : ℝ≥0∞} (hq : 1 ≤ q) [Fact (1 ≤ q)] :
    Continuous (fun f : Lp ℝ q ν => ∫ x, f x ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro f
  have hmem (g : Lp ℝ q ν) : MemLp g q μ := (Lp.memLp g).mono_measure hμν
  have ht : Tendsto (fun g : Lp ℝ q ν => eLpNorm (⇑g - ⇑f) q ν) (𝓝 f) (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' id f).mp tendsto_id
  let C : ℝ≥0∞ := μ univ ^ (1 - 1 / q.toReal)
  have hC : C ≠ ∞ := by
    apply ENNReal.rpow_ne_top_of_nonneg _ (measure_ne_top μ univ)
    by_cases hqt : q = ∞
    · simp [hqt]
    · have hqr : 1 ≤ q.toReal := by exact_mod_cast (ENNReal.toReal_mono hqt hq)
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hqr)
  have htC : Tendsto (fun g : Lp ℝ q ν => eLpNorm (⇑g - ⇑f) q ν * C)
      (𝓝 f) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const ht (Or.inr hC)
  have ht1 : Tendsto (fun g : Lp ℝ q ν => eLpNorm (⇑g - ⇑f) 1 μ) (𝓝 f) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htC
    · exact fun _ => bot_le
    · intro g
      calc
        eLpNorm (⇑g - ⇑f) 1 μ ≤ eLpNorm (⇑g - ⇑f) q μ * C := by
          simpa [C] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq
            ((hmem g).sub (hmem f)).aestronglyMeasurable
        _ ≤ eLpNorm (⇑g - ⇑f) q ν * C :=
          mul_le_mul_left (eLpNorm_mono_measure _ hμν) _
  exact tendsto_integral_of_L1' f ((hmem f).integrable hq).aestronglyMeasurable
    (Eventually.of_forall (fun g => (hmem g).integrable hq)) ht1
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.FourierConvolution
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
theorem sourceFourier_convolution (μ ν : Measure V) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (ξ : V) :
    sourceFourier (μ ∗ ν) ξ = sourceFourier μ ξ * sourceFourier ν ξ := by
  exact charFun_conv _
theorem sourceFourier_convolution_norm_le (μ ν : Measure V) [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] (ξ : V) :
    ‖sourceFourier (μ ∗ ν) ξ‖ ≤ ‖sourceFourier μ ξ‖ := by
  rw [sourceFourier_convolution,norm_mul]
  have norm_bound : ‖sourceFourier ν ξ‖ ≤ 1 :=
    norm_charFun_le_one (μ := ν) ((-(2 * Real.pi)) • ξ)
  exact (mul_le_mul_of_nonneg_left norm_bound (norm_nonneg _)).trans_eq (mul_one _)
theorem rieszEnergyOn_convolution_probability_le (μ ν : Measure V) [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] {u : ℝ} (hu : 0 < u) (hun : u < Module.finrank ℝ V) :
    rieszEnergyOn (μ ∗ ν) u ≤ rieszEnergyOn μ u := by
  rw [source_fourier_energy_identity (μ ∗ ν) hu hun,source_fourier_energy_identity μ hu hun]
  apply mul_le_mul_right
  apply lintegral_mono
  intro ξ
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (norm_nonneg _) (sourceFourier_convolution_norm_le μ ν ξ) 2
theorem rieszEnergy_convolution_probability_le (μ ν : Measure Plane) [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] {u : ℝ} (hu : 0 < u) (hu2 : u < 2) :
    rieszEnergy (μ ∗ ν) u ≤ rieszEnergy μ u := by
  rw [← rieszEnergyOn_plane,← rieszEnergyOn_plane]
  exact rieszEnergyOn_convolution_probability_le μ ν hu (by simpa [Plane] using hu2)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularIntegrability
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def sineKernel (v θ : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (|Real.sin θ|))^(-v)
theorem sine_power_domination {v x : ℝ} (hv : 0 < v) (hx : |x| ≤ Real.pi/2) :
    ‖|Real.sin x|^(-v)‖ ≤ (2/Real.pi)^(-v) * |x|^(-v) := by
  by_cases hz : x = 0
  · subst x
    simp [Real.zero_rpow (neg_ne_zero.mpr hv.ne')]
  · have hxpos : 0 < |x| := abs_pos.mpr hz
    have hc : 0 < 2/Real.pi := by positivity
    have hs := Real.mul_abs_le_abs_sin hx
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    calc
      |Real.sin x|^(-v) ≤ ((2/Real.pi)*|x|)^(-v) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hc hxpos) hs (by linarith)
      _ = _ := Real.mul_rpow hc.le hxpos.le
theorem intervalIntegrable_sine_power {v : ℝ} (hv : 0 < v) (hv1 : v < 1)
    (a b : ℝ) : IntervalIntegrable (fun θ : ℝ => |Real.sin θ|^(-v)) volume a b := by
  have hi : IntegrableOn (fun θ : ℝ => |Real.sin θ|^(-v)) (ball 0 (Real.pi/2)) := by
    apply integrableOn_ball_of_norm_le_rpow (by simp) (by simpa using hv1)
      (C := (2/Real.pi)^(-v))
    · filter_upwards [self_mem_ae_restrict measurableSet_ball] with x hx
      rw [mem_ball_zero_iff] at hx
      simpa only [Real.norm_eq_abs] using sine_power_domination hv hx.le
    · have hm : Measurable (fun θ : ℝ => |Real.sin θ|^(-v)) := by fun_prop
      exact hm.aestronglyMeasurable
  have hj : IntervalIntegrable (fun θ : ℝ => |Real.sin θ|^(-v)) volume
      (-Real.pi/2) (Real.pi/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add, neg_div] using hi
  have hp : Function.Periodic (fun θ : ℝ => |Real.sin θ|^(-v)) Real.pi := by
    intro θ
    simp
  apply hp.intervalIntegrable Real.pi_ne_zero (t := -Real.pi/2) _ a b
  simpa only [show -Real.pi / 2 + Real.pi = Real.pi / 2 by ring] using hj
theorem sine_ne_zero_ae : ∀ᵐ θ : ℝ ∂volume, Real.sin θ ≠ 0 := by
  have he : {θ : ℝ | Real.sin θ = 0} = range (fun n : ℤ => (n : ℝ)*Real.pi) := by
    ext θ
    simp only [mem_ofPred_eq,mem_range,Real.sin_eq_zero_iff]
  rw [ae_iff]
  simp only [not_not]
  change volume {θ : ℝ | Real.sin θ = 0} = 0
  rw [he]
  exact (countable_range _).measure_zero volume
theorem sineKernel_lintegral_eq {v : ℝ} (hv : 0 < v) (hv1 : v < 1) (a b : ℝ) :
    (∫⁻ θ : ℝ in Ioc a b, sineKernel v θ) =
      ENNReal.ofReal (∫ θ : ℝ in Ioc a b, |Real.sin θ|^(-v)) := by
  rw [ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_sine_power hv hv1 a b).1
    (Filter.Eventually.of_forall (fun θ => Real.rpow_nonneg (abs_nonneg _) _))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae sine_ne_zero_ae] with θ hθ
  exact ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hθ)
theorem sineKernel_lintegral_lt_top {v : ℝ} (hv : 0 < v) (hv1 : v < 1) (a b : ℝ) :
    (∫⁻ θ : ℝ in Ioc a b, sineKernel v θ) < ∞ := by
  rw [sineKernel_lintegral_eq hv hv1]
  exact ENNReal.ofReal_lt_top
theorem one_le_sineKernel {v : ℝ} (hv : 0 ≤ v) (θ : ℝ) : 1 ≤ sineKernel v θ := by
  have hbase : ENNReal.ofReal |Real.sin θ| ≤ 1 := by
    exact ENNReal.ofReal_le_one.mpr (Real.abs_sin_le_one θ)
  simpa only [sineKernel,ENNReal.rpow_zero] using
    ENNReal.rpow_le_rpow_of_exponent_ge hbase (show -v ≤ 0 by linarith)
public noncomputable def angularEnergyConstant (v : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ : ℝ in Ioc 0 (2*Real.pi), sineKernel v θ
theorem angularEnergyConstant_lt_top {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    angularEnergyConstant v < ∞ := sineKernel_lintegral_lt_top hv hv1 _ _
theorem sine_shift_ne_zero_ae (c : ℝ) :
    ∀ᵐ θ : ℝ ∂volume, Real.sin (θ-c) ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  apply measure_mono_null (t := range (fun n : ℤ => (n : ℝ)*Real.pi+c))
  · intro θ hθ
    obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hθ
    exact ⟨n,by linarith⟩
  · exact (countable_range _).measure_zero volume
theorem sineKernel_shift_integral {v : ℝ} (hv : 0 < v) (hv1 : v < 1) (c : ℝ) :
    (∫⁻ θ : ℝ in Ioc 0 (2*Real.pi), sineKernel v (θ-c)) = angularEnergyConstant v := by
  let f : ℝ → ℝ := fun θ => |Real.sin θ|^(-v)
  have hp : Function.Periodic f (2*Real.pi) := by intro θ; simp [f]
  have hi : IntervalIntegrable (fun θ => f (θ-c)) volume 0 (2*Real.pi) := by
    simpa only [f, neg_add_cancel, sub_add_cancel] using
      (intervalIntegrable_sine_power hv hv1 (-c) (2*Real.pi-c)).comp_sub_right c
  have hnon : ∀ θ, 0 ≤ f θ := fun θ => Real.rpow_nonneg (abs_nonneg _) _
  have he : (∫⁻ θ : ℝ in Ioc 0 (2*Real.pi), sineKernel v (θ-c)) =
      ENNReal.ofReal (∫ θ : ℝ in Ioc 0 (2*Real.pi), f (θ-c)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi.1 (Filter.Eventually.of_forall (fun θ => hnon (θ-c)))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (sine_shift_ne_zero_ae c)] with θ hθ
    exact ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hθ)
  rw [he,angularEnergyConstant,sineKernel_lintegral_eq hv hv1]
  congr 1
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2*Real.pi),
    intervalIntegral.integral_comp_sub_right]
  rw [zero_sub]
  change (∫ x in -c..2*Real.pi-c, f x) = ∫ x in Ioc 0 (2*Real.pi), f x
  rw [show 2*Real.pi-c = -c+2*Real.pi by ring,
    hp.intervalIntegral_add_eq (-c) 0,zero_add,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2*Real.pi)]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ProjectionEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
public noncomputable def sourceProjection (θ : ℝ) (z : Plane) : ℝ :=
  -Real.sin θ * z 0 + Real.cos θ * z 1
public noncomputable def planePhase (z : Plane) : ℝ :=
  Complex.arg (Complex.orthonormalBasisOneI.repr.symm z)
theorem continuous_sourceProjection :
    Continuous (fun p : ℝ × Plane => sourceProjection p.1 p.2) := by
  unfold sourceProjection
  fun_prop
theorem sourceProjection_sub (θ : ℝ) (x y : Plane) :
    sourceProjection θ (x-y) = sourceProjection θ x - sourceProjection θ y := by
  simp only [sourceProjection,PiLp.sub_apply]
  ring
theorem abs_sourceProjection (θ : ℝ) {z : Plane} (hz : z ≠ 0) :
    |sourceProjection θ z| = ‖z‖ * |Real.sin (θ-planePhase z)| := by
  let w := Complex.orthonormalBasisOneI.repr.symm z
  have hw : w ≠ 0 := by
    intro h
    have hn := congrArg norm h
    simp only [w,LinearIsometryEquiv.norm_map,norm_zero] at hn
    exact hz (norm_eq_zero.mp hn)
  have hn : ‖w‖ = ‖z‖ := LinearIsometryEquiv.norm_map _ _
  have hre : w.re = z 0 := by simp [w,Complex.orthonormalBasisOneI_repr_symm_apply]
  have him : w.im = z 1 := by simp [w,Complex.orthonormalBasisOneI_repr_symm_apply]
  have he : sourceProjection θ z = -‖z‖ * Real.sin (θ-planePhase z) := by
    rw [Real.sin_sub]
    change -Real.sin θ*z 0+Real.cos θ*z 1 =
      -‖z‖*(Real.sin θ*Real.cos (Complex.arg w)-Real.cos θ*Real.sin (Complex.arg w))
    rw [Complex.cos_arg hw,Complex.sin_arg,hre,him,hn]
    field_simp [norm_ne_zero_iff.mpr hz]
    ring
  rw [he,abs_mul,abs_neg,abs_norm]
theorem sourceProjection_kernel_factor {t : ℝ} (ht : 0 < t) (θ : ℝ) (z : Plane) :
    (ENNReal.ofReal |sourceProjection θ z|)^(-t) =
      (ENNReal.ofReal ‖z‖)^(-t) * sineKernel t (θ-planePhase z) := by
  by_cases hz : z = 0
  · subst z
    simp only [sourceProjection,PiLp.zero_apply,mul_zero,add_zero,abs_zero,norm_zero,
      ENNReal.ofReal_zero,ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr ht)]
    exact (ENNReal.top_mul (ne_of_gt (zero_lt_one.trans_le
      (one_le_sineKernel ht.le _)))).symm
  · rw [abs_sourceProjection θ hz,ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    rfl
public noncomputable def projectedMeasure (μ : Measure Plane) (θ : ℝ) : Measure ℝ :=
  μ.map (sourceProjection θ)
public instance projectedMeasure_finite (μ : Measure Plane) [IsFiniteMeasure μ] (θ : ℝ) :
    IsFiniteMeasure (projectedMeasure μ θ) := by unfold projectedMeasure; infer_instance
theorem projected_energy_formula (μ : Measure Plane) [IsFiniteMeasure μ] (t θ : ℝ) :
    rieszEnergyOn (projectedMeasure μ θ) t =
      ∫⁻ z : Plane × Plane, (ENNReal.ofReal |sourceProjection θ (z.1-z.2)|)^(-t) ∂μ.prod μ := by
  have hm : Measurable (sourceProjection θ) := by unfold sourceProjection; (have := @OAI.PlanarFalconer.continuous_sourceProjection; fun_prop)
  rw [rieszEnergyOn,projectedMeasure,Measure.map_prod_map μ μ hm hm,
    lintegral_map (by (have := @OAI.PlanarFalconer.continuous_sourceProjection; fun_prop)) (hm.prodMap hm)]
  apply lintegral_congr
  intro z
  simp only [Prod.map,edist_dist,Real.dist_eq,sourceProjection_sub]
public noncomputable def differenceEnergyMeasure (μ : Measure Plane) (t : ℝ) : Measure (Plane × Plane) :=
  (μ.prod μ).withDensity (fun z => (edist z.1 z.2)^(-t))
theorem differenceEnergyMeasure_mass (μ : Measure Plane) (t : ℝ) :
    differenceEnergyMeasure μ t univ = rieszEnergyOn μ t := by
  rw [differenceEnergyMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  rfl
theorem projected_energy_weighted_formula (μ : Measure Plane) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    rieszEnergyOn (projectedMeasure μ θ) t =
      ∫⁻ z : Plane × Plane, sineKernel t (θ-planePhase (z.1-z.2))
        ∂differenceEnergyMeasure μ t := by
  rw [projected_energy_formula,differenceEnergyMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (by (have := @OAI.PlanarFalconer.continuous_sourceProjection; fun_prop))
      (by unfold sineKernel planePhase; (have := @OAI.PlanarFalconer.continuous_sourceProjection; fun_prop))]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply]
  rw [sourceProjection_kernel_factor ht,edist_dist,dist_eq_norm]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.FourierSlice
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
public noncomputable def sourceNormal (θ : ℝ) : Plane :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]
theorem inner_sourceNormal (θ : ℝ) (x : Plane) :
    ⟪x, sourceNormal θ⟫ = sourceProjection θ x := by
  simp [sourceNormal, sourceProjection, PiLp.inner_apply, Fin.sum_univ_two]
theorem source_fourier_slice (μ : Measure Plane) [IsFiniteMeasure μ] (θ ξ : ℝ) :
    sourceFourier (projectedMeasure μ θ) ξ = sourceFourier μ (ξ • sourceNormal θ) := by
  simp only [sourceFourier, charFun_apply, projectedMeasure]
  rw [integral_map (by unfold sourceProjection; (have := @OAI.PlanarFalconer.continuous_sourceProjection; fun_prop)) (by (have := @OAI.PlanarFalconer.continuous_sourceProjection; fun_prop))]
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  simp only [inner_smul_right, inner_sourceNormal, Real.inner_apply, smul_eq_mul]
  congr 1
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SliceAverage
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
theorem periodic_lintegral_interval {T : ℝ} (hT : 0 < T)
    (f : ℝ → ℝ≥0∞) (hf : Function.Periodic f T) (a : ℝ) :
    (∫⁻ θ in Ioc a (a+T), f θ) = ∫⁻ θ in Ioc 0 T, f θ := by
  let : Fact (0 < T) := ⟨hT⟩
  have h₁ := AddCircle.lintegral_preimage T a hf.lift
  have h₂ := AddCircle.lintegral_preimage T 0 hf.lift
  simpa using h₁.trans h₂.symm
theorem periodic_lintegral_shift {T : ℝ} (hT : 0 < T)
    (f : ℝ → ℝ≥0∞) (hf : Function.Periodic f T) (c : ℝ) :
    (∫⁻ θ in Ioc 0 T, f (θ+c)) = ∫⁻ θ in Ioc 0 T, f θ := by
  let : Fact (0 < T) := ⟨hT⟩
  have h₁ := AddCircle.lintegral_preimage T 0
    (fun θ : AddCircle T => hf.lift (θ+(c : AddCircle T)))
  have h₂ := AddCircle.lintegral_preimage T 0 hf.lift
  have h₃ := lintegral_add_right_eq_self (μ := (volume : Measure (AddCircle T))) hf.lift (c : AddCircle T)
  simpa only [zero_add, ← QuotientAddGroup.mk_add, Function.Periodic.lift_coe] using h₁.trans (h₃.trans h₂.symm)
public noncomputable def sourceDirection (θ : ℝ) : Plane :=
  Complex.orthonormalBasisOneI.repr (Real.cos θ + Real.sin θ * Complex.I)
theorem normal_eq_direction (θ : ℝ) :
    sourceNormal θ = sourceDirection (θ+Real.pi/2) := by
  ext i
  fin_cases i <;> simp [sourceNormal, sourceDirection,
    Complex.orthonormalBasisOneI_repr_apply, Real.cos_add, Real.sin_add, -Complex.ofReal_sin, -Complex.ofReal_cos]
theorem continuous_sourceDirection : Continuous sourceDirection := by
  unfold sourceDirection
  fun_prop
theorem sourceDirection_periodic : Function.Periodic sourceDirection (2*Real.pi) := by
  intro θ
  simp [sourceDirection]
theorem plane_polar_lintegral (f : Plane → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal r * f (r • sourceDirection θ)) = ∫⁻ z : Plane, f z := by
  have h := Complex.lintegral_comp_polarCoord_symm
    (fun z => f (Complex.orthonormalBasisOneI.repr z))
  have hμ := (LinearIsometryEquiv.measurePreserving
    Complex.orthonormalBasisOneI.repr).lintegral_comp_emb
      Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding f
  rw [hμ] at h
  change (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
    ENNReal.ofReal p.1 * f (Complex.orthonormalBasisOneI.repr
      (Complex.polarCoord.symm p))) = _ at h
  have he (r θ : ℝ) : Complex.orthonormalBasisOneI.repr
      (Complex.polarCoord.symm (r,θ)) = r • sourceDirection θ := by
    rw [Complex.polarCoord_symm_apply]
    change Complex.orthonormalBasisOneI.repr (r • (Real.cos θ + Real.sin θ * Complex.I)) = _
    exact Complex.orthonormalBasisOneI.repr.map_smul r _
  simp_rw [he] at h
  change (∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.1 * f (p.1 • sourceDirection p.2)
    ∂(volume.prod volume).restrict (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi)) = _ at h
  rw [← Measure.prod_restrict, lintegral_prod _ (by (have := @OAI.PlanarFalconer.continuous_sourceDirection; fun_prop))] at h
  have hm : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * f (p.1 • sourceDirection p.2)) := by (have := @OAI.PlanarFalconer.continuous_sourceDirection; fun_prop)
  rw [lintegral_lintegral_swap hm.aemeasurable] at h
  rw [restrict_Ioo_eq_restrict_Ioc] at h
  let F : ℝ → ℝ≥0∞ := fun θ => ∫⁻ r in Ioi (0:ℝ),
    ENNReal.ofReal r * f (r • sourceDirection θ)
  have hF : Function.Periodic F (2*Real.pi) := by
    intro θ
    simp only [F,sourceDirection_periodic θ]
  have ha := periodic_lintegral_interval (by positivity : 0 < 2*Real.pi) F hF (-Real.pi)
  have hend : -Real.pi+2*Real.pi = Real.pi := by ring
  rw [hend] at ha
  exact ha.symm.trans h
theorem norm_sourceDirection (θ : ℝ) : ‖sourceDirection θ‖ = 1 := by
  have h := Complex.norm_polarCoord_symm (1,θ)
  rw [sourceDirection,LinearIsometryEquiv.norm_map]
  simpa only [Complex.polarCoord_symm_apply,Prod.fst,Prod.snd,Complex.ofReal_one,one_mul,abs_one] using h
theorem plane_polar_weighted_lintegral (f : Plane → ℝ≥0∞) (hf : Measurable f) (s : ℝ) :
    (∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ r in Ioi (0:ℝ),
      f (r • sourceDirection θ) * ENNReal.ofReal (r^(s-1))) =
        ∫⁻ z : Plane, f z * ENNReal.ofReal (‖z‖^(s-2)) := by
  rw [← plane_polar_lintegral _ (by (have := @OAI.PlanarFalconer.continuous_sourceDirection; fun_prop))]
  apply lintegral_congr
  intro θ
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
  rw [norm_smul, norm_sourceDirection, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hpow : r * r^(s-2) = r^(s-1) := by
    nth_rw 1 [← Real.rpow_one r]
    rw [← Real.rpow_add hr]
    congr 1
    ring
  rw [mul_left_comm, ← ENNReal.ofReal_mul hr.le, hpow]
theorem normal_polar_weighted_lintegral (f : Plane → ℝ≥0∞) (hf : Measurable f) (s : ℝ) :
    (∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ r in Ioi (0:ℝ),
      f (r • sourceNormal θ) * ENNReal.ofReal (r^(s-1))) =
        ∫⁻ z : Plane, f z * ENNReal.ofReal (‖z‖^(s-2)) := by
  simp_rw [normal_eq_direction]
  let F : ℝ → ℝ≥0∞ := fun θ => ∫⁻ r in Ioi (0:ℝ),
    f (r • sourceDirection θ) * ENNReal.ofReal (r^(s-1))
  have hF : Function.Periodic F (2*Real.pi) := by
    intro θ
    simp only [F,sourceDirection_periodic θ]
  exact (periodic_lintegral_shift (by positivity) F hF (Real.pi/2)).trans
    (plane_polar_weighted_lintegral f hf s)
theorem even_lintegral_real (f : ℝ → ℝ≥0∞) (he : ∀ x, f (-x) = f x) :
    (∫⁻ r : ℝ, f r) = 2 * ∫⁻ r in Ioi (0:ℝ), f r := by
  have h := lintegral_neg_eq_self (μ := (volume : Measure ℝ)) ((Ioi (0:ℝ)).indicator f)
  have hi (x : ℝ) : (Ioi (0:ℝ)).indicator f (-x) = (Iio (0:ℝ)).indicator f x := by
    by_cases hx : x < 0 <;> simp [Set.indicator, hx, he]
  simp_rw [hi] at h
  rw [lintegral_indicator measurableSet_Iio,lintegral_indicator measurableSet_Ioi] at h
  rw [← lintegral_add_compl f measurableSet_Ioi,compl_Ioi,
    ← restrict_Iio_eq_restrict_Iic,h,two_mul]
theorem even_polar_slice_average (f : Plane → ℝ≥0∞) (hf : Measurable f)
    (he : ∀ z, f (-z) = f z) (s : ℝ) :
    (∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ r : ℝ,
      f (r • sourceNormal θ) * ENNReal.ofReal (|r|^(s-1))) =
        2 * ∫⁻ z : Plane, f z * ENNReal.ofReal (‖z‖^(s-2)) := by
  have h (θ : ℝ) : (∫⁻ r : ℝ,
      f (r • sourceNormal θ) * ENNReal.ofReal (|r|^(s-1))) =
      2 * ∫⁻ r in Ioi (0:ℝ), f (r • sourceNormal θ) * ENNReal.ofReal (r^(s-1)) := by
    rw [even_lintegral_real _ (by intro r; simp only [neg_smul, he,abs_neg])]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
    rw [abs_of_pos hr]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ (by norm_num),normal_polar_weighted_lintegral f hf s]
public noncomputable def sourceSliceEnergy (μ : Measure Plane) (s θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ r : ℝ, ENNReal.ofReal (‖sourceFourier μ (r • sourceNormal θ)‖^2) *
    ENNReal.ofReal (|r|^(s-1))
theorem source_slice_average (μ : Measure Plane) [IsFiniteMeasure μ] (s : ℝ) :
    (∫⁻ θ in Ioc 0 (2*Real.pi), sourceSliceEnergy μ s θ) =
      2 * ∫⁻ z : Plane, ENNReal.ofReal (‖sourceFourier μ z‖^2) *
        ENNReal.ofReal (‖z‖^(s-2)) := by
  unfold sourceSliceEnergy
  refine even_polar_slice_average (fun z => ENNReal.ofReal (‖sourceFourier μ z‖^2))
    (by unfold sourceFourier; fun_prop) ?_ s
  intro z
  simp [sourceFourier,smul_neg,charFun_neg]
theorem source_slice_average_energy (μ : Measure Plane) [IsFiniteMeasure μ]
    {s : ℝ} (hs : 0 < s) (hs2 : s < 2) :
    ENNReal.ofReal (sourceEnergyConstant 2 s) *
      (∫⁻ θ in Ioc 0 (2*Real.pi), sourceSliceEnergy μ s θ) = 2 * rieszEnergy μ s := by
  rw [source_slice_average,planar_fourier_energy_identity μ hs hs2,mul_left_comm]
theorem measurable_sourceSliceEnergy (μ : Measure Plane) [IsFiniteMeasure μ]
    (s : ℝ) : Measurable (sourceSliceEnergy μ s) := by
  unfold sourceSliceEnergy
  have h : Measurable (fun p : ℝ × ℝ =>
    ENNReal.ofReal (‖sourceFourier μ (p.2 • sourceNormal p.1)‖^2) *
      ENNReal.ofReal (|p.2|^(s-1))) := by
    unfold sourceFourier sourceNormal
    fun_prop
  exact h.lintegral_prod_right
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ProjectionDensity
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
public noncomputable def sourceFrame (θ : ℝ) (p : ℝ × ℝ) : Plane :=
  Complex.orthonormalBasisOneI.repr
    (rotation (Circle.exp θ) (Complex.measurableEquivRealProd.symm p.swap))
theorem sourceFrame_eq (θ z r : ℝ) :
    sourceFrame θ (z,r) = z • sourceNormal θ + r • sourceDirection θ := by
  ext i
  fin_cases i <;>
    simp [sourceFrame,sourceNormal,sourceDirection,rotation_apply,Circle.coe_exp,
      Complex.exp_mul_I,Complex.measurableEquivRealProd_symm_apply,
      Complex.orthonormalBasisOneI_repr_apply, -Complex.ofReal_cos,-Complex.ofReal_sin] <;>
    simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.ofReal_re] <;> ring
theorem continuous_sourceFrame (θ : ℝ) : Continuous (sourceFrame θ) := by
  have he : sourceFrame θ = fun p : ℝ × ℝ => p.1 • sourceNormal θ + p.2 • sourceDirection θ := by
    funext p
    exact sourceFrame_eq θ p.1 p.2
  rw [he]
  (have := @OAI.PlanarFalconer.continuous_sourceDirection; fun_prop)
theorem sourceFrame_measurePreserving (θ : ℝ) :
    MeasurePreserving (sourceFrame θ) volume volume := by
  have h₁ : MeasurePreserving (fun p : ℝ × ℝ => p.swap) volume volume :=
    Measure.measurePreserving_swap
  have h₂ : MeasurePreserving (fun p : ℝ × ℝ => Complex.measurableEquivRealProd.symm p)
      volume volume := Complex.volume_preserving_equiv_real_prod.symm
  have h₃ : MeasurePreserving (fun z : ℂ => rotation (Circle.exp θ) z) volume volume :=
    LinearIsometryEquiv.measurePreserving (rotation (Circle.exp θ))
  have h₄ : MeasurePreserving (fun z : ℂ => Complex.orthonormalBasisOneI.repr z) volume volume :=
    LinearIsometryEquiv.measurePreserving Complex.orthonormalBasisOneI.repr
  exact h₄.comp (h₃.comp (h₂.comp h₁))
theorem sourceProjection_frame (θ z r : ℝ) : sourceProjection θ (sourceFrame θ (z,r)) = z := by
  rw [sourceFrame_eq]
  simp only [sourceProjection,sourceNormal,sourceDirection,PiLp.add_apply,PiLp.smul_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    Complex.orthonormalBasisOneI_repr_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,add_zero,zero_add,sub_zero,smul_eq_mul]
  nlinarith [congrArg (fun x : ℝ => z*x) (Real.sin_sq_add_cos_sq θ)]
public noncomputable def projectedDensity (a : Plane → ℝ≥0∞) (θ z : ℝ) : ℝ≥0∞ :=
  ∫⁻ r : ℝ, a (sourceFrame θ (z,r))
theorem measurable_projectedDensity (a : Plane → ℝ≥0∞) (ha : Measurable a) (θ : ℝ) :
    Measurable (projectedDensity a θ) := by
  exact (ha.comp (continuous_sourceFrame θ).measurable).lintegral_prod_right'
theorem projectedMeasure_withDensity (a : Plane → ℝ≥0∞) (ha : Measurable a) (θ : ℝ) :
    projectedMeasure (volume.withDensity a) θ = volume.withDensity (projectedDensity a θ) := by
  have hP : Measurable (sourceProjection θ) := by unfold sourceProjection; (have := @OAI.PlanarFalconer.continuous_sourceProjection; have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceFrame; have := @OAI.PlanarFalconer.measurable_projectedDensity; fun_prop)
  ext S hS
  rw [projectedMeasure,Measure.map_apply hP hS,withDensity_apply _ (hS.preimage hP),
    withDensity_apply _ hS]
  have h := (sourceFrame_measurePreserving θ).setLIntegral_comp_preimage (hS.preimage hP) ha
  have hset : sourceFrame θ ⁻¹' (sourceProjection θ ⁻¹' S) = S ×ˢ univ := by
    ext ⟨z,r⟩
    simp only [mem_preimage,sourceProjection_frame,mem_prod,mem_univ,and_true]
  rw [hset] at h
  change (∫⁻ p : ℝ × ℝ in S ×ˢ univ, a (sourceFrame θ p) ∂volume.prod volume) = _ at h
  rw [setLIntegral_prod _ (by (have := @OAI.PlanarFalconer.continuous_sourceProjection; have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceFrame; have := @OAI.PlanarFalconer.measurable_projectedDensity; fun_prop))] at h
  simpa only [setLIntegral_univ,projectedDensity] using h.symm
public noncomputable def sourceAlong (θ : ℝ) (x : Plane) : ℝ :=
  Real.cos θ * x 0 + Real.sin θ * x 1
theorem sourceFrame_inverse (θ : ℝ) (x : Plane) :
    sourceFrame θ (sourceProjection θ x,sourceAlong θ x) = x := by
  rw [sourceFrame_eq]
  ext i
  fin_cases i <;>
    simp [sourceProjection,sourceAlong,sourceNormal,sourceDirection,
      Complex.orthonormalBasisOneI_repr_apply,-Complex.ofReal_cos,-Complex.ofReal_sin] <;>
    nlinarith [congrArg (fun a : ℝ => x 0*a) (Real.sin_sq_add_cos_sq θ),
      congrArg (fun a : ℝ => x 1*a) (Real.sin_sq_add_cos_sq θ)]
theorem sourceFrame_line (θ : ℝ) (x : Plane) (r : ℝ) :
    sourceFrame θ (sourceProjection θ x,r+sourceAlong θ x) = x + r • sourceDirection θ := by
  have hx := sourceFrame_inverse θ x
  rw [sourceFrame_eq] at hx
  rw [sourceFrame_eq,add_smul]
  calc
    _ = (sourceProjection θ x • sourceNormal θ + sourceAlong θ x • sourceDirection θ) +
        r • sourceDirection θ := by abel
    _ = _ := by rw [hx]
theorem projectedDensity_line (a : Plane → ℝ≥0∞) (θ : ℝ) (x : Plane) :
    projectedDensity a θ (sourceProjection θ x) = ∫⁻ r : ℝ, a (x+r • sourceDirection θ) := by
  have h := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun r => a (sourceFrame θ (sourceProjection θ x,r))) (sourceAlong θ x)
  simp_rw [sourceFrame_line] at h
  exact h.symm
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.FiberSchwartz
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal SchwartzMap FourierTransform Convolution
theorem contDiff_sourceFrame (θ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (sourceFrame θ) := by
  have h : sourceFrame θ = fun p : ℝ × ℝ =>
      p.1 • sourceNormal θ + p.2 • sourceDirection θ := by
    funext p
    exact sourceFrame_eq θ p.1 p.2
  rw [h]
  (have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceFrame; fun_prop)
theorem continuous_sourceAlong (θ : ℝ) : Continuous (sourceAlong θ) := by
  unfold sourceAlong
  (have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceFrame; have := @OAI.PlanarFalconer.contDiff_sourceFrame; fun_prop)
theorem sourceAlong_frame (θ z r : ℝ) : sourceAlong θ (sourceFrame θ (z,r)) = r := by
  rw [sourceFrame_eq]
  simp [sourceAlong,sourceNormal,sourceDirection,
    Complex.orthonormalBasisOneI_repr_apply,-Complex.ofReal_cos,-Complex.ofReal_sin]
  nlinarith [congrArg (fun a : ℝ => r*a) (Real.sin_sq_add_cos_sq θ)]
public noncomputable def sourceRealFiber (a : Plane → ℝ) (θ z : ℝ) : ℝ :=
  ∫ r : ℝ, a (sourceFrame θ (z,r))
theorem sourceFiber_line_compact (a : Plane → ℝ) (hc : HasCompactSupport a) (θ z : ℝ) :
    HasCompactSupport (fun r : ℝ => a (sourceFrame θ (z,r))) := by
  apply HasCompactSupport.intro (hc.image (continuous_sourceAlong θ))
  intro r hr
  by_contra hn
  apply hr
  exact ⟨sourceFrame θ (z,r), subset_tsupport a hn, sourceAlong_frame θ z r⟩
theorem sourceRealFiber_compact (a : Plane → ℝ) (hc : HasCompactSupport a) (θ : ℝ) :
    HasCompactSupport (sourceRealFiber a θ) := by
  have hP : Continuous (sourceProjection θ) := by unfold sourceProjection; (have := @OAI.PlanarFalconer.continuous_sourceProjection; have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceFrame; have := @OAI.PlanarFalconer.contDiff_sourceFrame; have := @OAI.PlanarFalconer.continuous_sourceAlong; fun_prop)
  apply HasCompactSupport.intro (hc.image hP)
  intro z hz
  apply integral_eq_zero_of_ae
  filter_upwards with r
  by_contra hn
  exact hz ⟨sourceFrame θ (z,r), subset_tsupport a hn, sourceProjection_frame θ z r⟩
theorem sourceRealFiber_smooth (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (θ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (sourceRealFiber a θ) := by
  let g : ℝ → ℝ → ℝ := fun z r => a (sourceFrame θ (z,r))
  have hgs : ∀ z r, z ∈ (univ : Set ℝ) → r ∉ sourceAlong θ '' tsupport a → g z r = 0 := by
    intro z r _ hr
    by_contra hn
    exact hr ⟨sourceFrame θ (z,r), subset_tsupport a hn, sourceAlong_frame θ z r⟩
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry g) (univ ×ˢ univ) :=
    (ha.comp (contDiff_sourceFrame θ)).contDiffOn
  have h := contDiffOn_convolution_right_with_param_comp (μ := (volume : Measure ℝ))
    (ContinuousLinearMap.mul ℝ ℝ) (v := fun _ : ℝ => (0 : ℝ)) contDiffOn_const
    isOpen_univ (hc.image (continuous_sourceAlong θ)) hgs
    (f := fun _ : ℝ => (1 : ℝ)) (continuous_const.locallyIntegrable) hg
  rw [contDiffOn_univ] at h
  convert h using 1
  funext z
  simp only [convolution,ContinuousLinearMap.mul_apply',one_mul,zero_sub,g,sourceRealFiber]
  exact (integral_neg_eq_self (fun r : ℝ => a (sourceFrame θ (z,r))) volume).symm
public noncomputable def sourceSchwartzFiber (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (θ : ℝ) : 𝓢(ℝ, ℝ) :=
  (sourceRealFiber_compact a hc θ).toSchwartzMap (sourceRealFiber_smooth a hc ha θ)
@[simp] theorem sourceSchwartzFiber_apply (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (θ z : ℝ) :
    sourceSchwartzFiber a hc ha θ z = ∫ r : ℝ, a (sourceFrame θ (z,r)) := rfl
theorem sourceSchwartzFiber_nonneg (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x) (θ z : ℝ) :
    0 ≤ sourceSchwartzFiber a hc ha θ z := integral_nonneg (fun _ => hn _)
theorem sourceSchwartzFiber_density (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x) (θ z : ℝ) :
    ENNReal.ofReal (sourceSchwartzFiber a hc ha θ z) =
      projectedDensity (fun x => ENNReal.ofReal (a x)) θ z := by
  apply ofReal_integral_eq_lintegral_ofReal
  · exact (ha.continuous.comp ((continuous_sourceFrame θ).comp (by (have := @OAI.PlanarFalconer.continuous_sourceFrame; have := @OAI.PlanarFalconer.measurable_projectedDensity; have := @OAI.PlanarFalconer.contDiff_sourceFrame; have := @OAI.PlanarFalconer.continuous_sourceAlong; fun_prop)))).integrable_of_hasCompactSupport
      (sourceFiber_line_compact a hc θ z)
  · exact Filter.Eventually.of_forall (fun r => hn _)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.FiberSlice
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal SchwartzMap FourierTransform RealInnerProductSpace
public noncomputable def sourceDensityMeasure (a : Plane → ℝ) : Measure Plane :=
  volume.withDensity (fun x => ENNReal.ofReal (a x))
theorem sourceDensityMeasure_finite (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : Continuous a) (hn : ∀ x, 0 ≤ a x) : IsFiniteMeasure (sourceDensityMeasure a) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (ha.integrable_of_hasCompactSupport hc)
    (Filter.Eventually.of_forall hn)]
  exact ENNReal.ofReal_ne_top
theorem sourceSchwartzFiber_measure (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x) (θ : ℝ) :
    projectedMeasure (sourceDensityMeasure a) θ =
      volume.withDensity (fun z => ENNReal.ofReal (sourceSchwartzFiber a hc ha θ z)) := by
  rw [sourceDensityMeasure,projectedMeasure_withDensity _ ha.continuous.measurable.ennreal_ofReal]
  congr 1
  funext z
  exact (sourceSchwartzFiber_density a hc ha hn θ z).symm
theorem schwartz_density_fourier (f : 𝓢(ℝ, ℝ)) (hf : ∀ z, 0 ≤ f z) (ξ : ℝ) :
    (𝓕 (complexSchwartz f)) ξ =
      sourceFourier (volume.withDensity (fun z => ENNReal.ofReal (f z))) ξ := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  simp only [sourceFourier,charFun_apply]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (hf z)]
  change Complex.exp _ * (f z : ℂ) = (f z : ℂ) * Complex.exp _
  rw [mul_comm]
  congr 2
  simp only [Real.inner_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring
theorem sourceSchwartzFiber_fourier (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x) (θ ξ : ℝ) :
    (𝓕 (complexSchwartz (sourceSchwartzFiber a hc ha θ))) ξ =
      sourceFourier (sourceDensityMeasure a) (ξ • sourceNormal θ) := by
  let := sourceDensityMeasure_finite a hc ha.continuous hn
  rw [schwartz_density_fourier _ (sourceSchwartzFiber_nonneg a hc ha hn θ),
    ← sourceSchwartzFiber_measure a hc ha hn θ,source_fourier_slice]
theorem sourceSchwartzFiber_sliceEnergy (a : Plane → ℝ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hn : ∀ x, 0 ≤ a x) (θ s : ℝ) :
    (∫⁻ ξ : ℝ, ENNReal.ofReal
      (‖(𝓕 (complexSchwartz (sourceSchwartzFiber a hc ha θ))) ξ‖^2 * |ξ|^(s-1))) =
        sourceSliceEnergy (sourceDensityMeasure a) s θ := by
  simp_rw [sourceSchwartzFiber_fourier a hc ha hn θ]
  apply lintegral_congr
  intro ξ
  exact ENNReal.ofReal_mul (sq_nonneg _)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SmoothKernel
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology Convolution
public noncomputable def sourceBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : Plane) where
  rIn := ε/2
  rOut := ε
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith
public noncomputable def sourceMollifier (ε : ℝ) (hε : 0 < ε) : Plane → ℝ :=
  (sourceBump ε hε).normed volume
theorem sourceMollifier_nonneg (ε : ℝ) (hε : 0 < ε) (x : Plane) :
    0 ≤ sourceMollifier ε hε x := (sourceBump ε hε).nonneg_normed x
theorem sourceMollifier_smooth (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (sourceMollifier ε hε) := (sourceBump ε hε).contDiff_normed
theorem sourceMollifier_compact (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (sourceMollifier ε hε) := (sourceBump ε hε).hasCompactSupport_normed
theorem sourceMollifier_support (ε : ℝ) (hε : 0 < ε) :
    Function.support (sourceMollifier ε hε) = ball (0 : Plane) ε :=
  (sourceBump ε hε).support_normed_eq
theorem sourceMollifier_integral (ε : ℝ) (hε : 0 < ε) :
    (∫ x, sourceMollifier ε hε x) = 1 := (sourceBump ε hε).integral_normed
public instance sourceMollifier_probability (ε : ℝ) (hε : 0 < ε) :
    IsProbabilityMeasure (sourceDensityMeasure (sourceMollifier ε hε)) := by
  constructor
  rw [sourceDensityMeasure,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (f := sourceMollifier ε hε)
      ((sourceBump ε hε).integrable_normed (μ := volume))
      (Eventually.of_forall (sourceMollifier_nonneg ε hε)),sourceMollifier_integral]
  exact ENNReal.ofReal_one
theorem sourceMollifier_energy_le (α : Measure Plane) [IsFiniteMeasure α]
    (ε : ℝ) (hε : 0 < ε) {s : ℝ} (hs : 0 < s) (hs2 : s < 2) :
    rieszEnergy (α ∗ sourceDensityMeasure (sourceMollifier ε hε)) s ≤ rieszEnergy α s :=
  rieszEnergy_convolution_probability_le α _ hs hs2
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialPreparation
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal
theorem exists_frostman_above_one (E : Set Plane) (hE : IsCompact E)
    (hd : 1 < dimH E) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ ζ : ProbabilityMeasure Plane,
      (ζ : Measure Plane) Eᶜ = 0 ∧ NullSingletonClass (ζ : Measure Plane) ∧
      ∃ C : ℝ, 0 < C ∧ BallBound ζ (1+δ) C ∧
        ∀ u : ℝ, 0 < u → u < 1+δ → rieszEnergy ζ u < ∞ := by
  obtain ⟨a,ha1,ha⟩ := exists_between (lt_min hd (by norm_num : (1 : ℝ≥0∞) < 2))
  have ha2 := ha.trans_le (min_le_right _ _)
  have hatop : a ≠ ∞ := ne_of_lt (ha2.trans_le (le_top))
  have har1 : 1 < a.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (by simp) hatop).mpr ha1
  have har2 : a.toReal < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hatop (by simp)).mpr ha2
  have has : 0 < a.toNNReal := ENNReal.toNNReal_pos (zero_lt_one.trans ha1).ne' hatop
  obtain ⟨ζ,hζ,C,hC,hb⟩ := frostman_probability E hE has
    (by rw [ENNReal.coe_toNNReal hatop]; exact ha.trans_le (min_le_left _ _))
  have hball : BallBound ζ (1+(a.toReal-1)) C := by
    simpa only [BallBound, add_sub_cancel, ENNReal.toReal] using hb
  refine ⟨a.toReal-1,by linarith,by linarith,ζ,hζ,
    noAtoms_of_ball_bound ζ (by linarith) hball,C,hC,hball,?_⟩
  intro u hu hus
  exact rieszEnergy_lt_top_of_ball_bound ζ hu hus hball
theorem normalized_restriction_ball_bound (μ : ProbabilityMeasure Plane)
    {s C : ℝ} (hb : BallBound μ s C) (hC : 0 < C)
    (A : Set Plane) (hA : MeasurableSet A) (hpos : 0 < (μ : Measure Plane) A) :
    ∃ ν : ProbabilityMeasure Plane, (ν : Measure Plane) Aᶜ = 0 ∧
      ∃ D : ℝ, 0 < D ∧ BallBound ν s D ∧
        (ν : Measure Plane) = (ENNReal.ofReal (((μ : Measure Plane) A).toReal))⁻¹ •
          (μ : Measure Plane).restrict A := by
  let m := ((μ : Measure Plane) A).toReal
  have hm : 0 < m := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hmass : (μ : Measure Plane).restrict A univ = ENNReal.ofReal m := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  let ν₀ := ENNReal.ofReal m⁻¹ • (μ : Measure Plane).restrict A
  have hprob : IsProbabilityMeasure ν₀ := by
    constructor
    dsimp [ν₀]
    rw [hmass,
      ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hm.ne',ENNReal.ofReal_one]
  let ν : ProbabilityMeasure Plane := ⟨ν₀,hprob⟩
  refine ⟨ν,?_,m⁻¹*C,mul_pos (inv_pos.mpr hm) hC,?_,?_⟩
  · simp [ν,ν₀,Measure.smul_apply,Measure.restrict_apply hA.compl]
  · intro x r hr
    change ν₀ (ball x r) ≤ _
    dsimp [ν₀]
    rw [Measure.restrict_apply measurableSet_ball]
    calc
      _ ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal (C*r^s) :=
        mul_le_mul_right ((measure_mono inter_subset_left).trans (hb x r hr)) _
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · change ENNReal.ofReal m⁻¹ • _ = (ENNReal.ofReal m)⁻¹ • _
    rw [ENNReal.ofReal_inv_of_pos hm]
theorem support_subset_carrier (μ : Measure Plane) {E : Set Plane}
    (hE : IsClosed E) (hμ : μ Eᶜ = 0) : μ.support ⊆ E :=
  μ.support_subset_of_isClosed hE hμ
theorem exists_distinct_support_points (μ : ProbabilityMeasure Plane)
    [NullSingletonClass (μ : Measure Plane)] :
    ∃ x ∈ (μ : Measure Plane).support, ∃ y ∈ (μ : Measure Plane).support, x ≠ y := by
  obtain ⟨x,hx⟩ := (μ : Measure Plane).nonempty_support (by
    intro h; have := congrArg (fun ν : Measure Plane => ν univ) h; simp at this)
  have hcomp : (μ : Measure Plane) {x}ᶜ = 1 := by
    rw [measure_compl (measurableSet_singleton x) (measure_ne_top _ _)]
    simp
  obtain ⟨y,hy,hyS⟩ := (μ : Measure Plane).nonempty_inter_support_of_pos
    (by rw [hcomp]; exact zero_lt_one)
  exact ⟨x,hx,y,hyS,fun he => hy (by simp [he])⟩
theorem radial_parameters {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 < 1+δ/2 ∧ 1+δ/2 < 2 ∧ 1 < 1+δ/8 ∧ 1+δ/8 < 2 ∧
      0 < 1-δ/4 ∧
      (1+δ/8)*(2-(1+δ/2)) < 1-δ/4 ∧
      1-δ/4 < 2-(1+δ/8) ∧ 1+δ/2 < 1+δ ∧ 1-δ/4 < 1+δ := by
  constructor <;> (try constructor) <;> (try constructor) <;>
    (try constructor) <;> (try constructor) <;> (try constructor) <;>
    (try constructor) <;> (try constructor) <;> nlinarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialContinuity
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal NNReal Topology
public abbrev UnitCircle := {z : Plane // ‖z‖ = 1}
theorem disjoint_sub_ne_zero {A B : Set Plane} (hAB : Disjoint A B)
    (x : A) (y : B) : (y : Plane) - x ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  exact Set.disjoint_left.mp hAB x.property (he ▸ y.property)
public noncomputable def radialOn {A B : Set Plane} (hAB : Disjoint A B)
    (x : A) (y : B) : UnitCircle :=
  ⟨‖(y : Plane)-x‖⁻¹ • ((y : Plane)-x), norm_smul_inv_norm (disjoint_sub_ne_zero hAB x y)⟩
public noncomputable def radialProbability {A B : Set Plane} (hAB : Disjoint A B)
    (μ : ProbabilityMeasure B) (x : A) : ProbabilityMeasure UnitCircle :=
  μ.map (f := radialOn hAB x) ((Continuous.subtype_mk (((continuous_subtype_val.sub continuous_const).norm.inv₀ (fun y => norm_ne_zero_iff.mpr (disjoint_sub_ne_zero hAB x y))).smul (continuous_subtype_val.sub continuous_const)) _).measurable.aemeasurable)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialDensity
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
public noncomputable def sourceUnitDirection (θ : ℝ) : UnitCircle :=
  ⟨sourceDirection θ,norm_sourceDirection θ⟩
theorem continuous_sourceUnitDirection : Continuous sourceUnitDirection :=
  continuous_sourceDirection.subtype_mk _
public noncomputable def sourceRadialVector (x y : Plane) : Plane :=
  if y=x then sourceDirection 0 else ‖y-x‖⁻¹ • (y-x)
theorem norm_sourceRadialVector (x y : Plane) : ‖sourceRadialVector x y‖ = 1 := by
  unfold sourceRadialVector
  split_ifs with h
  · exact norm_sourceDirection _
  · exact norm_smul_inv_norm (sub_ne_zero.mpr h)
public noncomputable def sourceRadialUnit (x y : Plane) : UnitCircle :=
  ⟨sourceRadialVector x y,norm_sourceRadialVector x y⟩
theorem measurable_sourceRadialUnit (x : Plane) : Measurable (sourceRadialUnit x) := by
  apply Measurable.subtype_mk
  unfold sourceRadialVector
  exact Measurable.ite (measurableSet_singleton x) measurable_const (by (have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; fun_prop))
theorem sourceRadialUnit_ray (x : Plane) (θ : ℝ) {r : ℝ} (hr : 0 < r) :
    sourceRadialUnit x (x+r • sourceDirection θ) = sourceUnitDirection θ := by
  have hne : x+r • sourceDirection θ ≠ x := by
    intro h
    have hn := congrArg (fun y : Plane => ‖y-x‖) h
    simp only [add_sub_cancel_left,norm_smul,norm_sourceDirection,mul_one,sub_self,norm_zero,
      Real.norm_eq_abs,abs_of_pos hr] at hn
    exact hr.ne' hn
  apply Subtype.ext
  simp [sourceRadialUnit,sourceRadialVector,hne,sourceUnitDirection,norm_smul,
    norm_sourceDirection,Real.norm_eq_abs,abs_of_pos hr,smul_smul,hr.ne']
public noncomputable def sourceRadialDensity (a : Plane → ℝ≥0∞) (x : Plane) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * a (x+r • sourceDirection θ)
theorem measurable_sourceRadialDensity (a : Plane → ℝ≥0∞)
    (ha : Measurable a) (x : Plane) : Measurable (sourceRadialDensity a x) := by
  unfold sourceRadialDensity
  have h : Measurable (fun p : ℝ × ℝ =>
    ENNReal.ofReal p.2 * a (x+p.2 • sourceDirection p.1)) := by (have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; have := @OAI.PlanarFalconer.measurable_sourceRadialUnit; fun_prop)
  exact h.lintegral_prod_right'
theorem translated_plane_polar_lintegral (f : Plane → ℝ≥0∞) (hf : Measurable f) (x : Plane) :
    (∫⁻ θ in Ioc 0 (2*Real.pi), ∫⁻ r in Ioi (0:ℝ),
      ENNReal.ofReal r * f (x+r • sourceDirection θ)) = ∫⁻ y : Plane, f y := by
  exact (plane_polar_lintegral (fun y => f (x+y)) (by (have := @OAI.PlanarFalconer.continuous_sourceDirection; have := @OAI.PlanarFalconer.continuous_sourceUnitDirection; have := @OAI.PlanarFalconer.measurable_sourceRadialUnit; have := @OAI.PlanarFalconer.measurable_sourceRadialDensity; fun_prop))).trans
    (lintegral_add_left_eq_self (μ := (volume : Measure Plane)) f x)
theorem sourceRadialUnit_withDensity (a : Plane → ℝ≥0∞) (ha : Measurable a) (x : Plane) :
    (volume.withDensity a).map (sourceRadialUnit x) =
      ((volume.restrict (Ioc 0 (2*Real.pi))).withDensity (sourceRadialDensity a x)).map
        sourceUnitDirection := by
  ext S hS
  rw [Measure.map_apply (measurable_sourceRadialUnit x) hS,
    Measure.map_apply continuous_sourceUnitDirection.measurable hS,
    withDensity_apply _ (hS.preimage (measurable_sourceRadialUnit x)),
    withDensity_apply _ (hS.preimage continuous_sourceUnitDirection.measurable)]
  let F : Plane → ℝ≥0∞ := (sourceRadialUnit x ⁻¹' S).indicator a
  have hF : Measurable F := ha.indicator (hS.preimage (measurable_sourceRadialUnit x))
  rw [← lintegral_indicator (hS.preimage (measurable_sourceRadialUnit x))]
  rw [← translated_plane_polar_lintegral F hF x]
  rw [← lintegral_indicator (hS.preimage continuous_sourceUnitDirection.measurable)]
  apply lintegral_congr
  intro θ
  by_cases hθ : sourceUnitDirection θ ∈ S
  · simp only [Set.indicator_of_mem (show θ ∈ sourceUnitDirection ⁻¹' S from hθ)]
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
    have hy : x+r • sourceDirection θ ∈ sourceRadialUnit x ⁻¹' S := by
      simpa only [mem_preimage,sourceRadialUnit_ray x θ hr] using hθ
    change _ * (sourceRadialUnit x ⁻¹' S).indicator a _ = _
    rw [Set.indicator_of_mem hy]
  · simp only [Set.indicator_of_notMem (show θ ∉ sourceUnitDirection ⁻¹' S from hθ)]
    calc
      _ = ∫⁻ r in Ioi (0:ℝ), (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
        have hy : x+r • sourceDirection θ ∉ sourceRadialUnit x ⁻¹' S := by
          simpa only [mem_preimage,sourceRadialUnit_ray x θ hr] using hθ
        change _ * (sourceRadialUnit x ⁻¹' S).indicator a _ = 0
        rw [Set.indicator_of_notMem hy,mul_zero]
      _ = 0 := by simp
theorem sourceRadialDensity_le (a : Plane → ℝ≥0∞) (x : Plane) {D : ℝ}
    (hbound : ∀ y, a y ≠ 0 → dist y x ≤ D) (θ : ℝ) :
    sourceRadialDensity a x θ ≤ ENNReal.ofReal D * projectedDensity a θ (sourceProjection θ x) := by
  rw [projectedDensity_line]
  calc
    _ ≤ ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal D * a (x+r • sourceDirection θ) := by
      apply lintegral_mono_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
      change 0 < r at hr
      by_cases hz : a (x+r • sourceDirection θ) = 0
      · simp [hz]
      · apply mul_le_mul_left
        apply ENNReal.ofReal_le_ofReal
        have h := hbound (x+r • sourceDirection θ) hz
        simpa [dist_eq_norm,norm_smul,norm_sourceDirection,Real.norm_eq_abs,abs_of_pos hr] using h
    _ = ENNReal.ofReal D * ∫⁻ r in Ioi (0:ℝ), a (x+r • sourceDirection θ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (lintegral_mono' Measure.restrict_le_self (le_refl _)) _
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.WeakApproximation
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology Convolution
theorem sourceMollifier_test_tendsto_at {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) (f : Plane → ℝ)
    (hf : Measurable f) (hc : ContinuousAt f 0) :
    Tendsto (fun n => ∫ x, f x ∂sourceDensityMeasure (sourceMollifier (ε n) (hε n)))
      atTop (𝓝 (f 0)) := by
  have ht : Tendsto (fun x : Plane => f (-x)) (𝓝 0) (𝓝 (f 0)) := by
    exact hc.tendsto.comp (by simpa only [neg_zero] using continuous_neg.tendsto (0 : Plane))
  have h := ContDiffBump.convolution_tendsto_right
    (μ := (volume : Measure Plane)) (φ := fun n => sourceBump (ε n) (hε n))
    (g := fun _ : ℕ => fun x : Plane => f (-x)) (k := fun _ => (0 : Plane))
    hlim (Eventually.of_forall (fun _ => (hf.comp measurable_neg).aestronglyMeasurable))
    (ht.comp tendsto_snd) tendsto_const_nhds
  have he (n : ℕ) : (∫ x, f x ∂sourceDensityMeasure (sourceMollifier (ε n) (hε n))) =
      ∫ x, sourceMollifier (ε n) (hε n) x • f x := by
    rw [sourceDensityMeasure,integral_withDensity_eq_integral_toReal_smul
      (sourceMollifier_smooth _ _).continuous.measurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (sourceMollifier_nonneg _ _ _)]
  simp_rw [he]
  simpa only [convolution,ContinuousLinearMap.lsmul_apply,zero_sub,neg_neg,sourceMollifier] using h
theorem sourceMollification_test_tendsto (α : Measure Plane) [IsFiniteMeasure α]
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (f : Plane → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C)
    (hc : ∀ᵐ y ∂α, ContinuousAt f y) :
    Tendsto (fun n => ∫ x, f x ∂(α ∗ sourceDensityMeasure (sourceMollifier (ε n) (hε n))))
      atTop (𝓝 (∫ x, f x ∂α)) := by
  let κ := fun n => sourceDensityMeasure (sourceMollifier (ε n) (hε n))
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
    have hcont : ContinuousAt (fun z : Plane => f (y+z)) 0 := by
      exact hy.comp_of_eq (continuous_const.add continuous_id).continuousAt (add_zero y)
    simpa only [add_zero] using sourceMollifier_test_tendsto_at hε hlim
      (fun z => f (y+z)) (hf.comp (measurable_const.add measurable_id)) hcont
  have h := tendsto_integral_of_dominated_convergence (fun _ => C) hm (integrable_const C) hbound hpoint
  have he (n : ℕ) : (∫ x, f x ∂(α ∗ κ n)) = ∫ y, ∫ z, f (y+z) ∂κ n ∂α := integral_conv (hi n)
  change Tendsto (fun n => ∫ x, f x ∂(α ∗ κ n)) atTop (𝓝 (∫ x, f x ∂α))
  simp_rw [he]
  exact h
theorem continuousAt_sourceRadialUnit (x y : Plane) (hy : y ≠ x) :
    ContinuousAt (sourceRadialUnit x) y := by
  rw [ContinuousAt,tendsto_subtype_rng]
  change ContinuousAt (sourceRadialVector x) y
  have hd : ContinuousAt (fun z : Plane => z-x) y := (continuous_id.sub continuous_const).continuousAt
  have h := (hd.norm.inv₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))).smul hd
  apply h.congr_of_eventuallyEq
  have hne : ∀ᶠ z in 𝓝 y, z ≠ x := isClosed_singleton.isOpen_compl.mem_nhds hy
  filter_upwards [hne] with z hz
  simp [sourceRadialVector,hz]
theorem sourceMollification_radial_test_tendsto (α : Measure Plane) [IsFiniteMeasure α]
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (x : Plane) (hx : ∀ᵐ y ∂α, y ≠ x) (F : BoundedContinuousFunction UnitCircle ℝ) :
    Tendsto (fun n => ∫ ω, F ω ∂(α ∗ sourceDensityMeasure (sourceMollifier (ε n) (hε n))).map
      (sourceRadialUnit x)) atTop (𝓝 (∫ ω, F ω ∂α.map (sourceRadialUnit x))) := by
  simp_rw [integral_map (measurable_sourceRadialUnit x).aemeasurable F.continuous.aestronglyMeasurable]
  exact sourceMollification_test_tendsto α hε hlim (fun y => F (sourceRadialUnit x y))
    (F.continuous.measurable.comp (measurable_sourceRadialUnit x))
    (fun y => F.norm_coe_le_norm _) (hx.mono (fun y hy =>
      F.continuous.continuousAt.comp (continuousAt_sourceRadialUnit x y hy)))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialTestNorm
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
public noncomputable def sourceArcLength : Measure UnitCircle :=
  (volume.restrict (Ioc 0 (2*Real.pi))).map sourceUnitDirection
public instance sourceArcLength_finite : IsFiniteMeasure sourceArcLength := by
  unfold sourceArcLength
  infer_instance
public noncomputable def sourceTestNorm (q : ℝ) (γ : Measure UnitCircle) : ℝ≥0∞ :=
  ⨆ (F : BoundedContinuousFunction UnitCircle ℝ)
    (_ : eLpNorm F (ENNReal.ofReal q) sourceArcLength ≤ 1),
      ENNReal.ofReal ‖∫ ω, F ω ∂γ‖
theorem sourceTestNorm_lowerSemicontinuous {X : Type*} [TopologicalSpace X]
    (γ : X → Measure UnitCircle) (q : ℝ)
    (hγ : ∀ F : BoundedContinuousFunction UnitCircle ℝ,
      Continuous (fun x => ∫ ω, F ω ∂γ x)) :
    LowerSemicontinuous (fun x => sourceTestNorm q (γ x)) := by
  unfold sourceTestNorm
  apply lowerSemicontinuous_biSup
  intro F _
  exact (ENNReal.continuous_ofReal.comp (hγ F).norm).lowerSemicontinuous
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.TestNormRepresentation
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem sourceTestNorm_test_bound (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {q : ℝ} (hN : sourceTestNorm q γ ≠ ∞)
    (F : BoundedContinuousFunction UnitCircle ℝ) :
    ‖∫ ω, F ω ∂γ‖ ≤ (sourceTestNorm q γ).toReal *
      (eLpNorm F (ENNReal.ofReal q) sourceArcLength).toReal := by
  have hf : MemLp F (ENNReal.ofReal q) sourceArcLength :=
    (memLp_top_of_bound F.continuous.aestronglyMeasurable ‖F‖
      (Eventually.of_forall F.norm_coe_le_norm)).mono_exponent le_top
  have haux (a : ℝ) (ha : (eLpNorm F (ENNReal.ofReal q) sourceArcLength).toReal < a) :
      ‖∫ ω, F ω ∂γ‖ ≤ (sourceTestNorm q γ).toReal * a := by
    have ha0 : 0 < a := lt_of_le_of_lt ENNReal.toReal_nonneg ha
    let G : BoundedContinuousFunction UnitCircle ℝ := a⁻¹ • F
    have hG : eLpNorm G (ENNReal.ofReal q) sourceArcLength ≤ 1 := by
      change eLpNorm (a⁻¹ • (F : UnitCircle → ℝ)) _ _ ≤ _
      rw [eLpNorm_const_smul]
      have hn : eLpNorm F (ENNReal.ofReal q) sourceArcLength ≤ ENNReal.ofReal a :=
        (ENNReal.le_ofReal_iff_toReal_le hf.eLpNorm_ne_top ha0.le).mpr ha.le
      calc
        ‖a⁻¹‖ₑ * eLpNorm F (ENNReal.ofReal q) sourceArcLength ≤
            ENNReal.ofReal a⁻¹ * ENNReal.ofReal a := by
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha0)]
          exact mul_le_mul_right hn _
        _ = 1 := by rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha0.le), inv_mul_cancel₀ ha0.ne', ENNReal.ofReal_one]
    have hb : ENNReal.ofReal ‖∫ ω, G ω ∂γ‖ ≤ sourceTestNorm q γ :=
      le_iSup_of_le G (le_iSup_of_le hG le_rfl)
    have hb' := (ENNReal.ofReal_le_iff_le_toReal hN).mp hb
    change ‖∫ ω, a⁻¹ • F ω ∂γ‖ ≤ _ at hb'
    rw [integral_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha0)] at hb'
    calc
      ‖∫ ω, F ω ∂γ‖ = a * (a⁻¹ * ‖∫ ω, F ω ∂γ‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]
      _ ≤ a * (sourceTestNorm q γ).toReal := mul_le_mul_of_nonneg_left hb' ha0.le
      _ = _ := mul_comm _ _
  apply ge_of_tendsto (f := fun a : ℝ => (sourceTestNorm q γ).toReal * a)
    ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
      (show 𝓝[>] (eLpNorm F (ENNReal.ofReal q) sourceArcLength).toReal ≤
        𝓝 (eLpNorm F (ENNReal.ofReal q) sourceArcLength).toReal from nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact haux a ha
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.TestNormMeasurable
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem sourceTestNorm_measurable_test_bound (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {q : ℝ} (hq : 1 ≤ q) (hN : sourceTestNorm q γ ≠ ∞)
    (f : UnitCircle → ℝ) (hf : MemLp f (ENNReal.ofReal q) (γ + sourceArcLength)) :
    ‖∫ ω, f ω ∂γ‖ ≤ (sourceTestNorm q γ).toReal *
      (eLpNorm f (ENNReal.ofReal q) sourceArcLength).toReal := by
  let μ := γ + sourceArcLength
  let Q := ENNReal.ofReal q
  have hQ : 1 ≤ Q := by simpa [Q] using ENNReal.ofReal_le_ofReal hq
  let : Fact (1 ≤ Q) := ⟨hQ⟩
  have hγ : γ ≤ μ := le_add_of_nonneg_right bot_le
  have hν : sourceArcLength ≤ μ := le_add_of_nonneg_left bot_le
  have hν' : sourceArcLength ≤ (1 : ℝ≥0∞) • μ := by simpa using hν
  let R : Lp ℝ Q μ →L[ℝ] Lp ℝ Q sourceArcLength :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hν'
  have hR (g : Lp ℝ Q μ) : R g =ᵐ[sourceArcLength] g :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hν' g
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (show Q ≠ ∞ from ENNReal.ofReal_ne_top)
  have hclosed : IsClosed {g : Lp ℝ Q μ | ‖∫ ω, g ω ∂γ‖ ≤
      (sourceTestNorm q γ).toReal * ‖R g‖} :=
    isClosed_le (continuous_integral_Lp_of_le γ μ hγ hQ).norm
      (continuous_const.mul R.continuous.norm)
  have hall (g : Lp ℝ Q μ) : ‖∫ ω, g ω ∂γ‖ ≤ (sourceTestNorm q γ).toReal * ‖R g‖ := by
    apply (hclosed.closure_subset_iff (s := Set.range (BoundedContinuousFunction.toLp Q μ ℝ))).mpr ?_ (hd g)
    rintro _ ⟨F, rfl⟩
    have hF := BoundedContinuousFunction.coeFn_toLp Q μ ℝ F
    have hi := integral_congr_ae (hγ.absolutelyContinuous.ae_eq hF)
    have hn : ‖R (BoundedContinuousFunction.toLp Q μ ℝ F)‖ =
        (eLpNorm F Q sourceArcLength).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae ((hR _).trans (hν.absolutelyContinuous.ae_eq hF))]
    change ‖∫ ω, (BoundedContinuousFunction.toLp Q μ ℝ F) ω ∂γ‖ ≤ _
    rw [hi, hn]
    exact sourceTestNorm_test_bound γ hN F
  have hg := hall (hf.toLp f)
  have he := hf.coeFn_toLp
  rw [integral_congr_ae (hγ.absolutelyContinuous.ae_eq he)] at hg
  have hn : ‖R (hf.toLp f)‖ = (eLpNorm f Q sourceArcLength).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae ((hR _).trans (hν.absolutelyContinuous.ae_eq he))]
  rwa [hn] at hg
theorem sourceTestNorm_absolutelyContinuous (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {q : ℝ} (hq : 1 ≤ q) (hN : sourceTestNorm q γ ≠ ∞) : γ ≪ sourceArcLength := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hνs
  let f : UnitCircle → ℝ := s.indicator (fun _ => 1)
  have hf : MemLp f (ENNReal.ofReal q) (γ + sourceArcLength) :=
    memLp_indicator_const _ hs _ (Or.inr (measure_ne_top _ _))
  have hb := sourceTestNorm_measurable_test_bound γ hq hN f hf
  have he : f =ᵐ[sourceArcLength] 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hνs] with x hx
    exact Set.indicator_of_notMem hx _
  rw [eLpNorm_congr_ae he, eLpNorm_zero, ENNReal.toReal_zero, mul_zero] at hb
  have hi : (∫ x, f x ∂γ) = (γ s).toReal := by
    simp [f, integral_indicator hs, measureReal_def]
  rw [hi, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] at hb
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hb ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top γ s)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.TestNormDensity
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem sourceTestNorm_bounded_density_lower (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {p q : ℝ} (hpq : p.HolderConjugate q) (hN : sourceTestNorm q γ ≠ ∞)
    (F : UnitCircle → ℝ≥0∞) (hF : Measurable F) {B : ℝ≥0∞}
    (hB : B ≠ ∞) (hFB : ∀ x, F x ≤ B)
    (hFR : ∀ᵐ x ∂sourceArcLength, F x ≤ γ.rnDeriv sourceArcLength x) :
    (∫⁻ x, F x^p ∂sourceArcLength)^(1/p) ≤ sourceTestNorm q γ := by
  have hq : 1 ≤ q := (Real.holderConjugate_iff.mp hpq.symm).1.le
  have hAC := sourceTestNorm_absolutelyContinuous γ hq hN
  have hmass : (∫⁻ x, F x^p ∂sourceArcLength) ≠ ∞ := by
    apply ne_of_lt
    calc
      (∫⁻ x, F x^p ∂sourceArcLength) ≤ ∫⁻ _, B^p ∂sourceArcLength :=
        lintegral_mono (fun x => ENNReal.rpow_le_rpow (hFB x) hpq.nonneg)
      _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hpq.nonneg hB).lt_top
          (measure_lt_top sourceArcLength univ)
  by_cases hzero : (∫⁻ x, F x^p ∂sourceArcLength) = 0
  · rw [hzero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpq.pos)]
    exact bot_le
  obtain ⟨h, hh, ⟨C, hC, hhC⟩, hnorm, hpair⟩ :=
    exists_bounded_normalized_dual_density sourceArcLength F hF hpq hB hFB hzero hmass
  have hht (x : UnitCircle) : h x ≠ ∞ := ne_of_lt ((hhC x).trans_lt hC.lt_top)
  have hen (x : UnitCircle) : ‖(h x).toReal‖ₑ = h x := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hht x)]
  have hm : MemLp (fun x => (h x).toReal) (ENNReal.ofReal q) (γ + sourceArcLength) :=
    (memLp_top_of_bound hh.ennreal_toReal.aestronglyMeasurable C.toReal
      (Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hC (hhC x)))).mono_exponent le_top
  have hn : eLpNorm (fun x => (h x).toReal) (ENNReal.ofReal q) sourceArcLength = 1 := by
    rw [_oai_eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
      ENNReal.ofReal_ne_top hh.ennreal_toReal.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpq.symm.nonneg]
    simp_rw [hen]
    rw [hnorm, ENNReal.one_rpow]
  have hb := sourceTestNorm_measurable_test_bound γ hq hN (fun x => (h x).toReal) hm
  rw [hn, ENNReal.toReal_one, mul_one] at hb
  have hi : Integrable (fun x => (h x).toReal) γ :=
    (hm.mono_measure (le_add_of_nonneg_right bot_le)).integrable
      (by simpa using ENNReal.ofReal_le_ofReal hq)
  have hlin : (∫⁻ x, h x ∂γ) ≤ sourceTestNorm q γ := by
    have he : ENNReal.ofReal ‖∫ x, (h x).toReal ∂γ‖ = ∫⁻ x, h x ∂γ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => ENNReal.toReal_nonneg)),
        ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))]
      exact lintegral_congr (fun x => ENNReal.ofReal_toReal (hht x))
    rw [← he]
    exact (ENNReal.ofReal_le_iff_le_toReal hN).mpr hb
  rw [← hpair]
  calc
    (∫⁻ x, F x * h x ∂sourceArcLength) ≤
        ∫⁻ x, γ.rnDeriv sourceArcLength x * h x ∂sourceArcLength :=
      lintegral_mono_ae (hFR.mono (fun x hx => mul_le_mul_left hx _))
    _ = ∫⁻ x, h x ∂γ := by
      have he := lintegral_withDensity_eq_lintegral_mul sourceArcLength
        (Measure.measurable_rnDeriv γ sourceArcLength) hh
      rw [Measure.withDensity_rnDeriv_eq γ sourceArcLength hAC] at he
      exact he.symm
    _ ≤ _ := hlin
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadonLpDensity
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
theorem sourceTestNorm_rnDeriv_eLpNorm_le (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {p q : ℝ} (hpq : p.HolderConjugate q) (hN : sourceTestNorm q γ ≠ ∞) :
    eLpNorm (fun x => (γ.rnDeriv sourceArcLength x).toReal) (ENNReal.ofReal p) sourceArcLength ≤
      sourceTestNorm q γ := by
  let R := γ.rnDeriv sourceArcLength
  let F : ℕ → UnitCircle → ℝ := fun n x => min (R x).toReal n
  have hm (n : ℕ) : Measurable (F n) :=
    (Measure.measurable_rnDeriv γ sourceArcLength).ennreal_toReal.min measurable_const
  have hpos (n : ℕ) (x : UnitCircle) : 0 ≤ F n x :=
    le_min ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hb (n : ℕ) : eLpNorm (F n) (ENNReal.ofReal p) sourceArcLength ≤ sourceTestNorm q γ := by
    have h := sourceTestNorm_bounded_density_lower γ hpq hN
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
    (Measure.measurable_rnDeriv γ sourceArcLength).ennreal_toReal.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_nat_ge (R x).toReal
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (min_eq_left (hn.trans (by exact_mod_cast hm))).symm
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ExtendedDensityNorm
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
public noncomputable def sourceDensityNorm (p : ℝ) (γ : Measure UnitCircle) : ℝ≥0∞ := by
  classical
  exact if γ ≪ sourceArcLength then
    eLpNorm (fun x => (γ.rnDeriv sourceArcLength x).toReal) (ENNReal.ofReal p) sourceArcLength
  else ∞
theorem sourceTestNorm_le_rnDeriv_norm (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {p q : ℝ} (hpq : p.HolderConjugate q) (hAC : γ ≪ sourceArcLength) :
    sourceTestNorm q γ ≤
      eLpNorm (fun x => (γ.rnDeriv sourceArcLength x).toReal) (ENNReal.ofReal p) sourceArcLength := by
  let R := γ.rnDeriv sourceArcLength
  have hm : Measurable R := Measure.measurable_rnDeriv _ _
  have hn : eLpNorm (fun x => (R x).toReal) (ENNReal.ofReal p) sourceArcLength =
      (∫⁻ x, R x^p ∂sourceArcLength)^(1/p) := by
    rw [_oai_eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpq.pos).ne'
      ENNReal.ofReal_ne_top hm.ennreal_toReal.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpq.nonneg]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_lt_top γ sourceArcLength] with x hx
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx.ne]
  rw [hn]
  apply iSup_le
  intro F
  apply iSup_le
  intro hF
  have hG : Measurable (fun x => ‖F x‖ₑ) := F.continuous.enorm.measurable
  have hq : (∫⁻ x, ‖F x‖ₑ^q ∂sourceArcLength)^(1/q) ≤ 1 := by
    rwa [_oai_eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
      ENNReal.ofReal_ne_top F.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpq.symm.nonneg] at hF
  have hb := enorm_integral_le_lintegral_enorm (μ := γ) (fun x => F x)
  rw [← ofReal_norm] at hb
  have he : (∫⁻ x, ‖F x‖ₑ ∂γ) = ∫⁻ x, R x * ‖F x‖ₑ ∂sourceArcLength := by
    have h := lintegral_withDensity_eq_lintegral_mul sourceArcLength hm hG
    rw [Measure.withDensity_rnDeriv_eq γ sourceArcLength hAC] at h
    exact h
  rw [he] at hb
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq sourceArcLength hpq hm.aemeasurable hG.aemeasurable
  exact hb.trans (hh.trans ((mul_le_mul_right hq _).trans_eq (mul_one _)))
theorem sourceTestNorm_eq_densityNorm (γ : Measure UnitCircle) [IsFiniteMeasure γ]
    {p q : ℝ} (hpq : p.HolderConjugate q) :
    sourceTestNorm q γ = sourceDensityNorm p γ := by
  unfold sourceDensityNorm
  split_ifs with hAC
  · apply le_antisymm (sourceTestNorm_le_rnDeriv_norm γ hpq hAC)
    by_cases hN : sourceTestNorm q γ = ∞
    · rw [hN]; exact le_top
    · exact sourceTestNorm_rnDeriv_eLpNorm_le γ hpq hN
  · by_contra h
    exact hAC (sourceTestNorm_absolutelyContinuous γ
      (Real.holderConjugate_iff.mp hpq.symm).1.le h)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CircleTests
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology
public instance unitCircle_compactSpace : CompactSpace UnitCircle := by
  apply isCompact_iff_compactSpace.mp
  have he : (fun z : Plane => ‖z‖ = 1) = (sphere (0 : Plane) 1 : Set Plane) := by
    funext z
    simp [Metric.sphere, dist_zero_right, Set.ofPred]
  rw [he]
  exact isCompact_sphere (0 : Plane) 1
theorem sourceTestNorm_mono (γ δ : Measure UnitCircle) [IsFiniteMeasure δ]
    (hγδ : γ ≤ δ) (q : ℝ) : sourceTestNorm q γ ≤ sourceTestNorm q δ := by
  apply iSup_le; intro F; apply iSup_le; intro hF
  let G : BoundedContinuousFunction UnitCircle ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => |F x|, F.continuous.abs⟩
  have hG : eLpNorm G (ENNReal.ofReal q) sourceArcLength ≤ 1 := by
    have he : eLpNorm G (ENNReal.ofReal q) sourceArcLength = eLpNorm F (ENNReal.ofReal q) sourceArcLength :=
      _oai_eLpNorm_congr_norm_ae G.continuous.aestronglyMeasurable
        F.continuous.aestronglyMeasurable
        (Eventually.of_forall (fun x => by simp [G, Real.norm_eq_abs]))
    rwa [he]
  have hi : Integrable G δ := (G.memLp_top (μ := δ)).integrable le_top
  have he : ENNReal.ofReal ‖∫ x, G x ∂δ‖ = ∫⁻ x, ‖F x‖ₑ ∂δ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun x => abs_nonneg (F x))),
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x => abs_nonneg (F x)))]
    apply lintegral_congr
    intro x
    exact ofReal_norm (F x)
  calc
    ENNReal.ofReal ‖∫ x, F x ∂γ‖ ≤ ∫⁻ x, ‖F x‖ₑ ∂γ := by
      simpa only [ofReal_norm] using enorm_integral_le_lintegral_enorm (μ := γ) (fun x => F x)
    _ ≤ ∫⁻ x, ‖F x‖ₑ ∂δ := lintegral_mono' hγδ le_rfl
    _ = ENNReal.ofReal ‖∫ x, G x ∂δ‖ := he.symm
    _ ≤ sourceTestNorm q δ := le_iSup_of_le G (le_iSup_of_le hG le_rfl)
theorem sourceTestNorm_smul_le (γ : Measure UnitCircle) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (q : ℝ) : sourceTestNorm q (c • γ) ≤ c * sourceTestNorm q γ := by
  apply iSup_le; intro F; apply iSup_le; intro hF
  rw [integral_smul_measure, norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc]
  have hb : ENNReal.ofReal ‖∫ x, F x ∂γ‖ ≤ sourceTestNorm q γ :=
    le_iSup_of_le F (le_iSup_of_le hF le_rfl)
  exact mul_le_mul_right hb c
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialShellMeasure
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def sourceAngularShellMeasure (v : ℝ) (Ψ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun r => ENNReal.ofReal (Ψ (r/(2:ℝ)^v)/(2:ℝ)^v))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.AngularShellEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
public noncomputable def sourceAngularTransform (ρ : Measure Plane) (X : Set Plane) (M : ℝ)
    (b : Plane → UnitCircle → ℂ) (r : ℝ) (ω : UnitCircle) : ℂ :=
  M⁻¹ • ∫ x in X, Complex.exp (Complex.I * (r : ℂ) * (inner ℝ (ω : Plane) x : ℂ)) * b x ω ∂ρ
public noncomputable def sourceAngularMoment (U : ℝ × UnitCircle → ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ‖U (r, ω)‖ₑ^2 ∂sourceArcLength
public noncomputable def sourceAngularH (a v : ℝ) (Ψ : ℝ → ℝ) (U V : ℝ × UnitCircle → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2:ℝ)^(2*(v-a))) * ∫⁻ r,
    sourceAngularMoment U r * sourceAngularMoment V r ∂sourceAngularShellMeasure v Ψ
theorem measurable_sourceAngularMoment (U : ℝ × UnitCircle → ℂ) (hU : Measurable U) :
    Measurable (sourceAngularMoment U) := (hU.enorm.pow_const 2).lintegral_prod_right'
theorem sourceAngularH_two_profile (a v : ℝ) (Ψ : ℝ → ℝ)
    (U V : ℝ × UnitCircle → ℂ) (hU : Measurable U) (hV : Measurable V) :
    sourceAngularH a v Ψ U V ≤
      (sourceAngularH a v Ψ U U)^(1/2 : ℝ) * (sourceAngularH a v Ψ V V)^(1/2 : ℝ) := by
  let C := ENNReal.ofReal ((2:ℝ)^(2*(v-a)))
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  have hCt : C ≠ ∞ := ENNReal.ofReal_ne_top
  have hCs : C^(1/2 : ℝ)*C^(1/2 : ℝ) = C := by
    rw [← ENNReal.rpow_add _ _ hC0 hCt]
    norm_num
  have hpq : (2:ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (sourceAngularShellMeasure v Ψ) hpq
    (measurable_sourceAngularMoment U hU).aemeasurable
    (measurable_sourceAngularMoment V hV).aemeasurable
  simp only [ENNReal.rpow_two, pow_two] at hh
  unfold sourceAngularH
  change C * _ ≤ (C * _)^(1/2 : ℝ) * (C * _)^(1/2 : ℝ)
  apply (mul_le_mul_right hh C).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
  calc
    _ = (C^(1/2 : ℝ)*C^(1/2 : ℝ)) * _ := by rw [hCs]
    _ = _ := by ac_rfl
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularTransform
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem measurable_sourceAngularTransform (ρ : Measure Plane) [IsFiniteMeasure ρ]
    (X : Set Plane) (M : ℝ) (b : Plane → UnitCircle → ℂ)
    (hb : Measurable (fun z : Plane × UnitCircle => b z.1 z.2)) :
    Measurable (fun z : ℝ × UnitCircle => sourceAngularTransform ρ X M b z.1 z.2) := by
  have hf : Measurable (fun z : (ℝ × UnitCircle) × Plane =>
      Complex.exp (Complex.I * (z.1.1 : ℂ) * (inner ℝ (z.1.2 : Plane) z.2 : ℂ)) * b z.2 z.1.2) := by
    apply Measurable.mul
    · fun_prop
    · exact hb.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hi := (hf.stronglyMeasurable.integral_prod_right' (ν := ρ.restrict X)).measurable
  exact (measurable_const (a := (M⁻¹ : ℝ))).smul hi
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SymbolProductBounds
section
namespace OAI
namespace PlanarFalconer
open scoped ContDiff Topology
 theorem iteratedDeriv_tsupport {f : ℝ → ℝ} (j : ℕ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih
 theorem product_iteratedDeriv_support {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ → ℝ) {b : ι} (hb : b ∈ S) (j : ℕ) :
    tsupport (iteratedDeriv j (fun x => ∏ i ∈ S, f i x)) ⊆ tsupport (f b) := by
  apply (iteratedDeriv_tsupport j).trans
  have he : (fun x => ∏ i ∈ S, f i x) =
      fun x => f b x * ∏ i ∈ S.erase b, f i x := by
    funext x
    exact (Finset.mul_prod_erase S (fun i => f i x) hb).symm
  rw [he]
  exact tsupport_mul_subset_left
 theorem iteratedDeriv_product_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ → ℝ) (c : ι → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (J : ℕ) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i))
    (hb : ∀ i ∈ S, ∀ n ≤ J, ∀ x, ‖iteratedDeriv n (f i) x‖ ≤ c i * d^n) :
    ∀ j ≤ J, ∀ x, ‖iteratedDeriv j (fun x => ∏ i ∈ S, f i x) x‖ ≤
      (∏ i ∈ S, c i) * ((S.card:ℝ)*d)^j := by
  induction S using Finset.induction_on with
  | empty =>
    intro j hj x
    cases j with
    | zero => simp
    | succ j => simp [iteratedDeriv_const]
  | @insert a S ha ih =>
    have hcS : ∀ i ∈ S, 0 ≤ c i := fun i hi => hc i (Finset.mem_insert_of_mem hi)
    have hfS : ∀ i ∈ S, ContDiff ℝ ∞ (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hbS := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have ih := ih hcS hfS hbS
    intro j hj x
    have hfa : ContDiffAt ℝ j (f a) x :=
      ((hf a (Finset.mem_insert_self _ _)).of_le (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).contDiffAt
    have hfp : ContDiffAt ℝ j (fun x => ∏ i ∈ S, f i x) x :=
      ((contDiff_prod fun i hi => hfS i hi).of_le (by exact_mod_cast (le_top : (j:ℕ∞) ≤ ⊤))).contDiffAt
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    rw [iteratedDeriv_fun_mul hfa hfp]
    calc
      _ ≤ ∑ k ∈ Finset.range (j+1),
          (j.choose k:ℝ) * (c a*d^k) * ((∏ i ∈ S, c i)*((S.card:ℝ)*d)^(j-k)) := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro k hk
        have hk : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        simp only [norm_mul, Real.norm_natCast]
        have hca := hc a (Finset.mem_insert_self _ _)
        gcongr
        · exact hb a (Finset.mem_insert_self _ _) k (hk.trans hj) x
        · exact ih (j-k) ((Nat.sub_le _ _).trans hj) x
      _ = (c a * ∏ i ∈ S, c i) * (d+(S.card:ℝ)*d)^j := by
        rw [add_pow, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by congr 2; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SmoothAngleMask
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Function ContinuousLinearMap
open scoped Convolution Topology ContDiff
public noncomputable def angleBump (η : ℝ) (hη : 0 < η) : ContDiffBump (0:ℝ) :=
  ⟨η/2,η,half_pos hη,half_lt_self hη⟩
public noncomputable def thickenedIndicator (G : Set ℝ) (η : ℝ) : ℝ → ℝ :=
  (thickening (2*η) G).indicator (fun _ => 1)
public noncomputable def smoothAngleMask (G : Set ℝ) (η : ℝ) (hη : 0 < η) : ℝ → ℝ :=
  (angleBump η hη).normed volume ⋆[lsmul ℝ ℝ,volume] thickenedIndicator G η
theorem thickenedIndicator_bounds (G : Set ℝ) (η x : ℝ) :
    0 ≤ thickenedIndicator G η x ∧ thickenedIndicator G η x ≤ 1 := by
  classical
  by_cases h : x ∈ thickening (2*η) G <;> simp [thickenedIndicator,h]
theorem thickenedIndicator_locallyIntegrable (G : Set ℝ) (η : ℝ) :
    LocallyIntegrable (thickenedIndicator G η) volume :=
  (continuous_const.locallyIntegrable (μ := volume)).indicator isOpen_thickening.measurableSet
theorem smoothAngleMask_contDiff (G : Set ℝ) (η : ℝ) (hη : 0 < η) :
    ContDiff ℝ ∞ (smoothAngleMask G η hη) :=
  (angleBump η hη).hasCompactSupport_normed.contDiff_convolution_left _
    (angleBump η hη).contDiff_normed (thickenedIndicator_locallyIntegrable G η)
theorem smoothAngleMask_bounds (G : Set ℝ) (η : ℝ) (hη : 0 < η) (x : ℝ) :
    0 ≤ smoothAngleMask G η hη x ∧ smoothAngleMask G η hη x ≤ 1 := by
  have hp := (angleBump η hη).nonneg_normed (μ := volume)
  constructor
  · apply integral_nonneg
    intro t
    exact mul_nonneg (hp t) (thickenedIndicator_bounds G η (x-t)).1
  · have he : (((angleBump η hη).normed volume) ⋆[lsmul ℝ ℝ,volume] (fun _ : ℝ => (1:ℝ))) x = 1 :=
      (angleBump η hη).normed_convolution_eq_right (fun _ _ => rfl)
    rw [← he]
    apply convolution_mono_right_of_nonneg _ hp (fun t => (thickenedIndicator_bounds G η t).2) (fun _ => zero_le_one)
    simpa only [ConvolutionExistsAt,lsmul_apply,smul_eq_mul,mul_one] using
      (angleBump η hη).integrable_normed (μ := volume)
theorem smoothAngleMask_eq_one (G : Set ℝ) (η : ℝ) (hη : 0 < η) {x : ℝ} (hx : x ∈ G) :
    smoothAngleMask G η hη x = 1 := by
  have hi : thickenedIndicator G η x = 1 := by
    apply Set.indicator_of_mem
    exact mem_thickening_iff.mpr ⟨x,hx,by simpa using mul_pos (by norm_num : (0:ℝ)<2) hη⟩
  rw [smoothAngleMask,← hi]
  apply ContDiffBump.normed_convolution_eq_right
  intro y hy
  rw [hi]
  apply Set.indicator_of_mem
  apply mem_thickening_iff.mpr
  refine ⟨x,hx,?_⟩
  change dist y x < η at hy
  linarith
theorem smoothAngleMask_support (G : Set ℝ) (η : ℝ) (hη : 0 < η) :
    Function.support (smoothAngleMask G η hη) ⊆ thickening (3*η) G := by
  intro x hx
  obtain ⟨a,ha,b,hb,hab⟩ := support_convolution_subset (lsmul ℝ ℝ) hx
  rw [(angleBump η hη).support_normed_eq] at ha
  have hb' : b ∈ thickening (2*η) G := by
    by_contra hn
    exact hb (Set.indicator_of_notMem hn (fun _ : ℝ => (1:ℝ)))
  obtain ⟨z,hz,hbz⟩ := mem_thickening_iff.mp hb'
  apply mem_thickening_iff.mpr
  refine ⟨z,hz,?_⟩
  change dist a 0 < η at ha
  rw [← hab]
  have he : dist (a+b) b = dist a 0 := by simp [dist_eq_norm]
  have hd := dist_triangle (a+b) b z
  rw [he] at hd
  linarith
theorem smoothAngleMask_tsupport (G : Set ℝ) (η : ℝ) (hη : 0 < η) :
    tsupport (smoothAngleMask G η hη) ⊆ thickening (4*η) G := by
  exact (closure_mono (smoothAngleMask_support G η hη)).trans
    ((closure_thickening_subset_cthickening (3*η) G).trans
      (cthickening_subset_thickening' (by positivity) (by linarith) G))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngleMaskPeriodicity
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Function ContinuousLinearMap
open scoped Convolution Topology ContDiff
theorem thickening_periodic {G : Set ℝ} {T : ℝ}
    (hG : ∀ x : ℝ, x+T ∈ G ↔ x ∈ G) (r x : ℝ) :
    x+T ∈ thickening r G ↔ x ∈ thickening r G := by
  constructor
  · intro hx
    obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hx
    refine mem_thickening_iff.mpr ⟨z-T,?_,?_⟩
    · exact (hG (z-T)).mp (by simpa using hz)
    · simpa only [Real.dist_eq] using (show |x-(z-T)| < r by
        convert hd using 1; simp only [Real.dist_eq]; congr 1; ring)
  · intro hx
    obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp hx
    exact mem_thickening_iff.mpr ⟨z+T,(hG z).mpr hz,by simpa using hd⟩
theorem thickenedIndicator_periodic {G : Set ℝ} {T : ℝ}
    (hG : ∀ x : ℝ, x+T ∈ G ↔ x ∈ G) (η : ℝ) :
    Function.Periodic (thickenedIndicator G η) T := by
  intro x
  classical
  simp only [thickenedIndicator,Set.indicator_apply,thickening_periodic hG]
theorem smoothAngleMask_periodic {G : Set ℝ} {T : ℝ}
    (hG : ∀ x : ℝ, x+T ∈ G ↔ x ∈ G) (η : ℝ) (hη : 0 < η) :
    Function.Periodic (smoothAngleMask G η hη) T := by
  intro x
  unfold smoothAngleMask
  simp only [convolution_def]
  apply integral_congr_ae
  filter_upwards [] with t
  have hp := thickenedIndicator_periodic hG η (x-t)
  rw [show x+T-t = (x-t)+T by ring,hp]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ScaledDyadicPacking
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def DyadicSquare.center (Q : DyadicSquare) : Plane :=
  WithLp.toLp 2 ![Q.x+Q.side/2,Q.y+Q.side/2]
theorem DyadicSquare.center_mem (Q : DyadicSquare) (hQ : 0 < Q.side) : Q.center ∈ Q.carrier := by
  simp only [center,carrier,mem_ofPred_eq,Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor
  · linarith
  · exact ⟨by linarith,by linarith,by linarith⟩
theorem box_subset_of_meets_scaled_ball (Q : DyadicSquare) (x : Plane) {r w C₀ : ℝ}
    (hside : Q.side = w) (hr : r ≤ C₀*w)
    (hmeet : (Q.carrier ∩ ball x r).Nonempty) :
    Q.box ⊆ Icc (x 0-(C₀+1)*w) (x 0+(C₀+1)*w) ×ˢ
      Icc (x 1-(C₀+1)*w) (x 1+(C₀+1)*w) := by
  obtain ⟨z,hz,hball⟩ := hmeet
  have hx0 := abs_lt.mp ((plane_coordinate_dist_le z x 0).trans_lt hball)
  have hx1 := abs_lt.mp ((plane_coordinate_dist_le z x 1).trans_lt hball)
  intro u hu
  simp only [DyadicSquare.box,mem_prod,mem_Ico] at hu
  simp only [DyadicSquare.carrier,mem_ofPred_eq] at hz
  simp only [mem_prod,mem_Icc]
  rw [hside] at hz hu
  constructor <;> constructor <;>
    linarith [hu.1.1,hu.1.2,hu.2.1,hu.2.2,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,
      hx0.1,hx0.2,hx1.1,hx1.2]
theorem dyadic_scaled_ball_card_le (Q : DyadicSquare) (hQ : 0 < Q.side)
    (n : ℕ) (x : Plane) {r C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hr : r ≤ C₀*(Q.side/(2:ℝ)^n)) :
    ((cellsMeeting Q n x r).card:ℝ) ≤ 4*(C₀+1)^2 := by
  classical
  let S := cellsMeeting Q n x r
  let w := Q.side/(2:ℝ)^n
  have hw : 0 < w := by dsimp [w]; positivity
  have hlen {path : List (Bool × Bool)} (hp : path ∈ S) : path.length = n :=
    (mem_dyadicPaths n path).mp (Finset.mem_filter.mp hp).1
  have hside {path : List (Bool × Bool)} (hp : path ∈ S) :
      (Q.descendant path).side = w := by rw [Q.descendant_side,hlen hp]
  have hdis : PairwiseDisjoint (S : Set (List (Bool × Bool)))
      (fun p => (Q.descendant p).box) := by
    intro p hp q hq hne
    exact Q.boxes_disjoint hQ ((hlen hp).trans (hlen hq).symm) hne
  have harea : (∑ _path ∈ S, ENNReal.ofReal w*ENNReal.ofReal w) ≤
      ENNReal.ofReal (2*(C₀+1)*w)*ENNReal.ofReal (2*(C₀+1)*w) := by
    calc
      _ = ∑ p ∈ S, (volume.prod volume) (Q.descendant p).box := by
        apply Finset.sum_congr rfl
        intro p hp; rw [DyadicSquare.box_area,hside hp]
      _ = (volume.prod volume) (⋃ p ∈ S, (Q.descendant p).box) :=
        (measure_biUnion_finset hdis (fun p _ => (Q.descendant p).box_measurable)).symm
      _ ≤ (volume.prod volume)
          (Icc (x 0-(C₀+1)*w) (x 0+(C₀+1)*w) ×ˢ Icc (x 1-(C₀+1)*w) (x 1+(C₀+1)*w)) := by
        apply measure_mono
        intro u hu
        obtain ⟨p,hp,hu⟩ := mem_iUnion₂.mp hu
        exact box_subset_of_meets_scaled_ball _ x (hside hp) hr (Finset.mem_filter.mp hp).2 hu
      _ = _ := by
        rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
        congr 2 <;> ring
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) harea
  simp only [Finset.sum_const,nsmul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hw.le, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*(C₀+1)*w)] at hreal
  have he : (2*(C₀+1)*w)*(2*(C₀+1)*w) = (4*(C₀+1)^2)*(w*w) := by ring
  rw [he,mul_assoc] at hreal
  apply (mul_le_mul_iff_left₀ (mul_pos hw hw)).mp
  simpa only [mul_assoc] using hreal
theorem dyadic_cell_frostman_bound (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) {s C : ℝ} (hball : ∀ x : Plane, ∀ r > 0,
      μ (ball x r) ≤ ENNReal.ofReal (C*r^s)) (p : List (Bool × Bool)) :
    μ (Q.descendant p).carrier ≤ ENNReal.ofReal (C*(3*(Q.descendant p).side)^s) := by
  let P := Q.descendant p
  have hP : 0 < P.side := Q.descendant_side_pos hQ p
  apply le_trans (measure_mono ?_) (hball P.center (3*P.side) (by positivity))
  intro z hz
  apply lt_of_le_of_lt (P.dist_le hP.le hz (P.center_mem hP))
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularizationLabels
section
namespace OAI
namespace PlanarFalconer
public abbrev CellPath := List (Bool × Bool)
public noncomputable def labeledChildren (L : Finset CellPath) (f : CellPath → List ℕ)
    (a b : ℕ) (p : CellPath) : Finset CellPath := by
  classical
  exact (L.filter fun q => q.take a = p.take a ∧ f q = f p).image (List.take b)
public noncomputable def extendLabel (L : Finset CellPath) (a b : ℕ)
    (f : CellPath → List ℕ) (p : CellPath) : List ℕ :=
  Nat.log 2 (labeledChildren L f a b p).card :: f p
public noncomputable def upwardLabels (L : Finset CellPath) :
    List (ℕ × ℕ) → (CellPath → List ℕ) → CellPath → List ℕ
  | [], f => f
  | (a,b) :: steps, f => upwardLabels L steps (extendLabel L a b f)
theorem take_eq_of_take_eq {p q : CellPath} {a c : ℕ}
    (hc : c ≤ a) (h : p.take a = q.take a) : p.take c = q.take c := by
  have := congrArg (List.take c) h
  simpa only [List.take_take, Nat.min_eq_left hc] using this
theorem labeledChildren_eq {L : Finset CellPath} {f : CellPath → List ℕ}
    {a b : ℕ} {p q : CellPath} (ha : p.take a = q.take a) (hf : f p = f q) :
    labeledChildren L f a b p = labeledChildren L f a b q := by
  classical
  simp only [labeledChildren, ha, hf]
theorem labeledChildren_nonempty {L : Finset CellPath} (f : CellPath → List ℕ)
    (a b : ℕ) {p : CellPath} (hp : p ∈ L) :
    (labeledChildren L f a b p).Nonempty := by
  classical
  exact Finset.image_nonempty.mpr ⟨p, by simp [hp]⟩
theorem extendLabel_old {L : Finset CellPath} {f : CellPath → List ℕ}
    {a b : ℕ} {p q : CellPath} (h : extendLabel L a b f p = extendLabel L a b f q) :
    f p = f q := (List.cons.inj h).2
theorem extendLabel_local {L : Finset CellPath} {f : CellPath → List ℕ}
    {a b : ℕ} {p q : CellPath} (ha : p.take a = q.take a) :
    extendLabel L a b f p = extendLabel L a b f q ↔ f p = f q := by
  constructor
  · exact extendLabel_old
  · intro hf
    simp only [extendLabel, labeledChildren_eq ha hf, hf]
theorem upwardLabels_old (L : Finset CellPath) (steps : List (ℕ × ℕ))
    (f : CellPath → List ℕ) {p q : CellPath}
    (h : upwardLabels L steps f p = upwardLabels L steps f q) : f p = f q := by
  induction steps generalizing f with
  | nil => exact h
  | cons s steps ih => exact extendLabel_old (ih _ h)
theorem upwardLabels_local (L : Finset CellPath) (steps : List (ℕ × ℕ))
    (f : CellPath → List ℕ) {a : ℕ} (hsteps : ∀ s ∈ steps, s.1 ≤ a)
    {p q : CellPath} (ha : p.take a = q.take a) :
    upwardLabels L steps f p = upwardLabels L steps f q ↔ f p = f q := by
  induction steps generalizing f with
  | nil => rfl
  | cons s steps ih =>
    rw [upwardLabels, ih _ (fun t ht => hsteps t (by simp [ht]))]
    exact extendLabel_local (take_eq_of_take_eq (hsteps s (by simp)) ha)
theorem final_labeledChildren_eq (L : Finset CellPath) (f : CellPath → List ℕ)
    (a b : ℕ) (steps : List (ℕ × ℕ)) (hsteps : ∀ s ∈ steps, s.1 ≤ a)
    (p : CellPath) :
    labeledChildren L (upwardLabels L steps (extendLabel L a b f)) a b p =
      labeledChildren L f a b p := by
  classical
  apply congrArg (Finset.image (List.take b))
  apply Finset.filter_congr
  intro q _
  constructor
  · rintro ⟨ha,hf⟩
    exact ⟨ha, extendLabel_old (upwardLabels_old L steps _ hf)⟩
  · rintro ⟨ha,hf⟩
    exact ⟨ha,(upwardLabels_local L steps _ hsteps ha).mpr
      ((extendLabel_local ha).mpr hf)⟩
theorem final_child_count_bin (L : Finset CellPath) (f : CellPath → List ℕ)
    (a b : ℕ) (steps : List (ℕ × ℕ)) (hsteps : ∀ s ∈ steps, s.1 ≤ a)
    {p q : CellPath}
    (hclass : upwardLabels L steps (extendLabel L a b f) p =
      upwardLabels L steps (extendLabel L a b f) q) :
    Nat.log 2 (labeledChildren L (upwardLabels L steps (extendLabel L a b f)) a b p).card =
      Nat.log 2 (labeledChildren L (upwardLabels L steps (extendLabel L a b f)) a b q).card := by
  rw [final_labeledChildren_eq L f a b steps hsteps,
    final_labeledChildren_eq L f a b steps hsteps]
  exact (List.cons.inj (upwardLabels_old L steps _ hclass)).1
theorem final_child_count_bounds (L : Finset CellPath) (f : CellPath → List ℕ)
    (a b : ℕ) (steps : List (ℕ × ℕ)) (hsteps : ∀ s ∈ steps, s.1 ≤ a)
    {p q : CellPath} (hq : q ∈ L)
    (hclass : upwardLabels L steps (extendLabel L a b f) p =
      upwardLabels L steps (extendLabel L a b f) q) :
    let F := upwardLabels L steps (extendLabel L a b f)
    let B := 2 ^ Nat.log 2 (labeledChildren L F a b p).card
    0 < B ∧ B ≤ (labeledChildren L F a b q).card ∧
      (labeledChildren L F a b q).card < 2 * B := by
  dsimp only
  rw [final_child_count_bin L f a b steps hsteps hclass]
  have hp := Finset.card_pos.mpr (labeledChildren_nonempty
    (upwardLabels L steps (extendLabel L a b f)) a b hq)
  refine ⟨by positivity, Nat.pow_log_le_self 2 (by omega), ?_⟩
  simpa only [pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by omega : 1 < 2)
    (labeledChildren L (upwardLabels L steps (extendLabel L a b f)) a b q).card
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.DyadicClasses
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def leafUnion (Q : DyadicSquare) (L : Finset (List (Bool × Bool))) : Set Plane :=
  ⋃ p ∈ L, (Q.descendant p).carrier
theorem leafUnion_measurable (Q : DyadicSquare) (L : Finset (List (Bool × Bool))) :
    MeasurableSet (leafUnion Q L) :=
  Finset.measurableSet_biUnion _ (fun p _ => (Q.descendant p).measurable)
theorem leafUnion_subset (Q : DyadicSquare) (hQ : 0 < Q.side)
    (L : Finset (List (Bool × Bool))) : leafUnion Q L ⊆ Q.carrier := by
  intro z hz
  obtain ⟨p,_,hp⟩ := mem_iUnion₂.mp hz
  exact Q.descendant_subset hQ p hp
theorem leafUnion_mono (Q : DyadicSquare) {L T : Finset (List (Bool × Bool))}
    (h : L ⊆ T) : leafUnion Q L ⊆ leafUnion Q T := by
  intro z hz
  obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨p,h hp,hz⟩
theorem leafUnion_all (Q : DyadicSquare) (hQ : 0 < Q.side) (N : ℕ) :
    leafUnion Q (dyadicPaths N) = Q.carrier := by
  apply Subset.antisymm (leafUnion_subset Q hQ _)
  intro z hz
  obtain ⟨p,hp,hz⟩ := Q.mem_descendant_at_depth N hz
  exact mem_iUnion₂.mpr ⟨p,hp,hz⟩
theorem leafUnion_disjoint (Q : DyadicSquare) (hQ : 0 < Q.side) {N : ℕ}
    {L T : Finset (List (Bool × Bool))} (hL : L ⊆ dyadicPaths N)
    (hT : T ⊆ dyadicPaths N) (h : Disjoint L T) :
    Disjoint (leafUnion Q L) (leafUnion Q T) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨p,hp,hzp⟩ := mem_iUnion₂.mp hz
  obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hz'
  have hne : p ≠ q := by
    intro he; subst q; exact Finset.disjoint_left.mp h hp hq
  exact Set.disjoint_left.mp (Q.descendants_disjoint hQ
    ((mem_dyadicPaths _ _).mp (hL hp) |>.trans ((mem_dyadicPaths _ _).mp (hT hq)).symm)
    hne) hzp hzq
theorem measure_leafUnion (Q : DyadicSquare) (hQ : 0 < Q.side) (μ : Measure Plane)
    {N : ℕ} {L : Finset (List (Bool × Bool))} (hL : L ⊆ dyadicPaths N) :
    μ (leafUnion Q L) = ∑ p ∈ L, μ (Q.descendant p).carrier := by
  apply measure_biUnion_finset
  · intro p hp q hq hne
    exact Q.descendants_disjoint hQ
      (((mem_dyadicPaths _ _).mp (hL hp)).trans ((mem_dyadicPaths _ _).mp (hL hq)).symm)
      hne
  · intro p _; exact (Q.descendant p).measurable
theorem dyadicPaths_card_le (N : ℕ) : (dyadicPaths N).card ≤ 4 ^ N := by
  classical
  induction N with
  | zero => simp [dyadicPaths]
  | succ N ih =>
    calc
      (dyadicPaths (N+1)).card ≤ ∑ a ∈ (Finset.univ : Finset (Bool × Bool)),
          ((dyadicPaths N).image (List.cons a)).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ (Finset.univ : Finset (Bool × Bool)), 4 ^ N := by
        apply Finset.sum_le_sum
        intro a _
        exact Finset.card_image_le.trans ih
      _ = 4 ^ (N+1) := by simp [pow_succ, Nat.mul_comm]
public noncomputable def retainedLeaves (Q : DyadicSquare) (μ : Measure Plane) (N : ℕ)
    (t : ℝ≥0∞) : Finset (List (Bool × Bool)) := by
  classical
  exact (dyadicPaths N).filter fun p => t ≤ μ (Q.descendant p).carrier
theorem discarded_leaves_mass (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) (N : ℕ) (t : ℝ≥0∞) :
    μ (leafUnion Q (dyadicPaths N \ retainedLeaves Q μ N t)) ≤ (4 : ℝ≥0∞)^N * t := by
  classical
  rw [measure_leafUnion Q hQ μ Finset.sdiff_subset]
  calc
    _ ≤ ∑ _p ∈ dyadicPaths N \ retainedLeaves Q μ N t, t := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := Finset.mem_sdiff.mp hp
      have : ¬ t ≤ μ (Q.descendant p).carrier := by
        intro ht
        exact hp'.2 (Finset.mem_filter.mpr ⟨hp'.1,ht⟩)
      exact (lt_of_not_ge this).le
    _ ≤ (4 : ℝ≥0∞)^N * t := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_left
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (dyadicPaths_card_le N)
public noncomputable def classLeaves (L : Finset (List (Bool × Bool)))
    (f : List (Bool × Bool) → List ℕ) (T : List ℕ) : Finset (List (Bool × Bool)) := by
  classical
  exact L.filter fun p => f p = T
public noncomputable def classMeasure (Q : DyadicSquare) (μ : Measure Plane)
    (L : Finset (List (Bool × Bool))) (f : List (Bool × Bool) → List ℕ) (T : List ℕ) :
    Measure Plane := μ.restrict (leafUnion Q (classLeaves L f T))
theorem classLeaves_disjoint (L : Finset (List (Bool × Bool)))
    (f : List (Bool × Bool) → List ℕ) {T U : List ℕ} (h : T ≠ U) :
    Disjoint (classLeaves L f T) (classLeaves L f U) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact h ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
theorem leafUnion_classes (Q : DyadicSquare) (L : Finset (List (Bool × Bool)))
    (f : List (Bool × Bool) → List ℕ) :
    (⋃ T ∈ L.image f, leafUnion Q (classLeaves L f T)) = leafUnion Q L := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨T,_,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨p,(Finset.mem_filter.mp hp).1,hz⟩
  · intro hz
    obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨f p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,
      mem_iUnion₂.mpr ⟨p,by simp [classLeaves,hp],hz⟩⟩
theorem class_mass_sum (Q : DyadicSquare) (hQ : 0 < Q.side) (μ : Measure Plane)
    {N : ℕ} {L : Finset (List (Bool × Bool))} (hL : L ⊆ dyadicPaths N)
    (f : List (Bool × Bool) → List ℕ) :
    (∑ T ∈ L.image f, classMeasure Q μ L f T univ) = μ (leafUnion Q L) := by
  classical
  simp only [classMeasure, Measure.restrict_apply_univ]
  rw [← leafUnion_classes Q L f]
  symm
  apply measure_biUnion_finset
  · intro T _ U _ hne
    exact leafUnion_disjoint Q hQ (fun _ hp => hL (Finset.mem_filter.mp hp).1)
      (fun _ hp => hL (Finset.mem_filter.mp hp).1) (classLeaves_disjoint L f hne)
  · intro T _; exact leafUnion_measurable Q _
theorem discarded_classes_mass (Q : DyadicSquare) (μ : Measure Plane)
    (L : Finset (List (Bool × Bool))) (f : List (Bool × Bool) → List ℕ)
    (t : ℝ≥0∞) :
    μ (⋃ T ∈ (L.image f).filter (fun T => classMeasure Q μ L f T univ < t),
      leafUnion Q (classLeaves L f T)) ≤ ((L.image f).card : ℝ≥0∞) * t := by
  classical
  calc
    _ ≤ ∑ T ∈ (L.image f).filter (fun T => classMeasure Q μ L f T univ < t),
        μ (leafUnion Q (classLeaves L f T)) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _T ∈ (L.image f).filter (fun T => classMeasure Q μ L f T univ < t), t := by
      apply Finset.sum_le_sum
      intro T hT
      simpa only [classMeasure, Measure.restrict_apply_univ] using (Finset.mem_filter.mp hT).2.le
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_left
      exact_mod_cast (Finset.card_filter_le (s := L.image f)
        (fun T => classMeasure Q μ L f T univ < t))
public noncomputable def normalizedClass (Q : DyadicSquare) (μ : Measure Plane)
    (L : Finset (List (Bool × Bool))) (f : List (Bool × Bool) → List ℕ) (T : List ℕ) :
    Measure Plane := (classMeasure Q μ L f T univ)⁻¹ • classMeasure Q μ L f T
theorem normalizedClass_probability (Q : DyadicSquare) (μ : Measure Plane)
    [IsFiniteMeasure μ] (L : Finset (List (Bool × Bool)))
    (f : List (Bool × Bool) → List ℕ) (T : List ℕ)
    (h : classMeasure Q μ L f T univ ≠ 0) :
    IsProbabilityMeasure (normalizedClass Q μ L f T) := by
  constructor
  simp only [normalizedClass, Measure.smul_apply, smul_eq_mul]
  apply ENNReal.inv_mul_cancel h
  simp only [classMeasure, Measure.restrict_apply_univ]
  exact measure_ne_top _ _
theorem normalizedClass_apply (Q : DyadicSquare) (μ : Measure Plane)
    (L : Finset (List (Bool × Bool))) (f : List (Bool × Bool) → List ℕ) (T : List ℕ)
    (S : Set Plane) :
    normalizedClass Q μ L f T S =
      (μ (leafUnion Q (classLeaves L f T)))⁻¹ *
        μ (S ∩ leafUnion Q (classLeaves L f T)) := by
  simp only [normalizedClass, classMeasure, univ_inter,
    Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply' (leafUnion_measurable Q _)]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularizationCardinality
section
namespace OAI
namespace PlanarFalconer
theorem labeledChildren_subset_extensions {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    {L : Finset CellPath} (hL : L ⊆ dyadicPaths N) (f : CellPath → List ℕ)
    (p : CellPath) :
    labeledChildren L f a b p ⊆ (dyadicPaths (b-a)).image (fun q => p.take a ++ q) := by
  classical
  intro c hc
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hq,ha,_⟩ := Finset.mem_filter.mp hq
  have hlen : q.length = N := (mem_dyadicPaths N q).mp (hL hq)
  refine Finset.mem_image.mpr ⟨(q.take b).drop a, ?_, ?_⟩
  · simp only [mem_dyadicPaths, List.length_drop, List.length_take, hlen,
      Nat.min_eq_left hbN]
  · have he := List.take_append_drop a (q.take b)
    simpa only [List.take_take, Nat.min_eq_left hab, ha] using he
theorem labeledChildren_card_le {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    {L : Finset CellPath} (hL : L ⊆ dyadicPaths N) (f : CellPath → List ℕ)
    (p : CellPath) : (labeledChildren L f a b p).card ≤ 4 ^ (b-a) :=
  (Finset.card_le_card (labeledChildren_subset_extensions hab hbN hL f p)).trans
    (Finset.card_image_le.trans (dyadicPaths_card_le (b-a)))
theorem child_bin_le {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    {L : Finset CellPath} (hL : L ⊆ dyadicPaths N) (f : CellPath → List ℕ)
    (p : CellPath) : Nat.log 2 (labeledChildren L f a b p).card ≤ 2*(b-a) := by
  have hc := labeledChildren_card_le hab hbN hL f p
  have hpow : 4 ^ (b-a) = 2 ^ (2*(b-a)) := by rw [pow_mul]; norm_num
  rw [hpow] at hc
  have := Nat.log_mono_right (b := 2) hc
  simpa only [Nat.log_pow (by decide : 1 < 2)] using this
theorem extendLabel_card_le {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    {L : Finset CellPath} (hL : L ⊆ dyadicPaths N) (f : CellPath → List ℕ) :
    (L.image (extendLabel L a b f)).card ≤ (2*(b-a)+1) * (L.image f).card := by
  classical
  let S := (Finset.range (2*(b-a)+1)).product (L.image f)
  have hs : L.image (extendLabel L a b f) ⊆ S.image (fun z => z.1 :: z.2) := by
    intro T hT
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_image.mpr ⟨(Nat.log 2 (labeledChildren L f a b p).card, f p),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (child_bin_le hab hbN hL f p)),
        Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩,rfl⟩
  calc
    _ ≤ (S.image (fun z => z.1 :: z.2)).card := Finset.card_le_card hs
    _ ≤ S.card := Finset.card_image_le
    _ = _ := by simp [S]
theorem upwardLabels_card_le {N : ℕ} {L : Finset CellPath} (hL : L ⊆ dyadicPaths N)
    (steps : List (ℕ × ℕ)) (hsteps : ∀ s ∈ steps, s.1 ≤ s.2 ∧ s.2 ≤ N)
    (f : CellPath → List ℕ) :
    (L.image (upwardLabels L steps f)).card ≤ (2*N+1)^steps.length * (L.image f).card := by
  classical
  induction steps generalizing f with
  | nil => simp [upwardLabels]
  | cons s steps ih =>
    have hs := hsteps s (List.mem_cons_self)
    have htail := ih (fun entry hentry => hsteps entry (List.mem_cons_of_mem _ hentry))
      (extendLabel L s.1 s.2 f)
    have hone := extendLabel_card_le hs.1 hs.2 hL f
    have hbound : 2*(s.2-s.1)+1 ≤ 2*N+1 := by omega
    calc
      _ ≤ (2*N+1)^steps.length * (L.image (extendLabel L s.1 s.2 f)).card := htail
      _ ≤ (2*N+1)^steps.length * ((2*N+1)*(L.image f).card) :=
        Nat.mul_le_mul_left _ (hone.trans (Nat.mul_le_mul_right _ hbound))
      _ = _ := by simp only [List.length_cons, pow_succ, Nat.mul_assoc]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PrefixCounting
section
namespace OAI
namespace PlanarFalconer
public noncomputable def prefixFiber (C : Finset CellPath) (a : ℕ) (P : CellPath) : Finset CellPath := by
  classical
  exact C.filter fun q => q.take a = P
public noncomputable def prefixChildren (C : Finset CellPath) (a b : ℕ) (P : CellPath) :
    Finset CellPath := (prefixFiber C a P).image (List.take b)
theorem prefixFiber_zero (C : Finset CellPath) : prefixFiber C 0 [] = C := by
  classical
  simp [prefixFiber]
theorem prefixFiber_leaf {N : ℕ} {C : Finset CellPath} (hC : C ⊆ dyadicPaths N)
    {p : CellPath} (hp : p ∈ C) : prefixFiber C N p = {p} := by
  classical
  ext q
  have hlen {path : CellPath} (hpath : path ∈ C) : path.length = N :=
    (mem_dyadicPaths N path).mp (hC hpath)
  simp only [prefixFiber, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hq,he⟩
    simpa only [← hlen hq, List.take_length] using he
  · intro he; subst q
    exact ⟨hp,by rw [← hlen hp,List.take_length]⟩
theorem prefixFiber_nonempty {C : Finset CellPath} {a : ℕ} {P : CellPath}
    (hP : P ∈ C.image (List.take a)) : (prefixFiber C a P).Nonempty := by
  classical
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hP
  exact ⟨q,by simp [prefixFiber,hq]⟩
theorem prefixChildren_mem_image {C : Finset CellPath} {a b : ℕ} {P q : CellPath}
    (hq : q ∈ prefixChildren C a b P) : q ∈ C.image (List.take b) := by
  classical
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
  exact Finset.mem_image.mpr ⟨r,(Finset.mem_filter.mp hr).1,rfl⟩
theorem prefixFiber_parent_filter {C : Finset CellPath} {a b : ℕ} (hab : a ≤ b)
    {P c : CellPath} (hc : c ∈ prefixChildren C a b P) :
    (prefixFiber C a P).filter (fun q => q.take b = c) = prefixFiber C b c := by
  classical
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hc
  have hr := (Finset.mem_filter.mp hr).2
  ext q
  simp only [prefixFiber, Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hq,he⟩
    exact ⟨⟨hq,(take_eq_of_take_eq hab he).trans hr⟩,he⟩
theorem prefixFiber_card_sum {C : Finset CellPath} {a b : ℕ} (hab : a ≤ b)
    (P : CellPath) :
    (prefixFiber C a P).card =
      ∑ c ∈ prefixChildren C a b P, (prefixFiber C b c).card := by
  classical
  rw [Finset.card_eq_sum_card_image (List.take b) (prefixFiber C a P)]
  apply Finset.sum_congr rfl
  intro c hc
  rw [prefixFiber_parent_filter hab hc]
theorem prefixFiber_count_bounds {C : Finset CellPath} {a b lo hi B : ℕ}
    (hab : a ≤ b) (P : CellPath)
    (hbranch : B ≤ (prefixChildren C a b P).card ∧ (prefixChildren C a b P).card ≤ 2*B)
    (hchild : ∀ c ∈ prefixChildren C a b P,
      lo ≤ (prefixFiber C b c).card ∧ (prefixFiber C b c).card ≤ hi) :
    B*lo ≤ (prefixFiber C a P).card ∧ (prefixFiber C a P).card ≤ 2*B*hi := by
  classical
  rw [prefixFiber_card_sum hab]
  constructor
  · calc
      B*lo ≤ (prefixChildren C a b P).card*lo := Nat.mul_le_mul_right _ hbranch.1
      _ = ∑ _c ∈ prefixChildren C a b P, lo := by simp
      _ ≤ _ := Finset.sum_le_sum (fun c hc => (hchild c hc).1)
  · calc
      _ ≤ ∑ _c ∈ prefixChildren C a b P, hi := Finset.sum_le_sum (fun c hc => (hchild c hc).2)
      _ = (prefixChildren C a b P).card*hi := by simp
      _ ≤ 2*B*hi := Nat.mul_le_mul_right _ hbranch.2
theorem prefixChildren_class_eq (L : Finset CellPath) (F : CellPath → List ℕ)
    (a b : ℕ) {T : List ℕ} {p : CellPath} (hp : p ∈ classLeaves L F T) :
    prefixChildren (classLeaves L F T) a b (p.take a) = labeledChildren L F a b p := by
  classical
  have hFp := (Finset.mem_filter.mp hp).2
  apply congrArg (Finset.image (List.take b))
  ext q
  simp only [prefixFiber, classLeaves, Finset.mem_filter, hFp]
  tauto
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PrefixMass
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem DyadicSquare.descendant_append (Q : DyadicSquare) (p q : CellPath) :
    Q.descendant (p++q) = (Q.descendant p).descendant q := by
  induction p generalizing Q with
  | nil => rfl
  | cons a p ih => exact ih (Q.child a.1 a.2)
theorem DyadicSquare.descendant_subset_take (Q : DyadicSquare) (hQ : 0 < Q.side)
    (p : CellPath) (a : ℕ) : (Q.descendant p).carrier ⊆ (Q.descendant (p.take a)).carrier := by
  have he := Q.descendant_append (p.take a) (p.drop a)
  rw [List.take_append_drop] at he
  rw [he]
  exact (Q.descendant (p.take a)).descendant_subset (Q.descendant_side_pos hQ _) _
theorem leafUnion_inter_prefix (Q : DyadicSquare) (hQ : 0 < Q.side)
    {N a : ℕ} (ha : a ≤ N) {C : Finset CellPath} (hC : C ⊆ dyadicPaths N)
    {P : CellPath} (hP : P.length = a) :
    (Q.descendant P).carrier ∩ leafUnion Q C = leafUnion Q (prefixFiber C a P) := by
  classical
  ext z
  constructor
  · rintro ⟨hzP,hzC⟩
    obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hzC
    have hqN := (mem_dyadicPaths _ _).mp (hC hq)
    have hlen : (q.take a).length = P.length := by simp [List.length_take,hqN,ha,hP]
    have he : q.take a = P := by
      by_contra hne
      exact Set.disjoint_left.mp (Q.descendants_disjoint hQ hlen hne)
        (Q.descendant_subset_take hQ q a hzq) hzP
    exact mem_iUnion₂.mpr ⟨q,by simp [prefixFiber,hq,he],hzq⟩
  · intro hz
    obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp hz
    obtain ⟨hq,he⟩ := Finset.mem_filter.mp hq
    refine ⟨?_,mem_iUnion₂.mpr ⟨q,hq,hzq⟩⟩
    rw [← he]
    exact Q.descendant_subset_take hQ q a hzq
theorem restriction_prefix_mass (Q : DyadicSquare) (hQ : 0 < Q.side) (μ : Measure Plane)
    {N a : ℕ} (ha : a ≤ N) {C : Finset CellPath} (hC : C ⊆ dyadicPaths N)
    {P : CellPath} (hP : P.length = a) :
    (μ.restrict (leafUnion Q C)) (Q.descendant P).carrier =
      ∑ q ∈ prefixFiber C a P, μ (Q.descendant q).carrier := by
  rw [Measure.restrict_apply (Q.descendant P).measurable,
    leafUnion_inter_prefix Q hQ ha hC hP]
  exact measure_leafUnion Q hQ μ (fun q hq => hC (Finset.mem_filter.mp hq).1)
theorem restriction_prefix_mass_real (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsFiniteMeasure μ]
    {N a : ℕ} (ha : a ≤ N) {C : Finset CellPath} (hC : C ⊆ dyadicPaths N)
    {P : CellPath} (hP : P.length = a) :
    ((μ.restrict (leafUnion Q C)) (Q.descendant P).carrier).toReal =
      ∑ q ∈ prefixFiber C a P, (μ (Q.descendant q).carrier).toReal := by
  rw [restriction_prefix_mass Q hQ μ ha hC hP, ENNReal.toReal_sum]
  intro q _
  exact measure_ne_top _ _
theorem restriction_prefix_mass_bounds (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsFiniteMeasure μ]
    {N a : ℕ} (ha : a ≤ N) {C : Finset CellPath} (hC : C ⊆ dyadicPaths N)
    {P : CellPath} (hP : P.length = a) {s : ℝ}
    (hm : ∀ q ∈ C, s ≤ (μ (Q.descendant q).carrier).toReal ∧
      (μ (Q.descendant q).carrier).toReal ≤ 2*s) :
    (prefixFiber C a P).card * s ≤
      ((μ.restrict (leafUnion Q C)) (Q.descendant P).carrier).toReal ∧
    ((μ.restrict (leafUnion Q C)) (Q.descendant P).carrier).toReal ≤
      (prefixFiber C a P).card * (2*s) := by
  rw [restriction_prefix_mass_real Q hQ μ ha hC hP]
  constructor
  · calc
      _ = ∑ _q ∈ prefixFiber C a P, s := by simp
      _ ≤ _ := Finset.sum_le_sum fun q hq => (hm q (Finset.mem_filter.mp hq).1).1
  · calc
      _ ≤ ∑ _q ∈ prefixFiber C a P, 2*s :=
        Finset.sum_le_sum fun q hq => (hm q (Finset.mem_filter.mp hq).1).2
      _ = _ := by simp
theorem restriction_total_mass_real (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsFiniteMeasure μ]
    {N : ℕ} {C : Finset CellPath} (hC : C ⊆ dyadicPaths N) :
    (μ (leafUnion Q C)).toReal = ∑ q ∈ C, (μ (Q.descendant q).carrier).toReal := by
  rw [measure_leafUnion Q hQ μ hC, ENNReal.toReal_sum]
  intro q _; exact measure_ne_top _ _
theorem restriction_total_mass_bounds (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsFiniteMeasure μ]
    {N : ℕ} {C : Finset CellPath} (hC : C ⊆ dyadicPaths N) {s : ℝ}
    (hm : ∀ q ∈ C, s ≤ (μ (Q.descendant q).carrier).toReal ∧
      (μ (Q.descendant q).carrier).toReal ≤ 2*s) :
    C.card*s ≤ (μ (leafUnion Q C)).toReal ∧
      (μ (leafUnion Q C)).toReal ≤ C.card*(2*s) := by
  rw [restriction_total_mass_real Q hQ μ hC]
  constructor
  · calc
      _ = ∑ _q ∈ C, s := by simp
      _ ≤ _ := Finset.sum_le_sum fun q hq => (hm q hq).1
  · calc
      _ ≤ ∑ _q ∈ C, 2*s := Finset.sum_le_sum fun q hq => (hm q hq).2
      _ = _ := by simp
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OccupiedPacking
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public noncomputable def occupiedCenterCells (Q : DyadicSquare) (ν : Measure Plane)
    (p : ℕ) (x : Plane) (r : ℝ) : Finset CellPath := by
  classical
  exact (dyadicPaths p).filter fun q => 0 < ν (Q.descendant q).carrier ∧
    (Q.descendant q).center ∈ ball x r
theorem occupied_center_count_le (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ν : Measure Plane) [IsFiniteMeasure ν] {g p : ℕ} (hgp : g ≤ p)
    (x : Plane) {r C₀ lo hi : ℝ} (hC₀ : 0 ≤ C₀) (hr : r ≤ C₀*(Q.side/(2:ℝ)^g))
    (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hfine : ∀ q ∈ dyadicPaths p, 0 < ν (Q.descendant q).carrier →
      lo ≤ (ν (Q.descendant q).carrier).toReal)
    (hcoarse : ∀ q ∈ dyadicPaths g, 0 < ν (Q.descendant q).carrier →
      (ν (Q.descendant q).carrier).toReal ≤ hi) :
    ((occupiedCenterCells Q ν p x r).card:ℝ) ≤ (4*(C₀+1)^2)*hi/lo := by
  classical
  let S := occupiedCenterCells Q ν p x r
  let T := S.image (List.take g)
  have hS : S ⊆ dyadicPaths p := Finset.filter_subset _ _
  have hT : T ⊆ dyadicPaths g := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    have hl := (mem_dyadicPaths _ _).mp (hS hq)
    simp [mem_dyadicPaths,List.length_take,hl,hgp]
  have hpos {q : CellPath} (hq : q ∈ S) : 0 < ν (Q.descendant q).carrier :=
    (Finset.mem_filter.mp hq).2.1
  have hparent (q : CellPath) : (Q.descendant q).carrier ⊆ (Q.descendant (q.take g)).carrier :=
    Q.descendant_subset_take hQ q g
  have hTm : T ⊆ cellsMeeting Q g x r := by
    intro c hc
    have hc' := hT hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    refine Finset.mem_filter.mpr ⟨hc',?_⟩
    refine ⟨(Q.descendant q).center,?_,(Finset.mem_filter.mp hq).2.2⟩
    exact hparent q ((Q.descendant q).center_mem (Q.descendant_side_pos hQ q))
  have hcard : (T.card:ℝ) ≤ 4*(C₀+1)^2 := by
    have hh : (T.card:ℝ) ≤ ((cellsMeeting Q g x r).card:ℝ) := by exact_mod_cast Finset.card_le_card hTm
    exact hh.trans (dyadic_scaled_ball_card_le Q hQ g x hC₀ hr)
  have hcover : leafUnion Q S ⊆ leafUnion Q T := by
    intro z hz
    obtain ⟨q,hq,hz⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨q.take g,Finset.mem_image.mpr ⟨q,hq,rfl⟩,hparent q hz⟩
  have hsum : (S.card:ℝ)*lo ≤ (T.card:ℝ)*hi := by
    calc
      _ = ∑ _q ∈ S, lo := by simp
      _ ≤ ∑ q ∈ S, (ν (Q.descendant q).carrier).toReal :=
        Finset.sum_le_sum (fun q hq => hfine q (hS hq) (hpos hq))
      _ = (ν (leafUnion Q S)).toReal := (restriction_total_mass_real Q hQ ν hS).symm
      _ ≤ (ν (leafUnion Q T)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcover)
      _ = ∑ q ∈ T, (ν (Q.descendant q).carrier).toReal := restriction_total_mass_real Q hQ ν hT
      _ ≤ ∑ _q ∈ T, hi := by
        apply Finset.sum_le_sum
        intro c hc
        apply hcoarse c (hT hc)
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
        exact (hpos hq).trans_le (measure_mono (hparent q))
      _ = _ := by simp
  exact (le_div_iff₀ hlo).mpr (hsum.trans (mul_le_mul_of_nonneg_right hcard hhi))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.LeafMassBins
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ENNReal
public noncomputable def massBinCandidates (N : ℕ) (w : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (4*N+1)).filter fun k => (2:ℝ)^k ≤ (2:ℝ)^(4*N)*w
public noncomputable def leafMassBin (N : ℕ) (w : ℝ) : ℕ :=
  if h : (massBinCandidates N w).Nonempty then (massBinCandidates N w).max' h else 0
theorem massBinCandidates_nonempty {N : ℕ} {w : ℝ}
    (hw : 1 ≤ (2:ℝ)^(4*N)*w) : (massBinCandidates N w).Nonempty := by
  classical
  exact ⟨0,by simp [massBinCandidates,hw]⟩
theorem leafMassBin_le (N : ℕ) (w : ℝ) : leafMassBin N w ≤ 4*N := by
  classical
  unfold leafMassBin
  split_ifs with h
  · exact Nat.le_of_lt_succ (Finset.mem_range.mp
      (Finset.mem_filter.mp ((massBinCandidates N w).max'_mem h)).1)
  · omega
theorem leafMassBin_lower {N : ℕ} {w : ℝ} (hw : 1 ≤ (2:ℝ)^(4*N)*w) :
    (2:ℝ)^(leafMassBin N w) ≤ (2:ℝ)^(4*N)*w := by
  classical
  unfold leafMassBin
  rw [dif_pos (massBinCandidates_nonempty hw)]
  exact (Finset.mem_filter.mp ((massBinCandidates N w).max'_mem (massBinCandidates_nonempty hw))).2
theorem leafMassBin_upper {N : ℕ} {w : ℝ} (hw : w ≤ 1) :
    (2:ℝ)^(4*N)*w < (2:ℝ)^(leafMassBin N w+1) := by
  classical
  by_cases hk : leafMassBin N w < 4*N
  · by_contra h
    have hm : leafMassBin N w+1 ∈ massBinCandidates N w := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),not_lt.mp h⟩
    have hh : leafMassBin N w+1 ≤ leafMassBin N w := by
      conv_rhs => rw [leafMassBin, dif_pos ⟨_,hm⟩]
      exact Finset.le_max' _ _ hm
    omega
  · have he : leafMassBin N w = 4*N := by have := leafMassBin_le N w; omega
    rw [he, pow_succ]
    have hp : 0 < (2:ℝ)^(4*N) := by positivity
    nlinarith
public noncomputable def leafBinEndpoint (N k : ℕ) : ℝ := (2:ℝ)^k / (2:ℝ)^(4*N)
theorem leafBinEndpoint_pos (N k : ℕ) : 0 < leafBinEndpoint N k := by
  unfold leafBinEndpoint; positivity
theorem leaf_mass_bin_bounds {N : ℕ} {w : ℝ}
    (hlo : 1 ≤ (2:ℝ)^(4*N)*w) (hhi : w ≤ 1) :
    leafBinEndpoint N (leafMassBin N w) ≤ w ∧
      w < 2 * leafBinEndpoint N (leafMassBin N w) := by
  have hp : 0 < (2:ℝ)^(4*N) := by positivity
  constructor
  · exact (div_le_iff₀ hp).mpr (by simpa [mul_comm] using leafMassBin_lower hlo)
  · have hu := leafMassBin_upper (N := N) hhi
    rw [pow_succ] at hu
    unfold leafBinEndpoint
    rw [← mul_div_assoc]
    exact (lt_div_iff₀ hp).mpr (by simpa only [mul_comm] using hu)
public noncomputable def sourceLeafLabel (Q : DyadicSquare) (μ : Measure Plane) (N : ℕ)
    (p : List (Bool × Bool)) : List ℕ := [leafMassBin N (μ (Q.descendant p).carrier).toReal]
theorem sourceLeafLabel_card_le (Q : DyadicSquare) (μ : Measure Plane) (N : ℕ)
    (L : Finset (List (Bool × Bool))) : (L.image (sourceLeafLabel Q μ N)).card ≤ 4*N+1 := by
  classical
  have hs : L.image (sourceLeafLabel Q μ N) ⊆
      (Finset.range (4*N+1)).image (fun k => [k]) := by
    intro T hT
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_image.mpr ⟨leafMassBin N (μ (Q.descendant p).carrier).toReal,
      Finset.mem_range.mpr (by have := leafMassBin_le N (μ (Q.descendant p).carrier).toReal; omega),rfl⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))
theorem retained_leaf_mass_bin_bounds (Q : DyadicSquare) (μ : Measure Plane)
    [IsProbabilityMeasure μ] (N : ℕ) {p : List (Bool × Bool)}
    (hp : p ∈ retainedLeaves Q μ N ((2:ℝ≥0∞)^(4*N))⁻¹) :
    let w := (μ (Q.descendant p).carrier).toReal
    leafBinEndpoint N (leafMassBin N w) ≤ w ∧ w < 2*leafBinEndpoint N (leafMassBin N w) := by
  have hm := (Finset.mem_filter.mp hp).2
  have ht := ENNReal.toReal_mono (measure_ne_top μ _) hm
  simp only [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at ht
  have hp : 0 < (2:ℝ)^(4*N) := by positivity
  apply leaf_mass_bin_bounds
  · exact (inv_le_iff_one_le_mul₀' hp).mp ht
  · have hh : μ (Q.descendant p).carrier ≤ 1 := prob_le_one
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.one_ne_top).mpr hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.BlockRegularization
section
namespace OAI
namespace PlanarFalconer
public abbrev blockDepth (N B i : ℕ) : ℕ := N-i*B
public noncomputable def blockLabel (L : Finset CellPath) (N B : ℕ)
    (f : CellPath → List ℕ) : ℕ → CellPath → List ℕ
  | 0 => f
  | i+1 => extendLabel L (blockDepth N B (i+1)) (blockDepth N B i) (blockLabel L N B f i)
theorem blockDepth_antitone (N B : ℕ) : Antitone (blockDepth N B) := by
  intro i j hij
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_right B hij) N
theorem blockDepth_gap (N B i : ℕ) : blockDepth N B i - blockDepth N B (i+1) ≤ B := by
  dsimp only [blockDepth]
  rw [Nat.add_mul, one_mul]
  omega
theorem blockDepth_terminal (N : ℕ) {B : ℕ} (hB : 0 < B) :
    blockDepth N B (N/B+1) = 0 := by
  have h := Nat.lt_mul_div_succ N hB
  simp only [blockDepth]
  rw [Nat.mul_comm] at h
  omega
theorem blockLabel_old (L : Finset CellPath) (N B : ℕ) (f : CellPath → List ℕ)
    {i j : ℕ} (hij : i ≤ j) {p q : CellPath}
    (he : blockLabel L N B f j p = blockLabel L N B f j q) :
    blockLabel L N B f i p = blockLabel L N B f i q := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact he
  | succ j ih =>
    by_cases heq : i = j+1
    · simpa only [heq] using he
    · exact ih (by omega) (extendLabel_old he)
theorem blockLabel_local (L : Finset CellPath) (N B : ℕ) (f : CellPath → List ℕ)
    {i j a : ℕ} (hij : i ≤ j) (ha : blockDepth N B i ≤ a)
    {p q : CellPath} (hpq : p.take a = q.take a) :
    blockLabel L N B f j p = blockLabel L N B f j q ↔
      blockLabel L N B f i p = blockLabel L N B f i q := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    by_cases heq : i = j+1
    · subst i; rfl
    · have hji : i ≤ j := by omega
      rw [blockLabel, extendLabel_local (take_eq_of_take_eq
        ((blockDepth_antitone N B (by omega : i ≤ j+1)).trans ha) hpq)]
      exact ih hji
theorem block_final_children (L : Finset CellPath) (N B : ℕ) (f : CellPath → List ℕ)
    {i K : ℕ} (hi : i < K) (p : CellPath) :
    labeledChildren L (blockLabel L N B f K)
      (blockDepth N B (i+1)) (blockDepth N B i) p =
    labeledChildren L (blockLabel L N B f i)
      (blockDepth N B (i+1)) (blockDepth N B i) p := by
  classical
  apply congrArg (Finset.image (List.take (blockDepth N B i)))
  apply Finset.filter_congr
  intro q _
  constructor
  · rintro ⟨ha,hf⟩
    exact ⟨ha,blockLabel_old L N B f (by omega) hf⟩
  · rintro ⟨ha,hf⟩
    refine ⟨ha,(blockLabel_local L N B f (by omega : i+1 ≤ K) le_rfl ha).mpr ?_⟩
    exact (extendLabel_local ha).mpr hf
theorem block_final_bin_eq (L : Finset CellPath) (N B : ℕ) (f : CellPath → List ℕ)
    {i K : ℕ} (hi : i < K) {p q : CellPath}
    (hclass : blockLabel L N B f K p = blockLabel L N B f K q) :
    Nat.log 2 (labeledChildren L (blockLabel L N B f K)
      (blockDepth N B (i+1)) (blockDepth N B i) p).card =
    Nat.log 2 (labeledChildren L (blockLabel L N B f K)
      (blockDepth N B (i+1)) (blockDepth N B i) q).card := by
  rw [block_final_children L N B f hi,block_final_children L N B f hi]
  exact (List.cons.inj (blockLabel_old L N B f (by omega : i+1 ≤ K) hclass)).1
theorem blockLabel_card_le {L : Finset CellPath} {N : ℕ} (hL : L ⊆ dyadicPaths N)
    (B : ℕ) (f : CellPath → List ℕ) (K : ℕ) :
    (L.image (blockLabel L N B f K)).card ≤ (2*N+1)^K * (L.image f).card := by
  classical
  induction K with
  | zero => simp [blockLabel]
  | succ K ih =>
    have hs := extendLabel_card_le (blockDepth_antitone N B (Nat.le_succ K))
      (Nat.sub_le N (K*B)) hL (blockLabel L N B f K)
    have hb : 2*(blockDepth N B K-blockDepth N B (K+1))+1 ≤ 2*N+1 := by
      have : blockDepth N B K ≤ N := Nat.sub_le _ _
      omega
    calc
      _ ≤ (2*N+1) * (L.image (blockLabel L N B f K)).card :=
        hs.trans (Nat.mul_le_mul_right _ hb)
      _ ≤ (2*N+1)*((2*N+1)^K*(L.image f).card) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ac_rfl
public noncomputable def regularizationLeaves (Q : DyadicSquare) (μ : MeasureTheory.Measure Plane)
    (N : ℕ) : Finset CellPath := retainedLeaves Q μ N ((2:ENNReal)^(4*N))⁻¹
public noncomputable def regularizationLabel (Q : DyadicSquare) (μ : MeasureTheory.Measure Plane)
    (N B : ℕ) : CellPath → List ℕ :=
  blockLabel (regularizationLeaves Q μ N) N B (sourceLeafLabel Q μ N) (N/B+1)
theorem regularization_label_count (Q : DyadicSquare) (μ : MeasureTheory.Measure Plane)
    (N B : ℕ) :
    ((regularizationLeaves Q μ N).image (regularizationLabel Q μ N B)).card ≤
      (2*N+1)^(N/B+1) * (4*N+1) := by
  classical
  exact (blockLabel_card_le (Finset.filter_subset _ _) B (sourceLeafLabel Q μ N) _).trans
    (Nat.mul_le_mul_left _ (sourceLeafLabel_card_le Q μ N _))
theorem regularization_label_mass_bin (Q : DyadicSquare) (μ : MeasureTheory.Measure Plane)
    (N B : ℕ) {p q : CellPath}
    (h : regularizationLabel Q μ N B p = regularizationLabel Q μ N B q) :
    leafMassBin N (μ (Q.descendant p).carrier).toReal =
      leafMassBin N (μ (Q.descendant q).carrier).toReal := by
  have := blockLabel_old (regularizationLeaves Q μ N) N B (sourceLeafLabel Q μ N)
    (Nat.zero_le (N/B+1)) h
  exact List.singleton_inj.mp this
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.BlockLeafCounts
section
namespace OAI
namespace PlanarFalconer
public noncomputable def blockBin (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B i : ℕ) (p : CellPath) : ℕ :=
  2 ^ Nat.log 2 (labeledChildren L F (blockDepth N B (i+1)) (blockDepth N B i) p).card
public noncomputable def blockProduct (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B i : ℕ) (p : CellPath) : ℕ := ∏ j ∈ Finset.range i, blockBin L F N B j p
theorem blockBin_pos (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B i : ℕ) (p : CellPath) : 0 < blockBin L F N B i p := by
  unfold blockBin; positivity
theorem blockProduct_pos (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B i : ℕ) (p : CellPath) : 0 < blockProduct L F N B i p := by
  exact Finset.prod_pos (fun j _ => blockBin_pos L F N B j p)
theorem blockBin_le {N : ℕ} {L : Finset CellPath} (hL : L ⊆ dyadicPaths N)
    (F : CellPath → List ℕ) (B i : ℕ) (p : CellPath) :
    blockBin L F N B i p ≤ 4 ^ (blockDepth N B i-blockDepth N B (i+1)) := by
  have hlog := child_bin_le (blockDepth_antitone N B (Nat.le_succ i)) (Nat.sub_le _ _) hL F p
  have hp := Nat.pow_le_pow_right (by omega : 0 < 2) hlog
  simpa only [pow_mul, show (2:ℕ)^2 = 4 by norm_num, blockBin] using hp
theorem blockClass_child_bounds (L : Finset CellPath) (N B : ℕ) (f : CellPath → List ℕ)
    {K i : ℕ} (hi : i < K) (p : CellPath)
    {P : CellPath}
    (hP : P ∈ (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)).image
      (List.take (blockDepth N B (i+1)))) :
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    blockBin L F N B i p ≤ (prefixChildren C (blockDepth N B (i+1)) (blockDepth N B i) P).card ∧
      (prefixChildren C (blockDepth N B (i+1)) (blockDepth N B i) P).card ≤ 2*blockBin L F N B i p := by
  classical
  dsimp only
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hP
  rw [prefixChildren_class_eq L _ _ _ hq]
  have hqL := (Finset.mem_filter.mp hq).1
  have hclass := (Finset.mem_filter.mp hq).2
  unfold blockBin
  rw [block_final_bin_eq L N B f hi hclass.symm]
  have hpos := Finset.card_pos.mpr (labeledChildren_nonempty
    (blockLabel L N B f K) (blockDepth N B (i+1)) (blockDepth N B i) hqL)
  refine ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos), ?_⟩
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2)
    (labeledChildren L (blockLabel L N B f K) (blockDepth N B (i+1)) (blockDepth N B i) q).card
  simpa only [pow_succ, Nat.mul_comm] using hu.le
theorem blockClass_leaf_count {N : ℕ} {L : Finset CellPath} (hL : L ⊆ dyadicPaths N)
    (B : ℕ) (f : CellPath → List ℕ) (K : ℕ) (p : CellPath)
    {i : ℕ} (hi : i ≤ K) {P : CellPath}
    (hP : P ∈ (classLeaves L (blockLabel L N B f K) (blockLabel L N B f K p)).image
      (List.take (blockDepth N B i))) :
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    blockProduct L F N B i p ≤ (prefixFiber C (blockDepth N B i) P).card ∧
      (prefixFiber C (blockDepth N B i) P).card ≤ 2^i * blockProduct L F N B i p := by
  classical
  let F := blockLabel L N B f K
  let C := classLeaves L F (F p)
  have hC : C ⊆ dyadicPaths N := fun q hq => hL (Finset.mem_filter.mp hq).1
  change blockProduct L F N B i p ≤ (prefixFiber C (blockDepth N B i) P).card ∧
    (prefixFiber C (blockDepth N B i) P).card ≤ 2^i * blockProduct L F N B i p
  change P ∈ C.image (List.take (blockDepth N B i)) at hP
  induction i generalizing P with
  | zero =>
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hP
    have hlen : q.length = N := (mem_dyadicPaths _ _).mp (hC hq)
    simp only [blockDepth, Nat.zero_mul, Nat.sub_zero, ← hlen, List.take_length]
    rw [show q.length = N from hlen, prefixFiber_leaf hC hq]
    simp [blockProduct]
  | succ i ih =>
    have hb := blockClass_child_bounds L N B f (by omega : i < K) p hP
    have hc := prefixFiber_count_bounds (blockDepth_antitone N B (Nat.le_succ i)) P hb
      (fun c hc => ih (by omega) (prefixChildren_mem_image hc))
    dsimp only [blockProduct] at hc ⊢
    rw [Finset.prod_range_succ]
    constructor
    · simpa only [Nat.mul_comm] using hc.1
    · have hh := hc.2
      convert hh using 1
      ring
theorem blockClass_root_count {N : ℕ} {L : Finset CellPath} (hL : L ⊆ dyadicPaths N)
    {B : ℕ} (hB : 0 < B) (f : CellPath → List ℕ) {p : CellPath} (hp : p ∈ L) :
    let K := N/B+1
    let F := blockLabel L N B f K
    let C := classLeaves L F (F p)
    blockProduct L F N B K p ≤ C.card ∧ C.card ≤ 2^K * blockProduct L F N B K p := by
  classical
  have hpC : p ∈ classLeaves L (blockLabel L N B f (N/B+1)) (blockLabel L N B f (N/B+1) p) := by
    simp [classLeaves,hp]
  have hc := blockClass_leaf_count hL B f (N/B+1) p (le_refl (N/B+1))
    (P := []) (by rw [blockDepth_terminal N hB]; exact Finset.mem_image.mpr ⟨p,hpC,rfl⟩)
  simpa only [blockDepth_terminal N hB, prefixFiber_zero] using hc
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularizedMass
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
theorem regularization_class_leaf_bounds (Q : DyadicSquare) (μ : Measure Plane)
    [IsProbabilityMeasure μ] (N B : ℕ) {p : CellPath}
    (_hp : p ∈ regularizationLeaves Q μ N) :
    let L := regularizationLeaves Q μ N
    let F := regularizationLabel Q μ N B
    let s := leafBinEndpoint N (leafMassBin N (μ (Q.descendant p).carrier).toReal)
    0 < s ∧ ∀ q ∈ classLeaves L F (F p),
      s ≤ (μ (Q.descendant q).carrier).toReal ∧ (μ (Q.descendant q).carrier).toReal ≤ 2*s := by
  refine ⟨leafBinEndpoint_pos _ _,?_⟩
  intro q hq
  obtain ⟨hq,hF⟩ := Finset.mem_filter.mp hq
  have hb := retained_leaf_mass_bin_bounds Q μ N hq
  have he := regularization_label_mass_bin Q μ N B hF
  dsimp only at hb ⊢
  rw [he] at hb
  exact ⟨hb.1,hb.2.le⟩
theorem ratio_bounds_of_mass_bounds {x t s u v C : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) (hC : 0 < C)
    (hx : u*s ≤ x ∧ x ≤ C*u*s) (ht : v*s ≤ t ∧ t ≤ C*v*s) :
    (u/v)/C ≤ x/t ∧ x/t ≤ C*(u/v) := by
  have htpos : 0 < t := (mul_pos hv hs).trans_le ht.1
  have hxn : 0 ≤ x := (mul_pos hu hs).le.trans hx.1
  constructor
  · have hh : (u*s)/(C*v*s) ≤ x/t := div_le_div₀ hxn hx.1 htpos ht.2
    rw [mul_div_mul_right _ _ hs.ne'] at hh
    simpa only [div_div, mul_comm C v] using hh
  · have hh : x/t ≤ (C*u*s)/(v*s) := div_le_div₀ (by positivity) hx.2 (mul_pos hv hs) ht.1
    simpa only [mul_div_mul_right _ _ hs.ne', mul_div_assoc] using hh
theorem regularization_grid_mass_bounds (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (N : ℕ) {B : ℕ} (hB : 0 < B)
    {p : CellPath} (hp : p ∈ regularizationLeaves Q μ N)
    {i : ℕ} (hi : i ≤ N/B+1) {P : CellPath}
    (hP : P ∈ (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
      (regularizationLabel Q μ N B p)).image (List.take (blockDepth N B i))) :
    let L := regularizationLeaves Q μ N
    let F := regularizationLabel Q μ N B
    let K := N/B+1
    let M := (blockProduct L F N B i p : ℝ) / (blockProduct L F N B K p : ℝ)
    let ρ := normalizedClass Q μ L F (F p)
    M/(2:ℝ)^(K+1) ≤ (ρ (Q.descendant P).carrier).toReal ∧
      (ρ (Q.descendant P).carrier).toReal ≤ (2:ℝ)^(K+1)*M := by
  classical
  let L := regularizationLeaves Q μ N
  let F := regularizationLabel Q μ N B
  let K := N/B+1
  let C := classLeaves L F (F p)
  let s := leafBinEndpoint N (leafMassBin N (μ (Q.descendant p).carrier).toReal)
  have hL : L ⊆ dyadicPaths N := Finset.filter_subset _ _
  have hC : C ⊆ dyadicPaths N := fun q hq => hL (Finset.mem_filter.mp hq).1
  have hleaf := regularization_class_leaf_bounds Q μ N B hp
  have hs : 0 < s := hleaf.1
  have hm : ∀ q ∈ C, s ≤ (μ (Q.descendant q).carrier).toReal ∧
      (μ (Q.descendant q).carrier).toReal ≤ 2*s := hleaf.2
  have hlen : P.length = blockDepth N B i := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hP
    have hqN := (mem_dyadicPaths _ _).mp (hC hq)
    simp [List.length_take,hqN]
  have hc := blockClass_leaf_count hL B (sourceLeafLabel Q μ N) K p hi hP
  have hr := blockClass_root_count hL hB (sourceLeafLabel Q μ N) hp
  change blockProduct L F N B i p ≤ (prefixFiber C (blockDepth N B i) P).card ∧
    (prefixFiber C (blockDepth N B i) P).card ≤ 2^i*blockProduct L F N B i p at hc
  change blockProduct L F N B K p ≤ C.card ∧ C.card ≤ 2^K*blockProduct L F N B K p at hr
  have hmass := restriction_prefix_mass_bounds Q hQ μ (Nat.sub_le _ _) hC hlen hm
  have htotal := restriction_total_mass_bounds Q hQ μ hC hm
  have hpow : (2:ℝ)^i ≤ (2:ℝ)^K := by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hi
  have hu : 0 < (blockProduct L F N B i p : ℝ) := by exact_mod_cast blockProduct_pos L F N B i p
  have hv : 0 < (blockProduct L F N B K p : ℝ) := by exact_mod_cast blockProduct_pos L F N B K p
  have hci : (blockProduct L F N B i p : ℝ) ≤ (prefixFiber C (blockDepth N B i) P).card ∧
    (prefixFiber C (blockDepth N B i) P).card ≤ (2:ℝ)^i*(blockProduct L F N B i p : ℝ) := by
    exact_mod_cast hc
  have hcr : (blockProduct L F N B K p : ℝ) ≤ C.card ∧
    (C.card : ℝ) ≤ (2:ℝ)^K*(blockProduct L F N B K p : ℝ) := by exact_mod_cast hr
  have hx : (blockProduct L F N B i p : ℝ)*s ≤
      ((μ.restrict (leafUnion Q C)) (Q.descendant P).carrier).toReal ∧
      ((μ.restrict (leafUnion Q C)) (Q.descendant P).carrier).toReal ≤
        (2:ℝ)^(K+1)*(blockProduct L F N B i p : ℝ)*s := by
    constructor
    · exact (mul_le_mul_of_nonneg_right hci.1 hs.le).trans hmass.1
    · have hc' := hci.2.trans (mul_le_mul_of_nonneg_right hpow hu.le)
      have hh := hmass.2.trans (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 2*s))
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hh
  have ht : (blockProduct L F N B K p : ℝ)*s ≤ (μ (leafUnion Q C)).toReal ∧
      (μ (leafUnion Q C)).toReal ≤ (2:ℝ)^(K+1)*(blockProduct L F N B K p : ℝ)*s := by
    constructor
    · exact (mul_le_mul_of_nonneg_right hcr.1 hs.le).trans htotal.1
    · have hh := htotal.2.trans (mul_le_mul_of_nonneg_right hcr.2 (by positivity : 0 ≤ 2*s))
      simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hh
  have hh := ratio_bounds_of_mass_bounds hs hu hv (by positivity) hx ht
  dsimp only
  simpa only [normalizedClass, classMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv,
    mul_comm] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OccupiedClasses
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
theorem normalizedClass_real (Q : DyadicSquare) (μ : Measure Plane)
    (L : Finset CellPath) (F : CellPath → List ℕ) (T : List ℕ) (S : Set Plane) :
    (normalizedClass Q μ L F T S).toReal =
      ((μ.restrict (leafUnion Q (classLeaves L F T))) S).toReal /
        (μ (leafUnion Q (classLeaves L F T))).toReal := by
  simp only [normalizedClass,classMeasure,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply_univ,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]
theorem normalizedClass_occupied_prefix (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) {N n : ℕ} (hn : n ≤ N) {L : Finset CellPath}
    (hL : L ⊆ dyadicPaths N) (F : CellPath → List ℕ) (T : List ℕ)
    {P : CellPath} (hP : P.length = n)
    (hp : 0 < (normalizedClass Q μ L F T (Q.descendant P).carrier).toReal) :
    P ∈ (classLeaves L F T).image (List.take n) := by
  classical
  have hC : classLeaves L F T ⊆ dyadicPaths N := fun q hq => hL (Finset.mem_filter.mp hq).1
  have hne : (prefixFiber (classLeaves L F T) n P).Nonempty := by
    by_contra he
    have hz : prefixFiber (classLeaves L F T) n P = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    rw [normalizedClass_real,restriction_prefix_mass Q hQ μ hn hC hP,hz] at hp
    simp at hp
  obtain ⟨q,hq⟩ := hne
  obtain ⟨hq,he⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_image.mpr ⟨q,hq,he⟩
theorem regularization_class_positive (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (N B : ℕ) {p : CellPath}
    (hp : p ∈ regularizationLeaves Q μ N) :
    0 < (classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
      (regularizationLabel Q μ N B p) univ).toReal := by
  classical
  let L := regularizationLeaves Q μ N
  let F := regularizationLabel Q μ N B
  let C := classLeaves L F (F p)
  have hm := regularization_class_leaf_bounds Q μ N B hp
  have hpC : p ∈ C := Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hC : C ⊆ dyadicPaths N := fun q hq =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hcount : 0 < (C.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p,hpC⟩
  have hh := restriction_total_mass_bounds Q hQ μ hC hm.2
  simpa only [classMeasure, Measure.restrict_apply_univ] using (mul_pos hcount hm.1).trans_le hh.1
theorem regularization_class_probability (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (N B : ℕ) {p : CellPath}
    (hp : p ∈ regularizationLeaves Q μ N) :
    IsProbabilityMeasure (normalizedClass Q μ (regularizationLeaves Q μ N)
      (regularizationLabel Q μ N B) (regularizationLabel Q μ N B p)) := by
  apply normalizedClass_probability
  intro he
  have hh := regularization_class_positive Q hQ μ N B hp
  rw [he,ENNReal.toReal_zero] at hh
  exact (lt_irrefl 0) hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularizationScales
section
namespace OAI
namespace PlanarFalconer
theorem division_blocks_control {H N : ℕ} (hH : 0 < H) (hN : H ≤ N) :
    0 < N/H ∧ N/(N/H)+1 ≤ 2*H := by
  have hB : 0 < N/H := Nat.div_pos hN hH
  have hrem : N < (N/H+1)*H := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ N hH
  have hmul : (N/H+1)*H ≤ (2*(N/H))*H := Nat.mul_le_mul_right H (by omega)
  have hlt : N < (2*H)*(N/H) := by
    calc
      N < (N/H+1)*H := hrem
      _ ≤ (2*(N/H))*H := hmul
      _ = (2*H)*(N/H) := by ac_rfl
  have hdiv : N/(N/H) < 2*H := (Nat.div_lt_iff_lt_mul hB).mpr hlt
  exact ⟨hB,by omega⟩
theorem division_block_width {H N : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hH : 1 ≤ lam*(H:ℝ)) : ((N/H:ℕ):ℝ) ≤ lam*(N:ℝ) := by
  have hn : (((N/H)*H:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.div_mul_le_self N H
  have h0 : 0 ≤ ((N/H:ℕ):ℝ) := Nat.cast_nonneg _
  have hh := mul_le_mul_of_nonneg_left hH h0
  have hl := mul_le_mul_of_nonneg_left hn hlam
  simp only [Nat.cast_mul, mul_one] at hh hl
  nlinarith
theorem exists_regularization_block_control {lam : ℝ} (hlam : 0 < lam) :
    ∃ H N₀ : ℕ, 0 < H ∧ ∀ N ≥ N₀,
      0 < N ∧ 0 < N/H ∧ N/(N/H)+1 ≤ 2*H ∧
      ((N/H:ℕ):ℝ) ≤ lam*(N:ℝ) ∧
      (2:ℝ)^(N/(N/H)+2) ≤ ((2:ℝ)^N)^lam := by
  obtain ⟨H,hH⟩ := exists_nat_gt (1/lam)
  have hHp : 0 < H := by
    have hp : 0 < (H:ℝ) := (one_div_pos.mpr hlam).trans hH
    exact_mod_cast hp
  have hHl : 1 ≤ lam*(H:ℝ) := by
    have := (div_lt_iff₀ hlam).mp hH
    nlinarith
  obtain ⟨M,hM⟩ := exists_nat_gt (((2*H+1:ℕ):ℝ)/lam)
  refine ⟨H,max H M,hHp,?_⟩
  intro N hN
  have hHN : H ≤ N := (le_max_left _ _).trans hN
  have hMN : M ≤ N := (le_max_right _ _).trans hN
  have hc := division_blocks_control hHp hHN
  refine ⟨lt_of_lt_of_le hHp hHN,hc.1,hc.2,division_block_width hlam.le hHl,?_⟩
  have hreal : ((2*H+1:ℕ):ℝ) ≤ (N:ℝ)*lam := by
    have hm := (div_lt_iff₀ hlam).mp hM
    have hn : (M:ℝ) ≤ N := by exact_mod_cast hMN
    nlinarith
  have hcount : ((N/(N/H)+2:ℕ):ℝ) ≤ (N:ℝ)*lam := by
    have hh : N/(N/H)+2 ≤ 2*H+1 := by omega
    have hhR : ((N/(N/H)+2:ℕ):ℝ) ≤ ((2*H+1:ℕ):ℝ) := by exact_mod_cast hh
    exact hhR.trans hreal
  rw [← Real.rpow_natCast (2:ℝ) (N/(N/H)+2), ← Real.rpow_natCast (2:ℝ) N,
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcount
theorem blockDepth_brackets {N n B : ℕ} (hn : n ≤ N) (hB : 0 < B) :
    let i := (N-n)/B
    i < N/B+1 ∧ blockDepth N B (i+1) ≤ n ∧ n ≤ blockDepth N B i ∧
      blockDepth N B i-n ≤ B ∧ n-blockDepth N B (i+1) ≤ B := by
  dsimp only
  have hlo := Nat.div_mul_le_self (N-n) B
  have hhi := Nat.lt_mul_div_succ (N-n) hB
  have hi : (N-n)/B ≤ N/B := Nat.div_le_div_right (Nat.sub_le _ _)
  simp only [blockDepth]
  rw [Nat.mul_comm B] at hhi
  have hgap := blockDepth_gap N B ((N-n)/B)
  dsimp only [blockDepth] at hgap
  omega
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProfileInterpolation
section
namespace OAI
namespace PlanarFalconer
public noncomputable def intervalRamp (a b u : ℝ) : ℝ := min u b - min u a
theorem intervalRamp_increment {a b u v : ℝ} (hab : a ≤ b) (huv : u ≤ v) :
    0 ≤ intervalRamp a b v - intervalRamp a b u ∧
      intervalRamp a b v - intervalRamp a b u ≤ v-u := by
  unfold intervalRamp
  simp only [min_def]
  split_ifs <;> constructor <;> linarith
public noncomputable def finiteRampProfile (d c : ℕ → ℝ) (K : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range K, c i * intervalRamp (d (i+1)) (d i) u
theorem finiteRampProfile_continuous (d c : ℕ → ℝ) (K : ℕ) :
    Continuous (finiteRampProfile d c K) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((continuous_id.min continuous_const).sub
    (continuous_id.min continuous_const))
theorem intervalRamp_sum (d : ℕ → ℝ) (K : ℕ) (u : ℝ) :
    (∑ i ∈ Finset.range K, intervalRamp (d (i+1)) (d i) u) = min u (d 0)-min u (d K) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ,ih]; unfold intervalRamp; ring
theorem finiteRampProfile_zero (d c : ℕ → ℝ) (K : ℕ) (hd : ∀ i, 0 ≤ d i) :
    finiteRampProfile d c K 0 = 0 := by
  simp [finiteRampProfile,intervalRamp, min_eq_left (hd _)]
theorem finiteRampProfile_increment (d c : ℕ → ℝ) (K : ℕ) {N C u v : ℝ}
    (hd : Antitone d) (h0 : d 0 = N) (hK : d K = 0)
    (hc : ∀ i < K, 0 ≤ c i ∧ c i ≤ C)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N) :
    0 ≤ finiteRampProfile d c K v - finiteRampProfile d c K u ∧
      finiteRampProfile d c K v - finiteRampProfile d c K u ≤ C*(v-u) := by
  have he : finiteRampProfile d c K v - finiteRampProfile d c K u =
      ∑ i ∈ Finset.range K, c i * (intervalRamp (d (i+1)) (d i) v -
        intervalRamp (d (i+1)) (d i) u) := by
    simp only [finiteRampProfile, ← Finset.sum_sub_distrib, mul_sub]
  rw [he]
  have hr (i : ℕ) := intervalRamp_increment (hd (Nat.le_succ i)) huv
  constructor
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hc i (Finset.mem_range.mp hi)).1 (hr i).1
  · calc
      _ ≤ ∑ i ∈ Finset.range K, C * (intervalRamp (d (i+1)) (d i) v -
          intervalRamp (d (i+1)) (d i) u) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
          (hc i (Finset.mem_range.mp hi)).2 (hr i).1
      _ = C*(v-u) := by
        rw [← Finset.mul_sum,Finset.sum_sub_distrib,intervalRamp_sum,intervalRamp_sum,h0,hK]
        rw [min_eq_left hv,min_eq_right (hu.trans huv),min_eq_left (huv.trans hv),min_eq_right hu]
        ring
public noncomputable def blockSlope (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B i : ℕ) (p : CellPath) : ℝ :=
  (Nat.log 2 (labeledChildren L F (blockDepth N B (i+1)) (blockDepth N B i) p).card : ℝ) /
    (N:ℝ) / ((blockDepth N B i : ℝ)-(blockDepth N B (i+1) : ℝ))
public noncomputable def regularizedProfile (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B K : ℕ) (p : CellPath) : ℝ → ℝ :=
  finiteRampProfile (fun i => (blockDepth N B i : ℝ)) (fun i => blockSlope L F N B i p) K
theorem blockSlope_bounds {N : ℕ} (hN : 0 < N) {L : Finset CellPath}
    (hL : L ⊆ dyadicPaths N) (F : CellPath → List ℕ) (B i : ℕ) (p : CellPath) :
    0 ≤ blockSlope L F N B i p ∧ blockSlope L F N B i p ≤ 2/(N:ℝ) := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hd := blockDepth_antitone N B (Nat.le_succ i)
  have hd' : (blockDepth N B (i+1):ℝ) ≤ (blockDepth N B i:ℝ) := by exact_mod_cast hd
  have hb := child_bin_le hd (Nat.sub_le _ _) hL F p
  have hb' : (Nat.log 2 (labeledChildren L F (blockDepth N B (i+1))
      (blockDepth N B i) p).card:ℝ) ≤ 2*((blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ)) := by
    have hbR : (Nat.log 2 (labeledChildren L F (blockDepth N B (i+1))
        (blockDepth N B i) p).card:ℝ) ≤ ((2*(blockDepth N B i-blockDepth N B (i+1)):ℕ):ℝ) := by
      exact_mod_cast hb
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hd] using hbR
  unfold blockSlope
  constructor
  · positivity
  · by_cases he : (blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ) = 0
    · rw [he,div_zero]; positivity
    · have hp : 0 < (blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ) := lt_of_le_of_ne (sub_nonneg.mpr hd') (Ne.symm he)
      apply (div_le_iff₀ hp).mpr
      apply (div_le_iff₀ hN').mpr
      have heq : 2/(N:ℝ)*((blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ))*(N:ℝ) =
          2*((blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ)) := by
        field_simp [hN'.ne']
      rw [heq]
      exact hb'
theorem regularizedProfile_continuous (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B K : ℕ) (p : CellPath) : Continuous (regularizedProfile L F N B K p) :=
  finiteRampProfile_continuous _ _ _
theorem regularizedProfile_zero (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B K : ℕ) (p : CellPath) : regularizedProfile L F N B K p 0 = 0 :=
  finiteRampProfile_zero _ _ _ (fun _ => Nat.cast_nonneg _)
theorem regularizedProfile_increment {N : ℕ} (hN : 0 < N) {L : Finset CellPath}
    (hL : L ⊆ dyadicPaths N) (F : CellPath → List ℕ) {B : ℕ} (hB : 0 < B)
    (p : CellPath) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N) :
    0 ≤ regularizedProfile L F N B (N/B+1) p v - regularizedProfile L F N B (N/B+1) p u ∧
      regularizedProfile L F N B (N/B+1) p v - regularizedProfile L F N B (N/B+1) p u ≤
        2*(v-u)/(N:ℝ) := by
  have hh := finiteRampProfile_increment (fun i => (blockDepth N B i:ℝ))
    (fun i => blockSlope L F N B i p) (N/B+1)
    (fun _ _ h => Nat.cast_le.mpr (blockDepth_antitone N B h)) (by simp [blockDepth])
    (by simp [blockDepth_terminal N hB]) (fun i _ => blockSlope_bounds hN hL F B i p) hu huv hv
  simpa only [regularizedProfile, div_mul_eq_mul_div] using hh
theorem regularizedProfile_adjusted_increment {N : ℕ} (hN : 0 < N) {L : Finset CellPath}
    (hL : L ⊆ dyadicPaths N) (F : CellPath → List ℕ) {B : ℕ} (hB : 0 < B)
    (p : CellPath) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N) :
    |(regularizedProfile L F N B (N/B+1) p v-v/(N:ℝ))-
      (regularizedProfile L F N B (N/B+1) p u-u/(N:ℝ))| ≤ (v-u)/(N:ℝ) := by
  have hh := regularizedProfile_increment hN hL F hB p hu huv hv
  apply abs_le.mpr
  constructor <;> simp only [sub_div,mul_div_assoc] at * <;> linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ProfileGrid
section
namespace OAI
namespace PlanarFalconer
theorem intervalRamp_at_upper {a b : ℝ} (hab : a ≤ b) : intervalRamp a b b = b-a := by
  simp [intervalRamp,min_eq_right hab]
theorem intervalRamp_at_lower {a b : ℝ} (hab : a ≤ b) : intervalRamp a b a = 0 := by
  simp [intervalRamp,min_eq_left hab]
theorem intervalRamp_of_le {a b u : ℝ} (hab : a ≤ b) (hu : u ≤ a) : intervalRamp a b u = 0 := by
  simp [intervalRamp,min_eq_left hu,min_eq_left (hu.trans hab)]
theorem intervalRamp_of_ge {a b u : ℝ} (hab : a ≤ b) (hu : b ≤ u) : intervalRamp a b u = b-a := by
  simp [intervalRamp,min_eq_right hu,min_eq_right (hab.trans hu)]
theorem finiteRampProfile_block_difference (d c : ℕ → ℝ) (hd : Antitone d)
    {K i : ℕ} (hi : i < K) :
    finiteRampProfile d c K (d i) - finiteRampProfile d c K (d (i+1)) =
      c i*(d i-d (i+1)) := by
  classical
  simp only [finiteRampProfile, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · rw [intervalRamp_at_upper (hd (Nat.le_succ i)), intervalRamp_at_lower (hd (Nat.le_succ i))]
    ring
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [intervalRamp_of_le (hd (Nat.le_succ j)) (hd (by omega : j+1 ≤ i)),
        intervalRamp_of_le (hd (Nat.le_succ j)) (hd (by omega : j+1 ≤ i+1))]
      ring
    · rw [intervalRamp_of_ge (hd (Nat.le_succ j)) (hd (by omega : i ≤ j)),
        intervalRamp_of_ge (hd (Nat.le_succ j)) (hd (by omega : i+1 ≤ j))]
      ring
  · intro h; exact (h (Finset.mem_range.mpr hi)).elim
theorem finiteRampProfile_knots_telescope (d c : ℕ → ℝ) (hd : Antitone d)
    {K i : ℕ} (hi : i ≤ K) :
    (∑ j ∈ Finset.range i, c j*(d j-d (j+1))) =
      finiteRampProfile d c K (d 0) - finiteRampProfile d c K (d i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ,ih (by omega)]
    rw [← finiteRampProfile_block_difference d c hd (by omega : i < K)]
    ring
theorem blockSlope_mul_gap {N : ℕ} {L : Finset CellPath} (hL : L ⊆ dyadicPaths N)
    (F : CellPath → List ℕ) (B i : ℕ) (p : CellPath) :
    blockSlope L F N B i p * ((blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ)) =
      (Nat.log 2 (labeledChildren L F (blockDepth N B (i+1)) (blockDepth N B i) p).card:ℝ)/(N:ℝ) := by
  have hd := blockDepth_antitone N B (Nat.le_succ i)
  have hb := child_bin_le hd (Nat.sub_le _ _) hL F p
  by_cases he : (blockDepth N B i:ℝ)-(blockDepth N B (i+1):ℝ) = 0
  · have he' : blockDepth N B i = blockDepth N B (i+1) := by exact_mod_cast sub_eq_zero.mp he
    have hk : Nat.log 2 (labeledChildren L F (blockDepth N B (i+1)) (blockDepth N B i) p).card = 0 := by
      exact Nat.eq_zero_of_le_zero (hb.trans_eq (by rw [he',Nat.sub_self,Nat.mul_zero]))
    simp [blockSlope,hk]
  · unfold blockSlope
    exact div_mul_cancel₀ _ he
public noncomputable def blockLogProduct (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B i : ℕ) (p : CellPath) : ℕ :=
  ∑ j ∈ Finset.range i,
    Nat.log 2 (labeledChildren L F (blockDepth N B (j+1)) (blockDepth N B j) p).card
theorem blockProduct_eq_pow (L : Finset CellPath) (F : CellPath → List ℕ)
    (N B i : ℕ) (p : CellPath) : blockProduct L F N B i p = 2 ^ blockLogProduct L F N B i p := by
  unfold blockProduct blockBin blockLogProduct
  rw [← Finset.prod_pow_eq_pow_sum]
theorem regularizedProfile_grid {N : ℕ} {L : Finset CellPath} (hL : L ⊆ dyadicPaths N)
    (F : CellPath → List ℕ) {B : ℕ} (hB : 0 < B) (p : CellPath)
    {i : ℕ} (hi : i ≤ N/B+1) :
    regularizedProfile L F N B (N/B+1) p (blockDepth N B i) =
      ((blockLogProduct L F N B (N/B+1) p:ℝ)-(blockLogProduct L F N B i p:ℝ))/(N:ℝ) := by
  let d := fun i => (blockDepth N B i:ℝ)
  let c := fun i => blockSlope L F N B i p
  have hd : Antitone d := fun _ _ h => Nat.cast_le.mpr (blockDepth_antitone N B h)
  have htel (j : ℕ) (hj : j ≤ N/B+1) := finiteRampProfile_knots_telescope d c hd hj
  have hsum (j : ℕ) : (∑ k ∈ Finset.range j, c k*(d k-d (k+1))) =
      (blockLogProduct L F N B j p:ℝ)/(N:ℝ) := by
    unfold c d
    simp only [blockSlope_mul_gap hL F B _ p, ← Finset.sum_div, blockLogProduct, Nat.cast_sum]
  have hi' := htel i hi
  have hK := htel (N/B+1) le_rfl
  rw [hsum] at hi' hK
  have hz : finiteRampProfile d c (N/B+1) (d (N/B+1)) = 0 := by
    change regularizedProfile L F N B (N/B+1) p _ = 0
    rw [show d (N/B+1) = 0 by simp [d,blockDepth_terminal N hB], regularizedProfile_zero]
  rw [hz] at hK
  change finiteRampProfile d c (N/B+1) (d i) = _
  rw [sub_div]
  linarith
theorem regularizedProfile_reference_grid {N : ℕ} (hN : 0 < N)
    {L : Finset CellPath} (hL : L ⊆ dyadicPaths N)
    (F : CellPath → List ℕ) {B : ℕ} (hB : 0 < B) (p : CellPath)
    {i : ℕ} (hi : i ≤ N/B+1) :
    ((2:ℝ)^N) ^ (-regularizedProfile L F N B (N/B+1) p (blockDepth N B i)) =
      (blockProduct L F N B i p:ℝ)/(blockProduct L F N B (N/B+1) p:ℝ) := by
  rw [regularizedProfile_grid hL F hB p hi, blockProduct_eq_pow,blockProduct_eq_pow]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  rw [← Real.rpow_natCast (2:ℝ) N, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (N:ℝ) * -(((blockLogProduct L F N B (N/B+1) p:ℝ)-(blockLogProduct L F N B i p:ℝ))/(N:ℝ)) =
      (blockLogProduct L F N B i p:ℝ)-(blockLogProduct L F N B (N/B+1) p:ℝ) := by field_simp; ring
  rw [he,Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_natCast,Real.rpow_natCast]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.IntermediateProfiles
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ENNReal
public noncomputable def sourceProfile (Q : DyadicSquare) (μ : Measure Plane)
    (N B : ℕ) (p : CellPath) : ℝ → ℝ :=
  regularizedProfile (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) N B (N/B+1) p
public noncomputable def sourceClass (Q : DyadicSquare) (μ : Measure Plane)
    (N B : ℕ) (p : CellPath) : Measure Plane :=
  normalizedClass Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
    (regularizationLabel Q μ N B p)
theorem sourceClass_grid_comparison (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {p : CellPath} (hp : p ∈ regularizationLeaves Q μ N)
    {i : ℕ} (hi : i ≤ N/B+1) {P : CellPath}
    (hP : P ∈ (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
      (regularizationLabel Q μ N B p)).image (List.take (blockDepth N B i))) :
    (((2:ℝ)^N)^(-sourceProfile Q μ N B p (blockDepth N B i)))/(2:ℝ)^(N/B+2) ≤
      (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ∧
    (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ≤
      (2:ℝ)^(N/B+2)*(((2:ℝ)^N)^(-sourceProfile Q μ N B p (blockDepth N B i))) := by
  classical
  rw [sourceProfile,regularizedProfile_reference_grid hN (show regularizationLeaves Q μ N ⊆ dyadicPaths N from Finset.filter_subset _ _)
    (regularizationLabel Q μ N B) hB p hi]
  exact regularization_grid_mass_bounds Q hQ μ N hB hp hi hP
theorem profile_bracket_mass_bound {R C lam m₀ mₙ m₁ x₀ xₙ x₁ : ℝ}
    (hR : 1 ≤ R) (hC : 0 < C) (hCL : C ≤ R^lam)
    (hml : m₁-mₙ ≤ 2*lam) (hmu : mₙ-m₀ ≤ 2*lam)
    (hlo : R^(-m₁)/C ≤ x₁) (hhi : x₀ ≤ C*R^(-m₀))
    (hxl : x₁ ≤ xₙ) (hxu : xₙ ≤ x₀) :
    R^(-3*lam)*R^(-mₙ) ≤ xₙ ∧ xₙ ≤ R^(3*lam)*R^(-mₙ) := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  constructor
  · apply le_trans ?_ (hlo.trans hxl)
    apply (le_div_iff₀ hC).mpr
    calc
      R^(-3*lam)*R^(-mₙ)*C ≤ R^(-3*lam)*R^(-mₙ)*R^lam :=
        mul_le_mul_of_nonneg_left hCL (by positivity)
      _ = R^(-2*lam-mₙ) := by rw [← Real.rpow_add hRp,← Real.rpow_add hRp]; congr 1; ring
      _ ≤ R^(-m₁) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  · apply le_trans (hxu.trans hhi)
    calc
      C*R^(-m₀) ≤ R^lam*R^(-m₀) := mul_le_mul_of_nonneg_right hCL (by positivity)
      _ = R^(lam-m₀) := by rw [← Real.rpow_add hRp]; rfl
      _ ≤ R^(3*lam-mₙ) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
      _ = R^(3*lam)*R^(-mₙ) := Real.rpow_add hRp _ _
theorem sourceProfile_short_increment (Q : DyadicSquare) (μ : Measure Plane)
    {N B : ℕ} (hN : 0 < N) (hB : 0 < B) (p : CellPath) {lam u v : ℝ}
    (hwidth : (B:ℝ) ≤ lam*(N:ℝ)) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ N)
    (hshort : v-u ≤ B) :
    sourceProfile Q μ N B p v-sourceProfile Q μ N B p u ≤ 2*lam := by
  classical
  have hh := regularizedProfile_increment hN (show regularizationLeaves Q μ N ⊆ dyadicPaths N from Finset.filter_subset _ _)
    (regularizationLabel Q μ N B) hB p hu huv hv
  apply hh.2.trans
  apply (div_le_iff₀ (by exact_mod_cast hN : 0 < (N:ℝ))).mpr
  nlinarith
theorem sourceClass_all_depth_comparison (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam : ℝ} (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p : CellPath} (hp : p ∈ regularizationLeaves Q μ N)
    {n : ℕ} (hn : n ≤ N) {P : CellPath}
    (hP : P ∈ (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
      (regularizationLabel Q μ N B p)).image (List.take n)) :
    ((2:ℝ)^N)^(-3*lam)*((2:ℝ)^N)^(-sourceProfile Q μ N B p n) ≤
      (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ∧
    (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ≤
      ((2:ℝ)^N)^(3*lam)*((2:ℝ)^N)^(-sourceProfile Q μ N B p n) := by
  classical
  let i := (N-n)/B
  have hb := blockDepth_brackets hn hB
  change i < N/B+1 ∧ blockDepth N B (i+1) ≤ n ∧ n ≤ blockDepth N B i ∧
    blockDepth N B i-n ≤ B ∧ n-blockDepth N B (i+1) ≤ B at hb
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hP
  let ρ := sourceClass Q μ N B p
  have : IsProbabilityMeasure ρ := regularization_class_probability Q hQ μ N B hp
  have hgp := sourceClass_grid_comparison Q hQ μ hN hB hp (Nat.le_of_lt hb.1)
    (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
  have hgm := sourceClass_grid_comparison Q hQ μ hN hB hp (by omega : i+1 ≤ N/B+1)
    (Finset.mem_image.mpr ⟨q,hq,rfl⟩)
  have hmono₁ : ρ (Q.descendant (q.take (blockDepth N B i))).carrier ≤
      ρ (Q.descendant (q.take n)).carrier := by
    apply measure_mono
    have hh := Q.descendant_subset_take hQ (q.take (blockDepth N B i)) n
    simpa only [List.take_take,Nat.min_eq_left hb.2.2.1] using hh
  have hmono₀ : ρ (Q.descendant (q.take n)).carrier ≤
      ρ (Q.descendant (q.take (blockDepth N B (i+1)))).carrier := by
    apply measure_mono
    have hh := Q.descendant_subset_take hQ (q.take n) (blockDepth N B (i+1))
    simpa only [List.take_take,Nat.min_eq_left hb.2.1] using hh
  have hml := sourceProfile_short_increment Q μ hN hB p hwidth
    (Nat.cast_nonneg n) (Nat.cast_le.mpr hb.2.2.1)
    (Nat.cast_le.mpr (Nat.sub_le N (i*B))) (by
      simpa only [Nat.cast_sub hb.2.2.1] using
        (show (((blockDepth N B i-n):ℕ):ℝ) ≤ (B:ℝ) by exact_mod_cast hb.2.2.2.1))
  have hmu := sourceProfile_short_increment Q μ hN hB p hwidth
    (Nat.cast_nonneg (blockDepth N B (i+1))) (Nat.cast_le.mpr hb.2.1) (Nat.cast_le.mpr hn) (by
      simpa only [Nat.cast_sub hb.2.1] using
        (show (((n-blockDepth N B (i+1)):ℕ):ℝ) ≤ (B:ℝ) by exact_mod_cast hb.2.2.2.2))
  exact profile_bracket_mass_bound (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (by positivity) hlarge hml hmu hgp.1 hgm.2
    (ENNReal.toReal_mono (measure_ne_top ρ _) hmono₁)
    (ENNReal.toReal_mono (measure_ne_top ρ _) hmono₀)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProfileEnvelopes
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
theorem sourceClass_occupied_comparison (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam : ℝ} (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p : CellPath} (hp : p ∈ regularizationLeaves Q μ N)
    {n : ℕ} (hn : n ≤ N) {P : CellPath} (hP : P.length = n)
    (hpos : 0 < sourceClass Q μ N B p (Q.descendant P).carrier) :
    ((2:ℝ)^N)^(-3*lam)*((2:ℝ)^N)^(-sourceProfile Q μ N B p n) ≤
      (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ∧
    (sourceClass Q μ N B p (Q.descendant P).carrier).toReal ≤
      ((2:ℝ)^N)^(3*lam)*((2:ℝ)^N)^(-sourceProfile Q μ N B p n) := by
  classical
  have : IsProbabilityMeasure (sourceClass Q μ N B p) := regularization_class_probability Q hQ μ N B hp
  apply sourceClass_all_depth_comparison Q hQ μ hN hB hwidth hlarge hp hn
  apply normalizedClass_occupied_prefix Q hQ μ hn
    (show regularizationLeaves Q μ N ⊆ dyadicPaths N from Finset.filter_subset _ _)
    (regularizationLabel Q μ N B) (regularizationLabel Q μ N B p) hP
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top (sourceClass Q μ N B p) _)
theorem sourceProfile_upper (Q : DyadicSquare) (μ : Measure Plane) {N B : ℕ}
    (hN : 0 < N) (hB : 0 < B) (p : CellPath) {u : ℝ} (hu : 0 ≤ u) (huN : u ≤ N) :
    sourceProfile Q μ N B p u-u/(N:ℝ) ≤ u/(N:ℝ) := by
  classical
  have hh := regularizedProfile_increment hN
    (show regularizationLeaves Q μ N ⊆ dyadicPaths N from Finset.filter_subset _ _)
    (regularizationLabel Q μ N B) hB p (le_refl 0) hu huN
  have hupper := hh.2
  rw [regularizedProfile_zero, sub_zero, sub_zero, mul_div_assoc] at hupper
  change regularizedProfile _ _ _ _ _ _ u-u/(N:ℝ) ≤ u/(N:ℝ)
  linarith
theorem normalizedClass_real_le (Q : DyadicSquare) (μ : Measure Plane) [IsFiniteMeasure μ]
    (L : Finset CellPath) (F : CellPath → List ℕ) (T : List ℕ) {t : ℝ} (ht : 0 < t)
    (hmass : t ≤ (classMeasure Q μ L F T univ).toReal) (S : Set Plane) :
    (normalizedClass Q μ L F T S).toReal ≤ (μ S).toReal/t := by
  rw [normalizedClass_real]
  have hr : ((μ.restrict (leafUnion Q (classLeaves L F T))) S).toReal ≤ (μ S).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_apply_le _ _)
  have hm : t ≤ (μ (leafUnion Q (classLeaves L F T))).toReal := by
    simpa only [classMeasure,Measure.restrict_apply_univ] using hmass
  exact div_le_div₀ ENNReal.toReal_nonneg hr ht hm
theorem sourceProfile_frostman_lower (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam δ : ℝ} (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p : CellPath} (hp : p ∈ regularizationLeaves Q μ N)
    (hmass : ((2:ℝ)^N)^(-lam) ≤
      (classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
        (regularizationLabel Q μ N B p) Set.univ).toReal)
    (hcell : ∀ n ≤ N, ∀ P : CellPath, P.length = n →
      (μ (Q.descendant P).carrier).toReal ≤
        ((2:ℝ)^N)^lam * ((2:ℝ)^N)^(-(1+δ)*(n:ℝ)/(N:ℝ)))
    {n : ℕ} (hn : n ≤ N) :
    δ*(n:ℝ)/(N:ℝ)-5*lam ≤ sourceProfile Q μ N B p n-(n:ℝ)/(N:ℝ) := by
  classical
  let R : ℝ := (2:ℝ)^N
  have hR : 1 < R := one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hN.ne'
  have hRp : 0 < R := (zero_lt_one.trans hR)
  have hpN : p.length = N := (mem_dyadicPaths _ _).mp (Finset.mem_filter.mp hp).1
  have hPn : (p.take n).length = n := by simp [List.length_take,hpN,hn]
  have hpC : p ∈ classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B)
      (regularizationLabel Q μ N B p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hcomp := sourceClass_all_depth_comparison Q hQ μ hN hB hwidth hlarge hp hn
    (Finset.mem_image.mpr ⟨p,hpC,rfl⟩)
  have hnorm := normalizedClass_real_le Q μ (regularizationLeaves Q μ N)
    (regularizationLabel Q μ N B) (regularizationLabel Q μ N B p)
    (Real.rpow_pos_of_pos hRp (-lam)) hmass (Q.descendant (p.take n)).carrier
  have hu := hnorm.trans (div_le_div_of_nonneg_right (hcell n hn (p.take n) hPn) (by positivity))
  have hpow : R^(-3*lam-sourceProfile Q μ N B p n) ≤ R^(2*lam-(1+δ)*(n:ℝ)/(N:ℝ)) := by
    have hh := hcomp.1.trans hu
    change R^(-3*lam)*R^(-sourceProfile Q μ N B p n) ≤
      (R^lam*R^(-(1+δ)*(n:ℝ)/(N:ℝ)))/R^(-lam) at hh
    rw [← Real.rpow_add hRp,← Real.rpow_add hRp,← Real.rpow_sub hRp] at hh
    convert hh using 1
    congr 1
    ring
  have he := (Real.rpow_le_rpow_left_iff hR).mp hpow
  have heq : (1+δ)*(n:ℝ)/(N:ℝ) = (n:ℝ)/(N:ℝ)+δ*(n:ℝ)/(N:ℝ) := by ring
  rw [heq] at he
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProfilePacking
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
open scoped ENNReal
theorem sourceClass_local_count (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {lam : ℝ} (hwidth : (B:ℝ) ≤ lam*(N:ℝ))
    (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {g p : ℕ} (hgp : g ≤ p) (hpN : p ≤ N) (x : Plane) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ((occupiedCenterCells Q (sourceClass Q μ N B p₀) p x (C₀/(2:ℝ)^g)).card:ℝ) ≤
      (4*(C₀/Q.side+1)^2)*((2:ℝ)^N)^
        (sourceProfile Q μ N B p₀ p-sourceProfile Q μ N B p₀ g+6*lam) := by
  have : IsProbabilityMeasure (sourceClass Q μ N B p₀) := regularization_class_probability Q hQ μ N B hp₀
  let R : ℝ := (2:ℝ)^N
  have hRp : 0 < R := by dsimp [R]; positivity
  have hh := occupied_center_count_le Q hQ (sourceClass Q μ N B p₀) hgp x
    (C₀ := C₀/Q.side) (by positivity) (r := C₀/(2:ℝ)^g)
    (div_mul_div_cancel₀ (ne_of_gt hQ)).ge
    (lo := R^(-3*lam)*R^(-sourceProfile Q μ N B p₀ p)) (by positivity)
    (hi := R^(3*lam)*R^(-sourceProfile Q μ N B p₀ g)) (by positivity)
    (fun q hq hpos => (sourceClass_occupied_comparison Q hQ μ hN hB hwidth hlarge hp₀ hpN
      ((mem_dyadicPaths p q).mp hq) hpos).1)
    (fun q hq hpos => (sourceClass_occupied_comparison Q hQ μ hN hB hwidth hlarge hp₀ (hgp.trans hpN)
      ((mem_dyadicPaths g q).mp hq) hpos).2)
  apply hh.trans_eq
  rw [mul_div_assoc]
  congr 1
  rw [← Real.rpow_add hRp,← Real.rpow_add hRp,← Real.rpow_sub hRp]
  congr 1
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphGeometry
section
namespace OAI
namespace PlanarFalconer
public def quarterTurn (v : Plane) : Plane := WithLp.toLp 2 ![-v 1,v 0]
public def planeDot (v w : Plane) : ℝ := v 0*w 0 + v 1*w 1
public noncomputable def graphA (z : ℝ) (v : Plane) : Plane := (1/2 : ℝ) • (v-z • quarterTurn v)
public noncomputable def graphB (z : ℝ) (v : Plane) : Plane := (1/2 : ℝ) • (v+z • quarterTurn v)
public noncomputable def graphDerivative (s : ℝ) (v w : Plane) : Plane :=
  (1/2 : ℝ) • (-quarterTurn v + s • quarterTurn w)
public noncomputable def graphDirection (z : ℝ) (ξ : Plane) : Plane :=
  (Real.sqrt (1+z^2))⁻¹ • (ξ+z • quarterTurn ξ)
theorem planeDot_abs_le (v w : Plane) : |planeDot v w| ≤ ‖v‖*‖w‖ := by
  have hv := EuclideanSpace.real_norm_sq_eq v
  have hw := EuclideanSpace.real_norm_sq_eq w
  simp only [Fin.sum_univ_two] at hv hw
  have hsq : (planeDot v w)^2 ≤ ‖v‖^2*‖w‖^2 := by
    rw [hv,hw]
    unfold planeDot
    nlinarith [sq_nonneg (v 0*w 1-v 1*w 0)]
  have hp : 0 ≤ ‖v‖*‖w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [sq_abs (planeDot v w),abs_nonneg (planeDot v w)]
theorem norm_quarterTurn_add (z : ℝ) (v : Plane) :
    ‖quarterTurn v + z • v‖ = Real.sqrt (1+z^2) * ‖v‖ := by
  have hs : 0 ≤ 1+z^2 := by positivity
  have hsq := Real.sq_sqrt hs
  have hv := EuclideanSpace.real_norm_sq_eq v
  have hw := EuclideanSpace.real_norm_sq_eq (quarterTurn v + z • v)
  simp [Fin.sum_univ_two,quarterTurn] at hv hw
  have he : ‖quarterTurn v + z • v‖^2 = (Real.sqrt (1+z^2)*‖v‖)^2 := by
    calc
      _ = (-v 1+z*v 0)^2+(v 0+z*v 1)^2 := hw
      _ = _ := by rw [mul_pow,hsq,hv]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp he
theorem graph_transverse_identity (z s : ℝ) (ξ v w : Plane) :
    (1+z^2)*planeDot ξ (graphDerivative s v w) =
      planeDot (quarterTurn ξ-z • ξ) v +
        planeDot ξ (quarterTurn (graphA z v+s • graphB z w) +
          z • (graphA z v+s • graphB z w)) := by
  simp [planeDot,quarterTurn,graphDerivative,graphA,graphB]
  ring
theorem graph_direction_transverse (z : ℝ) (ξ v : Plane) :
    planeDot (quarterTurn (graphDirection z ξ)) v =
      (Real.sqrt (1+z^2))⁻¹ * planeDot (quarterTurn ξ-z • ξ) v := by
  simp [planeDot,quarterTurn,graphDirection]
  ring
theorem graph_product_strip (z s S : ℝ) (ξ v w : Plane)
    (hξ : ‖ξ‖ = 1) (hS : 0 ≤ S)
    (hchart : Real.sqrt (1+z^2) ≤ 4)
    (hedge : ‖graphA z v+s • graphB z w‖ ≤ S)
    (hderiv : |planeDot ξ (graphDerivative s v w)| ≤ S) :
    |planeDot (quarterTurn (graphDirection z ξ)) v| ≤ 5*S := by
  let t := Real.sqrt (1+z^2)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t^2 = 1+z^2 := Real.sq_sqrt (by positivity)
  let e := graphA z v+s • graphB z w
  have herr : |planeDot ξ (quarterTurn e+z • e)| ≤ t*S := by
    calc
      _ ≤ ‖ξ‖*‖quarterTurn e+z • e‖ := planeDot_abs_le _ _
      _ = t*‖e‖ := by rw [hξ,one_mul,norm_quarterTurn_add]
      _ ≤ t*S := mul_le_mul_of_nonneg_left hedge ht.le
  have hid := graph_transverse_identity z s ξ v w
  have htrans : |planeDot (quarterTurn ξ-z • ξ) v| ≤ (t^2+t)*S := by
    have he : planeDot (quarterTurn ξ-z • ξ) v =
        (1+z^2)*planeDot ξ (graphDerivative s v w) -
          planeDot ξ (quarterTurn e+z • e) := by dsimp [e]; linarith [hid]
    rw [he]
    calc
      _ ≤ |(1+z^2)*planeDot ξ (graphDerivative s v w)| +
          |planeDot ξ (quarterTurn e+z • e)| := abs_sub _ _
      _ ≤ (t^2)*S+t*S := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+z^2),← ht2]
        exact add_le_add (mul_le_mul_of_nonneg_left hderiv (sq_nonneg _)) herr
      _ = _ := by ring
  rw [graph_direction_transverse,abs_mul,abs_of_pos (inv_pos.mpr ht)]
  change t⁻¹ * |planeDot (quarterTurn ξ-z • ξ) v| ≤ 5*S
  have hmul := mul_le_mul_of_nonneg_left htrans (inv_nonneg.mpr ht.le)
  have he : t⁻¹*((t^2+t)*S) = (t+1)*S := by field_simp
  rw [he] at hmul
  exact hmul.trans (by dsimp [t] at *; nlinarith)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualAngularTests
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
public noncomputable def stripCount {ι : Type*} (S : Finset ι) (v : ι → Plane)
    (W : ℝ) (ω : Plane) : ℕ := by
  classical
  exact (S.filter fun i => |planeDot (v i) ω| ≤ W).card
theorem measurable_stripCount {ι : Type*} (S : Finset ι) (v : ι → Plane) (W : ℝ) :
    Measurable (fun ω : Plane => stripCount S v W ω) := by
  classical
  have he : (fun ω : Plane => stripCount S v W ω) =
      fun ω => ∑ i ∈ S, if |planeDot (v i) ω| ≤ W then (1:ℕ) else 0 := by
    funext ω
    simp [stripCount]
  rw [he]
  apply Finset.measurable_sum
  intro i _
  apply Measurable.ite _ measurable_const measurable_const
  apply measurableSet_le _ measurable_const
  have hc : Continuous (fun ω : Plane => |planeDot (v i) ω|) := by
    unfold planeDot
    fun_prop
  exact hc.measurable
theorem stripCount_neg {ι : Type*} (S : Finset ι) (v : ι → Plane) (W : ℝ) (ω : Plane) :
    stripCount S v W (-ω) = stripCount S v W ω := by
  classical
  have he (i : ι) : planeDot (v i) (-ω) = -planeDot (v i) ω := by simp [planeDot]; ring
  simp only [stripCount,he,abs_neg]
theorem stripCount_transfer {ι : Type*} (S : Finset ι) (v : ι → Plane)
    {W W' D d : ℝ} (hD : 0 ≤ D) (hv : ∀ i ∈ S, ‖v i‖ ≤ D)
    {ω ω' : Plane} (hd : dist ω ω' ≤ d) (hgap : W'+D*d ≤ W) :
    stripCount S v W' ω' ≤ stripCount S v W ω := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi,hstrip⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi,?_⟩
  have he : planeDot (v i) ω = planeDot (v i) ω' + planeDot (v i) (ω-ω') := by
    simp [planeDot]; ring
  have hn : ‖ω-ω'‖ ≤ d := by simpa only [dist_eq_norm] using hd
  calc
    |planeDot (v i) ω| ≤ |planeDot (v i) ω'|+|planeDot (v i) (ω-ω')| := by
      rw [he]; exact abs_add_le _ _
    _ ≤ W'+D*d := add_le_add hstrip ((planeDot_abs_le _ _).trans
      (mul_le_mul (hv i hi) hn (norm_nonneg _) hD))
    _ ≤ W := hgap
public noncomputable def parallelTestCells (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) : Finset CellPath := by
  classical
  exact (dyadicPaths p).filter fun c => 0 < ρ (Q.descendant c).carrier ∧
    (Q.descendant c).center ∈ ball (Q.descendant P).center (10/(2:ℝ)^g)
public noncomputable def projectionTestCells (Q : DyadicSquare) (ρ : Measure Plane)
    (p u : ℕ) (P : CellPath) : Finset CellPath := by
  classical
  exact (dyadicPaths u).filter fun c => 0 < ρ (Q.descendant c).carrier ∧ c.take p = P
public noncomputable def parallelTestCount (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) (W : ℝ) (ω : Plane) : ℕ :=
  stripCount (parallelTestCells Q ρ g p P)
    (fun c => (Q.descendant c).center-(Q.descendant P).center) W (quarterTurn ω)
public noncomputable def projectionTestCount (Q : DyadicSquare) (ρ : Measure Plane)
    (p u : ℕ) (P : CellPath) (W : ℝ) (ω : Plane) : ℕ :=
  let S := projectionTestCells Q ρ p u P
  stripCount (S.product S) (fun cc => (Q.descendant cc.1).center-(Q.descendant cc.2).center) W ω
public noncomputable def parallelGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) (W threshold : ℝ) : Set UnitCircle :=
  {ω | (parallelTestCount Q ρ g p P W (ω:Plane):ℝ) ≤ threshold}
public noncomputable def projectionGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (p u : ℕ) (P : CellPath) (W threshold : ℝ) : Set UnitCircle :=
  {ω | (projectionTestCount Q ρ p u P W (ω:Plane):ℝ) ≤ threshold}
theorem continuous_quarterTurn : Continuous quarterTurn := by
  unfold quarterTurn
  fun_prop
theorem norm_quarterTurn (v : Plane) : ‖quarterTurn v‖ = ‖v‖ := by
  simpa using norm_quarterTurn_add 0 v
theorem quarterTurn_sub (v w : Plane) : quarterTurn (v-w) = quarterTurn v-quarterTurn w := by
  ext i
  fin_cases i <;> simp [quarterTurn]
  ring
theorem measurable_parallelGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) (W threshold : ℝ) : MeasurableSet (parallelGoodSet Q ρ g p P W threshold) := by
  apply measurableSet_le _ measurable_const
  apply (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
  exact (measurable_stripCount _ _ W).comp
    (continuous_quarterTurn.measurable.comp continuous_subtype_val.measurable)
theorem measurable_projectionGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (p u : ℕ) (P : CellPath) (W threshold : ℝ) : MeasurableSet (projectionGoodSet Q ρ p u P W threshold) := by
  apply measurableSet_le _ measurable_const
  apply (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
  exact (measurable_stripCount _ _ W).comp continuous_subtype_val.measurable
theorem parallelTestCount_neg (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) (W : ℝ) (ω : Plane) :
    parallelTestCount Q ρ g p P W (-ω) = parallelTestCount Q ρ g p P W ω := by
  have he : quarterTurn (-ω) = -quarterTurn ω := by ext i; fin_cases i <;> simp [quarterTurn]
  unfold parallelTestCount
  rw [he,stripCount_neg]
theorem projectionTestCount_neg (Q : DyadicSquare) (ρ : Measure Plane)
    (p u : ℕ) (P : CellPath) (W : ℝ) (ω : Plane) :
    projectionTestCount Q ρ p u P W (-ω) = projectionTestCount Q ρ p u P W ω :=
  stripCount_neg _ _ _ _
theorem parallelTestCount_transfer (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) {W W' d : ℝ} {ω ω' : Plane}
    (hd : dist ω ω' ≤ d) (hgap : W'+(10/(2:ℝ)^g)*d ≤ W) :
    parallelTestCount Q ρ g p P W' ω' ≤ parallelTestCount Q ρ g p P W ω := by
  classical
  apply stripCount_transfer _ _ (by positivity : 0 ≤ 10/(2:ℝ)^g) _ _ hgap
  · intro c hc
    have hh : ‖(Q.descendant c).center-(Q.descendant P).center‖ < 10/(2:ℝ)^g := by
      simpa only [mem_ball,dist_eq_norm] using (Finset.mem_filter.mp hc).2.2
    exact hh.le
  · simpa only [dist_eq_norm,← quarterTurn_sub,norm_quarterTurn] using hd
theorem projectionTestCount_transfer (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (p u : ℕ) {P : CellPath} (hP : P.length = p) {W W' d : ℝ} {ω ω' : Plane}
    (hd : dist ω ω' ≤ d) (hgap : W'+(2*Q.side/(2:ℝ)^p)*d ≤ W) :
    projectionTestCount Q ρ p u P W' ω' ≤ projectionTestCount Q ρ p u P W ω := by
  classical
  apply stripCount_transfer _ _ (by positivity : 0 ≤ 2*Q.side/(2:ℝ)^p) _ hd hgap
  intro cc hcc
  have hmem {c : CellPath} (hc : c ∈ projectionTestCells Q ρ p u P) :
      (Q.descendant c).center ∈ (Q.descendant P).carrier := by
    rw [← (Finset.mem_filter.mp hc).2.2]
    exact Q.descendant_subset_take hQ c p ((Q.descendant c).center_mem (Q.descendant_side_pos hQ c))
  have hh := (Q.descendant P).dist_le (Q.descendant_side_pos hQ P).le
    (hmem (Finset.mem_product.mp hcc).1) (hmem (Finset.mem_product.mp hcc).2)
  simpa only [dist_eq_norm,Q.descendant_side,hP,mul_div_assoc] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularStripIntervals
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem cos_strip_near_zero {x c t : ℝ} (hc : Real.cos c = 0)
    (hs : |Real.sin c| = 1) (hnear : |x-c| ≤ Real.pi/2)
    (ht : |Real.cos x| ≤ t) : |x-c| ≤ Real.pi/2*t := by
  have hh := Real.mul_abs_le_abs_sin hnear
  have he : |Real.sin (x-c)| = |Real.cos x| := by
    rw [Real.sin_sub,hc,mul_zero,zero_sub,abs_neg,abs_mul,hs,mul_one]
  rw [he] at hh
  have hp := Real.pi_pos
  have hi : (2/Real.pi:ℝ)*Real.pi = 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right (hh.trans ht) hp.le]
theorem cos_strip_four_intervals {x t : ℝ} (hx : -Real.pi ≤ x ∧ x ≤ 3*Real.pi)
    (ht : |Real.cos x| ≤ t) :
    |x-(-Real.pi/2)| ≤ Real.pi/2*t ∨
    |x-(Real.pi/2)| ≤ Real.pi/2*t ∨
    |x-(Real.pi/2+Real.pi)| ≤ Real.pi/2*t ∨
    |x-(Real.pi/2+2*Real.pi)| ≤ Real.pi/2*t := by
  have hp := Real.pi_pos
  by_cases h0 : x ≤ 0
  · left
    apply cos_strip_near_zero _ _ _ ht
    · simp [neg_div,Real.cos_neg]
    · simp [neg_div,Real.sin_neg]
    · rw [abs_le]; constructor <;> linarith
  by_cases h1 : x ≤ Real.pi
  · right; left
    apply cos_strip_near_zero (by simp) (by simp) _ ht
    rw [abs_le]; constructor <;> linarith
  by_cases h2 : x ≤ 2*Real.pi
  · right; right; left
    apply cos_strip_near_zero (by simp) (by simp) _ ht
    rw [abs_le]; constructor <;> linarith
  · right; right; right
    apply cos_strip_near_zero (by simp) (by simp) _ ht
    rw [abs_le]; constructor <;> linarith
theorem volume_cos_strip {a t : ℝ} (ha : -Real.pi ≤ a ∧ a ≤ Real.pi) (ht : 0 ≤ t) :
    volume {θ : ℝ | θ ∈ Ioc 0 (2*Real.pi) ∧ |Real.cos (θ-a)| ≤ t} ≤
      ENNReal.ofReal (4*Real.pi*t) := by
  let r := Real.pi/2*t
  let c0 := a-Real.pi/2
  let c1 := a+Real.pi/2
  let c2 := a+(Real.pi/2+Real.pi)
  let c3 := a+(Real.pi/2+2*Real.pi)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hsub : {θ : ℝ | θ ∈ Ioc 0 (2*Real.pi) ∧ |Real.cos (θ-a)| ≤ t} ⊆
      Icc (c0-r) (c0+r) ∪ Icc (c1-r) (c1+r) ∪
      Icc (c2-r) (c2+r) ∪ Icc (c3-r) (c3+r) := by
    intro θ hθ
    have hx : -Real.pi ≤ θ-a ∧ θ-a ≤ 3*Real.pi := by
      obtain ⟨⟨h0,h1⟩,hs⟩ := hθ
      constructor <;> linarith [Real.pi_pos]
    rcases cos_strip_four_intervals hx hθ.2 with h|h|h|h
    · left; left; left
      rw [abs_le] at h
      dsimp [c0,r]; constructor <;> linarith
    · left; left; right
      rw [abs_le] at h
      dsimp [c1,r]; constructor <;> linarith
    · left; right
      rw [abs_le] at h
      dsimp [c2,r]; constructor <;> linarith
    · right
      rw [abs_le] at h
      dsimp [c3,r]; constructor <;> linarith
  calc
    _ ≤ volume (Icc (c0-r) (c0+r) ∪ Icc (c1-r) (c1+r) ∪
        Icc (c2-r) (c2+r) ∪ Icc (c3-r) (c3+r)) := measure_mono hsub
    _ ≤ ((volume (Icc (c0-r) (c0+r))+volume (Icc (c1-r) (c1+r)))+
        volume (Icc (c2-r) (c2+r)))+volume (Icc (c3-r) (c3+r)) := by
      apply (measure_union_le _ _).trans
      gcongr
      apply (measure_union_le _ _).trans
      gcongr
      exact measure_union_le _ _
    _ = ENNReal.ofReal (4*Real.pi*t) := by
      simp only [Real.volume_Icc]
      have he (c : ℝ) : c+r-(c-r) = 2*r := by ring
      simp only [he]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [r]
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularStripMeasure
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem planeDot_sourceDirection_complex (z : ℂ) (θ : ℝ) :
    planeDot (Complex.orthonormalBasisOneI.repr z) (sourceDirection θ) =
      ‖z‖*Real.cos (θ-Complex.arg z) := by
  simp only [planeDot,sourceDirection,Complex.orthonormalBasisOneI_repr_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.add_im,Complex.mul_im,mul_zero,
    sub_zero,add_zero,zero_add,mul_one]
  rw [Real.cos_sub]
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  rw [← hc,← hs]
  ring
theorem measurableSet_directionStrip (z : Plane) (W : ℝ) :
    MeasurableSet {ω : UnitCircle | |planeDot z (ω:Plane)| ≤ W} := by
  apply measurableSet_le _ measurable_const
  have hc : Continuous (fun ω : UnitCircle => |planeDot z (ω:Plane)|) := by
    unfold planeDot
    (have := @OAI.PlanarFalconer.continuous_sourceDirection; fun_prop)
  exact hc.measurable
theorem sourceArcLength_strip_linear (z : Plane) (hz : z ≠ 0) {W : ℝ} (hW : 0 ≤ W) :
    sourceArcLength {ω : UnitCircle | |planeDot z (ω:Plane)| ≤ W} ≤
      ENNReal.ofReal (4*Real.pi*(W/‖z‖)) := by
  let c := Complex.orthonormalBasisOneI.repr.symm z
  have hc : Complex.orthonormalBasisOneI.repr c = z := by exact Complex.orthonormalBasisOneI.repr.apply_symm_apply z
  have hn : ‖c‖ = ‖z‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map z
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have he (θ : ℝ) : |planeDot z (sourceDirection θ)| ≤ W ↔
      |Real.cos (θ-Complex.arg c)| ≤ W/‖z‖ := by
    rw [← hc,planeDot_sourceDirection_complex,abs_mul,abs_of_nonneg (norm_nonneg c),hn,hc]
    simpa only [mul_comm] using (le_div_iff₀ (a := |Real.cos (θ-Complex.arg c)|) (b := W) hp).symm
  rw [sourceArcLength,Measure.map_apply continuous_sourceUnitDirection.measurable
    (measurableSet_directionStrip z W),Measure.restrict_apply
    ((measurableSet_directionStrip z W).preimage continuous_sourceUnitDirection.measurable)]
  have hset : sourceUnitDirection ⁻¹' {ω : UnitCircle | |planeDot z (ω:Plane)| ≤ W} ∩
      Ioc 0 (2*Real.pi) =
      {θ : ℝ | θ ∈ Ioc 0 (2*Real.pi) ∧ |Real.cos (θ-Complex.arg c)| ≤ W/‖z‖} := by
    ext θ
    simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq,sourceUnitDirection,he]
    exact and_comm
  rw [hset]
  exact volume_cos_strip ⟨(Complex.neg_pi_lt_arg c).le,Complex.arg_le_pi c⟩
    (div_nonneg hW hp.le)
theorem sourceArcLength_univ : sourceArcLength univ = ENNReal.ofReal (2*Real.pi) := by
  rw [sourceArcLength,Measure.map_apply continuous_sourceUnitDirection.measurable MeasurableSet.univ]
  simp
theorem sourceArcLength_strip (z : Plane) (hz : z ≠ 0) {W : ℝ} (hW : 0 ≤ W) :
    sourceArcLength {ω : UnitCircle | |planeDot z (ω:Plane)| ≤ W} ≤
      ENNReal.ofReal (4*Real.pi*min 1 (W/‖z‖)) := by
  by_cases h : W/‖z‖ ≤ 1
  · rw [min_eq_right h]
    exact sourceArcLength_strip_linear z hz hW
  · rw [min_eq_left (le_of_not_ge h)]
    calc
      _ ≤ sourceArcLength univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal (2*Real.pi) := sourceArcLength_univ
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularCountMean
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def stripHitBound (W : ℝ) (z : Plane) : ℝ≥0∞ :=
  if z=0 then ENNReal.ofReal (2*Real.pi)
  else ENNReal.ofReal (4*Real.pi*min 1 (W/‖z‖))
theorem sourceArcLength_strip_le_bound (z : Plane) {W : ℝ} (hW : 0 ≤ W) :
    sourceArcLength {ω : UnitCircle | |planeDot z (ω:Plane)| ≤ W} ≤ stripHitBound W z := by
  by_cases hz : z=0
  · simp only [stripHitBound,if_pos hz]
    exact (measure_mono (subset_univ _)).trans_eq sourceArcLength_univ
  · simpa only [stripHitBound,if_neg hz] using sourceArcLength_strip z hz hW
theorem stripCount_lintegral {ι : Type*} (S : Finset ι) (v : ι → Plane) (W : ℝ) :
    (∫⁻ ω : UnitCircle, (stripCount S v W (ω:Plane):ℝ≥0∞) ∂sourceArcLength) =
      ∑ i ∈ S, sourceArcLength {ω : UnitCircle | |planeDot (v i) (ω:Plane)| ≤ W} := by
  classical
  let f : ι → UnitCircle → ℝ≥0∞ := fun i =>
    {ω : UnitCircle | |planeDot (v i) (ω:Plane)| ≤ W}.indicator (fun _ => 1)
  have he (ω : UnitCircle) : (stripCount S v W (ω:Plane):ℝ≥0∞) = ∑ i ∈ S, f i ω := by
    rw [stripCount,Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : |planeDot (v i) (ω:Plane)| ≤ W <;> simp [hi,f]
  simp_rw [he]
  rw [lintegral_finsetSum S (fun i _ => measurable_const.indicator (measurableSet_directionStrip (v i) W))]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_indicator (measurableSet_directionStrip (v i) W)]
  simp
theorem stripCount_mean_bound {ι : Type*} (S : Finset ι) (v : ι → Plane) {W : ℝ} (hW : 0 ≤ W) :
    (∫⁻ ω : UnitCircle, (stripCount S v W (ω:Plane):ℝ≥0∞) ∂sourceArcLength) ≤
      ∑ i ∈ S, stripHitBound W (v i) := by
  rw [stripCount_lintegral]
  exact Finset.sum_le_sum (fun i _ => sourceArcLength_strip_le_bound (v i) hW)
theorem stripCount_exceptional_bound {ι : Type*} (S : Finset ι) (v : ι → Plane)
    {W T : ℝ} (hW : 0 ≤ W) (hT : 0 < T) :
    sourceArcLength {ω : UnitCircle | T < (stripCount S v W (ω:Plane):ℝ)} ≤
      (∑ i ∈ S, stripHitBound W (v i))/ENNReal.ofReal T := by
  have hm : Measurable (fun ω : UnitCircle => (stripCount S v W (ω:Plane):ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp
      ((measurable_stripCount S v W).comp continuous_subtype_val.measurable)
  have hsub : {ω : UnitCircle | T < (stripCount S v W (ω:Plane):ℝ)} ⊆
      {ω : UnitCircle | ENNReal.ofReal T ≤ (stripCount S v W (ω:Plane):ℝ≥0∞)} := by
    intro ω hω
    simpa using ENNReal.ofReal_le_ofReal hω.le
  apply (measure_mono hsub).trans
  apply (meas_ge_le_lintegral_div hm.aemeasurable
    (by positivity : ENNReal.ofReal T ≠ 0) ENNReal.ofReal_ne_top).trans
  gcongr
  exact stripCount_mean_bound S v hW
theorem planeDot_quarterTurn (z ω : Plane) :
    planeDot z (quarterTurn ω) = -planeDot (quarterTurn z) ω := by
  simp [planeDot,quarterTurn]
theorem parallelTestCount_as_strip (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) (W : ℝ) (ω : Plane) :
    parallelTestCount Q ρ g p P W ω =
      stripCount (parallelTestCells Q ρ g p P)
        (fun c => quarterTurn ((Q.descendant c).center-(Q.descendant P).center)) W ω := by
  classical
  simp only [parallelTestCount,stripCount,planeDot_quarterTurn,abs_neg]
theorem parallelGoodSet_compl_bound (Q : DyadicSquare) (ρ : Measure Plane)
    (g p : ℕ) (P : CellPath) {W T : ℝ} (hW : 0 ≤ W) (hT : 0 < T) :
    sourceArcLength (parallelGoodSet Q ρ g p P W T)ᶜ ≤
      (∑ c ∈ parallelTestCells Q ρ g p P,
        stripHitBound W (quarterTurn ((Q.descendant c).center-(Q.descendant P).center)))/
          ENNReal.ofReal T := by
  have he : (parallelGoodSet Q ρ g p P W T)ᶜ =
      {ω : UnitCircle | T < (stripCount (parallelTestCells Q ρ g p P)
        (fun c => quarterTurn ((Q.descendant c).center-(Q.descendant P).center)) W (ω:Plane):ℝ)} := by
    ext ω
    simp [parallelGoodSet,parallelTestCount_as_strip]
  rw [he]
  exact stripCount_exceptional_bound _ _ hW hT
theorem projectionGoodSet_compl_bound (Q : DyadicSquare) (ρ : Measure Plane)
    (p u : ℕ) (P : CellPath) {W T : ℝ} (hW : 0 ≤ W) (hT : 0 < T) :
    sourceArcLength (projectionGoodSet Q ρ p u P W T)ᶜ ≤
      (∑ cc ∈ (projectionTestCells Q ρ p u P).product (projectionTestCells Q ρ p u P),
        stripHitBound W ((Q.descendant cc.1).center-(Q.descendant cc.2).center))/
          ENNReal.ofReal T := by
  have he : (projectionGoodSet Q ρ p u P W T)ᶜ =
      {ω : UnitCircle | T < (stripCount
        ((projectionTestCells Q ρ p u P).product (projectionTestCells Q ρ p u P))
        (fun cc => (Q.descendant cc.1).center-(Q.descendant cc.2).center) W (ω:Plane):ℝ)} := by
    ext ω
    simp [projectionGoodSet,projectionTestCount]
  rw [he]
  exact stripCount_exceptional_bound _ _ hW hT
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.DyadicCenterSeparation
section
namespace OAI
namespace PlanarFalconer
open Set Metric
theorem DyadicSquare.center_separation (P Q : DyadicSquare)
    (hs : P.side = Q.side) (hd : Disjoint P.carrier Q.carrier) :
    P.side ≤ dist P.center Q.center := by
  by_contra h
  have hh : dist P.center Q.center < P.side := lt_of_not_ge h
  have h0 := abs_lt.mp ((plane_coordinate_dist_le P.center Q.center 0).trans_lt hh)
  have h1 := abs_lt.mp ((plane_coordinate_dist_le P.center Q.center 1).trans_lt hh)
  simp only [DyadicSquare.center,WithLp.ofLp_toLp,Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  let z : Plane := WithLp.toLp 2 ![(P.x+Q.x+P.side)/2,(P.y+Q.y+P.side)/2]
  have hP : z ∈ P.carrier := by
    simp only [DyadicSquare.carrier,mem_ofPred_eq,z,Matrix.cons_val_zero,
      Matrix.cons_val_one]
    constructor
    · linarith
    · exact ⟨by linarith,by linarith,by linarith⟩
  have hQ : z ∈ Q.carrier := by
    simp only [DyadicSquare.carrier,mem_ofPred_eq,z,Matrix.cons_val_zero,
      Matrix.cons_val_one]
    constructor
    · linarith
    · exact ⟨by linarith,by linarith,by linarith⟩
  exact Set.disjoint_left.mp hd hP hQ
theorem dyadic_centers_separated (Q : DyadicSquare) (hQ : 0 < Q.side)
    {n : ℕ} {p q : List (Bool × Bool)} (hp : p.length = n) (hq : q.length = n) (hne : p ≠ q) :
    Q.side/(2:ℝ)^n ≤ dist (Q.descendant p).center (Q.descendant q).center := by
  have hs : (Q.descendant p).side = (Q.descendant q).side := by
    rw [Q.descendant_side,Q.descendant_side,hp,hq]
  have hh := (Q.descendant p).center_separation (Q.descendant q) hs
    (Q.descendants_disjoint hQ (hp.trans hq.symm) hne)
  simpa only [Q.descendant_side,hp] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.DyadicInverseDistance
section
namespace OAI
namespace PlanarFalconer
theorem inverse_distance_dyadic {d : ℝ} (hd : 0 < d) (g k : ℕ)
    (hmin : 1/(2:ℝ)^(g+k) ≤ d) :
    1/d ≤ (2:ℝ)^g + ∑ j ∈ Finset.range k,
      if d < 1/(2:ℝ)^(g+j) then (2:ℝ)^(g+j+1) else 0 := by
  induction k with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,add_zero] at *
    apply (div_le_iff₀ hd).mpr
    have hh := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^g)).mp hmin
    nlinarith
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases hcoarse : 1/(2:ℝ)^(g+k) ≤ d
    · have hh := ih hcoarse
      have hnon : 0 ≤ (if d < 1/(2:ℝ)^(g+k) then (2:ℝ)^(g+k+1) else 0) := by
        split_ifs <;> positivity
      linarith
    · rw [if_pos (lt_of_not_ge hcoarse)]
      have hfine : 1/d ≤ (2:ℝ)^(g+k+1) := by
        apply (div_le_iff₀ hd).mpr
        have hh := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(g+(k+1)))).mp hmin
        simpa only [Nat.add_assoc,mul_comm] using hh
      have hsum : 0 ≤ ∑ j ∈ Finset.range k,
          if d < 1/(2:ℝ)^(g+j) then (2:ℝ)^(g+j+1) else 0 := by
        apply Finset.sum_nonneg
        intro j _
        split_ifs <;> positivity
      have hg : 0 < (2:ℝ)^g := by positivity
      linarith
theorem sum_inverse_distance_dyadic {ι : Type*} (S : Finset ι) (d : ι → ℝ)
    (g k : ℕ) (hd : ∀ i ∈ S, 0 < d i) (hmin : ∀ i ∈ S, 1/(2:ℝ)^(g+k) ≤ d i) :
    ∑ i ∈ S, 1/d i ≤ (S.card:ℝ)*(2:ℝ)^g +
      ∑ j ∈ Finset.range k, ((S.filter fun i => d i < 1/(2:ℝ)^(g+j)).card:ℝ)*(2:ℝ)^(g+j+1) := by
  classical
  calc
    _ ≤ ∑ i ∈ S, ((2:ℝ)^g + ∑ j ∈ Finset.range k,
        if d i < 1/(2:ℝ)^(g+j) then (2:ℝ)^(g+j+1) else 0) :=
      Finset.sum_le_sum (fun i hi => inverse_distance_dyadic (hd i hi) g k (hmin i hi))
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_comm]
      simp only [Finset.sum_const,nsmul_eq_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      simp
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularDyadicSum
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
theorem parallel_inverse_distance_sum (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) {g p : ℕ} (hgp : g ≤ p) {P : CellPath} (hP : P.length = p) :
    ∑ c ∈ (parallelTestCells Q ρ g p P).erase P,
        1/dist (Q.descendant c).center (Q.descendant P).center ≤
      ((parallelTestCells Q ρ g p P).card:ℝ)*(2:ℝ)^g +
        ∑ j ∈ Finset.range (p-g),
          ((occupiedCenterCells Q ρ p (Q.descendant P).center (1/(2:ℝ)^(g+j))).card:ℝ)*
            (2:ℝ)^(g+j+1) := by
  classical
  let S := (parallelTestCells Q ρ g p P).erase P
  let d := fun c => dist (Q.descendant c).center (Q.descendant P).center
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  have hsep (c : CellPath) (hc : c ∈ S) : 1/(2:ℝ)^p ≤ d c := by
    have hc' := Finset.mem_of_mem_erase hc
    have hl := (mem_dyadicPaths p c).mp (Finset.mem_filter.mp hc').1
    simpa only [hQ] using dyadic_centers_separated Q hside hl hP (Finset.ne_of_mem_erase hc)
  have hd (c : CellPath) (hc : c ∈ S) : 0 < d c :=
    lt_of_lt_of_le (by positivity : 0 < 1/(2:ℝ)^p) (hsep c hc)
  have hh := sum_inverse_distance_dyadic S d g (p-g) hd (fun c hc => by
    simpa only [Nat.add_sub_of_le hgp] using hsep c hc)
  apply hh.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_le_card (Finset.erase_subset P (parallelTestCells Q ρ g p P))
  · apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro c hc
    obtain ⟨hc,hdc⟩ := Finset.mem_filter.mp hc
    have hc' := Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)
    exact Finset.mem_filter.mpr ⟨hc'.1,hc'.2.1,hdc⟩
theorem parallel_inverse_distance_profile (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam : ℝ)
    (hpack : ∀ g p : ℕ, g ≤ p → p ≤ N → ∀ x : Plane, ∀ C₀ : ℝ, 0 ≤ C₀ →
      ((occupiedCenterCells Q ρ p x (C₀/(2:ℝ)^g)).card:ℝ) ≤
        (4*(C₀+1)^2)*((2:ℝ)^N)^(m p-m g+6*lam))
    {g p : ℕ} (hgp : g ≤ p) (hpN : p ≤ N) {P : CellPath} (hP : P.length = p) :
    ∑ c ∈ (parallelTestCells Q ρ g p P).erase P,
        1/dist (Q.descendant c).center (Q.descendant P).center ≤
      484*(((2:ℝ)^N)^(m p-m g+6*lam)*(2:ℝ)^g +
        ∑ j ∈ Finset.range (p-g),
          ((2:ℝ)^N)^(m p-m (g+j)+6*lam)*(2:ℝ)^(g+j+1)) := by
  classical
  apply (parallel_inverse_distance_sum Q hQ ρ hgp hP).trans
  rw [mul_add,Finset.mul_sum]
  apply add_le_add
  · have hh := hpack g p hgp hpN (Q.descendant P).center 10 (by norm_num)
    change ((parallelTestCells Q ρ g p P).card:ℝ) ≤ _ at hh
    norm_num at hh
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (2:ℝ)^g)
  · apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hh := hpack (g+j) p (by omega) hpN (Q.descendant P).center 1 (by norm_num)
    norm_num at hh
    have hpos : 0 ≤ ((2:ℝ)^N)^(m p-m (g+j)+6*lam) := by positivity
    have hh' : ((occupiedCenterCells Q ρ p (Q.descendant P).center (1/(2:ℝ)^(g+j))).card:ℝ) ≤
        484*((2:ℝ)^N)^(m p-m (g+j)+6*lam) := by
      simp only [one_div]
      linarith
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ (2:ℝ)^(g+j+1))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ClassPruning
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set
open scoped ENNReal
public noncomputable def retainedClassLabels (Q : DyadicSquare) (μ : Measure Plane)
    (N B : ℕ) (t : ℝ≥0∞) : Finset (List ℕ) := by
  classical
  let L := regularizationLeaves Q μ N
  let F := regularizationLabel Q μ N B
  exact (L.image F).filter fun T => t ≤ classMeasure Q μ L F T univ
public noncomputable def retainedClassUnion (Q : DyadicSquare) (μ : Measure Plane)
    (N B : ℕ) (t : ℝ≥0∞) : Set Plane :=
  ⋃ T ∈ retainedClassLabels Q μ N B t,
    leafUnion Q (classLeaves (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T)
theorem retainedClassLabels_count (Q : DyadicSquare) (μ : Measure Plane)
    (N B : ℕ) (t : ℝ≥0∞) : (retainedClassLabels Q μ N B t).card ≤
      (2*N+1)^(N/B+1)*(4*N+1) := by
  exact (Finset.card_filter_le _ _).trans (regularization_label_count Q μ N B)
theorem retainedClass_mass_lower (Q : DyadicSquare) (μ : Measure Plane)
    {N B : ℕ} {t : ℝ≥0∞} {T : List ℕ} (hT : T ∈ retainedClassLabels Q μ N B t) :
    t ≤ classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T univ :=
  (Finset.mem_filter.mp hT).2
theorem retainedClassUnion_mass (Q : DyadicSquare) (hQ : 0 < Q.side) (μ : Measure Plane)
    (N B : ℕ) (t : ℝ≥0∞) : μ (retainedClassUnion Q μ N B t) =
      ∑ T ∈ retainedClassLabels Q μ N B t,
        classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T univ := by
  classical
  simp only [classMeasure,Measure.restrict_apply_univ]
  apply measure_biUnion_finset
  · intro T _ U _ hne
    apply leafUnion_disjoint Q hQ (N := N)
    · exact fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact classLeaves_disjoint _ _ hne
  · intro T _; exact leafUnion_measurable Q _
theorem retainedClass_mass_sum_le_one (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (N B : ℕ) (t : ℝ≥0∞) :
    (∑ T ∈ retainedClassLabels Q μ N B t,
      classMeasure Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T univ) ≤ 1 := by
  rw [← retainedClassUnion_mass Q hQ μ N B t]
  exact prob_le_one
theorem retainedClass_discard_mass (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) (hcarry : μ Q.carrierᶜ = 0) (N B : ℕ) (t : ℝ≥0∞) :
    μ (retainedClassUnion Q μ N B t)ᶜ ≤
      (4:ℝ≥0∞)^N * ((2:ℝ≥0∞)^(4*N))⁻¹ +
      (((2*N+1)^(N/B+1)*(4*N+1):ℕ):ℝ≥0∞)*t := by
  classical
  let L := regularizationLeaves Q μ N
  let F := regularizationLabel Q μ N B
  let D := (L.image F).filter fun T => classMeasure Q μ L F T univ < t
  let bad := ⋃ T ∈ D, leafUnion Q (classLeaves L F T)
  have hcover : (retainedClassUnion Q μ N B t)ᶜ ⊆
      (leafUnion Q (dyadicPaths N \ L) ∪ bad) ∪ Q.carrierᶜ := by
    intro z hz
    by_cases hQz : z ∈ Q.carrier
    · obtain ⟨p,hp,hzp⟩ := Q.mem_descendant_at_depth N hQz
      by_cases hpL : p ∈ L
      · have hbad : classMeasure Q μ L F (F p) univ < t := by
          by_contra h
          apply hz
          exact mem_iUnion₂.mpr ⟨F p, Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨p,hpL,rfl⟩,not_lt.mp h⟩,
            mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hpL,rfl⟩,hzp⟩⟩
        exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨F p, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨p,hpL,rfl⟩,hbad⟩,
          mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hpL,rfl⟩,hzp⟩⟩))
      · exact Or.inl (Or.inl (mem_iUnion₂.mpr ⟨p,Finset.mem_sdiff.mpr ⟨hp,hpL⟩,hzp⟩))
    · exact Or.inr hQz
  calc
    _ ≤ μ ((leafUnion Q (dyadicPaths N \ L) ∪ bad) ∪ Q.carrierᶜ) := measure_mono hcover
    _ ≤ μ (leafUnion Q (dyadicPaths N \ L) ∪ bad) + μ Q.carrierᶜ := measure_union_le _ _
    _ = μ (leafUnion Q (dyadicPaths N \ L) ∪ bad) := by rw [hcarry,add_zero]
    _ ≤ μ (leafUnion Q (dyadicPaths N \ L)) + μ bad := measure_union_le _ _
    _ ≤ (4:ℝ≥0∞)^N * ((2:ℝ≥0∞)^(4*N))⁻¹ + ((L.image F).card:ℝ≥0∞)*t :=
      add_le_add (discarded_leaves_mass Q hQ μ N _) (discarded_classes_mass Q μ L F t)
    _ ≤ _ := by
      apply add_le_add_right
      apply mul_le_mul_left
      exact_mod_cast regularization_label_count Q μ N B
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Frostman.FrostmanProfileCells
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Set Metric
open scoped ENNReal
theorem dyadic_rpow_scale {N : ℕ} (hN : 0 < N) (n : ℕ) (s : ℝ) :
    ((2:ℝ)^N)^(-s*(n:ℝ)/(N:ℝ)) = (((2:ℝ)^n)^s)⁻¹ := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (N:ℝ)*(-s*(n:ℝ)/(N:ℝ)) = -((n:ℝ)*s) := by field_simp
  rw [he,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
theorem dyadic_cell_frostman_profile_bound (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsFiniteMeasure μ] {s C : ℝ} (hC : 0 ≤ C)
    (hball : ∀ x : Plane, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^s))
    {N : ℕ} (hN : 0 < N) (p : CellPath) :
    (μ (Q.descendant p).carrier).toReal ≤
      (C*(3*Q.side)^s)*((2:ℝ)^N)^(-s*(p.length:ℝ)/(N:ℝ)) := by
  have hb := dyadic_cell_frostman_bound Q hQ μ hball p
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have hP : 0 < (Q.descendant p).side := Q.descendant_side_pos hQ p
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ C*(3*(Q.descendant p).side)^s)] at hh
  apply hh.trans_eq
  rw [Q.descendant_side,dyadic_rpow_scale hN]
  rw [show 3*(Q.side/(2:ℝ)^p.length) = (3*Q.side)/(2:ℝ)^p.length by ring,
    Real.div_rpow (by positivity) (by positivity)]
  ring
theorem fixed_constant_absorbed {lam : ℝ} (hlam : 0 < lam) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, C ≤ ((2:ℝ)^N)^lam := by
  have hb : 1 < (2:ℝ)^lam := Real.one_lt_rpow (by norm_num) hlam
  obtain ⟨N₀,hN₀⟩ := pow_unbounded_of_one_lt C hb
  refine ⟨N₀,fun N hN => ?_⟩
  have hh := hN₀.le.trans (pow_le_pow_right₀ hb.le hN)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm,
    Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at hh
  exact hh
theorem retained_label_real_mass_lower (Q : DyadicSquare) (μ : Measure Plane)
    [IsFiniteMeasure μ] {N B : ℕ} {p : CellPath} {lam : ℝ}
    (hp : regularizationLabel Q μ N B p ∈ retainedClassLabels Q μ N B
      (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))) :
    ((2:ℝ)^N)^(-lam) ≤ (classMeasure Q μ (regularizationLeaves Q μ N)
      (regularizationLabel Q μ N B) (regularizationLabel Q μ N B p) univ).toReal := by
  have hm := retainedClass_mass_lower Q μ hp
  simp only [classMeasure,Measure.restrict_apply_univ] at hm ⊢
  have hh := ENNReal.toReal_mono (measure_ne_top μ _) hm
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2:ℝ)^N)^(-lam))] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.Potential
section
namespace OAI
namespace PlanarFalconer
open Finset
public noncomputable def finiteMin {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  if h : s.Nonempty then s.inf' h f else 0
theorem finiteMin_le {ι : Type*} {s : Finset ι} (f : ι → ℝ)
    {i : ι} (hi : i ∈ s) : finiteMin s f ≤ f i := by
  rw [finiteMin, dif_pos ⟨i, hi⟩]
  exact Finset.inf'_le f hi
theorem le_finiteMin {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) {c : ℝ} (h : ∀ i ∈ s, c ≤ f i) : c ≤ finiteMin s f := by
  rw [finiteMin, dif_pos hs]
  exact Finset.le_inf' hs f h
public def depthPairs (a t Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc a t) ×ˢ (Finset.Icc a t)).filter fun z => z.1 < z.2 ∧ Q ≤ z.2 - z.1
@[simp] theorem mem_depthPairs {a t Q i j : ℕ} :
    (i,j) ∈ depthPairs a t Q ↔ a ≤ i ∧ i < j ∧ j ≤ t ∧ i + Q ≤ j := by
  simp only [depthPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega
theorem depthPairs_nonempty {a t Q : ℕ} (hQ : 0 < Q) (hw : a + Q ≤ t) :
    (depthPairs a t Q).Nonempty := by
  refine ⟨(a,a+Q), mem_depthPairs.mpr ?_⟩
  omega
public noncomputable def potential (A : ℕ → ℝ) (a t Q : ℕ) : ℝ :=
  finiteMin (depthPairs a t Q) fun z => A z.1 + A z.2
theorem potential_le (A : ℕ → ℝ) {a t Q i j : ℕ}
    (hi : a ≤ i) (hij : i < j) (hjt : j ≤ t) (hgap : i + Q ≤ j) :
    potential A a t Q ≤ A i + A j :=
  finiteMin_le _ (mem_depthPairs.mpr ⟨hi,hij,hjt,hgap⟩)
theorem le_potential (A : ℕ → ℝ) {a t Q : ℕ} (hQ : 0 < Q)
    (hw : a+Q ≤ t) {c : ℝ}
    (h : ∀ i j, a ≤ i → i < j → j ≤ t → i+Q ≤ j → c ≤ A i + A j) :
    c ≤ potential A a t Q := by
  apply le_finiteMin (depthPairs_nonempty hQ hw)
  rintro ⟨i,j⟩ hij
  obtain ⟨hi, hij, hjt, hgap⟩ := mem_depthPairs.mp hij
  exact h i j hi hij hjt hgap
theorem potential_mono (A : ℕ → ℝ) {a b u t Q : ℕ}
    (hQ : 0 < Q) (hw : b+Q ≤ u) (hab : a ≤ b) (hut : u ≤ t) :
    potential A a t Q ≤ potential A b u Q := by
  apply le_potential A hQ hw
  intro i j hbi hij hju hgap
  exact potential_le A (hab.trans hbi) hij (hju.trans hut) hgap
theorem prefix_payment (A : ℕ → ℝ) {a p v t Q i₀ : ℕ}
    (hQ : 0 < Q) (hw : p+Q ≤ v) (hai : a ≤ i₀) (hip : i₀ ≤ p)
    (hvt : v ≤ t) (hcontrolled : ∀ i, p ≤ i → i+Q ≤ v → A p ≤ A i) :
    potential A a t Q + (A p - A i₀) ≤ potential A p v Q := by
  apply le_potential A hQ hw
  intro i j hpi hij hjv hgap
  have hparent := potential_le A hai (by omega : i₀ < j) (by omega : j ≤ t)
    (by omega : i₀+Q ≤ j)
  have hAi := hcontrolled i hpi (by omega)
  linarith
theorem suffix_payment (A : ℕ → ℝ) {a p t Q j₀ : ℕ}
    (hQ : 0 < Q) (hw : a+Q ≤ p) (hpj : p ≤ j₀) (hjt : j₀ ≤ t)
    (hcontrolled : ∀ j, a+Q ≤ j → j ≤ p → A p ≤ A j) :
    potential A a t Q + (A p - A j₀) ≤ potential A a p Q := by
  apply le_potential A hQ hw
  intro i j hai hij hjp hgap
  have hparent := potential_le A hai (by omega : i < j₀) hjt
    (by omega : i+Q ≤ j₀)
  have hAj := hcontrolled j (by omega) hjp
  linarith
theorem direct_origin_payment (A : ℕ → ℝ) {a p v b u l r L q Q i₀ : ℕ}
    (hq : 0 < q) (hQ : Q = 10*q) (hw : p+Q ≤ v)
    (hai : a ≤ i₀) (hip : i₀ ≤ p) (hlp : l ≤ p) (hpr : p ≤ r)
    (hl : l ≤ b+2*q) (hr : u ≤ r+2*q) (hLu : b+2*L ≤ u)
    (hv : v ≤ a+2*L) (hmin : A i₀ < A p)
    (hinner : ∀ n, l ≤ n → n ≤ r → A p ≤ A n) :
    potential A a v Q + (A p - A i₀) ≤ potential A p v Q := by
  have hi₀l : i₀ < l := by
    by_contra h
    have := hinner i₀ (by omega) (by omega)
    linarith
  apply prefix_payment A (by omega) hw hai hip (le_refl v)
  intro i hpi hiQ
  apply hinner i (by omega) (by omega)
theorem potential_lower (A : ℕ → ℝ) {a t Q : ℕ} (hQ : 0 < Q)
    (hw : a+Q ≤ t) {b : ℝ} (h : ∀ i, a ≤ i → i ≤ t → b ≤ A i) :
    2*b ≤ potential A a t Q := by
  apply le_potential A hQ hw
  intro i j hai hij hjt hgap
  have hi := h i hai (by omega)
  have hj := h j (by omega) hjt
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.Ledger
section
namespace OAI
namespace PlanarFalconer
open Finset
public noncomputable def intervalMin (A : ℕ → ℝ) (a t : ℕ) : ℝ :=
  finiteMin (Finset.Icc a t) A
public noncomputable def height (A : ℕ → ℝ) (a p : ℕ) : ℝ :=
  A p - intervalMin A a p
theorem intervalMin_attained (A : ℕ → ℝ) {a t : ℕ} (hat : a ≤ t) :
    ∃ i, a ≤ i ∧ i ≤ t ∧ intervalMin A a t = A i := by
  have hn : (Finset.Icc a t).Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨le_rfl,hat⟩⟩
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' hn A
  exact ⟨i,(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,
    by simpa only [intervalMin, finiteMin, dif_pos hn] using he⟩
theorem intervalMin_le (A : ℕ → ℝ) {a t i : ℕ} (hai : a ≤ i) (hit : i ≤ t) :
    intervalMin A a t ≤ A i := finiteMin_le A (Finset.mem_Icc.mpr ⟨hai,hit⟩)
theorem height_nonneg (A : ℕ → ℝ) {a p : ℕ} (hap : a ≤ p) :
    0 ≤ height A a p := sub_nonneg.mpr (intervalMin_le A hap le_rfl)
theorem policy_prefix_payment (A : ℕ → ℝ) {a p v t l r q : ℕ}
    (hq : 0 < q) (hw : p+10*q ≤ v) (hap : a ≤ p) (hvt : v ≤ t)
    (hlp : l ≤ p) (htr : t ≤ r+2*q)
    (hinner : ∀ n, l ≤ n → n ≤ r → A p ≤ A n) :
    potential A a t (10*q) + height A a p ≤ potential A p v (10*q) := by
  obtain ⟨i,hai,hip,hmin⟩ := intervalMin_attained A hap
  unfold height
  rw [hmin]
  apply prefix_payment A (by omega) hw hai hip hvt
  intro n hpn hnv
  exact hinner n (by omega) (by omega)
theorem policy_suffix_payment (A : ℕ → ℝ) {a p t l r q : ℕ}
    (hq : 0 < q) (hw : a+10*q ≤ p) (hpt : p ≤ t)
    (hla : l ≤ a+2*q) (hpr : p ≤ r)
    (hinner : ∀ n, l ≤ n → n ≤ r → A p ≤ A n) :
    potential A a t (10*q) + (A p - intervalMin A p t) ≤
      potential A a p (10*q) := by
  obtain ⟨j,hpj,hjt,hmin⟩ := intervalMin_attained A hpt
  rw [hmin]
  apply suffix_payment A (by omega) hw hpj hjt
  intro n han hnp
  exact hinner n (by omega) (by omega)
theorem policy_direct_payment (A : ℕ → ℝ) {a p v b u l r L q : ℕ}
    (hq : 0 < q) (hw : p+10*q ≤ v) (hap : a ≤ p)
    (hlp : l ≤ p) (hpr : p ≤ r) (hl : l ≤ b+2*q) (hr : u ≤ r+2*q)
    (hLu : b+2*L ≤ u) (hv : v ≤ a+2*L)
    (hinner : ∀ n, l ≤ n → n ≤ r → A p ≤ A n) :
    potential A a v (10*q) + height A a p ≤ potential A p v (10*q) := by
  obtain ⟨i,hai,hip,hmin⟩ := intervalMin_attained A hap
  by_cases hcost : 0 < height A a p
  · have hi : A i < A p := by unfold height at hcost; rw [hmin] at hcost; linarith
    simpa only [height, hmin] using
      direct_origin_payment A hq rfl hw hai hip hlp hpr hl hr hLu hv hi hinner
  · have hz : height A a p = 0 := le_antisymm (not_lt.mp hcost) (height_nonneg A hap)
    rw [hz, add_zero]
    exact potential_mono A (by omega) hw hap le_rfl
theorem branch_cost_bound (V C : ℕ → ℝ) (n : ℕ)
    (hpay : ∀ k < n, V k + C k ≤ V (k+1)) :
    ∑ k ∈ Finset.range n, C k ≤ V n - V 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hs := ih (fun k hk => hpay k (by omega))
    have hn := hpay n (by omega)
    linarith
theorem profile_increments_telescope (A : ℕ → ℝ) (start : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ Finset.range n, -2 * (A (start (k+1)) - A (start k)) =
      2*A (start 0) - 2*A (start n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring
theorem nearby_pair {a t f Q : ℕ} (hQ : 0 < Q) (hw : a+Q ≤ t)
    (haf : a ≤ f) (hft : f ≤ t) :
    ∃ i j, a ≤ i ∧ i < j ∧ j ≤ t ∧ i+Q = j ∧
      i ≤ f ∧ f ≤ j ∧ f ≤ i+Q ∧ j ≤ f+Q := by
  refine ⟨max a (f-Q), max a (f-Q)+Q, ?_⟩
  omega
theorem potential_near_final (A : ℕ → ℝ) {a t f Q : ℕ} {e : ℝ}
    (hQ : 0 < Q) (hw : a+Q ≤ t) (haf : a ≤ f) (hft : f ≤ t)
    (hlocal : ∀ i, a ≤ i → i ≤ t → i ≤ f+Q → f ≤ i+Q → A i ≤ A f+e) :
    potential A a t Q ≤ 2*A f+2*e := by
  obtain ⟨i,j,hai,hij,hjt,hgap,hif,hfj,hfi,hjf⟩ := nearby_pair hQ hw haf hft
  have hp := potential_le A (Q := Q) hai hij hjt (by omega)
  have hi := hlocal i hai (by omega) (by omega) hfi
  have hj := hlocal j (by omega) hjt hjf (by omega)
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularProfileSum
section
namespace OAI
namespace PlanarFalconer
theorem dyadic_power_as_R {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (2:ℝ)^n = ((2:ℝ)^N)^((n:ℝ)/(N:ℝ)) := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : (N:ℝ)*((n:ℝ)/(N:ℝ)) = n := mul_div_cancel₀ (n : ℝ) hn
  rw [he,Real.rpow_natCast]
theorem angular_profile_weight (m : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (lam : ℝ) {g h p : ℕ} (hgh : g ≤ h) (hhp : h ≤ p) :
    (((2:ℝ)^N)^(m p-m h+6*lam)*(2:ℝ)^h)/(2:ℝ)^p ≤
      ((2:ℝ)^N)^(height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+6*lam) := by
  let R : ℝ := (2:ℝ)^N
  have hRp : 0 < R := by dsimp [R]; positivity
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  rw [dyadic_power_as_R hN h,dyadic_power_as_R hN p,
    ← Real.rpow_add hRp,← Real.rpow_sub hRp]
  apply Real.rpow_le_rpow_of_exponent_le hR
  have hh := intervalMin_le (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) hgh hhp
  dsimp [height]
  linarith
theorem angular_profile_dyadic_sum (m : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (lam : ℝ) {g p : ℕ} (hgp : g ≤ p) :
    ((((2:ℝ)^N)^(m p-m g+6*lam)*(2:ℝ)^g +
      ∑ j ∈ Finset.range (p-g),
        ((2:ℝ)^N)^(m p-m (g+j)+6*lam)*(2:ℝ)^(g+j+1)))/(2:ℝ)^p ≤
      (1+2*(p-g:ℕ))*((2:ℝ)^N)^(height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+6*lam) := by
  let Z := ((2:ℝ)^N)^(height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+6*lam)
  rw [add_div,Finset.sum_div]
  have hbase := angular_profile_weight m hN lam (g := g) le_rfl hgp
  have hsum : (∑ j ∈ Finset.range (p-g),
      (((2:ℝ)^N)^(m p-m (g+j)+6*lam)*(2:ℝ)^(g+j+1))/(2:ℝ)^p) ≤
        (p-g:ℕ)*(2*Z) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (p-g), (2*Z) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hh := angular_profile_weight m hN lam (g := g) (h := g+j) (p := p) (by omega) (by omega)
        rw [pow_succ]
        have he : (((2:ℝ)^N)^(m p-m (g+j)+6*lam)*((2:ℝ)^(g+j)*2))/(2:ℝ)^p =
            2*((((2:ℝ)^N)^(m p-m (g+j)+6*lam)*(2:ℝ)^(g+j))/(2:ℝ)^p) := by ring
        rw [he]
        simp only [Nat.cast_add] at hh
        change _ ≤ Z at hh
        linarith
      _ = _ := by simp
  change _ ≤ (1+2*(p-g:ℕ))*Z
  change _ ≤ Z at hbase
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularMeanAssembly
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem stripHitBound_sum_diagonal {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (a : ι) (v : ι → Plane) (ha : v a = 0)
    (hv : ∀ i ∈ S.erase a, v i ≠ 0) {W : ℝ} (hW : 0 ≤ W) :
    ∑ i ∈ S, stripHitBound W (v i) ≤
      ENNReal.ofReal (2*Real.pi+4*Real.pi*W*(∑ i ∈ S.erase a, 1/‖v i‖)) := by
  have hh : ∑ i ∈ S.erase a, stripHitBound W (v i) ≤
      ∑ i ∈ S.erase a, ENNReal.ofReal (4*Real.pi*W*(1/‖v i‖)) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [stripHitBound,if_neg (hv i hi)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 4*Real.pi*(W/‖v i‖) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := by ring
  have he : (∑ i ∈ S.erase a, ENNReal.ofReal (4*Real.pi*W*(1/‖v i‖))) =
      ENNReal.ofReal (4*Real.pi*W*(∑ i ∈ S.erase a, 1/‖v i‖)) := by
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg]
    intro i _; positivity
  rw [he] at hh
  calc
    _ ≤ ∑ i ∈ insert a (S.erase a), stripHitBound W (v i) :=
      Finset.sum_le_sum_of_subset (by intro i hi; by_cases h : i=a <;> simp [h,hi])
    _ = ENNReal.ofReal (2*Real.pi) + ∑ i ∈ S.erase a, stripHitBound W (v i) := by
      rw [Finset.sum_insert (Finset.notMem_erase a S),ha]
      simp [stripHitBound]
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add_right hh _
theorem parallel_strip_sum_inverse (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (g p : ℕ) {P : CellPath} (hP : P.length = p)
    {W : ℝ} (hW : 0 ≤ W) :
    ∑ c ∈ parallelTestCells Q ρ g p P,
      stripHitBound W (quarterTurn ((Q.descendant c).center-(Q.descendant P).center)) ≤
      ENNReal.ofReal (2*Real.pi+4*Real.pi*W*
        (∑ c ∈ (parallelTestCells Q ρ g p P).erase P,
          1/dist (Q.descendant c).center (Q.descendant P).center)) := by
  classical
  have hh := stripHitBound_sum_diagonal (parallelTestCells Q ρ g p P) P
    (fun c => quarterTurn ((Q.descendant c).center-(Q.descendant P).center))
    (by simp [quarterTurn]) ?_ hW
  · simpa only [norm_quarterTurn,dist_eq_norm] using hh
  intro c hc hz
  have hl := (mem_dyadicPaths p c).mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc)).1
  have hs := dyadic_centers_separated Q hQ hl hP (Finset.ne_of_mem_erase hc)
  have hn : dist (Q.descendant c).center (Q.descendant P).center = 0 := by
    rw [dist_eq_norm,← norm_quarterTurn,hz,norm_zero]
  rw [hn] at hs
  exact (not_le_of_gt (by positivity : 0 < Q.side/(2:ℝ)^p)) hs
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ProjectionAngularGeometry
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem stripHitBound_quarterTurn (W : ℝ) (z : Plane) :
    stripHitBound W (quarterTurn z) = stripHitBound W z := by
  have hz : quarterTurn z = 0 ↔ z = 0 := by
    rw [← norm_eq_zero, norm_quarterTurn,norm_eq_zero]
  simp only [stripHitBound,hz,norm_quarterTurn]
theorem projection_center_mem (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (p u : ℕ) (P : CellPath) {c : CellPath}
    (hc : c ∈ projectionTestCells Q ρ p u P) :
    (Q.descendant c).center ∈ (Q.descendant P).carrier := by
  rw [← (Finset.mem_filter.mp hc).2.2]
  exact Q.descendant_subset_take hQ c p
    ((Q.descendant c).center_mem (Q.descendant_side_pos hQ c))
theorem projection_cells_subset_parallel (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) (p u : ℕ) {P : CellPath} (hP : P.length = p)
    {a : CellPath} (ha : a ∈ projectionTestCells Q ρ p u P) :
    projectionTestCells Q ρ p u P ⊆ parallelTestCells Q ρ p u a := by
  classical
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  intro c hc
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,(Finset.mem_filter.mp hc).2.1,?_⟩
  have hd := (Q.descendant P).dist_le (Q.descendant_side_pos hside P).le
    (projection_center_mem Q hside ρ p u P hc) (projection_center_mem Q hside ρ p u P ha)
  rw [Q.descendant_side,hP,hQ] at hd
  change dist (Q.descendant c).center (Q.descendant a).center < _
  exact hd.trans_lt (by
    rw [mul_one_div]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity))
theorem projection_cells_subset_ball (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) (p u : ℕ) {P : CellPath} (hP : P.length = p) :
    projectionTestCells Q ρ p u P ⊆
      occupiedCenterCells Q ρ u (Q.descendant P).center (3/(2:ℝ)^p) := by
  classical
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  intro c hc
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,(Finset.mem_filter.mp hc).2.1,?_⟩
  have hd := (Q.descendant P).dist_le (Q.descendant_side_pos hside P).le
    (projection_center_mem Q hside ρ p u P hc)
    ((Q.descendant P).center_mem (Q.descendant_side_pos hside P))
  rw [Q.descendant_side,hP,hQ] at hd
  change dist (Q.descendant c).center (Q.descendant P).center < _
  exact hd.trans_lt (by
    rw [mul_one_div]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity))
theorem projection_strip_sum_rows (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) (p u : ℕ) {P : CellPath} (hP : P.length = p) (W : ℝ) :
    ∑ cc ∈ (projectionTestCells Q ρ p u P).product (projectionTestCells Q ρ p u P),
      stripHitBound W ((Q.descendant cc.1).center-(Q.descendant cc.2).center) ≤
    ∑ a ∈ projectionTestCells Q ρ p u P,
      ∑ c ∈ parallelTestCells Q ρ p u a,
        stripHitBound W (quarterTurn ((Q.descendant c).center-(Q.descendant a).center)) := by
  classical
  change (∑ cc ∈ (projectionTestCells Q ρ p u P) ×ˢ (projectionTestCells Q ρ p u P),
    stripHitBound W ((Q.descendant cc.1).center-(Q.descendant cc.2).center)) ≤ _
  rw [Finset.sum_product]
  apply Finset.sum_le_sum
  intro a ha
  have he (c : CellPath) :
      stripHitBound W ((Q.descendant a).center-(Q.descendant c).center) =
      stripHitBound W (quarterTurn ((Q.descendant c).center-(Q.descendant a).center)) := by
    rw [stripHitBound_quarterTurn]
    simp only [stripHitBound,sub_eq_zero,norm_sub_rev]
    simp only [eq_comm]
  simp_rw [he]
  exact Finset.sum_le_sum_of_subset (projection_cells_subset_parallel Q hQ ρ p u hP ha)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularizationSubpower
section
namespace OAI
namespace PlanarFalconer
open Filter
open scoped Topology ENNReal
theorem fixed_polynomial_subpower (k : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ((4*(N:ℝ)+1)^k) ≤ ((2:ℝ)^N)^e := by
  have hb : 1 < (2:ℝ)^e := Real.one_lt_rpow (by norm_num) he
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k hb).const_mul ((5:ℝ)^k)
  have hevent : ∀ᶠ N : ℕ in atTop, (5:ℝ)^k*((N:ℝ)^k/((2:ℝ)^e)^N) < 1 := by
    exact ht.eventually (gt_mem_nhds (by simp : (5:ℝ)^k*0 < (1:ℝ)))
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hevent
  refine ⟨max 1 N₀,?_⟩
  intro N hN
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast ((le_max_left 1 N₀).trans hN)
  have hh := hN₀ N ((le_max_right 1 N₀).trans hN)
  rw [← mul_div_assoc] at hh
  have hp : 0 < ((2:ℝ)^e)^N := by positivity
  have hpol : (4*(N:ℝ)+1)^k ≤ (5:ℝ)^k*(N:ℝ)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have hbound := hpol.trans ((div_lt_one hp).mp hh).le
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm e (N:ℝ),
    Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)] at hbound
  exact hbound
theorem thin_leaf_loss_identity (N : ℕ) :
    (4:ENNReal)^N*((2:ENNReal)^(4*N))⁻¹ = ENNReal.ofReal (((2:ℝ)^N)^(-2:ℝ)) := by
  have htwo : (2:ENNReal) ≠ 0 := by norm_num
  have htwofin : (2:ENNReal) ≠ ⊤ := by norm_num
  have hleft : (4:ENNReal)^N*((2:ENNReal)^(4*N))⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.inv_ne_top.mpr (pow_ne_zero _ htwo))
  rw [← ENNReal.ofReal_toReal hleft]
  apply congrArg ENNReal.ofReal
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  rw [Real.rpow_neg (by positivity),Real.rpow_two]
  have h4 : (4:ℝ)^N = ((2:ℝ)^N)^2 := by rw [← pow_mul, Nat.mul_comm N 2, pow_mul]; norm_num
  have hpow : (2:ℝ)^(4*N) = ((2:ℝ)^N)^4 := by rw [Nat.mul_comm 4 N,pow_mul]
  rw [h4,hpow]
  field_simp
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularUniformAbsorption
section
namespace OAI
namespace PlanarFalconer
theorem fixed_linear_subpower (C : ℝ) (hC : 0 ≤ C) {e : ℝ} (he : 0 < e) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, C*(1+2*(N:ℝ)) ≤ ((2:ℝ)^N)^e := by
  obtain ⟨N₁,hN₁⟩ := fixed_constant_absorbed (half_pos he) C
  obtain ⟨N₂,hN₂⟩ := fixed_polynomial_subpower 1 (half_pos he)
  refine ⟨max N₁ N₂,?_⟩
  intro N hN
  have hc := hN₁ N ((le_max_left _ _).trans hN)
  have hp := hN₂ N ((le_max_right _ _).trans hN)
  simp only [pow_one] at hp
  have hlin : 1+2*(N:ℝ) ≤ ((2:ℝ)^N)^(e/2) := by
    have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
    linarith
  calc
    _ ≤ C*((2:ℝ)^N)^(e/2) := mul_le_mul_of_nonneg_left hlin hC
    _ ≤ ((2:ℝ)^N)^(e/2)*((2:ℝ)^N)^(e/2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
theorem angular_ratio_absorption {N : ℕ} {K lam sig C : ℝ}
    (hlam : 0 < lam) (hsig : 0 < sig)
    (hC : C ≤ ((2:ℝ)^N)^(lam+sig)) :
    (C*((2:ℝ)^N)^(K+1000*sig+12*lam))/
        ((2:ℝ)^N)^(K+2000*(lam+sig)) ≤ ((2:ℝ)^N)^(-(lam+sig)) := by
  have hRp : 0 < (2:ℝ)^N := by positivity
  calc
    _ ≤ (((2:ℝ)^N)^(lam+sig)*((2:ℝ)^N)^(K+1000*sig+12*lam))/
        ((2:ℝ)^N)^(K+2000*(lam+sig)) := by gcongr
    _ = ((2:ℝ)^N)^((lam+sig)+(K+1000*sig+12*lam)-(K+2000*(lam+sig))) := by
      rw [← Real.rpow_add hRp,← Real.rpow_sub hRp]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ProfileAffine
section
namespace OAI
namespace PlanarFalconer
theorem finiteRampProfile_affine_block (d c : ℕ → ℝ) (hd : Antitone d)
    {K i : ℕ} (hi : i < K) {u v : ℝ} (hu : d (i+1) ≤ u) (huv : u ≤ v) (hv : v ≤ d i) :
    finiteRampProfile d c K v - finiteRampProfile d c K u = c i*(v-u) := by
  classical
  simp only [finiteRampProfile,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · simp only [intervalRamp,min_eq_left hv,min_eq_right (hu.trans huv),
      min_eq_left (huv.trans hv),min_eq_right hu]
    ring
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [intervalRamp_of_le (hd (Nat.le_succ j)) (hv.trans (hd (by omega : j+1 ≤ i))),
        intervalRamp_of_le (hd (Nat.le_succ j)) ((huv.trans hv).trans (hd (by omega : j+1 ≤ i)))]
      ring
    · rw [intervalRamp_of_ge (hd (Nat.le_succ j)) ((hd (by omega : i+1 ≤ j)).trans (hu.trans huv)),
        intervalRamp_of_ge (hd (Nat.le_succ j)) ((hd (by omega : i+1 ≤ j)).trans hu)]
      ring
theorem sourceProfile_affine_on_blocks (Q : DyadicSquare) (μ : MeasureTheory.Measure Plane)
    (N B : ℕ) (p : CellPath) {i : ℕ} (hi : i < N/B+1) :
    ∃ a b : ℝ, ∀ u : ℝ, (blockDepth N B (i+1):ℝ) ≤ u → u ≤ (blockDepth N B i:ℝ) →
      sourceProfile Q μ N B p u = a*u+b := by
  let d := fun j => (blockDepth N B j:ℝ)
  let c := fun j => blockSlope (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) N B j p
  refine ⟨c i,sourceProfile Q μ N B p (d (i+1))-c i*d (i+1),?_⟩
  intro u hlo hhi
  have hh := finiteRampProfile_affine_block d c
    (fun _ _ h => Nat.cast_le.mpr (blockDepth_antitone N B h)) hi (le_refl (d (i+1))) hlo hhi
  change sourceProfile Q μ N B p u - sourceProfile Q μ N B p (d (i+1)) = _ at hh
  linarith
theorem sourceProfile_adjusted_lipschitz (Q : DyadicSquare) (μ : MeasureTheory.Measure Plane)
    {N B : ℕ} (hN : 0 < N) (hB : 0 < B) (p : CellPath)
    {u v : ℝ} (hu : 0 ≤ u) (huN : u ≤ N) (hv : 0 ≤ v) (hvN : v ≤ N) :
    |(sourceProfile Q μ N B p v-v/(N:ℝ))-(sourceProfile Q μ N B p u-u/(N:ℝ))| ≤ |v-u|/(N:ℝ) := by
  classical
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    exact regularizedProfile_adjusted_increment hN
      (show regularizationLeaves Q μ N ⊆ dyadicPaths N from Finset.filter_subset _ _)
      (regularizationLabel Q μ N B) hB p hu huv hvN
  · rw [abs_sub_comm (sourceProfile Q μ N B p v-v/(N:ℝ)),abs_sub_comm v u,
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact regularizedProfile_adjusted_increment hN
      (show regularizationLeaves Q μ N ⊆ dyadicPaths N from Finset.filter_subset _ _)
      (regularizationLabel Q μ N B) hB p hv hvu huN
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularizationQuantifiers
section
namespace OAI
namespace PlanarFalconer
theorem exists_bounded_regularization_control {lam : ℝ} (hlam : 0 < lam) :
    ∃ H N₀ : ℕ, 0 < H ∧ (H:ℝ) ≤ 1/lam+2 ∧ ∀ N ≥ N₀,
      0 < N ∧ 0 < N/H ∧ N/(N/H)+1 ≤ 2*H ∧
      ((N/H:ℕ):ℝ) ≤ lam*(N:ℝ) ∧
      (2:ℝ)^(N/(N/H)+2) ≤ ((2:ℝ)^N)^lam := by
  let H := Nat.floor (1/lam)+1
  have hH : 0 < H := Nat.succ_pos _
  have hHlo : 1/lam < (H:ℝ) := by simpa only [H,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (1/lam)
  have hHhi : (H:ℝ) ≤ 1/lam+2 := by
    have hh := Nat.floor_le (by positivity : 0 ≤ 1/lam)
    dsimp [H]
    push_cast
    linarith
  have hHl : 1 ≤ lam*(H:ℝ) := by
    simpa only [mul_comm] using ((div_lt_iff₀ hlam).mp hHlo).le
  obtain ⟨M,hM⟩ := exists_nat_gt (((2*H+1:ℕ):ℝ)/lam)
  refine ⟨H,max H M,hH,hHhi,?_⟩
  intro N hN
  have hHN : H ≤ N := (le_max_left _ _).trans hN
  have hMN : M ≤ N := (le_max_right _ _).trans hN
  have hc := division_blocks_control hH hHN
  refine ⟨lt_of_lt_of_le hH hHN,hc.1,hc.2,division_block_width hlam.le hHl,?_⟩
  have hreal : ((2*H+1:ℕ):ℝ) ≤ (N:ℝ)*lam := by
    have hm := (div_lt_iff₀ hlam).mp hM
    have hn : (M:ℝ) ≤ N := by exact_mod_cast hMN
    exact hm.le.trans (mul_le_mul_of_nonneg_right hn hlam.le)
  have hcount : ((N/(N/H)+2:ℕ):ℝ) ≤ (N:ℝ)*lam := by
    have hh : N/(N/H)+2 ≤ 2*H+1 := by omega
    have hhR : ((N/(N/H)+2:ℕ):ℝ) ≤ ((2*H+1:ℕ):ℝ) := by exact_mod_cast hh
    exact hhR.trans hreal
  rw [← Real.rpow_natCast (2:ℝ) (N/(N/H)+2),← Real.rpow_natCast (2:ℝ) N,
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcount
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualRegularizedClasses
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public structure RegularizedProfileData (Q : DyadicSquare) (ν : Measure Plane)
    (N B : ℕ) (δ lam : ℝ) (m : ℝ → ℝ) : Prop where
  probability : IsProbabilityMeasure ν
  continuous : Continuous m
  zero : m 0 = 0
  slope : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ N → 0 ≤ m v-m u ∧ m v-m u ≤ 2*(v-u)/(N:ℝ)
  affine : ∀ i < N/B+1, ∃ a b : ℝ, ∀ u : ℝ,
    (blockDepth N B (i+1):ℝ) ≤ u → u ≤ (blockDepth N B i:ℝ) → m u = a*u+b
  cells : ∀ n ≤ N, ∀ P : CellPath, P.length = n → 0 < ν (Q.descendant P).carrier →
    ((2:ℝ)^N)^(-3*lam)*((2:ℝ)^N)^(-m n) ≤ (ν (Q.descendant P).carrier).toReal ∧
    (ν (Q.descendant P).carrier).toReal ≤ ((2:ℝ)^N)^(3*lam)*((2:ℝ)^N)^(-m n)
  envelope : ∀ n ≤ N, δ*(n:ℝ)/(N:ℝ)-5*lam ≤ m n-(n:ℝ)/(N:ℝ) ∧
    m n-(n:ℝ)/(N:ℝ) ≤ (n:ℝ)/(N:ℝ)
  adjusted : ∀ u v : ℝ, 0 ≤ u → u ≤ N → 0 ≤ v → v ≤ N →
    |(m v-v/(N:ℝ))-(m u-u/(N:ℝ))| ≤ |v-u|/(N:ℝ)
  packing : ∀ g p : ℕ, g ≤ p → p ≤ N → ∀ x : Plane, ∀ C₀ : ℝ, 0 ≤ C₀ →
    ((occupiedCenterCells Q ν p x (C₀/(2:ℝ)^g)).card:ℝ) ≤
      (4*(C₀/Q.side+1)^2)*((2:ℝ)^N)^(m p-m g+6*lam)
theorem actual_profile_regularization (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (hcarry : μ Q.carrierᶜ = 0)
    {δ C lam : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam)
    (hball : ∀ x : Plane, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^(1+δ))) :
    ∃ H N₀ : ℕ, 0 < H ∧ (H:ℝ) ≤ 1/lam+2 ∧ ∀ N ≥ N₀,
      let B := N/H
      let t := ENNReal.ofReal (((2:ℝ)^N)^(-lam))
      let L := regularizationLeaves Q μ N
      let F := regularizationLabel Q μ N B
      (retainedClassLabels Q μ N B t).card ≤ (4*N+1)^(2*H+1) ∧
      μ (retainedClassUnion Q μ N B t)ᶜ ≤ ENNReal.ofReal (((2:ℝ)^N)^(-2:ℝ))+
        (((4*N+1)^(2*H+1):ℕ):ENNReal)*t ∧
      ∀ T ∈ retainedClassLabels Q μ N B t,
        t ≤ classMeasure Q μ L F T univ ∧
        ∃ m : ℝ → ℝ, RegularizedProfileData Q (normalizedClass Q μ L F T) N B δ lam m := by
  classical
  obtain ⟨H,N₁,hH,hHbound,hscales⟩ := exists_bounded_regularization_control hlam
  obtain ⟨N₂,hconst⟩ := fixed_constant_absorbed hlam (C*(3*Q.side)^(1+δ))
  refine ⟨H,max H (max N₁ N₂),hH,hHbound,?_⟩
  intro N hN
  dsimp only
  have hNH : H ≤ N := (le_max_left _ _).trans hN
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hs := hscales N hN₁
  have hc : (2*N+1)^(N/(N/H)+1)*(4*N+1) ≤ (4*N+1)^(2*H+1) := by
    rw [pow_succ (4*N+1) (2*H)]
    apply Nat.mul_le_mul_right
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs.2.2.1)
  refine ⟨(retainedClassLabels_count Q μ N (N/H) _).trans hc,?_,?_⟩
  · have hh := retainedClass_discard_mass Q hQ μ hcarry N (N/H)
      (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
    rw [thin_leaf_loss_identity] at hh
    apply hh.trans
    apply add_le_add_right
    apply mul_le_mul_left
    exact_mod_cast hc
  · intro T hT
    refine ⟨retainedClass_mass_lower Q μ hT,?_⟩
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hT).1
    subst T
    refine ⟨sourceProfile Q μ N (N/H) p,?_⟩
    refine ⟨regularization_class_probability Q hQ μ N (N/H) hp,
      regularizedProfile_continuous _ _ _ _ _ _,regularizedProfile_zero _ _ _ _ _ _,
      ?_,?_,?_,?_,?_,?_⟩
    · intro u v hu huv hv
      exact regularizedProfile_increment hs.1
        (show regularizationLeaves Q μ N ⊆ dyadicPaths N from Finset.filter_subset _ _)
        (regularizationLabel Q μ N (N/H)) hs.2.1 p hu huv hv
    · exact fun i hi => sourceProfile_affine_on_blocks Q μ N (N/H) p hi
    · intro n hn P hP hpos
      exact sourceClass_occupied_comparison Q hQ μ hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2 hp hn hP hpos
    · intro n hn
      refine ⟨?_,sourceProfile_upper Q μ hs.1 hs.2.1 p (Nat.cast_nonneg n) (Nat.cast_le.mpr hn)⟩
      apply sourceProfile_frostman_lower Q hQ μ hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2 hp
        (retained_label_real_mass_lower Q μ hT) _ hn
      intro k hk P hP
      have hh := dyadic_cell_frostman_profile_bound Q hQ μ hC hball hs.1 P
      rw [hP] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (hconst N hN₂) (by positivity))
    · exact fun u v hu huN hv hvN => sourceProfile_adjusted_lipschitz Q μ hs.1 hs.2.1 p hu huN hv hvN
    · exact fun g p' hgp hpN x C₀ hC₀ =>
        sourceClass_local_count Q hQ μ hs.1 hs.2.1 hs.2.2.2.1 hs.2.2.2.2 hp hgp hpN x hC₀
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ParallelExceptional
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem regularized_parallel_inverse_scaled (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) {m : ℝ → ℝ} {N B : ℕ} {δ lam : ℝ}
    (hr : RegularizedProfileData Q ρ N B δ lam m) (hN : 0 < N)
    {g p : ℕ} (hgp : g ≤ p) (hpN : p ≤ N) {P : CellPath} (hP : P.length = p) :
    (∑ c ∈ (parallelTestCells Q ρ g p P).erase P,
      1/dist (Q.descendant c).center (Q.descendant P).center)/(2:ℝ)^p ≤
      484*(1+2*(N:ℝ))*((2:ℝ)^N)^
        (height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+6*lam) := by
  have hpack := hr.packing
  simp only [hQ,div_one] at hpack
  have hi := parallel_inverse_distance_profile Q hQ ρ m N lam hpack hgp hpN hP
  have hs := angular_profile_dyadic_sum m hN lam hgp
  have hn : ((p-g:ℕ):ℝ) ≤ N := by exact_mod_cast (show p-g ≤ N by omega)
  have hp : 0 < (2:ℝ)^p := by positivity
  apply (div_le_div_of_nonneg_right hi hp.le).trans
  rw [mul_div_assoc]
  calc
    _ ≤ 484*((1+2*(p-g:ℕ))*((2:ℝ)^N)^
        (height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+6*lam)) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ _ := by rw [← mul_assoc]; gcongr
theorem regularized_parallel_strip_sum (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) {m : ℝ → ℝ} {N B : ℕ} {δ lam sig : ℝ}
    (hr : RegularizedProfileData Q ρ N B δ lam m) (hN : 0 < N)
    (hlam : 0 < lam) (hsig : 0 < sig)
    {g p : ℕ} (hgp : g ≤ p) (hpN : p ≤ N) {P : CellPath} (hP : P.length = p) :
    ∑ c ∈ parallelTestCells Q ρ g p P,
      stripHitBound (2/(2:ℝ)^p*((2:ℝ)^N)^(1000*sig))
        (quarterTurn ((Q.descendant c).center-(Q.descendant P).center)) ≤
      ENNReal.ofReal ((3874*Real.pi)*(1+2*(N:ℝ))*((2:ℝ)^N)^
        (height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+1000*sig+6*lam)) := by
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  apply (parallel_strip_sum_inverse Q hside ρ g p hP (by positivity)).trans
  apply ENNReal.ofReal_le_ofReal
  let K := height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p
  have hi := regularized_parallel_inverse_scaled Q hQ ρ hr hN hgp hpN hP
  change _ ≤ 484*(1+2*(N:ℝ))*((2:ℝ)^N)^(K+6*lam) at hi
  have hRp : 0 < (2:ℝ)^N := by positivity
  have he : ((2:ℝ)^N)^(1000*sig)*((2:ℝ)^N)^(K+6*lam) =
      ((2:ℝ)^N)^(K+1000*sig+6*lam) := by rw [← Real.rpow_add hRp]; congr 1; ring
  have hK : 0 ≤ K := height_nonneg _ hgp
  have hz : 1 ≤ ((2:ℝ)^N)^(K+1000*sig+6*lam) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  have hn : 1 ≤ 1+2*(N:ℝ) := by have := Nat.cast_nonneg (α := ℝ) N; linarith
  have hb := mul_le_mul_of_nonneg_left hi
    (by positivity : 0 ≤ 8*Real.pi*((2:ℝ)^N)^(1000*sig))
  have hid : 8*Real.pi*((2:ℝ)^N)^(1000*sig)*
      (484*(1+2*(N:ℝ))*((2:ℝ)^N)^(K+6*lam)) =
      3872*Real.pi*(1+2*(N:ℝ))*((2:ℝ)^N)^(K+1000*sig+6*lam) := by
    calc
      _ = 3872*Real.pi*(1+2*(N:ℝ))*
        (((2:ℝ)^N)^(1000*sig)*((2:ℝ)^N)^(K+6*lam)) := by ring
      _ = _ := by rw [he]
  rw [hid] at hb
  have hdiag : 2*Real.pi ≤ 2*Real.pi*(1+2*(N:ℝ))*((2:ℝ)^N)^(K+1000*sig+6*lam) := by
    calc
      _ ≤ 2*Real.pi*(1+2*(N:ℝ)) := le_mul_of_one_le_right (by positivity) hn
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hz
  change _ ≤ (3874*Real.pi)*(1+2*(N:ℝ))*((2:ℝ)^N)^(K+1000*sig+6*lam)
  calc
    _ = 2*Real.pi+8*Real.pi*((2:ℝ)^N)^(1000*sig)*
      ((∑ c ∈ (parallelTestCells Q ρ g p P).erase P,
        1/dist (Q.descendant c).center (Q.descendant P).center)/(2:ℝ)^p) := by ring
    _ ≤ _ := by linarith
theorem uniform_parallel_exceptional {lam sig : ℝ} (hlam : 0 < lam) (hsig : 0 < sig) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare), Q.side = 1 →
      ∀ (ρ : Measure Plane) (m : ℝ → ℝ) (B : ℕ) (δ : ℝ),
      RegularizedProfileData Q ρ N B δ lam m →
      ∀ g p : ℕ, g ≤ p → p ≤ N → ∀ P : CellPath, P.length = p →
      sourceArcLength (parallelGoodSet Q ρ g p P
        (2/(2:ℝ)^p*((2:ℝ)^N)^(1000*sig))
        (((2:ℝ)^N)^(height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+2000*(lam+sig))))ᶜ ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
  obtain ⟨N₁,hN₁⟩ := fixed_linear_subpower (3874*Real.pi) (by positivity) (add_pos hlam hsig)
  refine ⟨max 1 N₁,?_⟩
  intro N hN Q hQ ρ m B δ hr g p hgp hpN P hP
  have hNpos : 0 < N := by omega
  let K := height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p
  have hb := regularized_parallel_strip_sum Q hQ ρ hr hNpos hlam hsig hgp hpN hP
  apply (parallelGoodSet_compl_bound Q ρ g p P (by positivity) (by positivity)).trans
  apply (ENNReal.div_le_div_right hb _).trans
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hc := hN₁ N ((le_max_right _ _).trans hN)
  apply le_trans _ (angular_ratio_absorption (K := K) hlam hsig hc)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
  dsimp [K]; linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ProjectionExceptional
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem regularized_projection_card (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) {m : ℝ → ℝ} {N B : ℕ} {δ lam : ℝ}
    (hr : RegularizedProfileData Q ρ N B δ lam m)
    {p u : ℕ} (hpu : p ≤ u) (huN : u ≤ N) {P : CellPath} (hP : P.length = p) :
    ((projectionTestCells Q ρ p u P).card:ℝ) ≤
      64*((2:ℝ)^N)^(m u-m p+6*lam) := by
  have hc : ((projectionTestCells Q ρ p u P).card:ℝ) ≤
      ((occupiedCenterCells Q ρ u (Q.descendant P).center (3/(2:ℝ)^p)).card:ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (projection_cells_subset_ball Q hQ ρ p u hP))
  have hp := hr.packing p u hpu huN (Q.descendant P).center 3 (by norm_num)
  norm_num [hQ] at hp
  exact hc.trans hp
theorem regularized_projection_strip_sum (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) {m : ℝ → ℝ} {N B : ℕ} {δ lam sig : ℝ}
    (hr : RegularizedProfileData Q ρ N B δ lam m) (hN : 0 < N)
    (hlam : 0 < lam) (hsig : 0 < sig)
    {p u : ℕ} (hpu : p ≤ u) (huN : u ≤ N) {P : CellPath} (hP : P.length = p) :
    ∑ cc ∈ (projectionTestCells Q ρ p u P).product (projectionTestCells Q ρ p u P),
      stripHitBound (2/(2:ℝ)^u*((2:ℝ)^N)^(1000*sig))
        ((Q.descendant cc.1).center-(Q.descendant cc.2).center) ≤
      ENNReal.ofReal ((247936*Real.pi)*(1+2*(N:ℝ))*((2:ℝ)^N)^
        (m u-m p+height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p u+1000*sig+12*lam)) := by
  apply (projection_strip_sum_rows Q hQ ρ p u hP _).trans
  let Z := (3874*Real.pi)*(1+2*(N:ℝ))*((2:ℝ)^N)^
    (height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p u+1000*sig+6*lam)
  have hz : 0 ≤ Z := by dsimp [Z]; positivity
  have hh : (∑ a ∈ projectionTestCells Q ρ p u P,
      ∑ c ∈ parallelTestCells Q ρ p u a,
        stripHitBound (2/(2:ℝ)^u*((2:ℝ)^N)^(1000*sig))
          (quarterTurn ((Q.descendant c).center-(Q.descendant a).center))) ≤
      ∑ _a ∈ projectionTestCells Q ρ p u P, ENNReal.ofReal Z := by
    apply Finset.sum_le_sum
    intro a ha
    exact regularized_parallel_strip_sum Q hQ ρ hr hN hlam hsig hpu huN
      ((mem_dyadicPaths u a).mp (Finset.mem_filter.mp ha).1)
  apply hh.trans
  rw [Finset.sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hc := mul_le_mul_of_nonneg_right (regularized_projection_card Q hQ ρ hr hpu huN hP) hz
  apply hc.trans_eq
  dsimp [Z]
  have hRp : 0 < (2:ℝ)^N := by positivity
  calc
    _ = (247936*Real.pi)*(1+2*(N:ℝ))*
      (((2:ℝ)^N)^(m u-m p+6*lam)*((2:ℝ)^N)^
        (height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p u+1000*sig+6*lam)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hRp]
      congr 2
      ring
theorem uniform_projection_exceptional {lam sig : ℝ} (hlam : 0 < lam) (hsig : 0 < sig) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare), Q.side = 1 →
      ∀ (ρ : Measure Plane) (m : ℝ → ℝ) (B : ℕ) (δ : ℝ),
      RegularizedProfileData Q ρ N B δ lam m →
      ∀ p u : ℕ, p ≤ u → u ≤ N → ∀ P : CellPath, P.length = p →
      sourceArcLength (projectionGoodSet Q ρ p u P
        (2/(2:ℝ)^u*((2:ℝ)^N)^(1000*sig))
        (((2:ℝ)^N)^(m u-m p+height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p u+2000*(lam+sig))))ᶜ ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
  obtain ⟨N₁,hN₁⟩ := fixed_linear_subpower (247936*Real.pi) (by positivity) (add_pos hlam hsig)
  refine ⟨max 1 N₁,?_⟩
  intro N hN Q hQ ρ m B δ hr p u hpu huN P hP
  have hb := regularized_projection_strip_sum Q hQ ρ hr (by omega) hlam hsig hpu huN hP
  apply (projectionGoodSet_compl_bound Q ρ p u P (by positivity) (by positivity)).trans
  apply (ENNReal.div_le_div_right hb _).trans
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact angular_ratio_absorption hlam hsig (hN₁ N ((le_max_right _ _).trans hN))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualAngularRegularization
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
public structure SourceAngularBounds (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) : Prop where
  parallel : ∀ g p : ℕ, g ≤ p → p ≤ N → ∀ P : CellPath, P.length = p →
    sourceArcLength (parallelGoodSet Q ρ g p P
      (2/(2:ℝ)^p*((2:ℝ)^N)^(1000*sig))
      (((2:ℝ)^N)^(height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+2000*(lam+sig))))ᶜ ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig)))
  projection : ∀ p u : ℕ, p ≤ u → u ≤ N → ∀ P : CellPath, P.length = p →
    sourceArcLength (projectionGoodSet Q ρ p u P
      (2/(2:ℝ)^u*((2:ℝ)^N)^(1000*sig))
      (((2:ℝ)^N)^(m u-m p+height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p u+2000*(lam+sig))))ᶜ ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig)))
theorem actual_angular_regularization (Q : DyadicSquare) (hQ : Q.side = 1)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (hcarry : μ Q.carrierᶜ = 0)
    {δ C lam sig : ℝ} (hC : 0 ≤ C) (hlam : 0 < lam) (hsig : 0 < sig)
    (hball : ∀ x : Plane, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^(1+δ))) :
    ∃ H N₀ : ℕ, 0 < H ∧ (H:ℝ) ≤ 1/lam+2 ∧ ∀ N ≥ N₀,
      let B := N/H
      let t := ENNReal.ofReal (((2:ℝ)^N)^(-lam))
      let L := regularizationLeaves Q μ N
      let F := regularizationLabel Q μ N B
      (retainedClassLabels Q μ N B t).card ≤ (4*N+1)^(2*H+1) ∧
      μ (retainedClassUnion Q μ N B t)ᶜ ≤ ENNReal.ofReal (((2:ℝ)^N)^(-2:ℝ))+
        (((4*N+1)^(2*H+1):ℕ):ENNReal)*t ∧
      ∀ T ∈ retainedClassLabels Q μ N B t,
        t ≤ classMeasure Q μ L F T univ ∧
        ∃ m : ℝ → ℝ,
          RegularizedProfileData Q (normalizedClass Q μ L F T) N B δ lam m ∧
          SourceAngularBounds Q (normalizedClass Q μ L F T) m N lam sig := by
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  obtain ⟨H,N₁,hH,hHbound,hreg⟩ := actual_profile_regularization Q hside μ hcarry hC hlam hball
  obtain ⟨N₂,hpar⟩ := uniform_parallel_exceptional hlam hsig
  obtain ⟨N₃,hproj⟩ := uniform_projection_exceptional hlam hsig
  refine ⟨H,max N₁ (max N₂ N₃),hH,hHbound,?_⟩
  intro N hN
  have hNmax : max N₂ N₃ ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hc,hd,hr⟩ := hreg N ((le_max_left _ _).trans hN)
  refine ⟨hc,hd,?_⟩
  intro T hT
  obtain ⟨hmass,m,hm⟩ := hr T hT
  exact ⟨hmass,m,hm,⟨hpar N ((le_max_left _ _).trans hNmax) Q hQ _ m _ δ hm,
    hproj N ((le_max_right _ _).trans hNmax) Q hQ _ m _ δ hm⟩⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularWidths
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
public noncomputable def sourceAngularWidth (N : ℕ) (sig : ℝ) (J i n : ℕ) : ℝ :=
  (2-(i:ℝ)/(J:ℝ))/(2:ℝ)^n*((2:ℝ)^N)^(1000*sig)
public noncomputable def sourceAngularRadius (N : ℕ) (sig : ℝ) (l : ℕ) : ℝ :=
  min 1 (1/(2:ℝ)^l*((2:ℝ)^N)^(50*sig))
theorem sourceAngularRadius_pos (N : ℕ) (sig : ℝ) (l : ℕ) :
    0 < sourceAngularRadius N sig l := by unfold sourceAngularRadius; positivity
theorem sourceAngularWidth_zero (N : ℕ) (sig : ℝ) (J n : ℕ) :
    sourceAngularWidth N sig J 0 n = 2/(2:ℝ)^n*((2:ℝ)^N)^(1000*sig) := by
  simp [sourceAngularWidth]
theorem sourceAngularWidth_gap (N : ℕ) (sig : ℝ) {J : ℕ} (hJ : 0 < J) (i n : ℕ) :
    sourceAngularWidth N sig J i n-sourceAngularWidth N sig J (i+1) n =
      ((2:ℝ)^N)^(1000*sig)/((J:ℝ)*(2:ℝ)^n) := by
  have hj : (J:ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  simp only [sourceAngularWidth,Nat.cast_add,Nat.cast_one]
  field_simp
  ring
theorem uniform_angular_width_gap {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ g n : ℕ, g ≤ n → ∀ i : ℕ,
      sourceAngularWidth N sig J (i+1) n+
        (C/(2:ℝ)^g)*sourceAngularRadius N sig (n-g) ≤
      sourceAngularWidth N sig J i n := by
  obtain ⟨N₀,hN₀⟩ := fixed_constant_absorbed (by positivity : 0 < 950*sig) (C*(J:ℝ))
  refine ⟨N₀,?_⟩
  intro N hN g n hgn i
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hRp : 0 < (2:ℝ)^N := by positivity
  have hconst := mul_le_mul_of_nonneg_right (hN₀ N hN)
    (by positivity : 0 ≤ ((2:ℝ)^N)^(50*sig))
  have he : ((2:ℝ)^N)^(950*sig)*((2:ℝ)^N)^(50*sig) =
      ((2:ℝ)^N)^(1000*sig) := by rw [← Real.rpow_add hRp]; congr 1; ring
  rw [he] at hconst
  have hp : (2:ℝ)^g*(2:ℝ)^(n-g) = (2:ℝ)^n := by rw [← pow_add,Nat.add_sub_of_le hgn]
  have hb : (C/(2:ℝ)^g)*sourceAngularRadius N sig (n-g) ≤
      ((2:ℝ)^N)^(1000*sig)/((J:ℝ)*(2:ℝ)^n) := by
    calc
      _ ≤ (C/(2:ℝ)^g)*(1/(2:ℝ)^(n-g)*((2:ℝ)^N)^(50*sig)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (C*(J:ℝ)*((2:ℝ)^N)^(50*sig))/((J:ℝ)*(2:ℝ)^n) := by
        rw [← hp]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hconst (by positivity)
  rw [← sourceAngularWidth_gap N sig hJ i n] at hb
  linarith
theorem uniform_parallel_width_transfer {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare) (ρ : Measure Plane),
      ∀ g p : ℕ, g ≤ p → ∀ (P : CellPath) (i : ℕ) (ω ω' : Plane),
      dist ω ω' ≤ C₀*sourceAngularRadius N sig (p-g) →
      parallelTestCount Q ρ g p P (sourceAngularWidth N sig J (i+1) p) ω' ≤
      parallelTestCount Q ρ g p P (sourceAngularWidth N sig J i p) ω := by
  obtain ⟨N₀,hN₀⟩ := uniform_angular_width_gap hsig hJ (10*C₀) (by positivity)
  refine ⟨N₀,?_⟩
  intro N hN Q ρ g p hgp P i ω ω' hdist
  apply parallelTestCount_transfer Q ρ g p P hdist
  convert hN₀ N hN g p hgp i using 1
  ring
theorem uniform_projection_width_transfer {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare), Q.side = 1 → ∀ (ρ : Measure Plane),
      ∀ p u : ℕ, p ≤ u → ∀ P : CellPath, P.length = p → ∀ (i : ℕ) (ω ω' : Plane),
      dist ω ω' ≤ C₀*sourceAngularRadius N sig (u-p) →
      projectionTestCount Q ρ p u P (sourceAngularWidth N sig J (i+1) u) ω' ≤
      projectionTestCount Q ρ p u P (sourceAngularWidth N sig J i u) ω := by
  obtain ⟨N₀,hN₀⟩ := uniform_angular_width_gap hsig hJ (2*C₀) (by positivity)
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ p u hpu P hP i ω ω' hdist
  apply projectionTestCount_transfer Q (by rw [hQ]; norm_num) ρ p u hP hdist
  rw [hQ]
  convert hN₀ N hN p u hpu i using 1
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngleCoordinateTests
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
theorem sourceDirection_add_pi (θ : ℝ) :
    sourceDirection (θ+Real.pi) = -sourceDirection θ := by
  simp only [sourceDirection,Real.cos_add_pi,Real.sin_add_pi]
  rw [show ((-(Real.cos θ):ℝ):ℂ)+((-(Real.sin θ):ℝ):ℂ)*Complex.I =
      -((Real.cos θ:ℂ)+(Real.sin θ:ℂ)*Complex.I) by push_cast; ring]
  exact map_neg _ _
theorem sourceDirection_dist_le (θ φ : ℝ) :
    dist (sourceDirection θ) (sourceDirection φ) ≤ 2*dist θ φ := by
  unfold sourceDirection
  rw [LinearIsometryEquiv.dist_map]
  have hc := Real.lipschitzWith_cos.dist_le_mul θ φ
  have hs := Real.lipschitzWith_sin.dist_le_mul θ φ
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hc hs
  rw [dist_eq_norm]
  have hh := Complex.norm_le_abs_re_add_abs_im
    ((Real.cos θ+Real.sin θ*Complex.I)-(Real.cos φ+Real.sin φ*Complex.I))
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,add_zero,Complex.sub_im,Complex.add_im,
    Complex.mul_I_im,zero_add] at hh
  exact hh.trans (by rw [Real.dist_eq]; linarith)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngleBumpScaling
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Function
open scoped ContDiff Topology
theorem angleBump_scale (η : ℝ) (hη : 0 < η) (x : ℝ) :
    angleBump η hη x = angleBump 1 zero_lt_one (η⁻¹*x) := by
  rw [ContDiffBump.apply,ContDiffBump.apply]
  simp only [angleBump,smul_eq_mul,sub_zero]
  congr 1 <;> field_simp
theorem angleBump_integral_scale (η : ℝ) (hη : 0 < η) :
    (∫ x : ℝ, angleBump η hη x) = η*(∫ x : ℝ, angleBump 1 zero_lt_one x) := by
  simp_rw [angleBump_scale η hη]
  rw [Measure.integral_comp_mul_left]
  simp [abs_of_pos hη,smul_eq_mul]
theorem angleBump_normed_scale (η : ℝ) (hη : 0 < η) (x : ℝ) :
    (angleBump η hη).normed volume x =
      η⁻¹*(angleBump 1 zero_lt_one).normed volume (η⁻¹*x) := by
  rw [ContDiffBump.normed_def,angleBump_scale,angleBump_integral_scale,ContDiffBump.normed_def]
  ring
theorem angleBump_normed_iteratedDeriv (η : ℝ) (hη : 0 < η) (j : ℕ) (x : ℝ) :
    iteratedDeriv j ((angleBump η hη).normed volume) x =
      η⁻¹*(η⁻¹)^j*iteratedDeriv j ((angleBump 1 zero_lt_one).normed volume) (η⁻¹*x) := by
  have he : (angleBump η hη).normed volume = fun x =>
      η⁻¹*(angleBump 1 zero_lt_one).normed volume (η⁻¹*x) := funext (angleBump_normed_scale η hη)
  rw [he,iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul (angleBump 1 zero_lt_one).contDiff_normed]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngleMaskDerivatives
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory Function ContinuousLinearMap
open scoped Convolution Topology ContDiff
theorem compactSupport_iteratedDeriv {f : ℝ → ℝ} (hf : HasCompactSupport f) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j f) := by
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
theorem iteratedDeriv_convolution_left {f g : ℝ → ℝ}
    (hfc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (hg : LocallyIntegrable g volume)
    (j : ℕ) :
    iteratedDeriv j (f ⋆[lsmul ℝ ℝ,volume] g) =
      iteratedDeriv j f ⋆[lsmul ℝ ℝ,volume] g := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    have hd : ContDiff ℝ 1 (iteratedDeriv j f) :=
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp
        (hf.of_le (by exact_mod_cast (le_top : (j+1:ℕ∞) ≤ ⊤)) : ContDiff ℝ (j+1:ℕ) f)).2
    funext x
    simpa only [iteratedDeriv_succ] using
      ((compactSupport_iteratedDeriv hfc j).hasDerivAt_convolution_left
        (lsmul ℝ ℝ) hd hg x).deriv
public noncomputable def angleDerivativeConstant (j : ℕ) : ℝ :=
  ∫ x : ℝ, ‖iteratedDeriv j ((angleBump 1 zero_lt_one).normed volume) x‖
theorem angleDerivativeConstant_nonneg (j : ℕ) : 0 ≤ angleDerivativeConstant j :=
  integral_nonneg (fun _ => norm_nonneg _)
theorem angleBump_derivative_L1 (η : ℝ) (hη : 0 < η) (j : ℕ) :
    (∫ x : ℝ, ‖iteratedDeriv j ((angleBump η hη).normed volume) x‖) =
      (η⁻¹)^j*angleDerivativeConstant j := by
  simp_rw [angleBump_normed_iteratedDeriv η hη j,norm_mul,Real.norm_eq_abs,abs_pow,
    abs_inv,abs_of_pos hη]
  rw [integral_const_mul,Measure.integral_comp_inv_mul_left
    (fun y : ℝ => |iteratedDeriv j ((angleBump 1 zero_lt_one).normed volume) y|) η]
  simp only [abs_of_pos hη,smul_eq_mul,angleDerivativeConstant,Real.norm_eq_abs]
  field_simp
theorem smoothAngleMask_derivative_bound (G : Set ℝ) (η : ℝ) (hη : 0 < η) (j : ℕ) (x : ℝ) :
    ‖iteratedDeriv j (smoothAngleMask G η hη) x‖ ≤
      (η⁻¹)^j*angleDerivativeConstant j := by
  rw [smoothAngleMask,iteratedDeriv_convolution_left
    (angleBump η hη).hasCompactSupport_normed (angleBump η hη).contDiff_normed
    (thickenedIndicator_locallyIntegrable G η),← angleBump_derivative_L1 η hη j]
  apply norm_integral_le_of_norm_le
  · exact (ContDiff.continuous_iteratedDeriv' j (angleBump η hη).contDiff_normed).integrable_of_hasCompactSupport
      (compactSupport_iteratedDeriv (angleBump η hη).hasCompactSupport_normed j) |>.norm
  · filter_upwards [] with t
    simp only [lsmul_apply,smul_eq_mul,norm_mul]
    have hb := thickenedIndicator_bounds G η (x-t)
    simp only [Real.norm_eq_abs,abs_of_nonneg hb.1]
    exact (mul_le_mul_of_nonneg_left hb.2 (abs_nonneg _)).trans_eq (mul_one _)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualAngleMasks
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
public noncomputable def sourceTestMask (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) : ℝ → ℝ :=
  smoothAngleMask (sourceUnitDirection ⁻¹' G) (d/100) (by positivity)
theorem sourceTestMask_contDiff (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) :
    ContDiff ℝ ∞ (sourceTestMask G d hd) := smoothAngleMask_contDiff _ _ _
theorem sourceTestMask_bounds (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) (θ : ℝ) :
    0 ≤ sourceTestMask G d hd θ ∧ sourceTestMask G d hd θ ≤ 1 := smoothAngleMask_bounds _ _ _ _
theorem sourceTestMask_eq_one (G : Set UnitCircle) (d : ℝ) (hd : 0 < d)
    {θ : ℝ} (hθ : sourceUnitDirection θ ∈ G) : sourceTestMask G d hd θ = 1 :=
  smoothAngleMask_eq_one _ _ _ hθ
theorem sourceTestMask_derivatives (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) (j : ℕ) (θ : ℝ) :
    ‖iteratedDeriv j (sourceTestMask G d hd) θ‖ ≤
      ((100:ℝ)^j*angleDerivativeConstant j)*(d⁻¹)^j := by
  apply (smoothAngleMask_derivative_bound _ _ _ _ _).trans_eq
  rw [inv_div,div_eq_mul_inv,mul_pow]
  ring
theorem sourceTestMask_support_transfer {G H : Set UnitCircle} {d : ℝ} (hd : 0 < d)
    (htransfer : ∀ (dir : UnitCircle), dir ∈ G → ∀ dir' : UnitCircle, dist (dir:Plane) (dir':Plane) ≤ d → dir' ∈ H) :
    tsupport (sourceTestMask G d hd) ⊆ sourceUnitDirection ⁻¹' H := by
  intro θ hθ
  obtain ⟨φ,hφ,hclose⟩ := mem_thickening_iff.mp (smoothAngleMask_tsupport _ _ _ hθ)
  apply htransfer (sourceUnitDirection φ) hφ (sourceUnitDirection θ)
  change dist (sourceDirection φ) (sourceDirection θ) ≤ d
  have hh := sourceDirection_dist_le φ θ
  rw [dist_comm θ φ] at hclose
  exact hh.trans (by linarith only [hclose, hd])
public noncomputable def sourceParallelMask (N : ℕ) (sig : ℝ) (J i : ℕ)
    (Q : DyadicSquare) (ρ : Measure Plane) (g p : ℕ) (P : CellPath) (T : ℝ) : ℝ → ℝ :=
  sourceTestMask (parallelGoodSet Q ρ g p P (sourceAngularWidth N sig J i p) T)
    (sourceAngularRadius N sig (p-g)) (sourceAngularRadius_pos _ _ _)
public noncomputable def sourceProjectionMask (N : ℕ) (sig : ℝ) (J i : ℕ)
    (Q : DyadicSquare) (ρ : Measure Plane) (p u : ℕ) (P : CellPath) (T : ℝ) : ℝ → ℝ :=
  sourceTestMask (projectionGoodSet Q ρ p u P (sourceAngularWidth N sig J i u) T)
    (sourceAngularRadius N sig (u-p)) (sourceAngularRadius_pos _ _ _)
theorem uniform_parallel_mask_support {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare) (ρ : Measure Plane),
      ∀ g p : ℕ, g ≤ p → ∀ (P : CellPath) (i : ℕ) (T : ℝ),
      tsupport (sourceParallelMask N sig J i Q ρ g p P T) ⊆
        sourceUnitDirection ⁻¹' parallelGoodSet Q ρ g p P (sourceAngularWidth N sig J (i+1) p) T := by
  obtain ⟨N₀,hN₀⟩ := uniform_parallel_width_transfer hsig hJ (C₀ := 1) zero_le_one
  refine ⟨N₀,?_⟩
  intro N hN Q ρ g p hgp P i T
  apply sourceTestMask_support_transfer
  intro dir hdir dir' hdist
  change (parallelTestCount Q ρ g p P (sourceAngularWidth N sig J (i+1) p) (dir':Plane):ℝ) ≤ T
  exact (Nat.cast_le.mpr (hN₀ N hN Q ρ g p hgp P i dir dir' (by simpa using hdist))).trans hdir
theorem uniform_projection_mask_support {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare), Q.side = 1 → ∀ (ρ : Measure Plane),
      ∀ p u : ℕ, p ≤ u → ∀ P : CellPath, P.length = p → ∀ (i : ℕ) (T : ℝ),
      tsupport (sourceProjectionMask N sig J i Q ρ p u P T) ⊆
        sourceUnitDirection ⁻¹' projectionGoodSet Q ρ p u P (sourceAngularWidth N sig J (i+1) u) T := by
  obtain ⟨N₀,hN₀⟩ := uniform_projection_width_transfer hsig hJ (C₀ := 1) zero_le_one
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ p u hpu P hP i T
  apply sourceTestMask_support_transfer
  intro dir hdir dir' hdist
  change (projectionTestCount Q ρ p u P (sourceAngularWidth N sig J (i+1) u) (dir':Plane):ℝ) ≤ T
  exact (Nat.cast_le.mpr (hN₀ N hN Q hQ ρ p u hpu P hP i dir dir' (by simpa using hdist))).trans hdir
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CircleMaskCoordinates
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
public noncomputable def sourceAngle (dir : UnitCircle) : ℝ :=
  Complex.arg (Complex.orthonormalBasisOneI.repr.symm (dir:Plane))
theorem measurable_sourceAngle : Measurable sourceAngle := by
  unfold sourceAngle
  exact Complex.measurable_arg.comp
    (Complex.orthonormalBasisOneI.repr.symm.continuous.measurable.comp continuous_subtype_val.measurable)
theorem sourceUnitDirection_sourceAngle (dir : UnitCircle) :
    sourceUnitDirection (sourceAngle dir) = dir := by
  apply Subtype.ext
  let z := Complex.orthonormalBasisOneI.repr.symm (dir:Plane)
  have hn : ‖z‖ = 1 := (Complex.orthonormalBasisOneI.repr.symm.norm_map _).trans dir.property
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  rw [hn,one_mul] at hc hs
  change Complex.orthonormalBasisOneI.repr
    ((Real.cos (Complex.arg z):ℂ)+(Real.sin (Complex.arg z):ℂ)*Complex.I) = _
  rw [hc,hs,Complex.re_add_im]
  exact Complex.orthonormalBasisOneI.repr.apply_symm_apply _
theorem sourceAngle_sourceUnitDirection (θ : ℝ) :
    sourceAngle (sourceUnitDirection θ) =
      Complex.arg ((Real.cos θ:ℂ)+(Real.sin θ:ℂ)*Complex.I) := by
  simp only [sourceAngle,sourceUnitDirection,sourceDirection,LinearIsometryEquiv.symm_apply_apply]
theorem sourceTestMask_periodic (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) :
    Function.Periodic (sourceTestMask G d hd) (2*Real.pi) := by
  apply smoothAngleMask_periodic
  intro θ
  have he : sourceUnitDirection (θ+2*Real.pi) = sourceUnitDirection θ := by
    apply Subtype.ext
    simp only [sourceUnitDirection,sourceDirection,Real.cos_add_two_pi,Real.sin_add_two_pi]
  simp only [mem_preimage,he]
public noncomputable def circleTestMask (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) : UnitCircle → ℝ :=
  fun dir => sourceTestMask G d hd (sourceAngle dir)
theorem measurable_circleTestMask (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) :
    Measurable (circleTestMask G d hd) :=
  (sourceTestMask_contDiff G d hd).continuous.measurable.comp measurable_sourceAngle
theorem circleTestMask_bounds (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) (dir : UnitCircle) :
    0 ≤ circleTestMask G d hd dir ∧ circleTestMask G d hd dir ≤ 1 := sourceTestMask_bounds _ _ _ _
theorem circleTestMask_eq_one (G : Set UnitCircle) (d : ℝ) (hd : 0 < d)
    {dir : UnitCircle} (hdir : dir ∈ G) : circleTestMask G d hd dir = 1 := by
  apply sourceTestMask_eq_one
  simpa only [sourceUnitDirection_sourceAngle] using hdir
theorem circleTestMask_comp (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) (θ : ℝ) :
    circleTestMask G d hd (sourceUnitDirection θ) = sourceTestMask G d hd θ := by
  unfold circleTestMask
  rw [sourceAngle_sourceUnitDirection]
  have he := Complex.arg_cos_add_sin_mul_I_sub θ
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin] at he
  rw [sub_eq_iff_eq_add] at he
  rw [he]
  have hp := (sourceTestMask_periodic G d hd).int_mul ⌊(Real.pi-θ)/(2*Real.pi)⌋
  simpa only [mul_comm,add_comm] using hp θ
theorem circleTestMask_angular_contDiff (G : Set UnitCircle) (d : ℝ) (hd : 0 < d) :
    ContDiff ℝ ∞ (fun θ => circleTestMask G d hd (sourceUnitDirection θ)) := by
  simpa only [circleTestMask_comp] using sourceTestMask_contDiff G d hd
theorem circleTestMask_failure_le (G : Set UnitCircle) (hG : MeasurableSet G)
    (d : ℝ) (hd : 0 < d) :
    sourceArcLength {dir | circleTestMask G d hd dir ≠ 1} ≤ sourceArcLength Gᶜ := by
  rw [measure_eq_iInf {dir | circleTestMask G d hd dir ≠ 1}]
  refine iInf_le_of_le Gᶜ (iInf_le_of_le ?_ (iInf_le_of_le hG.compl le_rfl))
  intro dir hdir hmem
  exact hdir (circleTestMask_eq_one G d hd hmem)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CircleMaskSupport
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
public noncomputable def circleAntipode (dir : UnitCircle) : UnitCircle :=
  ⟨-(dir:Plane),by simpa using dir.property⟩
theorem sourceUnitDirection_add_pi (θ : ℝ) :
    sourceUnitDirection (θ+Real.pi) = circleAntipode (sourceUnitDirection θ) := by
  apply Subtype.ext
  exact sourceDirection_add_pi θ
theorem circleTestMask_antipodal {G : Set UnitCircle}
    (hG : ∀ dir : UnitCircle, circleAntipode dir ∈ G ↔ dir ∈ G)
    (d : ℝ) (hd : 0 < d) (dir : UnitCircle) :
    circleTestMask G d hd (circleAntipode dir) = circleTestMask G d hd dir := by
  have hp : Function.Periodic (sourceTestMask G d hd) Real.pi := by
    apply smoothAngleMask_periodic
    intro θ
    simpa only [mem_preimage,sourceUnitDirection_add_pi] using hG (sourceUnitDirection θ)
  rw [← sourceUnitDirection_sourceAngle dir,← sourceUnitDirection_add_pi,
    circleTestMask_comp,circleTestMask_comp,hp]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SpatialAnchorMasks
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
public noncomputable def occupiedAnchorPaths (Q : DyadicSquare) (ρ : Measure Plane) (n : ℕ) : Finset CellPath := by
  classical
  exact (dyadicPaths n).filter fun P => 0 < ρ (Q.descendant P).carrier
public noncomputable def spatialAnchorMask (Q : DyadicSquare) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) (x : Plane) (dir : UnitCircle) : ℝ := by
  classical
  exact ∑ P ∈ occupiedAnchorPaths Q ρ n,
    if x ∈ (Q.descendant P).carrier then circleTestMask (G P) d hd dir else 0
theorem spatialAnchorMask_eq (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) {P : CellPath}
    (hP : P ∈ occupiedAnchorPaths Q ρ n) {x : Plane} (hx : x ∈ (Q.descendant P).carrier)
    (dir : UnitCircle) : spatialAnchorMask Q ρ n G d hd x dir = circleTestMask (G P) d hd dir := by
  classical
  unfold spatialAnchorMask
  rw [Finset.sum_eq_single P]
  · simp [hx]
  · intro c hc hcP
    have hdj := Q.descendants_disjoint hQ
      (((mem_dyadicPaths n c).mp (Finset.mem_filter.mp hc).1).trans
        ((mem_dyadicPaths n P).mp (Finset.mem_filter.mp hP).1).symm) hcP
    have hx' : x ∉ (Q.descendant c).carrier := fun h => Set.disjoint_left.mp hdj h hx
    simp [hx']
  · intro h; exact (h hP).elim
theorem spatialAnchorMask_zero (Q : DyadicSquare) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) {x : Plane}
    (hx : ∀ P ∈ occupiedAnchorPaths Q ρ n, x ∉ (Q.descendant P).carrier) (dir : UnitCircle) :
    spatialAnchorMask Q ρ n G d hd x dir = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro P hP
  simp [hx P hP]
theorem spatialAnchorMask_bounds (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) (x : Plane) (dir : UnitCircle) :
    0 ≤ spatialAnchorMask Q ρ n G d hd x dir ∧ spatialAnchorMask Q ρ n G d hd x dir ≤ 1 := by
  by_cases hx : ∃ P ∈ occupiedAnchorPaths Q ρ n, x ∈ (Q.descendant P).carrier
  · obtain ⟨P,hP,hx⟩ := hx
    rw [spatialAnchorMask_eq Q hQ ρ n G d hd hP hx]
    exact circleTestMask_bounds _ _ _ _
  · push Not at hx
    rw [spatialAnchorMask_zero Q ρ n G d hd hx]
    norm_num
theorem measurable_spatialAnchorMask (Q : DyadicSquare) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) :
    Measurable (fun z : Plane × UnitCircle => spatialAnchorMask Q ρ n G d hd z.1 z.2) := by
  classical
  apply Finset.measurable_sum
  intro P _
  exact Measurable.ite ((Q.descendant P).measurable.preimage measurable_fst)
    ((measurable_circleTestMask _ _ _).comp measurable_snd) measurable_const
theorem spatialAnchorMask_contDiff (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) (x : Plane) :
    ContDiff ℝ ∞ (fun θ => spatialAnchorMask Q ρ n G d hd x (sourceUnitDirection θ)) := by
  by_cases hx : ∃ P ∈ occupiedAnchorPaths Q ρ n, x ∈ (Q.descendant P).carrier
  · obtain ⟨P,hP,hx⟩ := hx
    simpa only [spatialAnchorMask_eq Q hQ ρ n G d hd hP hx] using circleTestMask_angular_contDiff (G P) d hd
  · push Not at hx
    simp only [spatialAnchorMask_zero Q ρ n G d hd hx]
    exact contDiff_const
theorem ae_occupied_anchor (Q : DyadicSquare) (ρ : Measure Plane) (hcarry : ρ Q.carrierᶜ = 0) (n : ℕ) :
    ∀ᵐ x ∂ρ, ∃ P ∈ occupiedAnchorPaths Q ρ n, x ∈ (Q.descendant P).carrier := by
  have hroot : ∀ᵐ x ∂ρ, x ∈ Q.carrier := ae_iff.mpr hcarry
  have hz : ∀ᵐ x ∂ρ, ∀ P : CellPath, ρ (Q.descendant P).carrier = 0 → x ∉ (Q.descendant P).carrier := by
    apply ae_all_iff.mpr
    intro P
    by_cases h : ρ (Q.descendant P).carrier = 0
    · filter_upwards [show ∀ᵐ x ∂ρ, x ∉ (Q.descendant P).carrier from by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using h] with x hx
      exact fun _ => hx
    · exact Filter.Eventually.of_forall (fun _ h' => (h h').elim)
  filter_upwards [hroot,hz] with x hx hzero
  obtain ⟨P,hP,hx⟩ := Q.mem_descendant_at_depth n hx
  refine ⟨P,Finset.mem_filter.mpr ⟨hP,?_⟩,hx⟩
  exact bot_lt_iff_ne_bot.mpr (fun he => hzero P he hx)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.InteriorPolicy
section
namespace OAI
namespace PlanarFalconer
public noncomputable def finiteArgmin (S : Finset ℕ) (f : ℕ → ℝ) : ℕ :=
  if h : S.Nonempty then Classical.choose (Finset.exists_mem_eq_inf' h f) else 0
theorem finiteArgmin_spec {S : Finset ℕ} (hS : S.Nonempty) (f : ℕ → ℝ) :
    finiteArgmin S f ∈ S ∧ ∀ j ∈ S, f (finiteArgmin S f) ≤ f j := by
  rw [finiteArgmin,dif_pos hS]
  have hs := Classical.choose_spec (Finset.exists_mem_eq_inf' hS f)
  refine ⟨hs.1,?_⟩
  intro j hj
  rw [← hs.2]
  exact Finset.inf'_le f hj
public def policyBlock (N q k : ℕ) : Finset ℕ := Finset.Ico (k*q) (min ((k+1)*q) (N+1))
public noncomputable def policyRepresentative (A : ℕ → ℝ) (N q k : ℕ) : ℕ :=
  finiteArgmin (policyBlock N q k) A
public def policyBlocks (N q a t : ℕ) : Finset ℕ :=
  (Finset.range (N/q+1)).filter fun k => a+q ≤ k*q ∧ (k+1)*q ≤ t-q+1
public noncomputable def policyKey (A : ℕ → ℝ) (N q a t : ℕ) : ℕ :=
  finiteArgmin (policyBlocks N q a t) (fun k => A (policyRepresentative A N q k))
public noncomputable def policyDepth (A : ℕ → ℝ) (N q a t : ℕ) : ℕ :=
  policyRepresentative A N q (policyKey A N q a t)
theorem policyBlock_nonempty {N q k : ℕ} (hq : 0 < q) (hk : k*q ≤ N) :
    (policyBlock N q k).Nonempty := by
  apply Finset.nonempty_Ico.mpr
  have he : (k+1)*q = k*q+q := by ring
  omega
theorem policyRepresentative_spec (A : ℕ → ℝ) {N q k : ℕ} (hq : 0 < q) (hk : k*q ≤ N) :
    k*q ≤ policyRepresentative A N q k ∧ policyRepresentative A N q k < (k+1)*q ∧
      policyRepresentative A N q k ≤ N ∧
      ∀ n ∈ policyBlock N q k, A (policyRepresentative A N q k) ≤ A n := by
  have hh := finiteArgmin_spec (policyBlock_nonempty hq hk) A
  have hm := Finset.mem_Ico.mp hh.1
  refine ⟨hm.1,lt_of_lt_of_le hm.2 (min_le_left _ _),?_,hh.2⟩
  exact Nat.le_of_lt_succ (lt_of_lt_of_le hm.2 (min_le_right _ _))
theorem policyBlocks_mem {N q a t k : ℕ} (h : k ∈ policyBlocks N q a t) :
    k ≤ N/q ∧ a+q ≤ k*q ∧ (k+1)*q ≤ t-q+1 := by
  obtain ⟨hk,hl,hr⟩ := Finset.mem_filter.mp h
  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hk),hl,hr⟩
theorem policy_left_block {N q a t : ℕ} (hq : 0 < q) (ht : t ≤ N) (hwide : a+100*q < t) :
    ∃ k ∈ policyBlocks N q a t, k*q ≤ a+2*q := by
  let k := (a+2*q-1)/q
  have hlo := Nat.div_mul_le_self (a+2*q-1) q
  have hhi := Nat.lt_mul_div_succ (a+2*q-1) hq
  have hprod : (k+1)*q = k*q+q := by ring
  change k*q ≤ a+2*q-1 at hlo
  have hceil : a+q ≤ k*q := by
    rw [Nat.mul_comm q] at hhi
    change a+2*q-1 < (k+1)*q at hhi
    omega
  have hend : (k+1)*q ≤ t-q+1 := by omega
  have hkn : k*q ≤ N := by omega
  refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,hceil,hend⟩,by omega⟩
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hq).mpr hkn)
theorem policy_right_block {N q a t : ℕ} (hq : 0 < q) (ht : t ≤ N) (hwide : a+100*q < t) :
    ∃ k ∈ policyBlocks N q a t, t-2*q ≤ (k+1)*q-1 := by
  let j := (t-q+1)/q
  have hj : 0 < j := Nat.div_pos (by omega) hq
  have hlo := Nat.div_mul_le_self (t-q+1) q
  have hhi := Nat.lt_mul_div_succ (t-q+1) hq
  change j*q ≤ t-q+1 at hlo
  rw [Nat.mul_comm q] at hhi
  change t-q+1 < (j+1)*q at hhi
  have hmul : (j+1)*q = j*q+q := by ring
  have he : (j-1+1)*q = j*q := by rw [Nat.sub_add_cancel hj]
  have he' : (j-1)*q+q = j*q := by simpa only [Nat.add_mul,one_mul] using he
  have hleft : a+q ≤ (j-1)*q := by omega
  have hkn : (j-1)*q ≤ N := by omega
  refine ⟨j-1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,hleft,by omega⟩,by omega⟩
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hq).mpr hkn)
theorem policyBlocks_nonempty {N q a t : ℕ} (hq : 0 < q) (ht : t ≤ N) (hwide : a+100*q < t) :
    (policyBlocks N q a t).Nonempty := by
  obtain ⟨k,hk,_⟩ := policy_left_block hq ht hwide
  exact ⟨k,hk⟩
theorem policyDepth_minimizes (A : ℕ → ℝ) {N q a t n : ℕ} (hq : 0 < q)
    (hne : (policyBlocks N q a t).Nonempty) (hn : n ≤ N)
    (hblock : n/q ∈ policyBlocks N q a t) : A (policyDepth A N q a t) ≤ A n := by
  have hkey := finiteArgmin_spec hne (fun k => A (policyRepresentative A N q k))
  have hcell : n ∈ policyBlock N q (n/q) := by
    apply Finset.mem_Ico.mpr
    have hlo := Nat.div_mul_le_self n q
    have hhi := Nat.lt_mul_div_succ n hq
    rw [Nat.mul_comm q] at hhi
    exact ⟨hlo,lt_min hhi (Nat.lt_succ_of_le hn)⟩
  exact (hkey.2 _ hblock).trans
    ((policyRepresentative_spec A hq ((Nat.div_mul_le_self n q).trans hn)).2.2.2 n hcell)
theorem policyDepth_interior (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q)
    (hne : (policyBlocks N q a t).Nonempty) :
    a+q ≤ policyDepth A N q a t ∧ policyDepth A N q a t ≤ t-q := by
  have hkey := (finiteArgmin_spec hne (fun k => A (policyRepresentative A N q k))).1
  have hb := policyBlocks_mem hkey
  have hrep := policyRepresentative_spec A hq ((Nat.le_div_iff_mul_le hq).mp hb.1)
  exact ⟨hb.2.1.trans hrep.1,Nat.le_of_lt_succ (hrep.2.1.trans_le hb.2.2)⟩
theorem policy_move_length (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q)
    (hne : (policyBlocks N q a t).Nonempty) :
    let p := policyDepth A N q a t
    let l := min (p-a) (t-p)
    q ≤ l ∧ a ≤ p-l ∧ p+l ≤ t := by
  have hh := policyDepth_interior A hq hne
  dsimp only
  omega
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PolicyInteriorInterval
section
namespace OAI
namespace PlanarFalconer
theorem policy_blocks_order_convex {N q a t j k l : ℕ}
    (hj : j ∈ policyBlocks N q a t) (hl : l ∈ policyBlocks N q a t)
    (hjk : j ≤ k) (hkl : k ≤ l) : k ∈ policyBlocks N q a t := by
  have hj' := policyBlocks_mem hj
  have hl' := policyBlocks_mem hl
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_,?_⟩
  · exact hj'.2.1.trans (Nat.mul_le_mul_right q hjk)
  · exact (Nat.mul_le_mul_right q (Nat.add_le_add_right hkl 1)).trans hl'.2.2
theorem policy_interior_interval (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q)
    (ht : t ≤ N) (hwide : a+100*q < t) :
    ∃ l u : ℕ, l ≤ a+2*q ∧ t ≤ u+2*q ∧
      l ≤ policyDepth A N q a t ∧ policyDepth A N q a t ≤ u ∧
      ∀ n, l ≤ n → n ≤ u → A (policyDepth A N q a t) ≤ A n := by
  let S := policyBlocks N q a t
  have hS : S.Nonempty := policyBlocks_nonempty hq ht hwide
  let j := S.min' hS
  let k := S.max' hS
  have hj : j ∈ S := S.min'_mem hS
  have hk : k ∈ S := S.max'_mem hS
  have hj' := policyBlocks_mem hj
  have hk' := policyBlocks_mem hk
  have hkpos : 0 < (k+1)*q := Nat.mul_pos (by omega) hq
  have huN : (k+1)*q-1 ≤ N := by omega
  obtain ⟨j₀,hj₀,hleft⟩ := policy_left_block hq ht hwide
  obtain ⟨k₀,hk₀,hright⟩ := policy_right_block hq ht hwide
  have hjj₀ : j ≤ j₀ := S.min'_le j₀ hj₀
  have hk₀k : k₀ ≤ k := S.le_max' k₀ hk₀
  have hlower : j*q ≤ a+2*q := (Nat.mul_le_mul_right q hjj₀).trans hleft
  have hupper : t ≤ ((k+1)*q-1)+2*q := by
    have hh := Nat.mul_le_mul_right q (Nat.add_le_add_right hk₀k 1)
    omega
  let key := policyKey A N q a t
  have hkey : key ∈ S := (finiteArgmin_spec hS (fun j => A (policyRepresentative A N q j))).1
  have hkeylo : j ≤ key := S.min'_le key hkey
  have hkeyhi : key ≤ k := S.le_max' key hkey
  have hrep := policyRepresentative_spec A hq
    ((Nat.le_div_iff_mul_le hq).mp (policyBlocks_mem hkey).1)
  have hplo : j*q ≤ policyDepth A N q a t := (Nat.mul_le_mul_right q hkeylo).trans hrep.1
  have hphi : policyDepth A N q a t ≤ (k+1)*q-1 := by
    have hh := hrep.2.1.trans_le (Nat.mul_le_mul_right q (Nat.add_le_add_right hkeyhi 1))
    exact Nat.le_sub_one_of_lt hh
  refine ⟨j*q,(k+1)*q-1,hlower,hupper,hplo,hphi,?_⟩
  intro n hnlo hnhi
  have hnN : n ≤ N := hnhi.trans huN
  have hjn : j ≤ n/q := (Nat.le_div_iff_mul_le hq).mpr hnlo
  have hnk : n/q ≤ k := by
    have hh : n < (k+1)*q := by omega
    have hd := (Nat.div_lt_iff_lt_mul hq).mpr hh
    omega
  exact policyDepth_minimizes A hq hS hnN (policy_blocks_order_convex hj hk hjn hnk)
public noncomputable def policyRepresentatives (A : ℕ → ℝ) (N q : ℕ) : Finset ℕ :=
  (Finset.range (N/q+1)).image (policyRepresentative A N q)
theorem policy_representatives_card (A : ℕ → ℝ) (N q : ℕ) :
    (policyRepresentatives A N q).card ≤ N/q+1 :=
  Finset.card_image_le.trans (by simp)
theorem policyDepth_mem_representatives (A : ℕ → ℝ) {N q a t : ℕ}
    (hne : (policyBlocks N q a t).Nonempty) :
    policyDepth A N q a t ∈ policyRepresentatives A N q := by
  have hk := (finiteArgmin_spec hne (fun k => A (policyRepresentative A N q k))).1
  exact Finset.mem_image.mpr ⟨policyKey A N q a t,(Finset.mem_filter.mp hk).1,rfl⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PolicyDescriptors
section
namespace OAI
namespace PlanarFalconer
public inductive PolicyDescriptor where
  | parallel (g p : ℕ)
  | projection (p u : ℕ)
  deriving DecidableEq
public def descriptorAnchor : PolicyDescriptor → ℕ
  | .parallel _ p => p
  | .projection p _ => p
public def descriptorLength : PolicyDescriptor → ℕ
  | .parallel g p => p-g
  | .projection p u => u-p
public noncomputable def originDescriptors (A : ℕ → ℝ) (N q b u : ℕ) : Finset PolicyDescriptor :=
  let p := policyDepth A N q b u
  let l := min (p-b) (u-p)
  (Finset.Ico (p-l) p).image (fun g => PolicyDescriptor.parallel g p) ∪
    if b+u < 2*p then {PolicyDescriptor.projection p u} else ∅
public def policyOrigins (N q a t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N+1)).product (Finset.range (N+1))).filter fun z =>
    a ≤ z.1 ∧ z.2 ≤ t ∧ z.1+100*q < z.2
public noncomputable def policyDescriptorList (A : ℕ → ℝ) (N q a t : ℕ) : Finset PolicyDescriptor :=
  (policyOrigins N q a t).biUnion (fun z => originDescriptors A N q z.1 z.2)
theorem policyOrigins_mono {N q a a' t t' : ℕ} (ha : a ≤ a') (ht : t' ≤ t) :
    policyOrigins N q a' t' ⊆ policyOrigins N q a t := by
  intro z hz
  obtain ⟨hz,ha',ht',hwide⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz,ha.trans ha',ht'.trans ht,hwide⟩
theorem policyDescriptorList_mono (A : ℕ → ℝ) {N q a a' t t' : ℕ}
    (ha : a ≤ a') (ht : t' ≤ t) :
    policyDescriptorList A N q a' t' ⊆ policyDescriptorList A N q a t := by
  intro d hd
  obtain ⟨z,hz,hd⟩ := Finset.mem_biUnion.mp hd
  exact Finset.mem_biUnion.mpr ⟨z,policyOrigins_mono ha ht hz,hd⟩
theorem originDescriptor_anchor (A : ℕ → ℝ) {N q b u : ℕ} {d : PolicyDescriptor}
    (hd : d ∈ originDescriptors A N q b u) : descriptorAnchor d = policyDepth A N q b u := by
  obtain hd | hd := Finset.mem_union.mp hd
  · obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hd
    rfl
  · split_ifs at hd with h
    · have he := Finset.mem_singleton.mp hd
      subst d; rfl
    · simp at hd
theorem policyDescriptor_anchor_mem (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q)
    {d : PolicyDescriptor} (hd : d ∈ policyDescriptorList A N q a t) :
    descriptorAnchor d ∈ policyRepresentatives A N q := by
  obtain ⟨z,hz,hd⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨hz,_,_,hwide⟩ := Finset.mem_filter.mp hz
  have huN : z.2 ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hz).2)
  rw [originDescriptor_anchor A hd]
  exact policyDepth_mem_representatives A (policyBlocks_nonempty hq huN hwide)
theorem originDescriptor_length (A : ℕ → ℝ) {N q b u : ℕ} (hq : 0 < q)
    (huN : u ≤ N) (hwide : b+100*q < u) {d : PolicyDescriptor}
    (hd : d ∈ originDescriptors A N q b u) :
    0 < descriptorLength d ∧ b ≤ descriptorAnchor d-descriptorLength d ∧
      descriptorAnchor d+descriptorLength d ≤ u := by
  have hne := policyBlocks_nonempty hq huN hwide
  have hp := policyDepth_interior A hq hne
  have hl := policy_move_length A hq hne
  obtain hd | hd := Finset.mem_union.mp hd
  · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hd
    have hg := Finset.mem_Ico.mp hg
    dsimp only [descriptorLength,descriptorAnchor] at *
    omega
  · split_ifs at hd with h
    · have he := Finset.mem_singleton.mp hd
      subst d
      dsimp only [descriptorLength,descriptorAnchor]
      omega
    · simp at hd
theorem policyDescriptor_origin (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q)
    {d : PolicyDescriptor} (hd : d ∈ policyDescriptorList A N q a t) :
    ∃ b u : ℕ, a ≤ b ∧ u ≤ t ∧ b+100*q < u ∧
      descriptorAnchor d = policyDepth A N q b u ∧ 0 < descriptorLength d ∧
      b ≤ descriptorAnchor d-descriptorLength d ∧ descriptorAnchor d+descriptorLength d ≤ u := by
  obtain ⟨z,hz,hd⟩ := Finset.mem_biUnion.mp hd
  obtain ⟨hz,hb,hu,hwide⟩ := Finset.mem_filter.mp hz
  have huN : z.2 ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hz).2)
  exact ⟨z.1,z.2,hb,hu,hwide,originDescriptor_anchor A hd,
    originDescriptor_length A hq huN hwide hd⟩
theorem originDescriptors_card (A : ℕ → ℝ) {N q b u : ℕ} (hq : 0 < q)
    (huN : u ≤ N) (hwide : b+100*q < u) : (originDescriptors A N q b u).card ≤ N+1 := by
  classical
  have hp := policyDepth_interior A hq (policyBlocks_nonempty hq huN hwide)
  unfold originDescriptors
  apply (Finset.card_union_le _ _).trans
  have hfirst : ((Finset.Ico (policyDepth A N q b u-min (policyDepth A N q b u-b)
      (u-policyDepth A N q b u)) (policyDepth A N q b u)).image
      (fun g => PolicyDescriptor.parallel g (policyDepth A N q b u))).card ≤ N := by
    apply Finset.card_image_le.trans
    rw [Nat.card_Ico]
    omega
  split_ifs <;> simp only [Finset.card_singleton,Finset.card_empty] <;> omega
theorem policyDescriptorList_card (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q) :
    (policyDescriptorList A N q a t).card ≤ (N+1)^3 := by
  classical
  calc
    _ ≤ ∑ z ∈ policyOrigins N q a t, (originDescriptors A N q z.1 z.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ policyOrigins N q a t, (N+1) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hz,_,_,hwide⟩ := Finset.mem_filter.mp hz
      have huN := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hz).2)
      exact originDescriptors_card A hq huN hwide
    _ = (policyOrigins N q a t).card*(N+1) := by simp
    _ ≤ ((N+1)*(N+1))*(N+1) := by
      apply Nat.mul_le_mul_right
      exact (Finset.card_filter_le _ _).trans (by simp)
    _ = (N+1)^3 := by ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.DescriptorMasks
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
public def ValidDescriptor (N : ℕ) : PolicyDescriptor → Prop
  | .parallel g p => g ≤ p ∧ p ≤ N
  | .projection p u => p ≤ u ∧ u ≤ N
public noncomputable def descriptorGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : CellPath) : PolicyDescriptor → Set UnitCircle
  | .parallel g p => parallelGoodSet Q ρ g p P (sourceAngularWidth N sig J i p)
      (((2:ℝ)^N)^(height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) g p+2000*(lam+sig)))
  | .projection p u => projectionGoodSet Q ρ p u P (sourceAngularWidth N sig J i u)
      (((2:ℝ)^N)^(m u-m p+height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p u+2000*(lam+sig)))
public noncomputable def descriptorSpatialMask (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) : Plane → UnitCircle → ℝ :=
  spatialAnchorMask Q ρ (descriptorAnchor b) (fun P => descriptorGoodSet Q ρ m N lam sig J i P b)
    (sourceAngularRadius N sig (descriptorLength b)) (sourceAngularRadius_pos _ _ _)
public noncomputable def descriptorListMask (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset PolicyDescriptor)
    (x : Plane) (dir : UnitCircle) : ℝ :=
  ∏ b ∈ S, descriptorSpatialMask Q ρ m N lam sig J i b x dir
theorem measurable_descriptorGoodSet (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : CellPath) (b : PolicyDescriptor) :
    MeasurableSet (descriptorGoodSet Q ρ m N lam sig J i P b) := by
  cases b with
  | parallel g p => exact measurable_parallelGoodSet _ _ _ _ _ _ _
  | projection p u => exact measurable_projectionGoodSet _ _ _ _ _ _ _
theorem descriptorSpatialMask_bounds (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) (x : Plane) (dir : UnitCircle) :
    0 ≤ descriptorSpatialMask Q ρ m N lam sig J i b x dir ∧
      descriptorSpatialMask Q ρ m N lam sig J i b x dir ≤ 1 := spatialAnchorMask_bounds Q hQ _ _ _ _ _ _ _
theorem measurable_descriptorSpatialMask (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) :
    Measurable (fun z : Plane × UnitCircle => descriptorSpatialMask Q ρ m N lam sig J i b z.1 z.2) :=
  measurable_spatialAnchorMask _ _ _ _ _ _
theorem measurable_descriptorListMask (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset PolicyDescriptor) :
    Measurable (fun z : Plane × UnitCircle => descriptorListMask Q ρ m N lam sig J i S z.1 z.2) := by
  apply Finset.measurable_prod
  intro b _
  exact measurable_descriptorSpatialMask _ _ _ _ _ _ _ _ _
theorem descriptorListMask_bounds (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset PolicyDescriptor) (x : Plane) (dir : UnitCircle) :
    0 ≤ descriptorListMask Q ρ m N lam sig J i S x dir ∧
      descriptorListMask Q ρ m N lam sig J i S x dir ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun b _ => (descriptorSpatialMask_bounds Q hQ ρ m N lam sig J i b x dir).1)
  · exact Finset.prod_le_one (fun b _ => (descriptorSpatialMask_bounds Q hQ ρ m N lam sig J i b x dir).1)
      (fun b _ => (descriptorSpatialMask_bounds Q hQ ρ m N lam sig J i b x dir).2)
theorem descriptorGoodSet_exceptional (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J : ℕ)
    (ha : SourceAngularBounds Q ρ m N lam sig) {b : PolicyDescriptor} (hb : ValidDescriptor N b)
    {P : CellPath} (hP : P.length = descriptorAnchor b) :
    sourceArcLength (descriptorGoodSet Q ρ m N lam sig J 0 P b)ᶜ ≤
      ENNReal.ofReal (((2:ℝ)^N)^(-(lam+sig))) := by
  cases b with
  | parallel g p => simpa only [descriptorGoodSet,sourceAngularWidth_zero] using ha.parallel g p hb.1 hb.2 P hP
  | projection p u => simpa only [descriptorGoodSet,sourceAngularWidth_zero] using ha.projection p u hb.1 hb.2 P hP
theorem policyDescriptor_valid (A : ℕ → ℝ) {N q a t : ℕ} (hq : 0 < q) (ht : t ≤ N)
    {b : PolicyDescriptor} (hb : b ∈ policyDescriptorList A N q a t) : ValidDescriptor N b := by
  obtain ⟨s,u,_,hut,_,_,hpos,_,hbound⟩ := policyDescriptor_origin A hq hb
  cases b <;> simp only [descriptorLength,descriptorAnchor,ValidDescriptor] at hpos hbound ⊢ <;> omega
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.DescriptorMaskSymmetry
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff Topology
theorem descriptorGoodSet_antipodal (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : CellPath) (b : PolicyDescriptor) (dir : UnitCircle) :
    circleAntipode dir ∈ descriptorGoodSet Q ρ m N lam sig J i P b ↔
      dir ∈ descriptorGoodSet Q ρ m N lam sig J i P b := by
  cases b with
  | parallel g p =>
    change (parallelTestCount Q ρ g p P _ (-(dir:Plane)):ℝ) ≤ _ ↔ _
    rw [parallelTestCount_neg]
    rfl
  | projection p u =>
    change (projectionTestCount Q ρ p u P _ (-(dir:Plane)):ℝ) ≤ _ ↔ _
    rw [projectionTestCount_neg]
    rfl
theorem spatialAnchorMask_antipodal (Q : DyadicSquare) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d)
    (hG : ∀ P : CellPath, ∀ dir : UnitCircle, circleAntipode dir ∈ G P ↔ dir ∈ G P)
    (x : Plane) (dir : UnitCircle) :
    spatialAnchorMask Q ρ n G d hd x (circleAntipode dir) = spatialAnchorMask Q ρ n G d hd x dir := by
  classical
  unfold spatialAnchorMask
  apply Finset.sum_congr rfl
  intro P _
  rw [circleTestMask_antipodal (hG P)]
theorem descriptorSpatialMask_antipodal (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) (x : Plane) (dir : UnitCircle) :
    descriptorSpatialMask Q ρ m N lam sig J i b x (circleAntipode dir) =
      descriptorSpatialMask Q ρ m N lam sig J i b x dir :=
  spatialAnchorMask_antipodal Q ρ _ _ _ _ (fun P dir => descriptorGoodSet_antipodal Q ρ m N lam sig J i P b dir) x dir
theorem descriptorListMask_antipodal (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (S : Finset PolicyDescriptor) (x : Plane) (dir : UnitCircle) :
    descriptorListMask Q ρ m N lam sig J i S x (circleAntipode dir) =
      descriptorListMask Q ρ m N lam sig J i S x dir := by
  unfold descriptorListMask
  apply Finset.prod_congr rfl
  intro b _
  exact descriptorSpatialMask_antipodal Q ρ m N lam sig J i b x dir
theorem spatialAnchorMask_derivative_bound (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (n : ℕ)
    (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d) (x : Plane) (j : ℕ) (θ : ℝ) :
    ‖iteratedDeriv j (fun φ => spatialAnchorMask Q ρ n G d hd x (sourceUnitDirection φ)) θ‖ ≤
      ((100:ℝ)^j*angleDerivativeConstant j)*(d⁻¹)^j := by
  by_cases hx : ∃ P ∈ occupiedAnchorPaths Q ρ n, x ∈ (Q.descendant P).carrier
  · obtain ⟨P,hP,hx⟩ := hx
    simpa only [spatialAnchorMask_eq Q hQ ρ n G d hd hP hx,circleTestMask_comp] using
      sourceTestMask_derivatives (G P) d hd j θ
  · push Not at hx
    simp only [spatialAnchorMask_zero Q ρ n G d hd hx,iteratedDeriv_fun_const_zero,norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (angleDerivativeConstant_nonneg j)) (by positivity)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.NormalizedSymbolFactors
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
public noncomputable def symbolDerivativeConstant (B : ℕ) : ℝ :=
  1 + ∑ n ∈ Finset.range (B+1), (100:ℝ)^n * angleDerivativeConstant n
theorem symbolDerivativeConstant_one_le (B : ℕ) : 1 ≤ symbolDerivativeConstant B := by
  have : 0 ≤ ∑ n ∈ Finset.range (B+1), (100:ℝ)^n * angleDerivativeConstant n :=
    Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (angleDerivativeConstant_nonneg n)
  unfold symbolDerivativeConstant
  linarith
theorem symbolDerivativeConstant_dominates {B n : ℕ} (hn : n ≤ B) :
    (100:ℝ)^n * angleDerivativeConstant n ≤ symbolDerivativeConstant B := by
  have h := Finset.single_le_sum
    (fun i (_ : i ∈ Finset.range (B+1)) =>
      mul_nonneg (by positivity : 0 ≤ (100:ℝ)^i) (angleDerivativeConstant_nonneg i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  unfold symbolDerivativeConstant
  linarith
theorem iteratedDeriv_shift (f : ℝ → ℝ) (j k : ℕ) :
    iteratedDeriv j (iteratedDeriv k f) = iteratedDeriv (j+k) f := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedDeriv_succ,ih,Nat.succ_add,iteratedDeriv_succ]
theorem smooth_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
public noncomputable def normalizedMaskFactor (w : ℝ → ℝ) (d : ℝ) (k : ℕ) : ℝ → ℝ :=
  fun θ => d^k * iteratedDeriv k w θ
 theorem normalizedMaskFactor_contDiff {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (d : ℝ) (k : ℕ) : ContDiff ℝ ∞ (normalizedMaskFactor w d k) :=
  contDiff_const.mul (smooth_iteratedDeriv hw k)
 theorem normalizedMaskFactor_support (w : ℝ → ℝ) (d : ℝ) (k : ℕ) :
    tsupport (normalizedMaskFactor w d k) ⊆ tsupport w :=
  tsupport_mul_subset_right.trans (iteratedDeriv_tsupport k)
 theorem normalizedMaskFactor_derivative_bound {w : ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hzero : ∀ θ, ‖w θ‖ ≤ 1)
    (hall : ∀ n θ, ‖iteratedDeriv n w θ‖ ≤
      ((100:ℝ)^n*angleDerivativeConstant n)*(d⁻¹)^n)
    {B k j : ℕ} (hkj : k+j ≤ B) (θ : ℝ) :
    ‖iteratedDeriv j (normalizedMaskFactor w d k) θ‖ ≤
      (symbolDerivativeConstant B)^k * (symbolDerivativeConstant B*d⁻¹)^j := by
  have hA := symbolDerivativeConstant_one_le B
  have hA0 : 0 ≤ symbolDerivativeConstant B := le_trans zero_le_one hA
  unfold normalizedMaskFactor
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_shift]
  simp only [norm_mul, Real.norm_eq_abs, abs_pow, abs_of_pos hd]
  by_cases hz : j+k = 0
  · have hj : j = 0 := by omega
    have hk : k = 0 := by omega
    subst j; subst k
    simpa only [Nat.zero_add,pow_zero,one_mul,mul_one,iteratedDeriv_zero,Real.norm_eq_abs] using hzero θ
  · have hbudget : j+k ≤ B := by omega
    have hC : (100:ℝ)^(j+k)*angleDerivativeConstant (j+k) ≤
        symbolDerivativeConstant B^(j+k) := by
      apply (symbolDerivativeConstant_dominates hbudget).trans
      exact le_self_pow₀ hA (by omega)
    calc
      _ ≤ d^k * (((100:ℝ)^(j+k)*angleDerivativeConstant (j+k))*(d⁻¹)^(j+k)) :=
        mul_le_mul_of_nonneg_left (hall (j+k) θ) (by positivity)
      _ ≤ d^k * (symbolDerivativeConstant B^(j+k)*(d⁻¹)^(j+k)) := by gcongr
      _ = _ := by
        rw [pow_add,pow_add,mul_pow]
        have he : d^k*(d⁻¹)^k = 1 := by rw [← mul_pow,mul_inv_cancel₀ hd.ne',one_pow]
        calc
          _ = (d^k*(d⁻¹)^k) * (symbolDerivativeConstant B)^k *
              (symbolDerivativeConstant B)^j * (d⁻¹)^j := by ring
          _ = _ := by rw [he]; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.InheritedAngularSymbols
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
public noncomputable def descriptorAngleMask (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) (x : Plane) : ℝ → ℝ :=
  fun θ => descriptorSpatialMask Q ρ m N lam sig J i b x (sourceUnitDirection θ)
 theorem descriptorAngleMask_contDiff (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) (x : Plane) :
    ContDiff ℝ ∞ (descriptorAngleMask Q ρ m N lam sig J i b x) :=
  spatialAnchorMask_contDiff Q hQ _ _ _ _ _ _
 theorem descriptorAngleMask_norm_le_one (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) (x : Plane) (θ : ℝ) :
    ‖descriptorAngleMask Q ρ m N lam sig J i b x θ‖ ≤ 1 := by
  have hb := descriptorSpatialMask_bounds Q hQ ρ m N lam sig J i b x (sourceUnitDirection θ)
  simpa only [descriptorAngleMask,Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2
 theorem descriptorAngleMask_derivatives (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (b : PolicyDescriptor) (x : Plane) (j : ℕ) (θ : ℝ) :
    ‖iteratedDeriv j (descriptorAngleMask Q ρ m N lam sig J i b x) θ‖ ≤
      ((100:ℝ)^j*angleDerivativeConstant j)*(sourceAngularRadius N sig (descriptorLength b))⁻¹^j :=
  spatialAnchorMask_derivative_bound Q hQ _ _ _ _ _ _ _ _
public noncomputable def inheritedMaskProduct {ι : Type*} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → Plane) : ℝ → ℝ :=
  fun θ => ∏ a ∈ S, normalizedMaskFactor
    (descriptorAngleMask Q ρ m N lam sig J i (b a) (x a))
    (sourceAngularRadius N sig (descriptorLength (b a))) (k a) θ
 theorem inheritedMaskProduct_contDiff {ι : Type*} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → Plane) :
    ContDiff ℝ ∞ (inheritedMaskProduct S b k Q ρ m N lam sig J i x) := by
  apply contDiff_prod
  intro a _
  exact normalizedMaskFactor_contDiff (descriptorAngleMask_contDiff Q hQ ρ m N lam sig J i (b a) (x a)) _ _
 theorem inheritedMaskProduct_support {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ)
    (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → Plane) {a : ι} (ha : a ∈ S) (j : ℕ) :
    tsupport (iteratedDeriv j (inheritedMaskProduct S b k Q ρ m N lam sig J i x)) ⊆
      tsupport (descriptorAngleMask Q ρ m N lam sig J i (b a) (x a)) :=
  (product_iteratedDeriv_support S _ ha j).trans (normalizedMaskFactor_support _ _ _)
 theorem inheritedMaskProduct_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → Plane)
    (K j : ℕ) (hK : ∑ a ∈ S, k a ≤ K) (D : ℝ) (hD : 0 ≤ D)
    (hscale : ∀ a ∈ S, (sourceAngularRadius N sig (descriptorLength (b a)))⁻¹ ≤ D)
    (θ : ℝ) :
    ‖iteratedDeriv j (inheritedMaskProduct S b k Q ρ m N lam sig J i x) θ‖ ≤
      symbolDerivativeConstant (K+j)^(K+j) * ((S.card:ℝ)*D)^j := by
  let A := symbolDerivativeConstant (K+j)
  have hA : 1 ≤ A := symbolDerivativeConstant_one_le _
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hk (a : ι) (ha : a ∈ S) : k a ≤ K :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hK
  have hh := iteratedDeriv_product_bound S
    (fun a => normalizedMaskFactor (descriptorAngleMask Q ρ m N lam sig J i (b a) (x a))
      (sourceAngularRadius N sig (descriptorLength (b a))) (k a))
    (fun a => A^(k a)) (A*D) (mul_nonneg hA0 hD) j
    (fun _ _ => pow_nonneg hA0 _) (fun a _ => normalizedMaskFactor_contDiff
      (descriptorAngleMask_contDiff Q hQ ρ m N lam sig J i (b a) (x a)) _ _)
    (fun a ha n hn θ => (normalizedMaskFactor_derivative_bound (sourceAngularRadius_pos _ _ _)
      (descriptorAngleMask_norm_le_one Q hQ ρ m N lam sig J i (b a) (x a))
      (descriptorAngleMask_derivatives Q hQ ρ m N lam sig J i (b a) (x a))
      (Nat.add_le_add (hk a ha) hn) θ).trans (by
        change A^(k a)*(A*_ )^n ≤ _
        have hp := sourceAngularRadius_pos N sig (descriptorLength (b a))
        gcongr
        exact hscale a ha)) j le_rfl θ
  change ‖iteratedDeriv j (inheritedMaskProduct S b k Q ρ m N lam sig J i x) θ‖ ≤ _ at hh
  apply hh.trans
  rw [Finset.prod_pow_eq_pow_sum]
  calc
    _ ≤ A^K * ((S.card:ℝ)*(A*D))^j := by
      apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hK) (by positivity)
    _ = A^(K+j)*((S.card:ℝ)*D)^j := by rw [pow_add,mul_pow,mul_pow]; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.AnchorSymbolDropping
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
 theorem spatialAnchorMask_eq_on_child (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (n : ℕ) (G : CellPath → Set UnitCircle) (d : ℝ) (hd : 0 < d)
    (P : CellPath) (hn : n ≤ P.length) {x y : Plane}
    (hx : x ∈ (Q.descendant P).carrier) (hy : y ∈ (Q.descendant P).carrier) (dir : UnitCircle) :
    spatialAnchorMask Q ρ n G d hd x dir = spatialAnchorMask Q ρ n G d hd y dir := by
  classical
  have hp : (P.take n).length = n := by simp [List.length_take, Nat.min_eq_left hn]
  have hxP := Q.descendant_subset_take hQ P n hx
  have hyP := Q.descendant_subset_take hQ P n hy
  unfold spatialAnchorMask
  apply Finset.sum_congr rfl
  intro c hc
  have hlen : c.length = n := (mem_dyadicPaths n c).mp (Finset.mem_filter.mp hc).1
  by_cases he : c = P.take n
  · subst c; simp [hxP,hyP]
  · have hh := Q.descendants_disjoint hQ (hlen.trans hp.symm) he
    have hxc : x ∉ (Q.descendant c).carrier := fun h => Set.disjoint_left.mp hh h hxP
    have hyc : y ∉ (Q.descendant c).carrier := fun h => Set.disjoint_left.mp hh h hyP
    simp [hxc,hyc]
 theorem descriptorAngleMask_eq_on_child (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (b : PolicyDescriptor) (P : CellPath) (hb : descriptorAnchor b ≤ P.length)
    {x y : Plane} (hx : x ∈ (Q.descendant P).carrier) (hy : y ∈ (Q.descendant P).carrier) :
    descriptorAngleMask Q ρ m N lam sig J i b x = descriptorAngleMask Q ρ m N lam sig J i b y := by
  funext θ
  exact spatialAnchorMask_eq_on_child Q hQ ρ _ _ _ _ P hb hx hy _
 theorem inheritedMaskProduct_zero_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → Plane)
    (K : ℕ) (hK : ∑ a ∈ S, k a ≤ K) (θ : ℝ) :
    ‖inheritedMaskProduct S b k Q ρ m N lam sig J i x θ‖ ≤ symbolDerivativeConstant K^K := by
  let D := ∑ a ∈ S, (sourceAngularRadius N sig (descriptorLength (b a)))⁻¹
  have hp a : 0 ≤ (sourceAngularRadius N sig (descriptorLength (b a)))⁻¹ :=
    inv_nonneg.mpr (sourceAngularRadius_pos _ _ _).le
  have hD : 0 ≤ D := Finset.sum_nonneg (fun a _ => hp a)
  have hh := inheritedMaskProduct_bound S b k Q hQ ρ m N lam sig J i x K 0 hK D hD
    (fun a ha => Finset.single_le_sum (fun a _ => hp a) ha) θ
  simpa using hh
 theorem inheritedMaskProduct_split {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : CellPath)
    {x z : Plane} (hx : x ∈ (Q.descendant P).carrier) (hz : z ∈ (Q.descendant P).carrier) :
    inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x) =
      fun θ => inheritedMaskProduct (S.filter fun a => descriptorAnchor (b a) ≤ P.length)
        b k Q ρ m N lam sig J i (fun _ => z) θ *
      inheritedMaskProduct (S.filter fun a => P.length < descriptorAnchor (b a))
        b k Q ρ m N lam sig J i (fun _ => x) θ := by
  classical
  funext θ
  have he : inheritedMaskProduct (S.filter fun a => descriptorAnchor (b a) ≤ P.length)
      b k Q ρ m N lam sig J i (fun _ => x) θ =
      inheritedMaskProduct (S.filter fun a => descriptorAnchor (b a) ≤ P.length)
      b k Q ρ m N lam sig J i (fun _ => z) θ := by
    apply Finset.prod_congr rfl
    intro a ha
    have ha := (Finset.mem_filter.mp ha).2
    rw [descriptorAngleMask_eq_on_child Q hQ ρ m N lam sig J i (b a) P ha hx hz]
  rw [← he]
  unfold inheritedMaskProduct
  symm
  convert Finset.prod_filter_mul_prod_filter_not S (fun a => descriptorAnchor (b a) ≤ P.length)
    (fun a => normalizedMaskFactor (descriptorAngleMask Q ρ m N lam sig J i (b a) x)
      (sourceAngularRadius N sig (descriptorLength (b a))) (k a) θ) using 1
  simp
 theorem inheritedMaskProduct_removed_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : CellPath) (z : Plane)
    (K : ℕ) (hK : ∑ a ∈ S, k a ≤ K) (θ : ℝ) :
    ‖inheritedMaskProduct (S.filter fun a => descriptorAnchor (b a) ≤ P.length)
      b k Q ρ m N lam sig J i (fun _ => z) θ‖ ≤ symbolDerivativeConstant K^K := by
  apply inheritedMaskProduct_zero_bound _ _ _ Q hQ _ _ _ _ _ _ _ _ K _ θ
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.zero_le _)).trans hK
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularEnergyDropping
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
 theorem sourceAngularTransform_factor (ρ : Measure Plane) (X : Set Plane)
    (hX : MeasurableSet X) (M : ℝ) (b c : Plane → UnitCircle → ℂ) (a : UnitCircle → ℂ)
    (he : ∀ x ∈ X, ∀ ω, b x ω = a ω * c x ω) (r : ℝ) (ω : UnitCircle) :
    sourceAngularTransform ρ X M b r ω = a ω * sourceAngularTransform ρ X M c r ω := by
  unfold sourceAngularTransform
  have hh : (∫ x in X, Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (ω:Plane) x:ℂ))*b x ω ∂ρ) =
      ∫ x in X, a ω*(Complex.exp (Complex.I*(r:ℂ)*(inner ℝ (ω:Plane) x:ℂ))*c x ω) ∂ρ := by
    apply setIntegral_congr_fun hX
    intro x hx
    dsimp only
    rw [he x hx ω]
    ring
  rw [hh,integral_const_mul]
  simp only [Complex.real_smul]
  ring
 theorem sourceAngularMoment_le_of_enorm (U V : ℝ × UnitCircle → ℂ)
    (C : ℝ≥0∞) (hC : C ≠ ∞) (h : ∀ z, ‖U z‖ₑ ≤ C*‖V z‖ₑ) (r : ℝ) :
    sourceAngularMoment U r ≤ C^2 * sourceAngularMoment V r := by
  unfold sourceAngularMoment
  calc
    _ ≤ ∫⁻ ω, (C*‖V (r,ω)‖ₑ)^2 ∂sourceArcLength :=
      lintegral_mono (fun ω => pow_le_pow_left' (h (r,ω)) 2)
    _ = _ := by simp_rw [mul_pow]; exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top hC)
 theorem sourceAngularH_le_of_enorm (a v : ℝ) (Ψ : ℝ → ℝ)
    (U₁ U₂ V₁ V₂ : ℝ × UnitCircle → ℂ) (C₁ C₂ : ℝ≥0∞)
    (hC₁ : C₁ ≠ ∞) (hC₂ : C₂ ≠ ∞)
    (h₁ : ∀ z, ‖U₁ z‖ₑ ≤ C₁*‖V₁ z‖ₑ) (h₂ : ∀ z, ‖U₂ z‖ₑ ≤ C₂*‖V₂ z‖ₑ) :
    sourceAngularH a v Ψ U₁ U₂ ≤ (C₁^2*C₂^2)*sourceAngularH a v Ψ V₁ V₂ := by
  unfold sourceAngularH
  calc
    _ ≤ ENNReal.ofReal ((2:ℝ)^(2*(v-a))) * ∫⁻ r,
        (C₁^2*sourceAngularMoment V₁ r)*(C₂^2*sourceAngularMoment V₂ r)
          ∂sourceAngularShellMeasure v Ψ := by
      apply mul_le_mul_right
      apply lintegral_mono
      intro r
      exact mul_le_mul' (sourceAngularMoment_le_of_enorm U₁ V₁ C₁ hC₁ h₁ r)
        (sourceAngularMoment_le_of_enorm U₂ V₂ C₂ hC₂ h₂ r)
    _ = _ := by
      simp_rw [show ∀ r, (C₁^2*sourceAngularMoment V₁ r)*(C₂^2*sourceAngularMoment V₂ r) =
        (C₁^2*C₂^2)*(sourceAngularMoment V₁ r*sourceAngularMoment V₂ r) from fun r => by ring]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top hC₁) (ENNReal.pow_ne_top hC₂))]
      ring
public noncomputable def inheritedCircleSymbol {ι : Type*} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane) (ω : UnitCircle) : ℂ :=
  h x * (inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x) (sourceAngle ω):ℂ)
 theorem inherited_transform_drop {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : CellPath) (h : Plane → ℂ)
    {z : Plane} (hz : z ∈ (Q.descendant P).carrier) (M r : ℝ) (ω : UnitCircle) :
    sourceAngularTransform ρ (Q.descendant P).carrier M
      (inheritedCircleSymbol S b k Q ρ m N lam sig J i h) r ω =
      (inheritedMaskProduct (S.filter fun a => descriptorAnchor (b a) ≤ P.length)
        b k Q ρ m N lam sig J i (fun _ => z) (sourceAngle ω):ℂ) *
      sourceAngularTransform ρ (Q.descendant P).carrier M
        (inheritedCircleSymbol (S.filter fun a => P.length < descriptorAnchor (b a))
          b k Q ρ m N lam sig J i h) r ω := by
  apply sourceAngularTransform_factor ρ _ (Q.descendant P).measurable
  intro x hx ω
  unfold inheritedCircleSymbol
  rw [inheritedMaskProduct_split S b k Q hQ ρ m N lam sig J i P hx hz]
  simp only [Complex.ofReal_mul]
  ring
 theorem inherited_transform_drop_enorm {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ)
    (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (P : CellPath) (h : Plane → ℂ)
    (K : ℕ) (hK : ∑ a ∈ S, k a ≤ K) {z : Plane} (hz : z ∈ (Q.descendant P).carrier)
    (M r : ℝ) (ω : UnitCircle) :
    ‖sourceAngularTransform ρ (Q.descendant P).carrier M
      (inheritedCircleSymbol S b k Q ρ m N lam sig J i h) r ω‖ₑ ≤
      ENNReal.ofReal (symbolDerivativeConstant K^K) *
      ‖sourceAngularTransform ρ (Q.descendant P).carrier M
        (inheritedCircleSymbol (S.filter fun a => P.length < descriptorAnchor (b a))
          b k Q ρ m N lam sig J i h) r ω‖ₑ := by
  rw [inherited_transform_drop S b k Q hQ ρ m N lam sig J i P h hz, enorm_mul]
  apply mul_le_mul_left
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Complex.norm_real] using
    inheritedMaskProduct_removed_bound S b k Q hQ ρ m N lam sig J i P z K hK (sourceAngle ω)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.UniformSymbolScale
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
 theorem sourceAngularRadius_inv (N : ℕ) (sig : ℝ) (l : ℕ) :
    (sourceAngularRadius N sig l)⁻¹ = max 1 ((2:ℝ)^l*((2:ℝ)^N)^(-50*sig)) := by
  have hp : 0 < 1/(2:ℝ)^l*((2:ℝ)^N)^(50*sig) := by positivity
  have he : (1/(2:ℝ)^l*((2:ℝ)^N)^(50*sig))⁻¹ =
      (2:ℝ)^l*((2:ℝ)^N)^(-50*sig) := by
    rw [mul_inv_rev,inv_div,div_one,show -50*sig = -(50*sig) by ring,Real.rpow_neg (by positivity)]
    ring
  unfold sourceAngularRadius
  rcases le_total 1 (1/(2:ℝ)^l*((2:ℝ)^N)^(50*sig)) with h | h
  · rw [min_eq_left h,inv_one,← he,max_eq_left (by simpa using inv_anti₀ zero_lt_one h)]
  · rw [min_eq_right h,he,← he,max_eq_right (by simpa using inv_anti₀ hp h)]
 theorem sourceAngularRadius_inv_mono (N : ℕ) (sig : ℝ) {l L : ℕ} (h : l ≤ L) :
    (sourceAngularRadius N sig l)⁻¹ ≤ (sourceAngularRadius N sig L)⁻¹ := by
  rw [sourceAngularRadius_inv,sourceAngularRadius_inv]
  apply max_le_max_left
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)
public noncomputable def sourceSymbolScale (N : ℕ) (sig : ℝ) (L : ℕ) : ℝ :=
  ((2:ℝ)^N)^sig * max 1 ((2:ℝ)^L*((2:ℝ)^N)^(-50*sig))
 theorem sourceSymbolScale_pos (N : ℕ) (sig : ℝ) (L : ℕ) : 0 < sourceSymbolScale N sig L := by
  unfold sourceSymbolScale
  positivity
 theorem uniform_inheritedMaskProduct_bound {sig : ℝ} (hsig : 0 < sig) (K j : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    S.card ≤ (N+1)^3+1 → (∑ a ∈ S, k a) ≤ K →
    ∀ L : ℕ, (∀ a ∈ S, descriptorLength (b a) ≤ L) →
    ∀ Q : DyadicSquare, 0 < Q.side → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (J i : ℕ) (x : ι → Plane) (θ : ℝ),
    ‖iteratedDeriv j (inheritedMaskProduct S b k Q ρ m N lam sig J i x) θ‖ ≤
      symbolDerivativeConstant (K+j)^(K+j) * sourceSymbolScale N sig L^j := by
  obtain ⟨N₁,h₁⟩ := fixed_polynomial_subpower 3 (half_pos hsig)
  obtain ⟨N₂,h₂⟩ := fixed_constant_absorbed (half_pos hsig) 2
  refine ⟨max N₁ N₂,?_⟩
  intro N hN ι inst S b k hcard hK L hL Q hQ ρ m lam J i x θ
  have hpol : (S.card:ℝ) ≤ ((2:ℝ)^N)^sig := by
    have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
    have hc : (S.card:ℝ) ≤ ((N:ℝ)+1)^3+1 := by exact_mod_cast hcard
    have hc' : ((N:ℝ)+1)^3+1 ≤ 2*(4*(N:ℝ)+1)^3 := by
      nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)+1)
        (by linarith : (N:ℝ)+1 ≤ 4*(N:ℝ)+1) 3,
        one_le_pow₀ (by linarith : (1:ℝ) ≤ 4*(N:ℝ)+1) (n := 3)]
    apply (hc.trans hc').trans
    calc
      _ ≤ ((2:ℝ)^N)^(sig/2)*((2:ℝ)^N)^(sig/2) :=
        mul_le_mul (h₂ N ((le_max_right _ _).trans hN))
          (h₁ N ((le_max_left _ _).trans hN)) (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hd := sourceAngularRadius_pos N sig L
  apply (inheritedMaskProduct_bound S b k Q hQ ρ m N lam sig J i x K j hK
    (sourceAngularRadius N sig L)⁻¹ (by positivity)
    (fun a ha => sourceAngularRadius_inv_mono N sig (hL a ha)) θ).trans
  have hC : 0 ≤ symbolDerivativeConstant (K+j) := zero_le_one.trans (symbolDerivativeConstant_one_le _)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC _)
  apply pow_le_pow_left₀ (by positivity)
  rw [sourceSymbolScale,← sourceAngularRadius_inv]
  exact mul_le_mul_of_nonneg_right hpol (by positivity)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.InheritedCircleRegularity
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff Topology
 theorem periodic_iteratedDeriv {f : ℝ → ℝ} {p : ℝ} (hp : Function.Periodic f p) (j : ℕ) :
    Function.Periodic (iteratedDeriv j f) p := by
  have he : (fun x => f (x+p)) = f := funext hp
  have hh := iteratedDeriv_comp_add_const j f p
  rw [he] at hh
  intro x
  exact (congrFun hh x).symm
 theorem inheritedMaskProduct_periodic {ι : Type*} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (x : ι → Plane) :
    Function.Periodic (inheritedMaskProduct S b k Q ρ m N lam sig J i x) Real.pi := by
  have hp a : Function.Periodic (descriptorAngleMask Q ρ m N lam sig J i (b a) (x a)) Real.pi := by
    intro θ
    exact (congrArg (descriptorSpatialMask Q ρ m N lam sig J i (b a) (x a))
      (sourceUnitDirection_add_pi θ)).trans (descriptorSpatialMask_antipodal _ _ _ _ _ _ _ _ _ _ _)
  intro θ
  apply Finset.prod_congr rfl
  intro a _
  unfold normalizedMaskFactor
  rw [periodic_iteratedDeriv (hp a) (k a) θ]
 theorem periodic_sourceAngle {f : ℝ → ℝ} (hf : Function.Periodic f (2*Real.pi)) (θ : ℝ) :
    f (sourceAngle (sourceUnitDirection θ)) = f θ := by
  rw [sourceAngle_sourceUnitDirection]
  have he := Complex.arg_cos_add_sin_mul_I_sub θ
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin] at he
  rw [sub_eq_iff_eq_add] at he
  rw [he]
  have hp := hf.int_mul ⌊(Real.pi-θ)/(2*Real.pi)⌋
  simpa only [mul_comm,add_comm] using hp θ
 theorem inheritedCircleSymbol_comp {ι : Type*} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane) (θ : ℝ) :
    inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection θ) =
      h x * (inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x) θ : ℂ) := by
  have hp := (inheritedMaskProduct_periodic S b k Q ρ m N lam sig J i (fun _ => x)).nat_mul 2
  have hp' : Function.Periodic (inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x))
      (2*Real.pi) := by simpa using hp
  unfold inheritedCircleSymbol
  rw [periodic_sourceAngle hp']
 theorem iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun θ => (f θ : ℂ)) = fun θ => ((iteratedDeriv j f θ : ℝ) : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext θ
    have hd := (hf.differentiable_iteratedDeriv j
      (by exact_mod_cast (ENat.natCast_lt_top j))).differentiableAt (x := θ)
    simpa only [iteratedDeriv_succ] using hd.hasDerivAt.ofReal_comp.deriv
 theorem inheritedCircleSymbol_contDiff {ι : Type*} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane) :
    ContDiff ℝ ∞ (fun θ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection θ)) := by
  simp only [inheritedCircleSymbol_comp]
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (inheritedMaskProduct_contDiff S b k Q hQ ρ m N lam sig J i (fun _ => x)))
 theorem inheritedCircleSymbol_derivative_norm {ι : Type*} (S : Finset ι) (b : ι → PolicyDescriptor)
    (k : ι → ℕ) (Q : DyadicSquare) (hQ : 0 < Q.side) (ρ : Measure Plane) (m : ℝ → ℝ)
    (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane) (j : ℕ) (θ : ℝ) :
    ‖iteratedDeriv j (fun φ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection φ)) θ‖ =
      ‖h x‖ * ‖iteratedDeriv j (inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x)) θ‖ := by
  simp only [inheritedCircleSymbol_comp, iteratedDeriv_const_mul_field,
    iteratedDeriv_ofReal (inheritedMaskProduct_contDiff S b k Q hQ ρ m N lam sig J i (fun _ => x)),
    norm_mul,Complex.norm_real]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.OscillatoryTaylor
section
namespace OAI
namespace PlanarFalconer
open Set
open scoped ContDiff
public noncomputable def imaginaryExponential (t : ℝ) : ℂ := Complex.exp (Complex.I*(t:ℂ))
 theorem imaginaryExponential_contDiff : ContDiff ℝ ∞ imaginaryExponential := by
  unfold imaginaryExponential
  have hf : ContDiff ℝ ∞ (fun t : ℝ => (t:ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop
 theorem imaginaryExponential_hasDerivAt (t : ℝ) :
    HasDerivAt imaginaryExponential (Complex.I*imaginaryExponential t) t := by
  unfold imaginaryExponential
  convert (((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).cexp) using 1 <;>
    simp [mul_comm]
 theorem imaginaryExponential_iteratedDeriv (n : ℕ) :
    iteratedDeriv n imaginaryExponential = fun t => Complex.I^n * imaginaryExponential t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    rw [((imaginaryExponential_hasDerivAt t).const_mul (Complex.I^n)).deriv,pow_succ]
    ring
 theorem imaginaryExponential_derivative_norm (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv n imaginaryExponential t‖ = 1 := by
  rw [imaginaryExponential_iteratedDeriv]
  simp [imaginaryExponential,Complex.norm_exp,Complex.mul_re]
public noncomputable def imaginaryTaylor (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), ((k.factorial:ℝ)⁻¹*t^k) • (Complex.I^k)
 theorem imaginaryExponential_taylor_bound (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖imaginaryExponential t - imaginaryTaylor n t‖ ≤ t^(n+1)/(n.factorial:ℝ) := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp [imaginaryTaylor,imaginaryExponential,zero_pow_eq]
  have hd : UniqueDiffOn ℝ (Icc 0 t) := uniqueDiffOn_Icc ht
  have hs (k : ℕ) : ContDiff ℝ k imaginaryExponential :=
    imaginaryExponential_contDiff.of_le (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤))
  have hh := taylor_mean_remainder_bound ht.le (hs (n+1)).contDiffOn
    (show t ∈ Icc 0 t from ⟨ht.le,le_rfl⟩) (C := 1) (fun y hy => by
      rw [iteratedDerivWithin_eq_iteratedDeriv hd (hs (n+1)).contDiffAt hy,
        imaginaryExponential_derivative_norm])
  have he : taylorWithinEval imaginaryExponential n (Icc 0 t) 0 t = imaginaryTaylor n t := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv hd (hs k).contDiffAt (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht.le⟩),
      imaginaryExponential_iteratedDeriv]
    simp [imaginaryExponential]
  simpa only [he,sub_zero,one_mul] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianFourier
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped FourierTransform SchwartzMap RealInnerProductSpace
public noncomputable def gaussianFourierKernel (n : ℕ) (a : ℂ) (ξ : Space n) : ℂ :=
  ((Real.pi : ℂ) / a) ^ ((n : ℂ) / 2) *
    Complex.exp (-(Real.pi : ℂ)^2 * (‖ξ‖^2 : ℝ) / a)
theorem fourier_gaussian_kernel {n : ℕ} {a : ℂ} (ha : 0 < a.re) (ξ : Space n) :
    𝓕 (fun x : Space n => Complex.exp (-a * (‖x‖^2 : ℝ))) ξ =
      gaussianFourierKernel n a ξ := by
  simpa [gaussianFourierKernel, Space] using fourier_gaussian_innerProductSpace ha ξ
theorem gaussian_fourier_pairing {n : ℕ} {a : ℂ} (ha : 0 < a.re)
    (φ : 𝓢(Space n, ℂ)) :
    (∫ x : Space n, Complex.exp (-a * (‖x‖^2 : ℝ)) * 𝓕 φ x) =
      ∫ ξ : Space n, gaussianFourierKernel n a ξ * φ ξ := by
  have hgauss : Integrable (fun x : Space n => Complex.exp (-a * (‖x‖^2 : ℝ))) := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add ha 0 (0 : Space n)
  have hh := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ (Space n)) (μ := volume) (ν := volume)
    (f := fun x : Space n => Complex.exp (-a * (‖x‖^2 : ℝ)))
    (g := (φ : Space n → ℂ))
    Real.continuous_fourierChar continuous_inner hgauss φ.integrable
  have hflip : (innerₗ (Space n)).flip = innerₗ (Space n) := by
    ext x y
    change inner ℝ y x = inner ℝ x y
    exact real_inner_comm _ _
  rw [hflip] at hh
  have he : (∫ x : Space n, Complex.exp (-a * (‖x‖^2 : ℝ)) * 𝓕 φ x) =
      ∫ ξ : Space n, 𝓕 (fun x : Space n =>
        Complex.exp (-a * (‖x‖^2 : ℝ))) ξ * φ ξ := by
    simpa only [smul_eq_mul] using! hh.symm
  rw [he]
  simp only [fourier_gaussian_kernel ha]
theorem gaussian_exponential_norm_le_one {a : ℂ} (ha : 0 ≤ a.re)
    {s : ℝ} (hs : 0 ≤ s) : ‖Complex.exp (-(s : ℂ) / a)‖ ≤ 1 := by
  rw [Complex.norm_exp, div_eq_mul_inv, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
  apply Real.exp_le_one_iff.mpr
  have hi : 0 ≤ a⁻¹.re := by
    rw [Complex.inv_re]
    exact div_nonneg ha (Complex.normSq_nonneg _)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hi
theorem gaussianFourierKernel_norm_bound {n : ℕ} {a : ℂ} (ha : 0 ≤ a.re)
    {b : ℝ} (hb : 0 < b) (hn : b ≤ ‖a‖) (ξ : Space n) :
    ‖gaussianFourierKernel n a ξ‖ ≤ (Real.pi / b)^((n : ℝ)/2) := by
  have he : -(Real.pi : ℂ)^2 * (‖ξ‖^2 : ℝ) / a =
      -((Real.pi^2 * ‖ξ‖^2 : ℝ) : ℂ) / a := by push_cast; ring
  have hpow : ‖((Real.pi : ℂ) / a)^((n : ℂ)/2)‖ =
      (Real.pi / ‖a‖)^((n : ℝ)/2) := by
    convert Complex.norm_cpow_real ((Real.pi : ℂ)/a) ((n : ℝ)/2) using 1 <;>
      simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  unfold gaussianFourierKernel
  rw [norm_mul, hpow, he]
  calc
    _ ≤ (Real.pi / ‖a‖)^((n : ℝ)/2) * 1 :=
      mul_le_mul_of_nonneg_left (gaussian_exponential_norm_le_one ha (by positivity))
        (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left Real.pi_pos.le hb hn) (by positivity)
theorem gaussianFourierKernel_damped_bound {n : ℕ} {b ε : ℝ}
    (hb : 0 < b) (hε : 0 ≤ ε) (ξ : Space n) :
    ‖gaussianFourierKernel n ((ε : ℂ) + (b : ℂ)*Complex.I) ξ‖ ≤
      (Real.pi / b)^((n : ℝ)/2) := by
  apply gaussianFourierKernel_norm_bound (by simpa using hε) hb
  simpa [abs_of_pos hb] using
    Complex.abs_im_le_norm ((ε : ℂ) + (b : ℂ)*Complex.I)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.OscillatoryGaussian
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter
open scoped FourierTransform SchwartzMap Topology
theorem gaussianFourierKernel_continuous_damping {n : ℕ} (hn : 0 < n)
    {b : ℝ} (hb : 0 < b) (ξ : Space n) :
    ContinuousAt (fun ε : ℝ =>
      gaussianFourierKernel n ((ε : ℂ) + (b : ℂ)*Complex.I) ξ) 0 := by
  have hne : (b : ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne') Complex.I_ne_zero
  unfold gaussianFourierKernel
  apply ContinuousAt.mul
  · have ht : ContinuousAt (fun ε : ℝ =>
        (Real.pi : ℂ) / ((ε : ℂ) + (b : ℂ)*Complex.I)) 0 :=
      continuousAt_const.div (by fun_prop) (by simpa using hne)
    have hp : ContinuousAt (fun z : ℂ => z^((n : ℂ)/2))
        ((Real.pi : ℂ) / ((0 : ℂ) + (b : ℂ)*Complex.I)) :=
      Complex.continuousAt_cpow_const_of_re_pos
        (Or.inl (by simp [Complex.div_re])) (by simpa using (show 0 < (n : ℝ)/2 by positivity))
    exact hp.comp (f := fun ε : ℝ =>
      (Real.pi : ℂ) / ((ε : ℂ) + (b : ℂ)*Complex.I)) (x := 0) ht
  · apply Complex.continuous_exp.continuousAt.comp
    exact continuousAt_const.div (by fun_prop) (by simpa using hne)
theorem gaussianFourierKernel_integral_limit {n : ℕ} (hn : 0 < n)
    {b : ℝ} (hb : 0 < b) (φ : 𝓢(Space n, ℂ)) :
    Tendsto (fun c : ℝ => ∫ ξ : Space n,
      gaussianFourierKernel n (((c⁻¹ : ℝ) : ℂ) + (b : ℂ)*Complex.I) ξ * φ ξ) atTop
      (𝓝 (∫ ξ : Space n, gaussianFourierKernel n ((b : ℂ)*Complex.I) ξ * φ ξ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ξ => (Real.pi/b)^((n : ℝ)/2) * ‖φ ξ‖) _ _ (φ.integrable.norm.const_mul _) _
  · filter_upwards with c
    exact (show Continuous (fun ξ : Space n =>
      gaussianFourierKernel n (((c⁻¹ : ℝ) : ℂ) + (b : ℂ)*Complex.I) ξ * φ ξ) by
        unfold gaussianFourierKernel; fun_prop).aestronglyMeasurable
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with c hc
    filter_upwards with ξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (gaussianFourierKernel_damped_bound hb (inv_nonneg.mpr hc) ξ) (norm_nonneg _)
  · filter_upwards with ξ
    have hh := (gaussianFourierKernel_continuous_damping hn hb ξ).tendsto.comp
      tendsto_inv_atTop_zero
    simpa using hh.mul_const (φ ξ)
theorem gaussian_integral_damping_limit {n : ℕ} {b : ℝ} (φ : 𝓢(Space n, ℂ)) :
    Tendsto (fun c : ℝ => ∫ x : Space n,
      Complex.exp (-(((c⁻¹ : ℝ) : ℂ) + (b : ℂ)*Complex.I) * (‖x‖^2 : ℝ)) * 𝓕 φ x)
      atTop (𝓝 (∫ x : Space n,
        Complex.exp (-((b : ℂ)*Complex.I) * (‖x‖^2 : ℝ)) * 𝓕 φ x)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖𝓕 φ x‖) _ _ (𝓕 φ).integrable.norm _
  · filter_upwards with c
    exact (show Continuous (fun x : Space n =>
      Complex.exp (-(((c⁻¹ : ℝ) : ℂ) + (b : ℂ)*Complex.I) * (‖x‖^2 : ℝ)) *
        𝓕 φ x) by fun_prop).aestronglyMeasurable
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with c hc
    filter_upwards with x
    rw [norm_mul]
    have hh : ‖Complex.exp (-(((c⁻¹ : ℝ) : ℂ) + (b : ℂ)*Complex.I) *
        (‖x‖^2 : ℝ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.mpr
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      simp only [mul_zero, add_zero, zero_add, sub_zero, mul_one]
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (inv_nonneg.mpr hc)) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq (one_mul _)
  · filter_upwards with x
    have hh := ((tendsto_inv_atTop_zero.ofReal.add_const ((b : ℂ)*Complex.I)).neg.mul_const
      ((‖x‖^2 : ℝ) : ℂ)).cexp
    simpa using hh.mul_const (𝓕 φ x)
theorem gaussian_oscillatory_pairing {n : ℕ} (hn : 0 < n)
    {b : ℝ} (hb : 0 < b) (φ : 𝓢(Space n, ℂ)) :
    (∫ x : Space n, Complex.exp (-((b : ℂ)*Complex.I) * (‖x‖^2 : ℝ)) * 𝓕 φ x) =
      ∫ ξ : Space n, gaussianFourierKernel n ((b : ℂ)*Complex.I) ξ * φ ξ := by
  have he : (fun c : ℝ => ∫ x : Space n,
      Complex.exp (-(((c⁻¹ : ℝ) : ℂ) + (b : ℂ)*Complex.I) * (‖x‖^2 : ℝ)) * 𝓕 φ x)
      =ᶠ[atTop] (fun c : ℝ => ∫ ξ : Space n,
        gaussianFourierKernel n (((c⁻¹ : ℝ) : ℂ) + (b : ℂ)*Complex.I) ξ * φ ξ) := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
    exact gaussian_fourier_pairing (a := ((c⁻¹ : ℝ) : ℂ) + (b : ℂ)*Complex.I)
      (by simpa using inv_pos.mpr (show 0 < c from hc)) φ
  exact tendsto_nhds_unique (gaussian_integral_damping_limit φ)
    ((gaussianFourierKernel_integral_limit hn hb φ).congr' he.symm)
theorem gaussian_fresnel_coefficient (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ((Real.pi : ℂ) / ((b : ℂ)*Complex.I))^((n : ℂ)/2) =
      ((Real.pi/b)^((n : ℝ)/2) : ℝ) *
        Complex.exp (-(Real.pi : ℂ)*(n : ℂ)/4*Complex.I) := by
  have hr : 0 < Real.pi/b := div_pos Real.pi_pos hb
  have hi : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have he : (Real.pi : ℂ) / ((b : ℂ)*Complex.I) =
      ((Real.pi/b : ℝ) : ℂ)*(-Complex.I) := by
    push_cast
    field_simp
    simp [Complex.I_sq, div_eq_mul_inv]
  rw [he, Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hi),
    Complex.log_ofReal_mul hr hi, Complex.log_neg_I]
  have hex : (((Real.log (Real.pi/b) : ℝ) : ℂ) + (-((Real.pi : ℂ)/2)*Complex.I)) *
        ((n : ℂ)/2) =
      ((Real.log (Real.pi/b) : ℝ) : ℂ)*((n : ℂ)/2) +
        (-(Real.pi : ℂ)*(n : ℂ)/4*Complex.I) := by ring
  rw [hex, Complex.exp_add]
  congr 1
  rw [Real.rpow_def_of_pos hr]
  push_cast
  rfl
theorem gaussian_stationary_identity {n : ℕ} (hn : 0 < n)
    {b : ℝ} (hb : 0 < b) (φ : 𝓢(Space n, ℂ)) :
    (∫ x : Space n, Complex.exp (-((b : ℂ)*Complex.I) * (‖x‖^2 : ℝ)) * φ x) =
      (((Real.pi/b)^((n : ℝ)/2) : ℝ) *
        Complex.exp (-(Real.pi : ℂ)*(n : ℂ)/4*Complex.I)) *
      ∫ ξ : Space n, Complex.exp
        (Complex.I*((Real.pi : ℂ)^2*(‖ξ‖^2 : ℝ)/(b : ℂ))) * 𝓕⁻ φ ξ := by
  have hh := gaussian_oscillatory_pairing hn hb (𝓕⁻ φ)
  simp only [FourierTransform.fourier_fourierInv_eq] at hh
  rw [hh]
  simp only [gaussianFourierKernel, gaussian_fresnel_coefficient n hb]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  have he : -(Real.pi : ℂ)^2*(‖ξ‖^2 : ℝ)/((b : ℂ)*Complex.I) =
      Complex.I*((Real.pi : ℂ)^2*(‖ξ‖^2 : ℝ)/(b : ℂ)) := by
    field_simp [Complex.ofReal_ne_zero.mpr hb.ne']
    simp [Complex.I_sq]
  rw [he]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.QuadraticNormalization
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped FourierTransform SchwartzMap
theorem normalized_gaussian_coefficient (n : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    ((Λ^((n : ℝ)/2) : ℝ) : ℂ) *
      (((Real.pi/(Λ/2))^((n : ℝ)/2) : ℝ) *
        Complex.exp (-(Real.pi : ℂ)*(n : ℂ)/4*Complex.I)) =
      sphereStationaryConstant n := by
  rw [sphereStationaryConstant, ← mul_assoc, ← Complex.ofReal_mul]
  congr 1
  rw [← Real.mul_rpow hΛ.le (by positivity)]
  congr 1
  field_simp [hΛ.ne']
theorem normalized_gaussian_identity {n : ℕ} (hn : 0 < n) {Λ : ℝ} (hΛ : 0 < Λ)
    (φ : 𝓢(Space n, ℂ)) :
    ((Λ^((n : ℝ)/2) : ℝ) : ℂ) *
      (∫ x : Space n, Complex.exp (-(Complex.I*(Λ : ℂ)/2)*(‖x‖^2 : ℝ)) * φ x) =
      sphereStationaryConstant n * ∫ ξ : Space n,
        PlanarFalconer.imaginaryExponential ((2*Real.pi^2/Λ)*‖ξ‖^2) * 𝓕⁻ φ ξ := by
  have hphase (x : Space n) :
      -(Complex.I*(Λ : ℂ)/2)*(‖x‖^2 : ℝ) =
        -(((Λ/2 : ℝ) : ℂ)*Complex.I)*(‖x‖^2 : ℝ) := by push_cast; ring
  simp_rw [hphase]
  rw [gaussian_stationary_identity hn (half_pos hΛ), ← mul_assoc,
    normalized_gaussian_coefficient n hΛ]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  congr 1
  unfold PlanarFalconer.imaginaryExponential
  congr 1
  push_cast
  field_simp
theorem norm_sphereStationaryConstant (n : ℕ) :
    ‖sphereStationaryConstant n‖ = (2*Real.pi)^((n : ℝ)/2) := by
  have hp : 0 ≤ (2*Real.pi)^((n : ℝ)/2) := Real.rpow_nonneg (by positivity) _
  simp [sphereStationaryConstant, Complex.norm_real, Complex.norm_exp,
    Complex.mul_re, abs_of_nonneg hp]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.LaplacianFourier
section
namespace OAI
namespace Falconer
open MeasureTheory Laplacian
open scoped FourierTransform SchwartzMap LineDeriv RealInnerProductSpace
theorem inverse_fourier_lineDeriv_apply {n : ℕ} (φ : 𝓢(Space n, ℂ))
    (v ξ : Space n) :
    𝓕⁻ (∂_{v} φ) ξ = -(2 * Real.pi * Complex.I) * (inner ℝ ξ v : ℝ) * 𝓕⁻ φ ξ := by
  have hg : (inner ℝ · v).HasTemperateGrowth := by fun_prop
  have h := congrArg (fun f : 𝓢(Space n, ℂ) => f ξ)
    (SchwartzMap.fourierInv_lineDerivOp_eq φ v)
  simpa [SchwartzMap.smulLeftCLM_apply hg, smul_eq_mul, mul_assoc] using h
theorem inverse_fourier_laplacian_apply {n : ℕ} (φ : 𝓢(Space n, ℂ)) (ξ : Space n) :
    𝓕⁻ (Δ φ) ξ = (-(2 * (Real.pi : ℂ))^2 * (‖ξ‖^2 : ℝ)) * 𝓕⁻ φ ξ := by
  let e := stdOrthonormalBasis ℝ (Space n)
  rw [SchwartzMap.laplacian_eq_sum e]
  simp only [FourierTransform.fourierInv_sum, sum_apply, inverse_fourier_lineDeriv_apply]
  have hsum : ∑ i, ((inner ℝ ξ (e i) : ℝ) : ℂ)^2 = (‖ξ‖^2 : ℝ) := by
    exact_mod_cast e.sum_sq_inner_left ξ
  calc
    _ = (-(2 * (Real.pi : ℂ))^2 * ∑ i, ((inner ℝ ξ (e i) : ℝ) : ℂ)^2) *
        𝓕⁻ φ ξ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring_nf
      simp [Complex.I_sq]
    _ = _ := by rw [hsum]
theorem schwartz_iterate_laplacian_coe {n : ℕ} (j : ℕ) (φ : 𝓢(Space n, ℂ)) :
    (((laplacian : 𝓢(Space n, ℂ) → 𝓢(Space n, ℂ))^[j] φ) : Space n → ℂ) =
      (laplacian : (Space n → ℂ) → (Space n → ℂ))^[j] (φ : Space n → ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext x
    exact SchwartzMap.laplacian_apply _ x
theorem inverse_fourier_iterate_laplacian {n : ℕ} (j : ℕ)
    (φ : 𝓢(Space n, ℂ)) (ξ : Space n) :
    𝓕⁻ ((laplacian : 𝓢(Space n, ℂ) → 𝓢(Space n, ℂ))^[j] φ) ξ =
      (-(2 * (Real.pi : ℂ))^2)^j * ((‖ξ‖^2 : ℝ) : ℂ)^j * 𝓕⁻ φ ξ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', inverse_fourier_laplacian_apply, ih]
    ring
theorem integral_inverse_fourier {n : ℕ} (φ : 𝓢(Space n, ℂ)) :
    (∫ ξ : Space n, 𝓕⁻ φ ξ) = φ 0 := by
  have hid : 𝓕 (𝓕⁻ φ : 𝓢(Space n, ℂ)) = φ := FourierTransform.fourier_fourierInv_eq φ
  have h := congrArg (fun f : 𝓢(Space n, ℂ) => f 0) hid
  change 𝓕 (((𝓕⁻ φ : 𝓢(Space n, ℂ))) : Space n → ℂ) 0 = φ 0 at h
  simpa only [Real.fourier_eq, inner_zero_right, neg_zero,
    AddChar.map_zero_eq_one, one_smul] using h
theorem inverse_fourier_radial_moment {n : ℕ} (j : ℕ) (φ : 𝓢(Space n, ℂ)) :
    (∫ ξ : Space n, ((‖ξ‖^2 : ℝ) : ℂ)^j * 𝓕⁻ φ ξ) =
      ((-(2 * (Real.pi : ℂ))^2)^j)⁻¹ *
        ((laplacian : (Space n → ℂ) → (Space n → ℂ))^[j] (φ : Space n → ℂ)) 0 := by
  have h := integral_inverse_fourier ((laplacian : 𝓢(Space n, ℂ) → 𝓢(Space n, ℂ))^[j] φ)
  simp only [inverse_fourier_iterate_laplacian] at h
  simp_rw [mul_assoc] at h
  rw [integral_const_mul] at h
  rw [← schwartz_iterate_laplacian_coe j φ]
  have hc : (-(2 * (Real.pi : ℂ))^2)^j ≠ 0 := by
    apply pow_ne_zero
    exact neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  rw [← h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialTaylor
section
namespace OAI
namespace Falconer
open MeasureTheory
open PlanarFalconer (imaginaryExponential imaginaryTaylor)
open scoped FourierTransform SchwartzMap
theorem schwartz_radius_power_integrable {n : ℕ} (φ : 𝓢(Space n, ℂ)) (j : ℕ) :
    Integrable (fun x : Space n => ((‖x‖^2 : ℝ) : ℂ)^j * φ x) := by
  apply (φ.integrable_pow_mul volume (2*j)).mono' (by fun_prop)
  filter_upwards with x
  simp [norm_pow, Complex.norm_real, pow_mul]
theorem imaginaryTaylor_radius_integrable {n : ℕ} (φ : 𝓢(Space n, ℂ)) (K : ℕ) (β : ℝ) :
    Integrable (fun x : Space n => imaginaryTaylor K (β*‖x‖^2) * φ x) := by
  have he : (fun x : Space n => imaginaryTaylor K (β*‖x‖^2)*φ x) =
      fun x => ∑ j ∈ Finset.range (K+1),
        (((j.factorial : ℝ)⁻¹ * β^j : ℝ) : ℂ) * Complex.I^j *
          (((‖x‖^2 : ℝ) : ℂ)^j * φ x) := by
    funext x
    unfold imaginaryTaylor
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow, mul_pow]
    ring
  rw [he]
  exact integrable_finsetSum _ (fun j _ => (schwartz_radius_power_integrable φ j).const_mul _)
theorem imaginaryExponential_radius_integrable {n : ℕ} (φ : 𝓢(Space n, ℂ)) (β : ℝ) :
    Integrable (fun x : Space n => imaginaryExponential (β*‖x‖^2) * φ x) := by
  apply φ.integrable.norm.mono' (by unfold imaginaryExponential; fun_prop)
  filter_upwards with x
  have h := PlanarFalconer.imaginaryExponential_derivative_norm 0 (β*‖x‖^2)
  simp only [iteratedDeriv_zero] at h
  rw [norm_mul, h, one_mul]
theorem radial_taylor_integral_bound {n : ℕ} (φ : 𝓢(Space n, ℂ)) (K : ℕ)
    {β : ℝ} (hβ : 0 ≤ β) :
    ‖(∫ x : Space n, imaginaryExponential (β*‖x‖^2)*φ x) -
      (∫ x : Space n, imaginaryTaylor K (β*‖x‖^2)*φ x)‖ ≤
      (β^(K+1)/(K.factorial : ℝ)) *
        ∫ x : Space n, ‖x‖^(2*(K+1))*‖φ x‖ := by
  rw [← integral_sub (imaginaryExponential_radius_integrable φ β)
    (imaginaryTaylor_radius_integrable φ K β), ← integral_const_mul]
  apply norm_integral_le_of_norm_le
    ((φ.integrable_pow_mul volume (2*(K+1))).const_mul _) _
  filter_upwards with x
  rw [← sub_mul, norm_mul]
  calc
    _ ≤ ((β*‖x‖^2)^(K+1)/(K.factorial : ℝ))*‖φ x‖ :=
      mul_le_mul_of_nonneg_right (PlanarFalconer.imaginaryExponential_taylor_bound K
        (mul_nonneg hβ (sq_nonneg _))) (norm_nonneg _)
    _ = _ := by rw [mul_pow, pow_mul]; ring
theorem radial_taylor_integral {n : ℕ} (φ : 𝓢(Space n, ℂ)) (K : ℕ) (β : ℝ) :
    (∫ x : Space n, imaginaryTaylor K (β*‖x‖^2)*φ x) =
      ∑ j ∈ Finset.range (K+1),
        (((j.factorial : ℝ)⁻¹ * β^j : ℝ) : ℂ) * Complex.I^j *
          ∫ x : Space n, ((‖x‖^2 : ℝ) : ℂ)^j * φ x := by
  have he : (fun x : Space n => imaginaryTaylor K (β*‖x‖^2)*φ x) =
      fun x => ∑ j ∈ Finset.range (K+1),
        (((j.factorial : ℝ)⁻¹ * β^j : ℝ) : ℂ) * Complex.I^j *
          (((‖x‖^2 : ℝ) : ℂ)^j * φ x) := by
    funext x
    unfold imaginaryTaylor
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow, mul_pow]
    ring
  rw [he, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    exact integral_const_mul _ _
  · intro j _
    exact (schwartz_radius_power_integrable φ j).const_mul _
theorem radial_taylor_inverse_integral {n : ℕ} (φ : 𝓢(Space n, ℂ)) (K : ℕ) (β : ℝ) :
    (∫ x : Space n, imaginaryTaylor K (β*‖x‖^2)*𝓕⁻ φ x) =
      ∑ j ∈ Finset.range (K+1),
        (((j.factorial : ℝ)⁻¹ * β^j : ℝ) : ℂ) * Complex.I^j *
          (((-(2 * (Real.pi : ℂ))^2)^j)⁻¹ *
            ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j]
              (φ : Space n → ℂ)) 0) := by
  rw [radial_taylor_integral]
  simp only [inverse_fourier_radial_moment]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.QuadraticCoefficients
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped FourierTransform SchwartzMap
theorem quadratic_taylor_scalar (j : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    (((j.factorial : ℝ)⁻¹ * (2*Real.pi^2/Λ)^j : ℝ) : ℂ) * Complex.I^j *
      ((-(2 * (Real.pi : ℂ))^2)^j)⁻¹ =
        ((Λ^(-(j : ℝ)) : ℝ) : ℂ) / ((2*Complex.I)^j * (j.factorial : ℂ)) := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hl : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ.ne'
  have hbase : (2*(Real.pi : ℂ)^2/(Λ : ℂ)) * Complex.I *
      (-(2*(Real.pi : ℂ))^2)⁻¹ = (Λ : ℂ)⁻¹ * (2*Complex.I)⁻¹ := by
    field_simp [hp, hl]
    simp [Complex.I_sq]
  rw [Real.rpow_neg hΛ.le, Real.rpow_natCast]
  push_cast
  calc
    _ = (j.factorial : ℂ)⁻¹ *
        ((2*(Real.pi : ℂ)^2/(Λ : ℂ))*Complex.I*(-(2*(Real.pi : ℂ))^2)⁻¹)^j := by
      rw [mul_pow, mul_pow, inv_pow]
      ring
    _ = _ := by
      rw [hbase]
      simp only [mul_pow, inv_pow, div_eq_mul_inv]
      ring
theorem normalized_quadratic_taylor {n : ℕ} (φ : 𝓢(Space n, ℂ)) (K : ℕ)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    sphereStationaryConstant n *
      (∫ x : Space n, PlanarFalconer.imaginaryTaylor K ((2*Real.pi^2/Λ)*‖x‖^2)*𝓕⁻ φ x) =
      ∑ j ∈ Finset.range (K+1), ((Λ^(-(j : ℝ)) : ℝ) : ℂ) * quadraticJetCoefficient j φ := by
  rw [radial_taylor_inverse_integral, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold quadraticJetCoefficient
  have h := quadratic_taylor_scalar j hΛ
  calc
    _ = sphereStationaryConstant n *
        ((((j.factorial : ℝ)⁻¹ * (2*Real.pi^2/Λ)^j : ℝ) : ℂ) * Complex.I^j *
          ((-(2*(Real.pi : ℂ))^2)^j)⁻¹) *
          ((Laplacian.laplacian : (Space n → ℂ) → (Space n → ℂ))^[j]
            (φ : Space n → ℂ)) 0 := by ring
    _ = _ := by rw [h]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.CompactFourierBound
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped FourierTransform SchwartzMap
public noncomputable def unitBallVolume (n : ℕ) : ℝ :=
  (volume (Metric.closedBall (0 : Space n) 1)).toReal
theorem integral_compact_derivative_bound {n : ℕ} (φ : 𝓢(Space n, ℂ))
    (hs : tsupport φ ⊆ Metric.closedBall (0 : Space n) 1)
    (k : ℕ) {B : ℝ}
    (hd : ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ B) :
    (∫ x : Space n, ‖iteratedFDeriv ℝ k φ x‖) ≤ unitBallVolume n * B := by
  have hi : Integrable (fun x : Space n => ‖iteratedFDeriv ℝ k φ x‖) := by
    simpa using φ.integrable_pow_mul_iteratedFDeriv volume 0 k
  have he : (∫ x in Metric.closedBall (0 : Space n) 1, ‖iteratedFDeriv ℝ k φ x‖) =
      ∫ x : Space n, ‖iteratedFDeriv ℝ k φ x‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hx' : x ∉ Function.support (iteratedFDeriv ℝ k (φ : Space n → ℂ)) :=
      fun h => hx (hs ((support_iteratedFDeriv_subset k) h))
    simpa only [Function.mem_support, not_not, norm_eq_zero] using hx'
  rw [← he]
  calc
    _ ≤ ∫ _x in Metric.closedBall (0 : Space n) 1, B :=
      integral_mono hi.integrableOn (integrableOn_const measure_closedBall_lt_top.ne) hd
    _ = _ := by simp [unitBallVolume, measureReal_def]
theorem compact_fourier_decay {n m : ℕ} (φ : 𝓢(Space n, ℂ))
    (hs : tsupport φ ⊆ Metric.closedBall (0 : Space n) 1)
    {B : ℝ} (_hB : 0 ≤ B)
    (hd : ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ B) (ξ : Space n) :
    ‖ξ‖^m * ‖𝓕 φ ξ‖ ≤ (2 : ℝ)^m * (m+1) * unitBallVolume n * B := by
  have hh := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := ⊤) (φ.smooth ⊤)
    (fun k j _ _ => φ.integrable_pow_mul_iteratedFDeriv volume k j)
    (k := 0) (n := m) (by simp) (by simp) ξ
  have hsum : (∑ p ∈ Finset.range (0+1) ×ˢ Finset.range (m+1),
      ∫ x : Space n, ‖x‖^p.1 * ‖iteratedFDeriv ℝ p.2 φ x‖) ≤
      (m+1) * (unitBallVolume n * B) := by
    calc
      _ ≤ ∑ _p ∈ Finset.range (0+1) ×ˢ Finset.range (m+1), unitBallVolume n * B := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := Finset.mem_product.mp hp
        have hp0 : p.1 = 0 := by simpa using hp'.1
        have hp2 : p.2 ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hp'.2)
        simpa [hp0] using integral_compact_derivative_bound φ hs p.2 (hd p.2 hp2)
      _ = _ := by simp
  calc
    _ ≤ (2 : ℝ)^m * _ := by simpa [SchwartzMap.fourier_coe] using hh
    _ ≤ (2 : ℝ)^m * ((m+1) * (unitBallVolume n * B)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring
theorem compact_inverse_fourier_decay {n m : ℕ} (φ : 𝓢(Space n, ℂ))
    (hs : tsupport φ ⊆ Metric.closedBall (0 : Space n) 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ B) (ξ : Space n) :
    ‖ξ‖^m * ‖𝓕⁻ φ ξ‖ ≤ (2 : ℝ)^m * (m+1) * unitBallVolume n * B := by
  have h := compact_fourier_decay φ hs hB hd (-ξ)
  simpa [SchwartzMap.fourierInv_apply_eq] using h
theorem compact_inverse_fourier_moment_bound (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : 𝓢(Space n, ℂ)),
      tsupport φ ⊆ Metric.closedBall (0 : Space n) 1 →
      ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ k+n+1, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ B) →
      (∫ ξ : Space n, ‖ξ‖^k * ‖𝓕⁻ φ ξ‖) ≤ C * B := by
  let q := n+1
  let A := (2 : ℝ)^(k+q) * ((k+q : ℕ)+1) * unitBallVolume n
  let W := ∫ x : Space n, (1+‖x‖)^(-(q : ℝ))
  refine ⟨2^q * W * (unitBallVolume n + A), by
    dsimp [W, A, unitBallVolume]
    positivity, ?_⟩
  intro φ hs B hB hd
  have h0 (ξ : Space n) : ‖𝓕⁻ φ ξ‖ ≤ unitBallVolume n * B := by
    have h := compact_inverse_fourier_decay (m := 0) φ hs hB
      (fun j hj => hd j (by omega)) ξ
    simpa using h
  have htop (ξ : Space n) : ‖ξ‖^(k+q) * ‖𝓕⁻ φ ξ‖ ≤ A * B := by
    exact compact_inverse_fourier_decay φ hs hB (fun j hj => hd j (by dsimp [q] at hj; omega)) ξ
  have hW : Integrable (fun x : Space n => (1+‖x‖)^(-(q : ℝ))) := by
    apply integrable_one_add_norm
    simp [Space, q]
  calc
    _ ≤ ∫ ξ : Space n, (2^q * (unitBallVolume n * B + A * B)) *
        (1+‖ξ‖)^(-(q : ℝ)) := by
      apply integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun ξ => by positivity) (hW.const_mul _)
      filter_upwards with ξ
      exact pow_mul_le_of_le_of_pow_mul_le (norm_nonneg ξ) (norm_nonneg _) (h0 ξ) (htop ξ)
    _ = _ := by rw [integral_const_mul]; dsimp [W]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.QuadraticDischarge
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped FourierTransform SchwartzMap
theorem quadratic_stationary_schwartz (n K : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : 𝓢(Space n, ℂ)),
      tsupport φ ⊆ Metric.closedBall (0 : Space n) 1 →
      ∀ B : ℝ, 0 ≤ B →
      (∀ j ≤ 2*(K+1)+n+1, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ B) →
      ∀ Λ : ℝ, 1 ≤ Λ →
        ‖((Λ^((n : ℝ)/2) : ℝ) : ℂ) *
          (∫ x : Space n, Complex.exp (-(Complex.I*(Λ : ℂ)/2)*(‖x‖^2 : ℝ)) * φ x) -
          ∑ j ∈ Finset.range (K+1), ((Λ^(-(j : ℝ)) : ℝ) : ℂ) * quadraticJetCoefficient j φ‖ ≤
            C * Λ^(-((K+1 : ℕ) : ℝ)) * B := by
  obtain ⟨M, hM, hm⟩ := compact_inverse_fourier_moment_bound n (2*(K+1))
  let A := (2*Real.pi)^((n : ℝ)/2)
  let D := (2*Real.pi^2)^(K+1)/(K.factorial : ℝ)
  refine ⟨A*D*M, by dsimp [A, D]; positivity, ?_⟩
  intro φ hs B hB hd Λ hΛ
  have hΛ0 : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hβ : 0 ≤ 2*Real.pi^2/Λ := by positivity
  have hmoment := hm φ hs B hB hd
  have ht := radial_taylor_integral_bound (𝓕⁻ φ) K hβ
  have he : ‖((Λ^((n : ℝ)/2) : ℝ) : ℂ) *
        (∫ x : Space n, Complex.exp (-(Complex.I*(Λ : ℂ)/2)*(‖x‖^2 : ℝ)) * φ x) -
        ∑ j ∈ Finset.range (K+1), ((Λ^(-(j : ℝ)) : ℝ) : ℂ) * quadraticJetCoefficient j φ‖ =
      A * ‖(∫ x : Space n, PlanarFalconer.imaginaryExponential
          ((2*Real.pi^2/Λ)*‖x‖^2)*𝓕⁻ φ x) -
        (∫ x : Space n, PlanarFalconer.imaginaryTaylor K
          ((2*Real.pi^2/Λ)*‖x‖^2)*𝓕⁻ φ x)‖ := by
    rw [normalized_gaussian_identity hn hΛ0 φ, ← normalized_quadratic_taylor φ K hΛ0,
      ← mul_sub, norm_mul, norm_sphereStationaryConstant]
  rw [he]
  calc
    _ ≤ A * (((2*Real.pi^2/Λ)^(K+1)/(K.factorial : ℝ)) *
        ∫ x : Space n, ‖x‖^(2*(K+1))*‖𝓕⁻ φ x‖) :=
      mul_le_mul_of_nonneg_left ht (by dsimp [A]; positivity)
    _ ≤ A * (((2*Real.pi^2/Λ)^(K+1)/(K.factorial : ℝ)) * (M*B)) := by
      gcongr
    _ = (A*D*M) * Λ^(-((K+1 : ℕ) : ℝ)) * B := by
      rw [Real.rpow_neg hΛ0.le, Real.rpow_natCast, div_pow]
      dsimp [D]
      ring
theorem published_quadratic_stationary : PublishedQuadraticStationary := by
  intro n J hn hJ
  cases J with
  | zero => omega
  | succ K =>
    obtain ⟨C, hC, hc⟩ := quadratic_stationary_schwartz n K (by omega)
    refine ⟨C, hC, ?_⟩
    intro a ha hs B hB hd Λ hΛ
    have hsupp : HasCompactSupport a :=
      (isCompact_closedBall (0 : Space n) 1).of_isClosed_subset isClosed_closure hs
    let φ : 𝓢(Space n, ℂ) := hsupp.toSchwartzMap ha
    exact hc φ hs B hB hd Λ hΛ
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SphereRotations
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Pointwise
public def sphereMap {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d) (w : Sphere d) : Sphere d :=
  ⟨e w, by simpa only [Metric.mem_sphere,dist_zero_right,e.norm_map] using w.property⟩
theorem continuous_sphereMap {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d) :
    Continuous (sphereMap e) :=
  (e.continuous.comp continuous_subtype_val).subtype_mk _
public noncomputable def sphereHomeomorph {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d) : Sphere d ≃ₜ Sphere d where
  toFun := sphereMap e
  invFun := sphereMap e.symm
  left_inv := by intro w; apply Subtype.ext; simp [sphereMap]
  right_inv := by intro w; apply Subtype.ext; simp [sphereMap]
  continuous_toFun := continuous_sphereMap e
  continuous_invFun := continuous_sphereMap e.symm
theorem sphereMap_cone_preimage {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (s : Set (Sphere d)) :
    Ioo (0 : ℝ) 1 • ((↑) '' ((sphereMap e) ⁻¹' s)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
  ext x
  constructor
  · rintro ⟨r,hr,y,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨r,hr,e w,⟨sphereMap e w,hw,rfl⟩,by simp⟩
  · rintro ⟨r,hr,y,⟨w,hw,rfl⟩,heq⟩
    refine ⟨r,hr,e.symm w,⟨sphereMap e.symm w,?_,rfl⟩,?_⟩
    · change sphereMap e (sphereMap e.symm w) ∈ s
      convert hw using 1
      apply Subtype.ext
      simp [sphereMap]
    · have hh := congrArg e.symm heq
      simpa using hh
theorem sphereMap_measurePreserving {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d) :
    MeasurePreserving (sphereMap e) (sphereMeasure d) (sphereMeasure d) := by
  have hm := (continuous_sphereMap e).measurable
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs]
  unfold sphereMeasure
  rw [Measure.toSphere_apply' _ (hm hs),Measure.toSphere_apply' _ hs,sphereMap_cone_preimage]
  rw [e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]
theorem sphere_integral_rotation {d : ℕ} (e : Space d ≃ₗᵢ[ℝ] Space d)
    (f : Sphere d → ℂ) :
    (∫ w, f (sphereMap e w) ∂sphereMeasure d) = ∫ w, f w ∂sphereMeasure d :=
  (sphereMap_measurePreserving e).integral_comp (sphereHomeomorph e).measurableEmbedding f
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.AllDimensionalGraphGeometry
section
namespace OAI
namespace Falconer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def perpendicularPart (w v : E) : E := v - inner ℝ w v • w
theorem perpendicularPart_sub (w u v : E) :
    perpendicularPart w (u-v) = perpendicularPart w u - perpendicularPart w v := by
  simp only [perpendicularPart, inner_sub_right, sub_smul]
  abel
theorem norm_perpendicularPart_le {w : E} (hw : ‖w‖ = 1) (v : E) :
    ‖perpendicularPart w v‖ ≤ ‖v‖ := by
  have hn := norm_sub_sq_real v (inner ℝ w v • w)
  rw [real_inner_smul_right, real_inner_comm v w, norm_smul, hw,
    mul_one, Real.norm_eq_abs, sq_abs] at hn
  change ‖v - inner ℝ w v • w‖ ≤ ‖v‖
  rw [real_inner_comm v w]
  nlinarith [norm_nonneg (v - inner ℝ v w • w), norm_nonneg v, sq_nonneg (inner ℝ v w)]
theorem perpendicularPart_direction_error {w z : E} (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (v : E) :
    ‖perpendicularPart w v - perpendicularPart z v‖ ≤ 2 * ‖w-z‖ * ‖v‖ := by
  have he : perpendicularPart w v - perpendicularPart z v =
      inner ℝ z v • (z-w) + inner ℝ (z-w) v • w := by
    simp only [perpendicularPart, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖inner ℝ z v • (z-w)‖ + ‖inner ℝ (z-w) v • w‖ := norm_add_le _ _
    _ = |inner ℝ z v| * ‖z-w‖ + |inner ℝ (z-w) v| := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hw, mul_one]
    _ ≤ (‖z‖ * ‖v‖) * ‖z-w‖ + (‖z-w‖ * ‖v‖) := by
      exact add_le_add (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm z v)
        (norm_nonneg _)) (abs_real_inner_le_norm (z-w) v)
    _ = _ := by rw [hz, one_mul, norm_sub_rev z w]; ring
theorem perpendicularPart_test_error {w z : E} (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (u v : E) :
    ‖perpendicularPart w u - perpendicularPart z v‖ ≤
      ‖u-v‖ + 2 * ‖w-z‖ * ‖v‖ := by
  calc
    _ ≤ ‖perpendicularPart w u - perpendicularPart w v‖ +
        ‖perpendicularPart w v - perpendicularPart z v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖u-v‖ + 2 * ‖w-z‖ * ‖v‖ := by
      rw [← perpendicularPart_sub]
      exact add_le_add (norm_perpendicularPart_le hw _) (perpendicularPart_direction_error hw hz v)
theorem longitudinal_test_error {w z : E} (hw : ‖w‖ = 1) (u v : E) :
    |inner ℝ w u - inner ℝ z v| ≤ ‖u-v‖ + ‖w-z‖ * ‖v‖ := by
  have he : inner ℝ w u - inner ℝ z v =
      inner ℝ w (u-v) + inner ℝ (w-z) v := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [he]
  calc
    _ ≤ |inner ℝ w (u-v)| + |inner ℝ (w-z) v| := abs_add_le _ _
    _ ≤ ‖w‖ * ‖u-v‖ + ‖w-z‖ * ‖v‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ = _ := by rw [hw, one_mul]
theorem norm_le_longitudinal_add_perpendicular {w : E} (hw : ‖w‖ = 1) (v : E) :
    ‖v‖ ≤ |inner ℝ w v| + ‖perpendicularPart w v‖ := by
  have he : v = inner ℝ w v • w + perpendicularPart w v := by
    dsimp [perpendicularPart]
    abel
  calc
    ‖v‖ = ‖inner ℝ w v • w + perpendicularPart w v‖ := congrArg norm he
    _ ≤ ‖inner ℝ w v • w‖ + ‖perpendicularPart w v‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, hw, mul_one]
theorem two_test_diameter {w : E} (hw : ‖w‖ = 1) {u v : E} {a b : ℝ}
    (hlong : |inner ℝ w u - inner ℝ w v| ≤ a)
    (hperp : ‖perpendicularPart w u - perpendicularPart w v‖ ≤ b) :
    ‖u-v‖ ≤ a+b := by
  calc
    ‖u-v‖ ≤ |inner ℝ w (u-v)| + ‖perpendicularPart w (u-v)‖ :=
      norm_le_longitudinal_add_perpendicular hw _
    _ = |inner ℝ w u - inner ℝ w v| +
        ‖perpendicularPart w u - perpendicularPart w v‖ := by
      rw [inner_sub_right, perpendicularPart_sub]
    _ ≤ a+b := add_le_add hlong hperp
theorem retained_candidates_diameter {w : E} (hw : ‖w‖ = 1) {u v : E} {c τ : ℝ}
    (hu : |inner ℝ w u - c| ≤ τ) (hv : |inner ℝ w v - c| ≤ τ)
    (hpu : ‖perpendicularPart w u‖ ≤ τ) (hpv : ‖perpendicularPart w v‖ ≤ τ) :
    ‖u-v‖ ≤ 4*τ := by
  have hlong : |inner ℝ w u - inner ℝ w v| ≤ 2*τ := by
    calc
      _ = |(inner ℝ w u-c) - (inner ℝ w v-c)| := by congr 1; ring
      _ ≤ |inner ℝ w u-c| + |inner ℝ w v-c| := abs_sub _ _
      _ ≤ 2*τ := by linarith
  have hperp : ‖perpendicularPart w u - perpendicularPart w v‖ ≤ 2*τ :=
    (norm_sub_le _ _).trans (by linarith)
  exact (two_test_diameter hw hlong hperp).trans_eq (by ring)
theorem witness_tube_bound {w w₀ : E} (hw : ‖w‖ = 1) (hw₀ : ‖w₀‖ = 1)
    {u v z : E} {τ δ L : ℝ} (hδ : 0 ≤ δ)
    (hu : ‖perpendicularPart w₀ (u-z)‖ ≤ τ)
    (hv : ‖perpendicularPart w₀ (v-z)‖ ≤ τ)
    (hclose : ‖w-w₀‖ ≤ δ) (hsize : ‖u-v‖ ≤ L) :
    ‖perpendicularPart w (u-v)‖ ≤ 2*τ + 2*δ*L := by
  have he : (u-z) - (v-z) = u-v := by abel
  have hbase : ‖perpendicularPart w₀ (u-v)‖ ≤ 2*τ := by
    rw [← he, perpendicularPart_sub]
    exact (norm_sub_le _ _).trans (by linarith)
  have herror := perpendicularPart_direction_error hw hw₀ (u-v)
  have hg : 2 * ‖w-w₀‖ * ‖u-v‖ ≤ 2*δ*L := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hclose (by norm_num)) hsize
      (norm_nonneg _) (mul_nonneg (by norm_num) hδ)
  have ht := norm_sub_le_norm_sub_add_norm_sub
    (perpendicularPart w (u-v)) (perpendicularPart w₀ (u-v)) 0
  simp only [sub_zero] at ht
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.NonstationaryGeometry
section
namespace OAI
namespace Falconer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem perpendicularPart_self_adjoint (w u v : E) :
    inner ℝ (perpendicularPart w u) v = inner ℝ u (perpendicularPart w v) := by
  simp only [perpendicularPart, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u w]
  ring
theorem perpendicularPart_orthogonal {w : E} (hw : ‖w‖ = 1) (v : E) :
    inner ℝ w (perpendicularPart w v) = 0 := by
  simp only [perpendicularPart, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hw, one_pow, mul_one, sub_self]
theorem perpendicularPart_inner_original {w : E} (hw : ‖w‖ = 1) (v : E) :
    inner ℝ (perpendicularPart w v) v = ‖perpendicularPart w v‖^2 := by
  have hp := perpendicularPart_orthogonal hw v
  have hp' : inner ℝ (perpendicularPart w v) w = 0 := by
    rw [real_inner_comm, hp]
  have hid : v = perpendicularPart w v + inner ℝ w v • w := by
    dsimp [perpendicularPart]
    abel
  calc
    _ = inner ℝ (perpendicularPart w v)
        (perpendicularPart w v + inner ℝ w v • w) :=
      congrArg (inner ℝ (perpendicularPart w v)) hid
    _ = _ := by
      rw [inner_add_right, real_inner_smul_right, hp', mul_zero, add_zero,
        real_inner_self_eq_norm_sq]
theorem exists_unit_tangent {w : E} (hw : ‖w‖ = 1) (v : E)
    (hne : perpendicularPart w v ≠ 0) :
    ∃ t : E, ‖t‖ = 1 ∧ inner ℝ w t = 0 ∧
      inner ℝ t v = ‖perpendicularPart w v‖ := by
  let p := perpendicularPart w v
  have hp : 0 < ‖p‖ := norm_pos_iff.mpr hne
  refine ⟨‖p‖⁻¹ • p, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  · rw [real_inner_smul_right, perpendicularPart_orthogonal hw v, mul_zero]
  · rw [real_inner_smul_left, perpendicularPart_inner_original hw v]
    dsimp only [p]
    field_simp
theorem angular_phase_derivative_error {w w₀ t : E}
    (hw : ‖w‖ = 1) (hw₀ : ‖w₀‖ = 1) (ht : ‖t‖ = 1)
    (htan : inner ℝ w₀ t = 0) (v d : E) :
    |inner ℝ (perpendicularPart w t) v - inner ℝ t d| ≤
      ‖v-d‖ + 2 * ‖w-w₀‖ * ‖d‖ := by
  have hbase : inner ℝ t (perpendicularPart w₀ d) = inner ℝ t d := by
    have htzero : inner ℝ t w₀ = 0 := by rw [real_inner_comm, htan]
    simp only [perpendicularPart, inner_sub_right, real_inner_smul_right,
      htzero, mul_zero, sub_zero]
  rw [perpendicularPart_self_adjoint, ← hbase, ← inner_sub_right]
  calc
    _ ≤ ‖t‖ * ‖perpendicularPart w v - perpendicularPart w₀ d‖ := abs_real_inner_le_norm _ _
    _ = ‖perpendicularPart w v - perpendicularPart w₀ d‖ := by rw [ht, one_mul]
    _ ≤ _ := perpendicularPart_test_error hw hw₀ v d
theorem perpendicular_failure_nonstationary {w₀ d : E} (hw₀ : ‖w₀‖ = 1)
    {τ : ℝ} (hτ : 0 < τ) (hbad : τ < ‖perpendicularPart w₀ d‖) :
    ∃ t : E, ‖t‖ = 1 ∧ inner ℝ w₀ t = 0 ∧
      ∀ w v : E, ‖w‖ = 1 →
        ‖v-d‖ + 2 * ‖w-w₀‖ * ‖d‖ ≤ τ/2 →
        τ/2 ≤ |inner ℝ (perpendicularPart w t) v| := by
  have hne : perpendicularPart w₀ d ≠ 0 := by
    intro he
    rw [he, norm_zero] at hbad
    linarith
  obtain ⟨t, ht, htan, hvalue⟩ := exists_unit_tangent hw₀ d hne
  refine ⟨t, ht, htan, ?_⟩
  intro w v hw herr
  have he := (angular_phase_derivative_error hw hw₀ ht htan v d).trans herr
  rw [hvalue] at he
  have habs := abs_sub_le ‖perpendicularPart w₀ d‖
    (inner ℝ (perpendicularPart w t) v) 0
  rw [sub_zero, abs_of_nonneg (norm_nonneg _), sub_zero, abs_sub_comm] at habs
  linarith
theorem longitudinal_failure_nonstationary {w₁ w₂ z₁ z₂ : E}
    (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (v₁ v₂ d₁ d₂ : E) {τ : ℝ}
    (hbad : τ < |inner ℝ z₁ d₁ + inner ℝ z₂ d₂|)
    (herr : (‖v₁-d₁‖ + ‖w₁-z₁‖ * ‖d₁‖) +
      (‖v₂-d₂‖ + ‖w₂-z₂‖ * ‖d₂‖) ≤ τ/2) :
    τ/2 ≤ |inner ℝ w₁ v₁ + inner ℝ w₂ v₂| := by
  have he₁ := longitudinal_test_error hw₁ v₁ d₁ (z := z₁)
  have he₂ := longitudinal_test_error hw₂ v₂ d₂ (z := z₂)
  have he : |(inner ℝ w₁ v₁ + inner ℝ w₂ v₂) -
      (inner ℝ z₁ d₁ + inner ℝ z₂ d₂)| ≤ τ/2 := by
    calc
      _ = |(inner ℝ w₁ v₁ - inner ℝ z₁ d₁) +
          (inner ℝ w₂ v₂ - inner ℝ z₂ d₂)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add he₁ he₂).trans herr)
  have ht := abs_sub_le (inner ℝ z₁ d₁ + inner ℝ z₂ d₂)
    (inner ℝ w₁ v₁ + inner ℝ w₂ v₂) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at ht
  linarith
end Falconer
end OAI
end


namespace OAI.Falconer
open MeasureTheory
open scoped ENNReal
public def _falconerTarget : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsCompact S →
    (∀ γ : ℝ → EuclideanSpace ℝ (Fin d), ContDiff ℝ 1 γ → μH[1] (S ∩ Set.range γ) = 0) →
    (d : ℝ≥0∞) / 2 < dimH S →
    volume (OMA.S_wp_falconer_s_conjecture.distanceSet S) ≠ 0
end OAI.Falconer


namespace OAI.Falconer
public def _falcMilestone_1 : Prop := ∀ (k : ℕ), 1 ≤ k + 1
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2

def H1 : Prop := OAI.Falconer._falcMilestone_1

def H2 : Prop := OAI.Falconer._falcMilestone_1 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3.H2 := by
  intro h1 h2; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2
