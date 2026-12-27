import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


-- OAI.MeasureTheory.Falconer.Slicing.GaussianMomentWeights
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianFrostmanFactor (h : ℕ) (s : ℝ) : ℝ :=
  1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-s))
theorem gaussian_point_moment_weight
    (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {Kt t C : ℝ} (hKt : 0 ≤ Kt) (ht : (h:ℝ) < t) (g N : ℕ) (hg : g ≤ N)
    (hmass : μ univ ≤ 1)
    (hball : ∀ x : Space d, ∀ j : ℕ, j ≤ N →
      μ (ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (Kt*(1/(2:ℝ)^j)^t))
    (hC : (4*gaussianVectorBandConstant)^h*Kt*gaussianFrostmanFactor h t ≤ C) :
    (∫⁻ p : (Fin h → Space d) × Space h,
      ((gaussianPointSliceMeasure μ p.1 p.2 (1/(2:ℝ)^N)).prod
        (gaussianPointSliceMeasure μ p.1 p.2 (1/(2:ℝ)^N)))
        {z | dist z.1 z.2 < 2*((1/(2:ℝ)^g)/2)} ∂(gaussianRows d h).prod volume) ≤
      ENNReal.ofReal (C*((2:ℝ)^g)^((h:ℝ)-t)) := by
  have hVC := gaussianVectorBandConstant_pos
  have hr : (2:ℝ)*((1/(2:ℝ)^g)/2) = 1/(2:ℝ)^g := by ring
  rw [hr]
  apply (gaussian_point_slice_close_frostman μ hKt ht g N hg hmass hball).trans
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (4*gaussianVectorBandConstant)^h)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ((4*gaussianVectorBandConstant)^h*Kt*gaussianFrostmanFactor h t)*
      ((2:ℝ)^g)^((h:ℝ)-t) := by unfold gaussianFrostmanFactor; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by positivity) _)
theorem gaussian_direction_moment_weight
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {Kq q C : ℝ} (hKq : 0 ≤ Kq) (hq : (h:ℝ) < q) (g N : ℕ) (hg : g ≤ N)
    (hmass : ν univ ≤ 1)
    (hball : ∀ x : Sphere d, ∀ j : ℕ, j ≤ N →
      ν (ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (Kq*(1/(2:ℝ)^j)^q))
    (hchart : ∀ᵐ z : Sphere d × Sphere d ∂ν.prod ν,
      0 ≤ inner ℝ (z.1:Space d) (z.2:Space d))
    (hC : (2*gaussianPairBandConstant)^h*Kq*gaussianFrostmanFactor h q ≤ C) :
    (∫⁻ A : Fin h → Space d,
      ((gaussianDirectionSliceMeasure ν A (1/(2:ℝ)^N)).prod
        (gaussianDirectionSliceMeasure ν A (1/(2:ℝ)^N)))
        {z | dist z.1 z.2 < 2*((1/(2:ℝ)^g)/2)} ∂gaussianRows d h) ≤
      ENNReal.ofReal (C*((2:ℝ)^g)^((h:ℝ)-q)) := by
  have hPC := gaussianPairBandConstant_pos
  have hr : (2:ℝ)*((1/(2:ℝ)^g)/2) = 1/(2:ℝ)^g := by ring
  rw [hr]
  apply (gaussian_direction_slice_close_frostman ν hKq hq g N hg hmass hball hchart).trans
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*gaussianPairBandConstant)^h)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ((2*gaussianPairBandConstant)^h*Kq*gaussianFrostmanFactor h q)*
      ((2:ℝ)^g)^((h:ℝ)-q) := by unfold gaussianFrostmanFactor; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by positivity) _)
theorem gaussian_direction_total_moment_bound
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {Kq q C : ℝ} (hKq : 0 ≤ Kq) (hq : (h:ℝ) < q) (N : ℕ)
    (hmass : ν univ ≤ 1)
    (hball : ∀ x : Sphere d, ∀ j : ℕ, j ≤ N →
      ν (ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (Kq*(1/(2:ℝ)^j)^q))
    (hchart : ∀ᵐ z : Sphere d × Sphere d ∂ν.prod ν,
      0 ≤ inner ℝ (z.1:Space d) (z.2:Space d))
    (hC : (2*gaussianPairBandConstant)^h*(|Kq*gaussianFrostmanFactor h q|+1) ≤ C) :
    (∫⁻ A : Fin h → Space d, (gaussianDirectionMass ν (1/(2:ℝ)^N) A)^2
      ∂gaussianRows d h) ≤ ENNReal.ofReal C := by
  have hPC := gaussianPairBandConstant_pos
  apply (gaussian_direction_mass_second_moment ν hKq hq N hmass hball hchart).trans
  have hb : ENNReal.ofReal (Kq*gaussianFrostmanFactor h q)+1 ≤
      ENNReal.ofReal (|Kq*gaussianFrostmanFactor h q|+1) := by
    rw [ENNReal.ofReal_add (abs_nonneg _) zero_le_one,ENNReal.ofReal_one]
    exact add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl
  apply (mul_le_mul' le_rfl hb).trans
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*gaussianPairBandConstant)^h)]
  exact ENNReal.ofReal_le_ofReal hC
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ProductRestrictionLoss
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
theorem product_restriction_incidence_loss (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν] (E : Set (X × Y)) (hE : MeasurableSet E)
    (P : Set X) (Q : Set Y) :
    (μ.prod ν) E ≤ (μ.restrict P).prod (ν.restrict Q) E +
      μ Pᶜ*ν univ + μ univ*ν Qᶜ := by
  have hs : E ⊆ (E ∩ (P ×ˢ Q)) ∪ (Pᶜ ×ˢ univ) ∪ (univ ×ˢ Qᶜ) := by
    intro z hz
    by_cases hp : z.1 ∈ P
    · by_cases hq : z.2 ∈ Q
      · exact Or.inl (Or.inl ⟨hz,hp,hq⟩)
      · exact Or.inr ⟨mem_univ _,hq⟩
    · exact Or.inl (Or.inr ⟨hp,mem_univ _⟩)
  rw [Measure.prod_restrict,Measure.restrict_apply hE]
  calc
    _ ≤ (μ.prod ν) ((E ∩ (P ×ˢ Q)) ∪ (Pᶜ ×ˢ univ) ∪ (univ ×ˢ Qᶜ)) := measure_mono hs
    _ ≤ (μ.prod ν) ((E ∩ (P ×ˢ Q)) ∪ (Pᶜ ×ˢ univ)) + (μ.prod ν) (univ ×ˢ Qᶜ) :=
      measure_union_le _ _
    _ ≤ ((μ.prod ν) (E ∩ (P ×ˢ Q)) + (μ.prod ν) (Pᶜ ×ˢ univ)) +
        (μ.prod ν) (univ ×ˢ Qᶜ) := add_le_add_left (measure_union_le _ _) _
    _ = _ := by rw [Measure.prod_prod,Measure.prod_prod]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.BallTruncation
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
theorem measurable_ball_mass (μ : Measure X) [SFinite μ] (r : ℝ) :
    Measurable (fun x => μ (ball x r)) := by
  have hS : MeasurableSet {z : X × X | dist z.1 z.2 < r} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hm := measurable_measure_prodMk_left (ν := μ) hS
  convert hm using 1
  ext x
  congr 1
  ext y
  simp only [mem_preimage,mem_ofPred_eq,mem_ball,dist_comm]
theorem ball_mass_pair_integral (μ : Measure X) [SFinite μ] (r : ℝ) :
    (∫⁻ x, μ (ball x r) ∂μ) = (μ.prod μ) {z | dist z.1 z.2 < r} := by
  rw [Measure.prod_apply (measurableSet_lt (by fun_prop) measurable_const)]
  apply lintegral_congr
  intro x
  congr 1
  ext y
  simp only [mem_preimage,mem_ofPred_eq,mem_ball,dist_comm]
theorem excessive_ball_mass (μ : Measure X) [SFinite μ] (r : ℝ)
    {B : ℝ≥0∞} (hB : B ≠ 0) :
    μ {x | B < μ (ball x r)} ≤ B⁻¹*(μ.prod μ) {z | dist z.1 z.2 < r} := by
  by_cases hTop : B = ∞
  · simp [hTop]
  calc
    _ ≤ μ {x | B ≤ μ (ball x r)} := measure_mono (show {x | B < μ (ball x r)} ⊆
        {x | B ≤ μ (ball x r)} from by
      intro x hx
      change B < μ (ball x r) at hx
      exact hx.le)
    _ ≤ (∫⁻ x, μ (ball x r) ∂μ)/B :=
      meas_ge_le_lintegral_div (measurable_ball_mass μ r).aemeasurable hB hTop
    _ = _ := by rw [ball_mass_pair_integral,div_eq_mul_inv,mul_comm]
omit [SecondCountableTopology X] in
theorem restricted_good_ball_bound (μ : Measure X) [SFinite μ] (r : ℝ) (B : ℝ≥0∞) :
    ∀ a : X, (μ.restrict {x | μ (ball x (2*r)) ≤ B}) (ball a r) ≤ B := by
  intro a
  rw [Measure.restrict_apply measurableSet_ball]
  by_cases hne : (ball a r ∩ {x | μ (ball x (2*r)) ≤ B}).Nonempty
  · obtain ⟨x,hxa,hx⟩ := hne
    have hsub : ball a r ∩ {x | μ (ball x (2*r)) ≤ B} ⊆ ball x (2*r) := by
      rintro y ⟨hy,_⟩
      rw [mem_ball] at hxa hy ⊢
      have htri := dist_triangle y a x
      rw [dist_comm a x] at htri
      linarith
    exact (measure_mono hsub).trans hx
  · rw [Set.not_nonempty_iff_eq_empty.mp hne,measure_empty]
    exact bot_le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.FiniteBallPruning
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {X ι : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [Fintype ι]
public def finiteBallGood (μ : Measure X) (r : ι → ℝ) (B : ι → ℝ≥0∞) : Set X :=
  {x | ∀ i, μ (ball x (2*r i)) ≤ B i}
omit [SecondCountableTopology X] [BorelSpace X] in
theorem finiteBallGood_compl_mass (μ : Measure X) [SFinite μ]
    (r : ι → ℝ) (B : ι → ℝ≥0∞) :
    μ (finiteBallGood μ r B)ᶜ ≤ ∑ i, μ {x | B i < μ (ball x (2*r i))} := by
  have he : (finiteBallGood μ r B)ᶜ = ⋃ i, {x | B i < μ (ball x (2*r i))} := by
    ext x
    simp [finiteBallGood,not_forall,not_le]
  rw [he]
  exact measure_iUnion_fintype_le _ _
omit [SecondCountableTopology X] [Fintype ι] in
theorem finiteBallGood_ball_bound (μ : Measure X) [SFinite μ]
    (r : ι → ℝ) (B : ι → ℝ≥0∞) (i : ι) (a : X) :
    (μ.restrict (finiteBallGood μ r B)) (ball a (r i)) ≤ B i := by
  calc
    _ ≤ (μ.restrict {x | μ (ball x (2*r i)) ≤ B i}) (ball a (r i)) :=
      Measure.restrict_mono_set μ (s := finiteBallGood μ r B)
        (t := {x | μ (ball x (2*r i)) ≤ B i}) (fun _ hx => hx i) _
    _ ≤ _ := restricted_good_ball_bound μ (r i) (B i) a
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianBallTruncation
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_direction_ball_deletion (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {r ρ : ℝ} {T B : ℝ≥0∞} (hT : 0 < T)
    (hpair : (∫⁻ A : Fin h → Space d,
      ((gaussianDirectionSliceMeasure ν A r).prod (gaussianDirectionSliceMeasure ν A r))
        {z | dist z.1 z.2 < ρ} ∂gaussianRows d h) ≤ B) :
    (∫⁻ A : Fin h → Space d,
      gaussianDirectionSliceMeasure ν A r
        {w | T < gaussianDirectionSliceMeasure ν A r (ball w ρ)} ∂gaussianRows d h) ≤ T⁻¹*B := by
  calc
    _ ≤ ∫⁻ A : Fin h → Space d, T⁻¹*
        ((gaussianDirectionSliceMeasure ν A r).prod (gaussianDirectionSliceMeasure ν A r))
          {z | dist z.1 z.2 < ρ} ∂gaussianRows d h :=
      lintegral_mono (fun A => excessive_ball_mass (gaussianDirectionSliceMeasure ν A r) ρ hT.ne')
    _ = T⁻¹*∫⁻ A : Fin h → Space d,
        ((gaussianDirectionSliceMeasure ν A r).prod (gaussianDirectionSliceMeasure ν A r))
          {z | dist z.1 z.2 < ρ} ∂gaussianRows d h :=
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hT.ne')
    _ ≤ _ := mul_le_mul_right hpair _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPointTruncation
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_point_ball_deletion (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {r ρ : ℝ} {T B : ℝ≥0∞} (hT : 0 < T)
    (hpair : (∫⁻ p : (Fin h → Space d) × Space h,
      ((gaussianPointSliceMeasure μ p.1 p.2 r).prod (gaussianPointSliceMeasure μ p.1 p.2 r))
        {z | dist z.1 z.2 < ρ} ∂(gaussianRows d h).prod volume) ≤ B) :
    (∫⁻ p : (Fin h → Space d) × Space h,
      gaussianPointSliceMeasure μ p.1 p.2 r
        {x | T < gaussianPointSliceMeasure μ p.1 p.2 r (ball x ρ)}
          ∂(gaussianRows d h).prod volume) ≤ T⁻¹*B := by
  calc
    _ ≤ ∫⁻ p : (Fin h → Space d) × Space h, T⁻¹*
        ((gaussianPointSliceMeasure μ p.1 p.2 r).prod (gaussianPointSliceMeasure μ p.1 p.2 r))
          {z | dist z.1 z.2 < ρ} ∂(gaussianRows d h).prod volume :=
      lintegral_mono (fun p => excessive_ball_mass (gaussianPointSliceMeasure μ p.1 p.2 r) ρ hT.ne')
    _ = T⁻¹*∫⁻ p : (Fin h → Space d) × Space h,
        ((gaussianPointSliceMeasure μ p.1 p.2 r).prod (gaussianPointSliceMeasure μ p.1 p.2 r))
          {z | dist z.1 z.2 < ρ} ∂(gaussianRows d h).prod volume :=
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hT.ne')
    _ ≤ _ := mul_le_mul_right hpair _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianBallMeasurable
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_direction_ball_mass_measurable (ν : Measure (Sphere d)) [SFinite ν] (r ρ : ℝ) :
    Measurable (fun p : (Fin h → Space d) × Sphere d =>
      gaussianDirectionSliceMeasure ν p.1 r (ball p.2 ρ)) := by
  simp only [gaussianDirectionSliceMeasure,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply measurableSet_ball]
  apply Measurable.const_mul
  let S : Set (((Fin h → Space d) × Sphere d) × Sphere d) :=
    {p | dist p.2 p.1.2 < ρ ∧ ∀ i, |inner ℝ (p.2:Space d) (p.1.1 i)| ≤ r}
  have hS : MeasurableSet S := by
    simp only [S,ofPred_and,ofPred_forall]
    apply MeasurableSet.inter (measurableSet_lt (by fun_prop) measurable_const)
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  convert (measurable_measure_prodMk_left (ν := ν) hS) using 1
  ext p
  congr 1
theorem gaussian_point_ball_mass_measurable (μ : Measure (Space d)) [SFinite μ] (r ρ : ℝ) :
    Measurable (fun p : ((Fin h → Space d) × Space h) × Space d =>
      gaussianPointSliceMeasure μ p.1.1 p.1.2 r (ball p.2 ρ)) := by
  simp only [gaussianPointSliceMeasure,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply measurableSet_ball]
  apply Measurable.const_mul
  let S : Set ((((Fin h → Space d) × Space h) × Space d) × Space d) :=
    {p | dist p.2 p.1.2 < ρ ∧ ∀ i, |inner ℝ p.2 (p.1.1.1 i)-p.1.1.2 i| ≤ r}
  have hS : MeasurableSet S := by
    simp only [S,ofPred_and,ofPred_forall]
    apply MeasurableSet.inter (measurableSet_lt (by fun_prop) measurable_const)
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const
  convert (measurable_measure_prodMk_left (ν := μ) hS) using 1
  ext p
  congr 1
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianRestrictedMass
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d h : ℕ}
theorem parameter_restricted_mass_measurable {P X : Type*} [MeasurableSpace P] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (B G : Set (P × X)) (hB : MeasurableSet B) (hG : MeasurableSet G) :
    Measurable (fun p : P => (μ.restrict {x | (p,x) ∈ B}) {x | (p,x) ∈ G}) := by
  convert (measurable_measure_prodMk_left (ν := μ) (hG.inter hB)) using 1
  ext p
  rw [Measure.restrict_apply (show MeasurableSet {x | (p,x) ∈ G} from
    hG.preimage measurable_prodMk_left)]
  rfl
theorem gaussian_direction_restriction_mass_measurable
    (ν : Measure (Sphere d)) [SFinite ν] (r : ℝ)
    (G : Set ((Fin h → Space d) × Sphere d)) (hG : MeasurableSet G) :
    Measurable (fun A : Fin h → Space d =>
      gaussianDirectionSliceMeasure ν A r {w | (A,w) ∈ G}) := by
  simp only [gaussianDirectionSliceMeasure,Measure.smul_apply,smul_eq_mul]
  apply Measurable.const_mul
  let B : Set ((Fin h → Space d) × Sphere d) :=
    {p | ∀ i, |inner ℝ (p.2:Space d) (p.1 i)| ≤ r}
  have hB : MeasurableSet B := by
    simp only [B,ofPred_forall]
    exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
  exact parameter_restricted_mass_measurable ν B G hB hG
theorem gaussian_point_restriction_mass_measurable
    (μ : Measure (Space d)) [SFinite μ] (r : ℝ)
    (G : Set (((Fin h → Space d) × Space h) × Space d)) (hG : MeasurableSet G) :
    Measurable (fun p : (Fin h → Space d) × Space h =>
      gaussianPointSliceMeasure μ p.1 p.2 r {x | (p,x) ∈ G}) := by
  simp only [gaussianPointSliceMeasure,Measure.smul_apply,smul_eq_mul]
  apply Measurable.const_mul
  let B : Set (((Fin h → Space d) × Space h) × Space d) :=
    {p | ∀ i, |inner ℝ p.2 (p.1.1 i)-p.1.2 i| ≤ r}
  have hB : MeasurableSet B := by
    simp only [B,ofPred_forall]
    exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
  exact parameter_restricted_mass_measurable μ B G hB hG
theorem gaussian_direction_bad_ball_mass_measurable
    (ν : Measure (Sphere d)) [SFinite ν] (r ρ : ℝ) (T : ℝ≥0∞) :
    Measurable (fun A : Fin h → Space d =>
      gaussianDirectionSliceMeasure ν A r
        {w | T < gaussianDirectionSliceMeasure ν A r (Metric.ball w ρ)}) :=
  gaussian_direction_restriction_mass_measurable ν r _
    (measurableSet_lt measurable_const (gaussian_direction_ball_mass_measurable ν r ρ))
theorem gaussian_point_bad_ball_mass_measurable
    (μ : Measure (Space d)) [SFinite μ] (r ρ : ℝ) (T : ℝ≥0∞) :
    Measurable (fun p : (Fin h → Space d) × Space h =>
      gaussianPointSliceMeasure μ p.1 p.2 r
        {x | T < gaussianPointSliceMeasure μ p.1 p.2 r (Metric.ball x ρ)}) :=
  gaussian_point_restriction_mass_measurable μ r _
    (measurableSet_lt measurable_const (gaussian_point_ball_mass_measurable μ r ρ))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianFinitePruning
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ} {ι : Type*} [Fintype ι]
theorem gaussian_direction_finite_ball_deletion
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (δ : ℝ)
    (r : ι → ℝ) (T C : ι → ℝ≥0∞) (hT : ∀ i, 0 < T i)
    (hp : ∀ i, (∫⁻ A : Fin h → Space d,
      ((gaussianDirectionSliceMeasure ν A δ).prod (gaussianDirectionSliceMeasure ν A δ))
        {z | dist z.1 z.2 < 2*r i} ∂gaussianRows d h) ≤ C i) :
    (∫⁻ A : Fin h → Space d, gaussianDirectionSliceMeasure ν A δ
      (finiteBallGood (gaussianDirectionSliceMeasure ν A δ) r T)ᶜ ∂gaussianRows d h) ≤
        ∑ i, (T i)⁻¹*C i := by
  classical
  calc
    _ ≤ ∫⁻ A : Fin h → Space d, ∑ i,
        gaussianDirectionSliceMeasure ν A δ
          {w | T i < gaussianDirectionSliceMeasure ν A δ (ball w (2*r i))}
          ∂gaussianRows d h :=
      lintegral_mono (fun A => finiteBallGood_compl_mass _ r T)
    _ = ∑ i, ∫⁻ A : Fin h → Space d, gaussianDirectionSliceMeasure ν A δ
        {w | T i < gaussianDirectionSliceMeasure ν A δ (ball w (2*r i))}
        ∂gaussianRows d h := lintegral_finsetSum _
          (fun i _ => gaussian_direction_bad_ball_mass_measurable ν δ (2*r i) (T i))
    _ ≤ _ := Finset.sum_le_sum (fun i _ => gaussian_direction_ball_deletion ν (hT i) (hp i))
theorem gaussian_point_finite_ball_deletion
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (δ : ℝ)
    (r : ι → ℝ) (T C : ι → ℝ≥0∞) (hT : ∀ i, 0 < T i)
    (hp : ∀ i, (∫⁻ p : (Fin h → Space d) × Space h,
      ((gaussianPointSliceMeasure μ p.1 p.2 δ).prod (gaussianPointSliceMeasure μ p.1 p.2 δ))
        {z | dist z.1 z.2 < 2*r i} ∂(gaussianRows d h).prod volume) ≤ C i) :
    (∫⁻ p : (Fin h → Space d) × Space h, gaussianPointSliceMeasure μ p.1 p.2 δ
      (finiteBallGood (gaussianPointSliceMeasure μ p.1 p.2 δ) r T)ᶜ
        ∂(gaussianRows d h).prod volume) ≤ ∑ i, (T i)⁻¹*C i := by
  classical
  calc
    _ ≤ ∫⁻ p : (Fin h → Space d) × Space h, ∑ i,
        gaussianPointSliceMeasure μ p.1 p.2 δ
          {x | T i < gaussianPointSliceMeasure μ p.1 p.2 δ (ball x (2*r i))}
          ∂(gaussianRows d h).prod volume :=
      lintegral_mono (fun p => finiteBallGood_compl_mass _ r T)
    _ = ∑ i, ∫⁻ p : (Fin h → Space d) × Space h, gaussianPointSliceMeasure μ p.1 p.2 δ
        {x | T i < gaussianPointSliceMeasure μ p.1 p.2 δ (ball x (2*r i))}
        ∂(gaussianRows d h).prod volume := lintegral_finsetSum _
          (fun i _ => gaussian_point_bad_ball_mass_measurable μ δ (2*r i) (T i))
    _ ≤ _ := Finset.sum_le_sum (fun i _ => gaussian_point_ball_deletion μ (hT i) (hp i))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPairRestrictions
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_pair_restriction_mass_measurable
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [SFinite μ] [SFinite ν]
    (r : ℝ) (G : Set (((Fin h → Space d) × Space h) × (Space d × Sphere d)))
    (hG : MeasurableSet G) :
    Measurable (fun p : (Fin h → Space d) × Space h =>
      (gaussianPointSliceMeasure μ p.1 p.2 r).prod (gaussianDirectionSliceMeasure ν p.1 r)
        {t | (p,t) ∈ G}) := by
  let B : Set (((Fin h → Space d) × Space h) × (Space d × Sphere d)) :=
    {p | p.2.1 ∈ gaussianPointBand p.1.1 p.1.2 r ∧ p.2.2 ∈ gaussianDirectionBand p.1.1 r}
  have hB : MeasurableSet B := by
    change MeasurableSet {p : ((Fin h → Space d) × Space h) × (Space d × Sphere d) |
      (∀ i, |inner ℝ p.2.1 (p.1.1 i)-p.1.2 i| ≤ r) ∧
      ∀ i, |inner ℝ (p.2.2:Space d) (p.1.1 i)| ≤ r}
    simp only [ofPred_and,ofPred_forall]
    apply MeasurableSet.inter
    · exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
    · exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
  have hm := parameter_restricted_mass_measurable (μ.prod ν) B G hB hG
  convert (hm.const_mul (ENNReal.ofReal (r^(-(h:ℝ))))).const_mul
    (ENNReal.ofReal (r^(-(h:ℝ)))) using 1
  ext p
  simp only [gaussianPointSliceMeasure,gaussianDirectionSliceMeasure,Measure.prod_smul_left,
    Measure.prod_smul_right,Measure.smul_apply,smul_eq_mul,Measure.prod_restrict]
  rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPruningSets
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d h : ℕ} {ι : Type*} [Fintype ι]
public def gaussianPointGood (μ : Measure (Space d)) (δ : ℝ) (r : ι → ℝ) (T : ι → ℝ≥0∞)
    (p : (Fin h → Space d) × Space h) : Set (Space d) :=
  finiteBallGood (gaussianPointSliceMeasure μ p.1 p.2 δ) r T
public def gaussianDirectionGood (ν : Measure (Sphere d)) (δ : ℝ) (r : ι → ℝ)
    (T : ι → ℝ≥0∞) (M : ℝ≥0∞) (A : Fin h → Space d) : Set (Sphere d) :=
  {w | gaussianDirectionMass ν δ A ≤ M ∧ w ∈ finiteBallGood (gaussianDirectionSliceMeasure ν A δ) r T}
theorem gaussianPointGood_measurable_joint (μ : Measure (Space d)) [SFinite μ]
    (δ : ℝ) (r : ι → ℝ) (T : ι → ℝ≥0∞) :
    MeasurableSet {p : ((Fin h → Space d) × Space h) × Space d |
      p.2 ∈ gaussianPointGood μ δ r T p.1} := by
  change MeasurableSet {p : ((Fin h → Space d) × Space h) × Space d |
    ∀ i, gaussianPointSliceMeasure μ p.1.1 p.1.2 δ (ball p.2 (2*r i)) ≤ T i}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun i => measurableSet_le
    (gaussian_point_ball_mass_measurable μ δ (2*r i)) measurable_const)
theorem gaussianDirectionGood_measurable_joint (ν : Measure (Sphere d)) [SFinite ν]
    (δ : ℝ) (r : ι → ℝ) (T : ι → ℝ≥0∞) (M : ℝ≥0∞) :
    MeasurableSet {p : (Fin h → Space d) × Sphere d | p.2 ∈ gaussianDirectionGood ν δ r T M p.1} := by
  change MeasurableSet {p : (Fin h → Space d) × Sphere d |
    gaussianDirectionMass ν δ p.1 ≤ M ∧
    ∀ i, gaussianDirectionSliceMeasure ν p.1 δ (ball p.2 (2*r i)) ≤ T i}
  simp only [ofPred_and,ofPred_forall]
  apply MeasurableSet.inter
  · exact measurableSet_le ((gaussianDirectionMass_measurable ν δ).comp measurable_fst) measurable_const
  · exact MeasurableSet.iInter (fun i => measurableSet_le
      (gaussian_direction_ball_mass_measurable ν δ (2*r i)) measurable_const)
omit [Fintype ι] in
theorem gaussianPointGood_ball (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (δ : ℝ) (r : ι → ℝ) (T : ι → ℝ≥0∞) (p : (Fin h → Space d) × Space h) (i : ι) (a : Space d) :
    ((gaussianPointSliceMeasure μ p.1 p.2 δ).restrict (gaussianPointGood μ δ r T p))
      (ball a (r i)) ≤ T i := finiteBallGood_ball_bound _ r T i a
omit [Fintype ι] in
theorem gaussianDirectionGood_ball (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    (δ : ℝ) (r : ι → ℝ) (T : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (A : Fin h → Space d) (i : ι) (a : Sphere d) :
    ((gaussianDirectionSliceMeasure ν A δ).restrict (gaussianDirectionGood ν δ r T M A))
      (ball a (r i)) ≤ T i := by
  calc
    _ ≤ ((gaussianDirectionSliceMeasure ν A δ).restrict
        (finiteBallGood (gaussianDirectionSliceMeasure ν A δ) r T)) (ball a (r i)) :=
      Measure.restrict_mono_set _ (s := gaussianDirectionGood ν δ r T M A)
        (t := finiteBallGood (gaussianDirectionSliceMeasure ν A δ) r T) (fun _ hw => hw.2) _
    _ ≤ _ := finiteBallGood_ball_bound _ r T i a
omit [Fintype ι] in
theorem gaussianDirectionGood_mass (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    (δ : ℝ) (r : ι → ℝ) (T : ι → ℝ≥0∞) (M : ℝ≥0∞) (A : Fin h → Space d) :
    ((gaussianDirectionSliceMeasure ν A δ).restrict (gaussianDirectionGood ν δ r T M A)) univ ≤ M := by
  by_cases hm : gaussianDirectionMass ν δ A ≤ M
  · calc
      _ ≤ gaussianDirectionSliceMeasure ν A δ univ := Measure.restrict_le_self _
      _ = gaussianDirectionMass ν δ A := by
        simp [gaussianDirectionSliceMeasure,gaussianDirectionMass,Measure.smul_apply]
      _ ≤ _ := hm
  · have he : gaussianDirectionGood ν δ r T M A = ∅ := by ext w; simp [gaussianDirectionGood,hm]
    simp only [he,Measure.restrict_empty,Measure.coe_zero,Pi.zero_apply]
    exact zero_le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPrunedIncidence
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d h : ℕ} {ι : Type*} [Fintype ι]
public noncomputable def gaussianPrunedIncidence
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) (δ : ℝ)
    (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (E : Set (Space d × Sphere d)) (p : (Fin h → Space d) × Space h) : ℝ≥0∞ :=
  ((gaussianPointSliceMeasure μ p.1 p.2 δ).restrict (gaussianPointGood μ δ r TP p)).prod
    ((gaussianDirectionSliceMeasure ν p.1 δ).restrict (gaussianDirectionGood ν δ r TD M p.1)) E
theorem gaussianPrunedIncidence_measurable
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (δ : ℝ) (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (E : Set (Space d × Sphere d)) (hE : MeasurableSet E) :
    Measurable (gaussianPrunedIncidence (h := h) μ ν δ r TP TD M E) := by
  let G : Set (((Fin h → Space d) × Space h) × (Space d × Sphere d)) :=
    {q | q.2 ∈ E ∧ q.2.1 ∈ gaussianPointGood μ δ r TP q.1 ∧
      q.2.2 ∈ gaussianDirectionGood ν δ r TD M q.1.1}
  have hG : MeasurableSet G := by
    have hp := (gaussianPointGood_measurable_joint (h := h) μ δ r TP).preimage
      (show Measurable (fun q : ((Fin h → Space d) × Space h) × (Space d × Sphere d) =>
        (q.1,q.2.1)) from by fun_prop)
    have hd := (gaussianDirectionGood_measurable_joint (h := h) ν δ r TD M).preimage
      (show Measurable (fun q : ((Fin h → Space d) × Space h) × (Space d × Sphere d) =>
        (q.1.1,q.2.2)) from by fun_prop)
    exact (hE.preimage measurable_snd).inter (hp.inter hd)
  convert gaussian_pair_restriction_mass_measurable μ ν δ G hG using 1
  ext p
  rw [gaussianPrunedIncidence,Measure.prod_restrict,Measure.restrict_apply hE]
  congr 1
omit [Fintype ι] in
theorem gaussian_pruning_pointwise_loss
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (δ : ℝ) (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (E : Set (Space d × Sphere d)) (hE : MeasurableSet E)
    (p : (Fin h → Space d) × Space h) :
    (gaussianPointSliceMeasure μ p.1 p.2 δ).prod (gaussianDirectionSliceMeasure ν p.1 δ) E ≤
      gaussianPrunedIncidence μ ν δ r TP TD M E p +
      gaussianPointSliceMeasure μ p.1 p.2 δ (gaussianPointGood μ δ r TP p)ᶜ*M +
      gaussianPointMass μ δ p*gaussianDirectionSliceMeasure ν p.1 δ
        (finiteBallGood (gaussianDirectionSliceMeasure ν p.1 δ) r TD)ᶜ +
      (if M < gaussianDirectionMass ν δ p.1 then
        gaussianPointMass μ δ p*gaussianDirectionMass ν δ p.1 else 0) := by
  have hm : gaussianDirectionSliceMeasure ν p.1 δ univ = gaussianDirectionMass ν δ p.1 := by
    simp [gaussianDirectionSliceMeasure,gaussianDirectionMass,Measure.smul_apply]
  by_cases hM : gaussianDirectionMass ν δ p.1 ≤ M
  · have hd : gaussianDirectionGood ν δ r TD M p.1 =
        finiteBallGood (gaussianDirectionSliceMeasure ν p.1 δ) r TD := by
      ext w
      simp only [gaussianDirectionGood,mem_ofPred_eq,hM,true_and]
    have hl := product_restriction_incidence_loss (gaussianPointSliceMeasure μ p.1 p.2 δ)
      (gaussianDirectionSliceMeasure ν p.1 δ) E hE (gaussianPointGood μ δ r TP p)
      (finiteBallGood (gaussianDirectionSliceMeasure ν p.1 δ) r TD)
    rw [gaussianPointSliceMeasure_univ,hm] at hl
    simp only [not_lt_of_ge hM,ite_false,add_zero,gaussianPrunedIncidence,hd]
    exact hl.trans (add_le_add (add_le_add le_rfl (mul_le_mul_right hM _)) le_rfl)
  · have hl : (gaussianPointSliceMeasure μ p.1 p.2 δ).prod
        (gaussianDirectionSliceMeasure ν p.1 δ) E ≤
        gaussianPointMass μ δ p*gaussianDirectionMass ν δ p.1 := by
      calc
        _ ≤ (gaussianPointSliceMeasure μ p.1 p.2 δ).prod
            (gaussianDirectionSliceMeasure ν p.1 δ) univ := measure_mono (subset_univ _)
        _ = _ := by rw [← univ_prod_univ,Measure.prod_prod,gaussianPointSliceMeasure_univ,hm]
    simp only [lt_of_not_ge hM,ite_true]
    exact hl.trans (show _ ≤ _ + _ from by
      exact (zero_add _).symm.le.trans (add_le_add bot_le le_rfl))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianSliceTail
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_direction_mass_tail (ν : Measure (Sphere d)) [IsFiniteMeasure ν]
    {r : ℝ} {T B : ℝ≥0∞} (hT : 0 < T) (hTtop : T ≠ ∞)
    (hmoment : (∫⁻ A : Fin h → Space d, (gaussianDirectionMass ν r A)^2
      ∂gaussianRows d h) ≤ B) :
    (∫⁻ A in {A : Fin h → Space d | T < gaussianDirectionMass ν r A},
      gaussianDirectionMass ν r A ∂gaussianRows d h) ≤ T⁻¹*B := by
  have hm := gaussianDirectionMass_measurable (h := h) ν r
  have hh := density_tail_mass (gaussianRows d h) (gaussianDirectionMass ν r) hm
    (p := 2) hT hTtop (by norm_num)
  rw [withDensity_apply _ (measurableSet_lt measurable_const hm)] at hh
  norm_num only [show (1-(2:ℝ)) = -1 by norm_num,ENNReal.rpow_neg_one,ENNReal.rpow_two] at hh
  exact hh.trans (mul_le_mul_right hmoment _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianIncidenceTail
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianLabelCost
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ} {ι : Type*} [Fintype ι]
theorem gaussian_point_weighted_label_integral
    (μ : Measure (Space d)) [SFinite μ] {δ : ℝ} (hδ : 0 < δ)
    (f : (Fin h → Space d) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p : (Fin h → Space d) × Space h, gaussianPointMass μ δ p*f p.1
      ∂(gaussianRows d h).prod volume) =
      (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*∫⁻ A, f A ∂gaussianRows d h := by
  rw [lintegral_prod (fun p : (Fin h → Space d) × Space h => gaussianPointMass μ δ p*f p.1)
    (show AEMeasurable (fun p : (Fin h → Space d) × Space h => gaussianPointMass μ δ p*f p.1)
      ((gaussianRows d h).prod volume) from
        ((gaussianPointMass_measurable μ δ).mul (hf.comp measurable_fst)).aemeasurable)]
  have hi (A : Fin h → Space d) :
      (∫⁻ z : Space h, gaussianPointMass μ δ (A,z)*f A) =
        (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*f A := by
    rw [lintegral_mul_const (f A) (show Measurable (fun z : Space h => gaussianPointMass μ δ (A,z)) from
      (gaussianPointMass_measurable μ δ).comp
        (show Measurable (fun z : Space h => (A,z)) from by fun_prop)),gaussianPointMass_integrated μ A hδ]
  simp_rw [hi]
  exact lintegral_const_mul _ hf
theorem gaussian_direction_good_compl_mass_measurable
    (ν : Measure (Sphere d)) [SFinite ν] (δ : ℝ) (r : ι → ℝ) (T : ι → ℝ≥0∞) :
    Measurable (fun A : Fin h → Space d => gaussianDirectionSliceMeasure ν A δ
      (finiteBallGood (gaussianDirectionSliceMeasure ν A δ) r T)ᶜ) := by
  have hg : MeasurableSet {p : (Fin h → Space d) × Sphere d |
      p.2 ∈ finiteBallGood (gaussianDirectionSliceMeasure ν p.1 δ) r T} := by
    change MeasurableSet {p : (Fin h → Space d) × Sphere d |
      ∀ i, gaussianDirectionSliceMeasure ν p.1 δ (Metric.ball p.2 (2*r i)) ≤ T i}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_le
      (gaussian_direction_ball_mass_measurable ν δ (2*r i)) measurable_const)
  exact gaussian_direction_restriction_mass_measurable ν δ _ hg.compl
theorem gaussian_point_good_compl_mass_measurable
    (μ : Measure (Space d)) [SFinite μ] (δ : ℝ) (r : ι → ℝ) (T : ι → ℝ≥0∞) :
    Measurable (fun p : (Fin h → Space d) × Space h => gaussianPointSliceMeasure μ p.1 p.2 δ
      (gaussianPointGood μ δ r T p)ᶜ) :=
  gaussian_point_restriction_mass_measurable μ δ _
    (gaussianPointGood_measurable_joint μ δ r T).compl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPruningCosts
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ} {ι : Type*} [Fintype ι]
theorem gaussian_point_pruning_incidence_cost
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (δ : ℝ)
    (r : ι → ℝ) (T C : ι → ℝ≥0∞) (hT : ∀ i, 0 < T i) (M : ℝ≥0∞)
    (hp : ∀ i, (∫⁻ p : (Fin h → Space d) × Space h,
      ((gaussianPointSliceMeasure μ p.1 p.2 δ).prod (gaussianPointSliceMeasure μ p.1 p.2 δ))
        {z | dist z.1 z.2 < 2*r i} ∂(gaussianRows d h).prod volume) ≤ C i) :
    (∫⁻ p : (Fin h → Space d) × Space h,
      gaussianPointSliceMeasure μ p.1 p.2 δ (gaussianPointGood μ δ r T p)ᶜ*M
        ∂(gaussianRows d h).prod volume) ≤ (∑ i, (T i)⁻¹*C i)*M := by
  rw [lintegral_mul_const _ (gaussian_point_good_compl_mass_measurable μ δ r T)]
  exact mul_le_mul_left (gaussian_point_finite_ball_deletion μ δ r T C hT hp) M
theorem gaussian_direction_pruning_incidence_cost
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) (r : ι → ℝ) (T C : ι → ℝ≥0∞) (hT : ∀ i, 0 < T i)
    (hp : ∀ i, (∫⁻ A : Fin h → Space d,
      ((gaussianDirectionSliceMeasure ν A δ).prod (gaussianDirectionSliceMeasure ν A δ))
        {z | dist z.1 z.2 < 2*r i} ∂gaussianRows d h) ≤ C i) :
    (∫⁻ p : (Fin h → Space d) × Space h, gaussianPointMass μ δ p*
      gaussianDirectionSliceMeasure ν p.1 δ
        (finiteBallGood (gaussianDirectionSliceMeasure ν p.1 δ) r T)ᶜ
        ∂(gaussianRows d h).prod volume) ≤
      (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*(∑ i, (T i)⁻¹*C i) := by
  rw [gaussian_point_weighted_label_integral μ hδ _
    (gaussian_direction_good_compl_mass_measurable ν δ r T)]
  exact mul_le_mul_right (gaussian_direction_finite_ball_deletion ν δ r T C hT hp) _
theorem gaussian_mass_pruning_incidence_cost
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) {M B : ℝ≥0∞} (hM : 0 < M) (hMtop : M ≠ ∞)
    (hp : (∫⁻ A : Fin h → Space d, (gaussianDirectionMass ν δ A)^2 ∂gaussianRows d h) ≤ B) :
    (∫⁻ p : (Fin h → Space d) × Space h,
      gaussianPointMass μ δ p*(if M < gaussianDirectionMass ν δ p.1 then
        gaussianDirectionMass ν δ p.1 else 0) ∂(gaussianRows d h).prod volume) ≤
      (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*(M⁻¹*B) := by
  let S : Set (Fin h → Space d) := {A | M < gaussianDirectionMass ν δ A}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (gaussianDirectionMass_measurable ν δ)
  have hf : Measurable (S.indicator (gaussianDirectionMass ν δ)) :=
    (gaussianDirectionMass_measurable ν δ).indicator hS
  have he (A : Fin h → Space d) :
      (if M < gaussianDirectionMass ν δ A then gaussianDirectionMass ν δ A else 0) =
        S.indicator (gaussianDirectionMass ν δ) A := by
    simp only [Set.indicator_apply,S,mem_ofPred_eq]
  simp_rw [he]
  rw [gaussian_point_weighted_label_integral μ hδ _ hf,lintegral_indicator hS]
  exact mul_le_mul_right (gaussian_direction_mass_tail ν hM hMtop hp) _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPruningLedger
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ} {ι : Type*} [Fintype ι]
theorem gaussian_pruning_integral_loss
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ξ : Measure ((Fin h → Space d) × Space h)) (hξ : ξ ≤ (gaussianRows d h).prod volume)
    {δ : ℝ} (hδ : 0 < δ) (r : ι → ℝ) (TP TD CP CD : ι → ℝ≥0∞)
    (hTP : ∀ i, 0 < TP i) (hTD : ∀ i, 0 < TD i)
    {M B : ℝ≥0∞} (hM : 0 < M) (hMtop : M ≠ ∞)
    (hpoint : ∀ i, (∫⁻ p : (Fin h → Space d) × Space h,
      ((gaussianPointSliceMeasure μ p.1 p.2 δ).prod (gaussianPointSliceMeasure μ p.1 p.2 δ))
        {z | dist z.1 z.2 < 2*r i} ∂(gaussianRows d h).prod volume) ≤ CP i)
    (hdir : ∀ i, (∫⁻ A : Fin h → Space d,
      ((gaussianDirectionSliceMeasure ν A δ).prod (gaussianDirectionSliceMeasure ν A δ))
        {z | dist z.1 z.2 < 2*r i} ∂gaussianRows d h) ≤ CD i)
    (hmoment : (∫⁻ A : Fin h → Space d, (gaussianDirectionMass ν δ A)^2 ∂gaussianRows d h) ≤ B)
    (E : Set (Space d × Sphere d)) (hE : MeasurableSet E) :
    (∫⁻ p : (Fin h → Space d) × Space h,
      (gaussianPointSliceMeasure μ p.1 p.2 δ).prod (gaussianDirectionSliceMeasure ν p.1 δ) E ∂ξ) ≤
      (∫⁻ p, gaussianPrunedIncidence μ ν δ r TP TD M E p ∂ξ) +
      (∑ i, (TP i)⁻¹*CP i)*M +
      (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*(∑ i, (TD i)⁻¹*CD i) +
      (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*(M⁻¹*B) := by
  let f := gaussianPrunedIncidence (h := h) μ ν δ r TP TD M E
  let a := fun p : (Fin h → Space d) × Space h =>
    gaussianPointSliceMeasure μ p.1 p.2 δ (gaussianPointGood μ δ r TP p)ᶜ*M
  let b := fun p : (Fin h → Space d) × Space h => gaussianPointMass μ δ p*
    gaussianDirectionSliceMeasure ν p.1 δ (finiteBallGood (gaussianDirectionSliceMeasure ν p.1 δ) r TD)ᶜ
  let c := fun p : (Fin h → Space d) × Space h =>
    if M < gaussianDirectionMass ν δ p.1 then gaussianPointMass μ δ p*gaussianDirectionMass ν δ p.1 else 0
  have hf : Measurable f := gaussianPrunedIncidence_measurable μ ν δ r TP TD M E hE
  have ha : Measurable a := (gaussian_point_good_compl_mass_measurable μ δ r TP).mul_const M
  have hb : Measurable b := (gaussianPointMass_measurable μ δ).mul
    ((gaussian_direction_good_compl_mass_measurable ν δ r TD).comp measurable_fst)
  have hia : (∫⁻ p, a p ∂ξ) ≤ (∑ i, (TP i)⁻¹*CP i)*M :=
    (lintegral_mono' hξ le_rfl).trans (gaussian_point_pruning_incidence_cost μ δ r TP CP hTP M hpoint)
  have hib : (∫⁻ p, b p ∂ξ) ≤ (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*(∑ i, (TD i)⁻¹*CD i) :=
    (lintegral_mono' hξ le_rfl).trans (gaussian_direction_pruning_incidence_cost μ ν hδ r TD CD hTD hdir)
  have hic : (∫⁻ p, c p ∂ξ) ≤ (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*(M⁻¹*B) := by
    apply (lintegral_mono' hξ le_rfl).trans
    simpa only [c,mul_ite,mul_zero] using gaussian_mass_pruning_incidence_cost μ ν hδ hM hMtop hmoment
  calc
    _ ≤ ∫⁻ p, f p+a p+b p+c p ∂ξ :=
      lintegral_mono (fun p => gaussian_pruning_pointwise_loss μ ν δ r TP TD M E hE p)
    _ = ((∫⁻ p, f p ∂ξ)+(∫⁻ p, a p ∂ξ))+(∫⁻ p, b p ∂ξ)+(∫⁻ p, c p ∂ξ) := by
      rw [lintegral_add_left (show Measurable (fun p => f p+a p+b p) from (hf.add ha).add hb),
        lintegral_add_left (show Measurable (fun p => f p+a p) from hf.add ha),lintegral_add_left hf]
    _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl hia) hib) hic
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianControlledLedger
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ} {ι : Type*} [Fintype ι]
theorem gaussian_controlled_pruning_ledger
    (B : Fin h → Space (n+1)) (hB : ∀ i, ‖B i‖ ≤ 1)
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {δ ρ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    (hwB : ∀ᵐ (w : Sphere (n+1)) ∂ν, ∀ i, |inner ℝ (w:Space (n+1)) (B i)| ≤ ρ)
    (r : ι → ℝ) (TP TD CP CD : ι → ℝ≥0∞)
    (hTP : ∀ i, 0 < TP i) (hTD : ∀ i, 0 < TD i)
    {M Q : ℝ≥0∞} (hM : 0 < M) (hMtop : M ≠ ∞)
    (hpoint : ∀ i, (∫⁻ p : (Fin h → Space (n+1)) × Space h,
      ((gaussianPointSliceMeasure μ p.1 p.2 δ).prod (gaussianPointSliceMeasure μ p.1 p.2 δ))
        {z | dist z.1 z.2 < 2*r i} ∂(gaussianRows (n+1) h).prod volume) ≤ CP i)
    (hdir : ∀ i, (∫⁻ A : Fin h → Space (n+1),
      ((gaussianDirectionSliceMeasure ν A δ).prod (gaussianDirectionSliceMeasure ν A δ))
        {z | dist z.1 z.2 < 2*r i} ∂gaussianRows (n+1) h) ≤ CD i)
    (hmoment : (∫⁻ A : Fin h → Space (n+1), (gaussianDirectionMass ν δ A)^2
      ∂gaussianRows (n+1) h) ≤ Q)
    (E : Set (Space (n+1) × Sphere (n+1))) (hE : MeasurableSet E) :
    ENNReal.ofReal ((2:ℝ)^h)*ENNReal.ofReal (gaussianLocalBandConstant n ρ^h)*(μ.prod ν) E ≤
      (∫⁻ p, gaussianPrunedIncidence μ ν δ r TP TD M E p
        ∂((gaussianRows (n+1) h).restrict
          (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ)))).prod volume) +
      (∑ i, (TP i)⁻¹*CP i)*M +
      (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*(∑ i, (TD i)⁻¹*CD i) +
      (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*(M⁻¹*Q) := by
  let G := gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))
  let ξ := ((gaussianRows (n+1) h).restrict G).prod (volume : Measure (Space h))
  have hlo := gaussian_controlled_incidence_mean_lower B hB μ ν E hE hδ hδρ
    (hδ.le.trans hδρ) hwB
  have hraw : Measurable (fun p : (Fin h → Space (n+1)) × Space h =>
      (gaussianPointSliceMeasure μ p.1 p.2 δ).prod (gaussianDirectionSliceMeasure ν p.1 δ) E) :=
    gaussian_pair_restriction_mass_measurable μ ν δ (Prod.snd ⁻¹' E) (hE.preimage measurable_snd)
  rw [← lintegral_prod _ (show AEMeasurable
    (fun p : (Fin h → Space (n+1)) × Space h =>
      (gaussianPointSliceMeasure μ p.1 p.2 δ).prod (gaussianDirectionSliceMeasure ν p.1 δ) E) ξ
      from hraw.aemeasurable)] at hlo
  exact hlo.trans (gaussian_pruning_integral_loss μ ν ξ
    (Measure.prod_mono Measure.restrict_le_self le_rfl) hδ r TP TD CP CD hTP hTD hM hMtop
    hpoint hdir hmoment E hE)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianActiveCount
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ} {ι : Type*}
public noncomputable def gaussianActiveAnchorCount (A : Fin h → Space d)
    (S : Finset ι) (a : ι → Space d) (r : ℝ) (z : Space h) : ℕ := by
  classical
  exact (S.filter (fun i => a i ∈ gaussianPointBand A z r)).card
theorem gaussianActiveAnchorCount_eq_sum (A : Fin h → Space d)
    (S : Finset ι) (a : ι → Space d) (r : ℝ) (z : Space h) :
    (gaussianActiveAnchorCount A S a r z : ℝ≥0∞) =
      ∑ i ∈ S, {v : Space h | a i ∈ gaussianPointBand A v r}.indicator (fun _ => (1:ℝ≥0∞)) z := by
  classical
  simp only [gaussianActiveAnchorCount,Finset.natCast_card_filter,Set.indicator_apply,mem_ofPred_eq]
theorem measurable_gaussianActiveAnchorCount (A : Fin h → Space d)
    (S : Finset ι) (a : ι → Space d) (r : ℝ) :
    Measurable (fun z : Space h => (gaussianActiveAnchorCount A S a r z : ℝ≥0∞)) := by
  simp_rw [gaussianActiveAnchorCount_eq_sum]
  apply Finset.measurable_sum
  intro i _
  apply measurable_const.indicator
  change MeasurableSet {v : Space h | ∀ j, |inner ℝ (a i) (A j)-v j| ≤ r}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
theorem gaussianActiveAnchorCount_integral (A : Fin h → Space d)
    (S : Finset ι) (a : ι → Space d) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ z : Space h, (gaussianActiveAnchorCount A S a r z : ℝ≥0∞)) =
      (S.card:ℝ≥0∞)*ENNReal.ofReal ((2*r)^h) := by
  simp_rw [gaussianActiveAnchorCount_eq_sum]
  have hm (i : ι) : MeasurableSet {v : Space h | a i ∈ gaussianPointBand A v r} := by
    change MeasurableSet {v : Space h | ∀ j, |inner ℝ (a i) (A j)-v j| ≤ r}
    simp only [ofPred_forall]
    exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
  rw [lintegral_finsetSum S (fun i _ => measurable_const.indicator (hm i))]
  simp only [lintegral_indicator_const (hm _),one_mul,gaussianPointBand_parameter_measure A _ hr,
    Finset.sum_const,nsmul_eq_mul]
theorem gaussianActiveAnchorCount_exceptional (A : Fin h → Space d)
    (S : Finset ι) (a : ι → Space d) {r : ℝ} (hr : 0 ≤ r)
    {T : ℝ≥0∞} (hT : T ≠ 0) (hTfin : T ≠ ∞) :
    volume {z : Space h | T < (gaussianActiveAnchorCount A S a r z : ℝ≥0∞)} ≤
      ((S.card:ℝ≥0∞)*ENNReal.ofReal ((2*r)^h))/T := by
  apply (measure_mono (show {z : Space h | T < (gaussianActiveAnchorCount A S a r z : ℝ≥0∞)} ⊆
      {z : Space h | T ≤ (gaussianActiveAnchorCount A S a r z : ℝ≥0∞)} from
    fun _ hz => (show T < _ from hz).le)).trans
  rw [← gaussianActiveAnchorCount_integral A S a hr]
  exact meas_ge_le_lintegral_div (measurable_gaussianActiveAnchorCount A S a r).aemeasurable hT hTfin
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianActiveFamily
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d h : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem gaussianActiveFamily_measurable (J : Sphere d → Finset ι)
    (hJ : ∀ i, MeasurableSet {w | i ∈ J w}) (a : ι → Space d) (r : ℝ) :
    Measurable (fun p : ((Fin h → Space d) × Space h) × Sphere d =>
      (gaussianActiveAnchorCount p.1.1 (J p.2) a r p.1.2 : ℝ≥0∞)) := by
  classical
  have he (p : ((Fin h → Space d) × Space h) × Sphere d) :
      (gaussianActiveAnchorCount p.1.1 (J p.2) a r p.1.2 : ℝ≥0∞) =
      ∑ i : ι, {q : ((Fin h → Space d) × Space h) × Sphere d |
        i ∈ J q.2 ∧ a i ∈ gaussianPointBand q.1.1 q.1.2 r}.indicator (fun _ => (1:ℝ≥0∞)) p := by
    rw [gaussianActiveAnchorCount_eq_sum]
    simp only [Set.indicator_apply,mem_ofPred_eq]
    calc
      _ = ∑ i ∈ J p.2, (if i ∈ J p.2 ∧ a i ∈ gaussianPointBand p.1.1 p.1.2 r then
          (1:ℝ≥0∞) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [hi,true_and]
      _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
        simp only [hi,false_and,ite_false])
  simp_rw [he]
  apply Finset.measurable_sum
  intro i _
  apply measurable_const.indicator
  apply ((hJ i).preimage measurable_snd).inter
  change MeasurableSet {q : ((Fin h → Space d) × Space h) × Sphere d |
    ∀ j, |inner ℝ (a i) (q.1.1 j)-q.1.2 j| ≤ r}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
omit [Fintype ι] [DecidableEq ι] in
theorem gaussianActiveFamily_exceptional_bound
    (A : Fin h → Space d) (J : Sphere d → Finset ι) (a : ι → Space d)
    {r : ℝ} (hr : 0 ≤ r) {N T : ℝ≥0∞} (hN : ∀ w, ((J w).card : ℝ≥0∞) ≤ N)
    (hT : T ≠ 0) (hTfin : T ≠ ∞) (w : Sphere d) :
    (volume : Measure (Space h)) {z | T < (gaussianActiveAnchorCount A (J w) a r z : ℝ≥0∞)} ≤
      N*ENNReal.ofReal ((2*r)^h)/T := by
  apply (gaussianActiveAnchorCount_exceptional A (J w) a hr hT hTfin).trans
  simp only [div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_left (hN w) _) _
theorem gaussianActiveFamily_slice_count_measurable
    (A : Fin h → Space d) (J : Sphere d → Finset ι)
    (hJ : ∀ i, MeasurableSet {w | i ∈ J w}) (a : ι → Space d) (R : ℝ) :
    Measurable (fun p : Space h × Sphere d =>
      (gaussianActiveAnchorCount A (J p.2) a R p.1 : ℝ≥0∞)) := by
  classical
  have he (p : Space h × Sphere d) :
      (gaussianActiveAnchorCount A (J p.2) a R p.1 : ℝ≥0∞) =
      ∑ i : ι, {q : Space h × Sphere d | i ∈ J q.2 ∧ a i ∈ gaussianPointBand A q.1 R}.indicator
        (fun _ => (1:ℝ≥0∞)) p := by
    rw [gaussianActiveAnchorCount_eq_sum]
    simp only [Set.indicator_apply,mem_ofPred_eq]
    calc
      _ = ∑ i ∈ J p.2, (if i ∈ J p.2 ∧ a i ∈ gaussianPointBand A p.1 R then
          (1:ℝ≥0∞) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [hi,true_and]
      _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
        simp only [hi,false_and,ite_false])
  simp_rw [he]
  apply Finset.measurable_sum
  intro i _
  apply measurable_const.indicator
  apply ((hJ i).preimage measurable_snd).inter
  change MeasurableSet {q : Space h × Sphere d |
    ∀ j, |inner ℝ (a i) (A j)-q.1 j| ≤ R}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun _ => measurableSet_le (by fun_prop) measurable_const)
theorem gaussianActiveFamily_slice_measurable
    (A : Fin h → Space d) (J : Sphere d → Finset ι)
    (hJ : ∀ i, MeasurableSet {w | i ∈ J w}) (a : ι → Space d) (R : ℝ) (T : ℝ≥0∞) :
    MeasurableSet {p : Space h × Sphere d |
      T < (gaussianActiveAnchorCount A (J p.2) a R p.1 : ℝ≥0∞)} :=
  measurableSet_lt measurable_const (gaussianActiveFamily_slice_count_measurable A J hJ a R)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPrunedMass
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d h : ℕ} {ι : Type*}
theorem gaussianPointSliceMeasure_ae_of_ae
    (μ : Measure (Space d)) (A : Fin h → Space d) (z : Space h) (δ : ℝ)
    {P : Space d → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂gaussianPointSliceMeasure μ A z δ, P x := by
  exact Measure.ae_smul_measure (ae_restrict_of_ae hP) _
theorem gaussianPointGood_mass
    (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (δ : ℝ) (r : ι → ℝ) (T : ι → ℝ≥0∞)
    (p : (Fin h → Space d) × Space h) {D : ℝ}
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D) (i : ι) (hi : D < r i) :
    ((gaussianPointSliceMeasure μ p.1 p.2 δ).restrict (gaussianPointGood μ δ r T p)) univ ≤ T i := by
  let α := (gaussianPointSliceMeasure μ p.1 p.2 δ).restrict (gaussianPointGood μ δ r T p)
  have ha : ∀ᵐ x ∂α, x ∈ ball 0 (r i) := by
    filter_upwards [ae_restrict_of_ae (gaussianPointSliceMeasure_ae_of_ae μ p.1 p.2 δ hμ)] with x hx
    simpa only [mem_ball,dist_zero_right] using hx.trans_lt hi
  have he : α (ball 0 (r i)) = α univ := measure_congr (by
    filter_upwards [ha] with x hx
    exact propext ⟨fun _ => mem_univ x,fun _ => hx⟩)
  rw [← he]
  exact gaussianPointGood_ball μ δ r T p i 0
theorem gaussian_pruned_incidence_le_masses
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (δ : ℝ) (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (E : Set (Space d × Sphere d)) (p : (Fin h → Space d) × Space h) :
    gaussianPrunedIncidence μ ν δ r TP TD M E p ≤
      ((gaussianPointSliceMeasure μ p.1 p.2 δ).restrict (gaussianPointGood μ δ r TP p)) univ *
      ((gaussianDirectionSliceMeasure ν p.1 δ).restrict (gaussianDirectionGood ν δ r TD M p.1)) univ := by
  let α := (gaussianPointSliceMeasure μ p.1 p.2 δ).restrict (gaussianPointGood μ δ r TP p)
  let β := (gaussianDirectionSliceMeasure ν p.1 δ).restrict (gaussianDirectionGood ν δ r TD M p.1)
  change (α.prod β) E ≤ α univ*β univ
  calc
    _ ≤ (α.prod β) univ := measure_mono (subset_univ _)
    _ = _ := by rw [← univ_prod_univ,Measure.prod_prod]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SliceDirectionDeletion
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {Z X W : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace W]
theorem slice_direction_deletion_cost
    (ζ : Measure Z) (α : Z → Measure X) (β : Measure W)
    [SFinite ζ] [SFinite β] [∀ z, SFinite (α z)]
    (D : Set (Z × W)) (hD : MeasurableSet D) (E : Set (X × W))
    {P C : ℝ≥0∞} (hP : ∀ z, α z univ ≤ P)
    (hC : ∀ w, ζ {z | (z,w) ∈ D} ≤ C) :
    (∫⁻ z, ((α z).prod β) (E ∩ (univ ×ˢ {w | (z,w) ∈ D})) ∂ζ) ≤ P*C*β univ := by
  have hm : Measurable (fun z => β {w | (z,w) ∈ D}) := measurable_measure_prodMk_left hD
  calc
    _ ≤ ∫⁻ z, P*β {w | (z,w) ∈ D} ∂ζ := by
      apply lintegral_mono
      intro z
      calc
        _ ≤ ((α z).prod β) (univ ×ˢ {w | (z,w) ∈ D}) := measure_mono inter_subset_right
        _ = α z univ*β {w | (z,w) ∈ D} := by rw [Measure.prod_prod]
        _ ≤ _ := mul_le_mul_left (hP z) _
    _ = P*(ζ.prod β) D := by
      rw [lintegral_const_mul _ hm]
      exact congrArg (fun t => P*t) (Measure.prod_apply hD).symm
    _ ≤ P*(C*β univ) := by
      apply mul_le_mul_right
      rw [Measure.prod_apply_symm hD]
      exact (lintegral_mono hC).trans_eq (lintegral_const _)
    _ = _ := (mul_assoc _ _ _).symm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianActiveLoss
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d h : ℕ} {ι κ : Type*} [Fintype κ] [DecidableEq κ]
theorem gaussian_active_loss_in_row
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (δ : ℝ) (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (A : Fin h → Space d) (E : Set (Space d × Sphere d))
    (J : Sphere d → Finset κ) (hJ : ∀ i, MeasurableSet {w | i ∈ J w}) (a : κ → Space d)
    {R : ℝ} (hR : 0 ≤ R) {N T P : ℝ≥0∞} (hN : ∀ w, ((J w).card : ℝ≥0∞) ≤ N)
    (hT : T ≠ 0) (hTfin : T ≠ ∞)
    (hP : ∀ z, ((gaussianPointSliceMeasure μ A z δ).restrict
      (gaussianPointGood μ δ r TP (A,z))) univ ≤ P) :
    (∫⁻ z : Space h, gaussianPrunedIncidence μ ν δ r TP TD M
      (E ∩ (univ ×ˢ {w | T < (gaussianActiveAnchorCount A (J w) a R z : ℝ≥0∞)})) (A,z)) ≤
      P*(N*ENNReal.ofReal ((2*R)^h)/T)*M := by
  let β := (gaussianDirectionSliceMeasure ν A δ).restrict (gaussianDirectionGood ν δ r TD M A)
  let α := fun z : Space h => (gaussianPointSliceMeasure μ A z δ).restrict
    (gaussianPointGood μ δ r TP (A,z))
  have : IsFiniteMeasure β := by change IsFiniteMeasure (Measure.restrict _ _); infer_instance
  have : ∀ z, SFinite (α z) := fun z => by change SFinite (Measure.restrict _ _); infer_instance
  let D : Set (Space h × Sphere d) :=
    {p | T < (gaussianActiveAnchorCount A (J p.2) a R p.1 : ℝ≥0∞)}
  have hD : MeasurableSet D := gaussianActiveFamily_slice_measurable A J hJ a R T
  have hc : ∀ w, (volume : Measure (Space h)) {z | (z,w) ∈ D} ≤
      N*ENNReal.ofReal ((2*R)^h)/T :=
    gaussianActiveFamily_exceptional_bound A J a hR hN hT hTfin
  change (∫⁻ z : Space h, ((α z).prod β) (E ∩ (univ ×ˢ {w | (z,w) ∈ D}))) ≤ _
  have hl := slice_direction_deletion_cost (Z := Space h) (X := Space d) (W := Sphere d)
    (volume : Measure (Space h)) α β D hD E hP hc
  exact hl.trans (mul_le_mul_right (gaussianDirectionGood_mass ν δ r TD M A) _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianParameterSupport
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussianRowNeighborhood_norm {n : ℕ} (B : Fin h → Space (n+1))
    (hB : ∀ i, ‖B i‖ ≤ 1) {ε : ℝ} {A : Fin h → Space (n+1)}
    (hA : A ∈ gaussianRowNeighborhood B ε) (i : Fin h) : ‖A i‖ ≤ ε+1 := by
  calc
    _ ≤ ‖A i-B i‖+‖B i‖ := by simpa only [sub_add_cancel] using norm_add_le (A i-B i) (B i)
    _ ≤ _ := add_le_add (hA i) (hB i)
theorem gaussianPointBand_parameter_bound (A : Fin h → Space d)
    {M D r : ℝ} (_hM : 0 ≤ M) (hA : ∀ i, ‖A i‖ ≤ M)
    {x : Space d} (hx : ‖x‖ ≤ D) {z : Space h} (hz : x ∈ gaussianPointBand A z r) :
    z ∈ coordinateBox h (D*M+r) := by
  intro i
  calc
    |z i| ≤ |inner ℝ x (A i)|+|inner ℝ x (A i)-z i| := by
      calc
        _ = |inner ℝ x (A i)-(inner ℝ x (A i)-z i)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    _ ≤ ‖x‖*‖A i‖+r := add_le_add (abs_real_inner_le_norm _ _) (hz i)
    _ ≤ D*M+r := add_le_add
      (mul_le_mul hx (hA i) (norm_nonneg _) ((norm_nonneg x).trans hx)) le_rfl
theorem gaussian_point_mass_zero_outside_box
    (μ : Measure (Space d)) (A : Fin h → Space d)
    {M D r : ℝ} (hM : 0 ≤ M) (hA : ∀ i, ‖A i‖ ≤ M)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D) {z : Space h} (hz : z ∉ coordinateBox h (D*M+r)) :
    gaussianPointMass μ r (A,z) = 0 := by
  have hs : gaussianPointBand A z r ⊆ {x | ¬‖x‖ ≤ D} := by
    intro x hx hnorm
    exact hz (gaussianPointBand_parameter_bound A hM hA hnorm hx)
  have he : μ (gaussianPointBand A z r) = 0 := measure_mono_null hs (ae_iff.mp hμ)
  simp only [gaussianPointMass,he,mul_zero]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SliceSelectionMean
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]
theorem exists_large_slice_of_mean (μ : Measure X) (S : Set X) (hS : MeasurableSet S)
    (f : X → ℝ≥0∞) (hsupport : ∀ᵐ x ∂μ, x ∉ S → f x = 0) {a : ℝ≥0∞}
    (hmean : a*μ S < ∫⁻ x, f x ∂μ) :
    ∃ x ∈ S, a < f x := by
  by_contra! hn
  have hle : f ≤ᵐ[μ] S.indicator (fun _ => a) := by
    filter_upwards [hsupport] with x hx
    by_cases hxs : x ∈ S
    · simpa only [indicator_of_mem hxs] using hn x hxs
    · simp only [hx hxs,indicator_of_notMem hxs,le_refl]
  have hi := lintegral_mono_ae hle
  rw [lintegral_indicator_const hS] at hi
  exact (not_le_of_gt hmean) hi
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianSelectPruned
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ} {ι : Type*}
theorem gaussian_pruned_incidence_zero_of_point_mass
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (δ : ℝ) (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (E : Set (Space (n+1) × Sphere (n+1)))
    (p : (Fin h → Space (n+1)) × Space h) (hp : gaussianPointMass μ δ p = 0) :
    gaussianPrunedIncidence μ ν δ r TP TD M E p = 0 := by
  have hz : gaussianPointSliceMeasure μ p.1 p.2 δ = 0 :=
    Measure.measure_univ_eq_zero.mp (by rw [gaussianPointSliceMeasure_univ]; exact hp)
  simp only [gaussianPrunedIncidence,hz,Measure.restrict_zero,Measure.zero_prod,Measure.coe_zero,Pi.zero_apply]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPrunedPair
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d h : ℕ} {ι : Type*} [Fintype ι]
public noncomputable def gaussianPrunedPairMass
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) (δ : ℝ)
    (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (G : Set (((Fin h → Space d) × Space h) × (Space d × Sphere d)))
    (p : (Fin h → Space d) × Space h) : ℝ≥0∞ :=
  gaussianPrunedIncidence μ ν δ r TP TD M {t | (p,t) ∈ G} p
theorem gaussianPrunedPairMass_measurable
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (δ : ℝ) (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (G : Set (((Fin h → Space d) × Space h) × (Space d × Sphere d))) (hG : MeasurableSet G) :
    Measurable (gaussianPrunedPairMass μ ν δ r TP TD M G) := by
  let F : Set (((Fin h → Space d) × Space h) × (Space d × Sphere d)) :=
    {q | q ∈ G ∧ q.2.1 ∈ gaussianPointGood μ δ r TP q.1 ∧
      q.2.2 ∈ gaussianDirectionGood ν δ r TD M q.1.1}
  have hF : MeasurableSet F := by
    have hp := (gaussianPointGood_measurable_joint (h := h) μ δ r TP).preimage
      (show Measurable (fun q : ((Fin h → Space d) × Space h) × (Space d × Sphere d) =>
        (q.1,q.2.1)) from by fun_prop)
    have hd := (gaussianDirectionGood_measurable_joint (h := h) ν δ r TD M).preimage
      (show Measurable (fun q : ((Fin h → Space d) × Space h) × (Space d × Sphere d) =>
        (q.1.1,q.2.2)) from by fun_prop)
    exact hG.inter (hp.inter hd)
  convert gaussian_pair_restriction_mass_measurable μ ν δ F hF using 1
  ext p
  rw [gaussianPrunedPairMass,gaussianPrunedIncidence,Measure.prod_restrict,
    Measure.restrict_apply (show MeasurableSet {t | (p,t) ∈ G} from
      hG.preimage measurable_prodMk_left)]
  congr 1
omit [Fintype ι] in
theorem gaussianPrunedPairMass_parameter_support {n : ℕ}
    (B : Fin h → Space (n+1)) (hB : ∀ i, ‖B i‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {D : ℝ} (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D)
    (δ : ℝ) (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (G : Set (((Fin h → Space (n+1)) × Space h) × (Space (n+1) × Sphere (n+1)))) :
    ∀ᵐ p ∂((gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ε)).prod volume,
      p ∉ (gaussianRowNeighborhood B ε) ×ˢ (coordinateBox h (D*(ε+1)+δ)) →
      gaussianPrunedPairMass μ ν δ r TP TD M G p = 0 := by
  have ha : ∀ᵐ p : (Fin h → Space (n+1)) × Space h
      ∂((gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ε)).prod volume,
      p.1 ∈ gaussianRowNeighborhood B ε :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (gaussianRowNeighborhood_measurable B ε))
  filter_upwards [ha] with p hp hnot
  apply gaussian_pruned_incidence_zero_of_point_mass μ ν δ r TP TD M _ p
  apply gaussian_point_mass_zero_outside_box μ p.1 (by linarith)
    (gaussianRowNeighborhood_norm B hB hp) hμ
  exact fun hz => hnot ⟨hp,hz⟩
omit [Fintype ι] in
theorem gaussian_select_pruned_pair {n : ℕ}
    (B : Fin h → Space (n+1)) (hB : ∀ i, ‖B i‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {D : ℝ} (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D)
    (δ : ℝ) (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (G : Set (((Fin h → Space (n+1)) × Space h) × (Space (n+1) × Sphere (n+1))))
    {a : ℝ≥0∞}
    (hmean : a*volume (coordinateBox h (D*(ε+1)+δ)) <
      ∫⁻ p, gaussianPrunedPairMass μ ν δ r TP TD M G p
        ∂((gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ε)).prod volume) :
    ∃ A ∈ gaussianRowNeighborhood B ε, ∃ z ∈ coordinateBox h (D*(ε+1)+δ),
      a < gaussianPrunedPairMass μ ν δ r TP TD M G (A,z) := by
  let U := gaussianRowNeighborhood B ε
  let Z := coordinateBox h (D*(ε+1)+δ)
  let ξ := ((gaussianRows (n+1) h).restrict U).prod (volume : Measure (Space h))
  have hmass : ξ (U ×ˢ Z) ≤ volume Z := by
    rw [Measure.prod_prod]
    have hg : ((gaussianRows (n+1) h).restrict U) U ≤ 1 := by
      calc
        _ ≤ gaussianRows (n+1) h U := Measure.restrict_le_self _
        _ ≤ gaussianRows (n+1) h univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    simpa only [one_mul] using mul_le_mul_left hg (volume Z)
  have hgt : a*ξ (U ×ˢ Z) < ∫⁻ p, gaussianPrunedPairMass μ ν δ r TP TD M G p ∂ξ :=
    (mul_le_mul_right hmass a).trans_lt hmean
  obtain ⟨⟨A,z⟩,hAz,hi⟩ := exists_large_slice_of_mean ξ (U ×ˢ Z)
    ((gaussianRowNeighborhood_measurable B ε).prod (coordinateBox_measurable _)) _
    (gaussianPrunedPairMass_parameter_support B hB hε μ ν hμ δ r TP TD M G) hgt
  exact ⟨A,hAz.1,z,hAz.2,hi⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianActiveRelation
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
public def gaussianActiveRelation (E : Set (Space d × Sphere d)) (J : Sphere d → Finset κ)
    (a : κ → Space d) (R : ℝ) (T : ℝ≥0∞) (good : Bool) :
    Set (((Fin h → Space d) × Space h) × (Space d × Sphere d)) :=
  {q | q.2 ∈ E ∧ if good then
      (gaussianActiveAnchorCount q.1.1 (J q.2.2) a R q.1.2 : ℝ≥0∞) ≤ T
    else T < (gaussianActiveAnchorCount q.1.1 (J q.2.2) a R q.1.2 : ℝ≥0∞)}
omit [Fintype ι] in
theorem gaussianActiveRelation_measurable (E : Set (Space d × Sphere d)) (hE : MeasurableSet E)
    (J : Sphere d → Finset κ) (hJ : ∀ i, MeasurableSet {w | i ∈ J w})
    (a : κ → Space d) (R : ℝ) (T : ℝ≥0∞) (good : Bool) :
    MeasurableSet (gaussianActiveRelation (h := h) E J a R T good) := by
  have hm := (gaussianActiveFamily_measurable (h := h) J hJ a R).comp
    (show Measurable (fun q : ((Fin h → Space d) × Space h) × (Space d × Sphere d) =>
      (q.1,q.2.2)) from by fun_prop)
  cases good
  · exact (hE.preimage measurable_snd).inter (measurableSet_lt measurable_const hm)
  · exact (hE.preimage measurable_snd).inter (measurableSet_le hm measurable_const)
theorem gaussian_active_bad_integral
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (δ : ℝ) (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (E : Set (Space d × Sphere d)) (hE : MeasurableSet E)
    (J : Sphere d → Finset κ) (hJ : ∀ i, MeasurableSet {w | i ∈ J w}) (a : κ → Space d)
    {R : ℝ} (hR : 0 ≤ R) {N T P : ℝ≥0∞} (hN : ∀ w, ((J w).card : ℝ≥0∞) ≤ N)
    (hT : T ≠ 0) (hTfin : T ≠ ∞)
    (hP : ∀ p : (Fin h → Space d) × Space h,
      ((gaussianPointSliceMeasure μ p.1 p.2 δ).restrict (gaussianPointGood μ δ r TP p)) univ ≤ P) :
    (∫⁻ p, gaussianPrunedPairMass μ ν δ r TP TD M
      (gaussianActiveRelation E J a R T false) p ∂(gaussianRows d h).prod volume) ≤
      P*(N*ENNReal.ofReal ((2*R)^h)/T)*M := by
  rw [lintegral_prod _ (show AEMeasurable
    (gaussianPrunedPairMass μ ν δ r TP TD M (gaussianActiveRelation E J a R T false))
    ((gaussianRows d h).prod volume) from
    (gaussianPrunedPairMass_measurable μ ν δ r TP TD M _
      (gaussianActiveRelation_measurable E hE J hJ a R T false)).aemeasurable)]
  calc
    _ ≤ ∫⁻ _ : Fin h → Space d, P*(N*ENNReal.ofReal ((2*R)^h)/T)*M ∂gaussianRows d h := by
      apply lintegral_mono
      intro A
      have he (z : Space h) : {t | ((A,z),t) ∈ gaussianActiveRelation E J a R T false} =
          E ∩ (univ ×ˢ {w | T < (gaussianActiveAnchorCount A (J w) a R z : ℝ≥0∞)}) := by
        ext t
        simp [gaussianActiveRelation]
      simp only [gaussianPrunedPairMass,he]
      exact gaussian_active_loss_in_row μ ν δ r TP TD M A E J hJ a hR hN hT hTfin
        (fun z => hP (A,z))
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]
theorem gaussian_active_pruning_loss
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ξ : Measure ((Fin h → Space d) × Space h)) (hξ : ξ ≤ (gaussianRows d h).prod volume)
    (δ : ℝ) (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (E : Set (Space d × Sphere d)) (hE : MeasurableSet E)
    (J : Sphere d → Finset κ) (hJ : ∀ i, MeasurableSet {w | i ∈ J w}) (a : κ → Space d)
    {R : ℝ} (hR : 0 ≤ R) {N T P : ℝ≥0∞} (hN : ∀ w, ((J w).card : ℝ≥0∞) ≤ N)
    (hT : T ≠ 0) (hTfin : T ≠ ∞)
    (hP : ∀ p : (Fin h → Space d) × Space h,
      ((gaussianPointSliceMeasure μ p.1 p.2 δ).restrict (gaussianPointGood μ δ r TP p)) univ ≤ P) :
    (∫⁻ p, gaussianPrunedIncidence μ ν δ r TP TD M E p ∂ξ) ≤
      (∫⁻ p, gaussianPrunedPairMass μ ν δ r TP TD M (gaussianActiveRelation E J a R T true) p ∂ξ) +
      P*(N*ENNReal.ofReal ((2*R)^h)/T)*M := by
  let f := gaussianPrunedPairMass (h := h) μ ν δ r TP TD M (gaussianActiveRelation E J a R T true)
  let g := gaussianPrunedPairMass (h := h) μ ν δ r TP TD M (gaussianActiveRelation E J a R T false)
  have hf : Measurable f := gaussianPrunedPairMass_measurable μ ν δ r TP TD M _
    (gaussianActiveRelation_measurable E hE J hJ a R T true)
  have hg : (∫⁻ p, g p ∂ξ) ≤ P*(N*ENNReal.ofReal ((2*R)^h)/T)*M :=
    (lintegral_mono' hξ le_rfl).trans
      (gaussian_active_bad_integral μ ν δ r TP TD M E hE J hJ a hR hN hT hTfin hP)
  calc
    _ ≤ ∫⁻ p, f p+g p ∂ξ := by
      apply lintegral_mono
      intro p
      apply (measure_mono (show E ⊆
        {t | (p,t) ∈ gaussianActiveRelation E J a R T true} ∪
        {t | (p,t) ∈ gaussianActiveRelation E J a R T false} from ?_)).trans (measure_union_le _ _)
      intro t ht
      rcases le_or_gt (gaussianActiveAnchorCount p.1 (J t.2) a R p.2 : ℝ≥0∞) T with hle | hgt
      · exact Or.inl ⟨ht,hle⟩
      · exact Or.inr ⟨ht,hgt⟩
    _ = (∫⁻ p, f p ∂ξ)+(∫⁻ p, g p ∂ξ) := lintegral_add_left hf _
    _ ≤ _ := add_le_add le_rfl hg
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianSelectActive
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
theorem gaussian_select_active_slice
    (B : Fin h → Space (n+1)) (hB : ∀ i, ‖B i‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {D : ℝ} (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D)
    (δ : ℝ) (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (E : Set (Space (n+1) × Sphere (n+1))) (hE : MeasurableSet E)
    (J : Sphere (n+1) → Finset κ) (hJ : ∀ i, MeasurableSet {w | i ∈ J w}) (a : κ → Space (n+1))
    {R : ℝ} (hR : 0 ≤ R) {N T P b : ℝ≥0∞} (hN : ∀ w, ((J w).card : ℝ≥0∞) ≤ N)
    (hT : T ≠ 0) (hTfin : T ≠ ∞)
    (hP : ∀ p : (Fin h → Space (n+1)) × Space h,
      ((gaussianPointSliceMeasure μ p.1 p.2 δ).restrict (gaussianPointGood μ δ r TP p)) univ ≤ P)
    (hmean : b*volume (coordinateBox h (D*(ε+1)+δ)) + P*(N*ENNReal.ofReal ((2*R)^h)/T)*M <
      ∫⁻ p, gaussianPrunedIncidence μ ν δ r TP TD M E p
        ∂((gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ε)).prod volume) :
    ∃ A ∈ gaussianRowNeighborhood B ε, ∃ z ∈ coordinateBox h (D*(ε+1)+δ),
      b < gaussianPrunedPairMass μ ν δ r TP TD M (gaussianActiveRelation E J a R T true) (A,z) := by
  have hξ : ((gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ε)).prod
      (volume : Measure (Space h)) ≤ (gaussianRows (n+1) h).prod volume :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hl := gaussian_active_pruning_loss μ ν _ hξ δ r TP TD M E hE J hJ a hR hN hT hTfin hP
  apply gaussian_select_pruned_pair B hB hε μ ν hμ δ r TP TD M _
  exact lt_of_add_lt_add_right (hmean.trans_le hl)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianOriginalSlice
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
theorem gaussian_select_original_slice
    (B : Fin h → Space (n+1)) (hB : ∀ i, ‖B i‖ ≤ 1)
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {D δ ρ : ℝ} (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D) (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    (hwB : ∀ᵐ (w : Sphere (n+1)) ∂ν, ∀ i, |inner ℝ (w:Space (n+1)) (B i)| ≤ ρ)
    (r : ι → ℝ) (TP TD CP CD : ι → ℝ≥0∞)
    (hTP : ∀ i, 0 < TP i) (hTD : ∀ i, 0 < TD i)
    (i₀ : ι) (hi₀ : D < r i₀)
    {M Q : ℝ≥0∞} (hM : 0 < M) (hMtop : M ≠ ∞)
    (hpoint : ∀ i, (∫⁻ p : (Fin h → Space (n+1)) × Space h,
      ((gaussianPointSliceMeasure μ p.1 p.2 δ).prod (gaussianPointSliceMeasure μ p.1 p.2 δ))
        {z | dist z.1 z.2 < 2*r i} ∂(gaussianRows (n+1) h).prod volume) ≤ CP i)
    (hdir : ∀ i, (∫⁻ A : Fin h → Space (n+1),
      ((gaussianDirectionSliceMeasure ν A δ).prod (gaussianDirectionSliceMeasure ν A δ))
        {z | dist z.1 z.2 < 2*r i} ∂gaussianRows (n+1) h) ≤ CD i)
    (hmoment : (∫⁻ A : Fin h → Space (n+1), (gaussianDirectionMass ν δ A)^2
      ∂gaussianRows (n+1) h) ≤ Q)
    (E : Set (Space (n+1) × Sphere (n+1))) (hE : MeasurableSet E)
    (J : Sphere (n+1) → Finset κ) (hJ : ∀ i, MeasurableSet {w | i ∈ J w}) (a : κ → Space (n+1))
    {R : ℝ} (hR : 0 ≤ R) {N T b : ℝ≥0∞} (hN : ∀ w, ((J w).card : ℝ≥0∞) ≤ N)
    (hT : T ≠ 0) (hTfin : T ≠ ∞)
    (hbudget : (b*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ)) +
      TP i₀*(N*ENNReal.ofReal ((2*R)^h)/T)*M) +
      (∑ i, (TP i)⁻¹*CP i)*M +
      (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*(∑ i, (TD i)⁻¹*CD i) +
      (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*(M⁻¹*Q) <
      ENNReal.ofReal ((2:ℝ)^h)*ENNReal.ofReal (gaussianLocalBandConstant n ρ^h)*(μ.prod ν) E) :
    ∃ A ∈ gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ)),
      ∃ z ∈ coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ),
      b < gaussianPrunedPairMass μ ν δ r TP TD M (gaussianActiveRelation E J a R T true) (A,z) := by
  have hρ : 0 ≤ ρ := hδ.le.trans hδρ
  have hlo := gaussian_controlled_pruning_ledger B hB μ ν hδ hδρ hwB r TP TD CP CD
    hTP hTD hM hMtop hpoint hdir hmoment E hE
  have hlt := hbudget.trans_le hlo
  have hmean := lt_of_add_lt_add_right (lt_of_add_lt_add_right (lt_of_add_lt_add_right hlt))
  apply gaussian_select_active_slice B hB (by positivity) μ ν hμ δ r TP TD M E hE J hJ a
    hR hN hT hTfin (fun p => gaussianPointGood_mass μ δ r TP p hμ i₀ hi₀)
  exact hmean
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SlicePruningRatios
section
namespace OAI
namespace Falconer
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
theorem pruning_real_weighted_sum {H C : ℝ} (hH : 0 < H)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : ι → ℝ≥0∞)
    (hB : ∀ i, B i ≤ ENNReal.ofReal (C*w i)) :
    (∑ i, (ENNReal.ofReal (H*w i))⁻¹*B i) ≤
      ENNReal.ofReal ((Fintype.card ι:ℝ)*C/H) := by
  have hi (i : ι) : (ENNReal.ofReal (H*w i))⁻¹*B i ≤ ENNReal.ofReal (C/H) := by
    apply (mul_le_mul_right (hB i) _).trans_eq
    rw [mul_comm]
    change ENNReal.ofReal (C*w i) / ENNReal.ofReal (H*w i) = _
    rw [← ENNReal.ofReal_div_of_pos (mul_pos hH (hw i))]
    congr 1
    field_simp [(hw i).ne']
  calc
    _ ≤ ∑ _i : ι, ENNReal.ofReal (C/H) := Finset.sum_le_sum (fun i _ => hi i)
    _ = (Fintype.card ι:ℝ≥0∞)*ENNReal.ofReal (C/H) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ = _ := by
      rw [show (Fintype.card ι:ℝ≥0∞) = ENNReal.ofReal (Fintype.card ι:ℝ) by simp,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SliceBudget
section
namespace OAI
namespace Falconer
open scoped ENNReal
theorem slice_four_cost_budget_real {K B A : ℝ} (hK : 0 < K)
    (hlarge : 4*(1+2*B+A) ≤ K) :
    1/(4*K)+1/K^2+B/K^2+B/K^2+A/K^2 < 1/K := by
  have he : 1/(4*K)+1/K^2+B/K^2+B/K^2+A/K^2 =
      (K/4+(1+2*B+A))/K^2 := by field_simp; ring
  rw [he]
  apply (div_lt_div_iff₀ (sq_pos_of_pos hK) hK).mpr
  have hh := mul_le_mul_of_nonneg_right hlarge hK.le
  nlinarith
theorem slice_four_cost_budget {K B A : ℝ} (hK : 0 < K) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hlarge : 4*(1+2*B+A) ≤ K)
    {base point direction mass active : ℝ≥0∞}
    (hb : base ≤ ENNReal.ofReal (1/(4*K))) (hp : point ≤ ENNReal.ofReal (1/K^2))
    (hd : direction ≤ ENNReal.ofReal (B/K^2)) (hm : mass ≤ ENNReal.ofReal (B/K^2))
    (ha : active ≤ ENNReal.ofReal (A/K^2)) :
    base+point+direction+mass+active < ENNReal.ofReal (1/K) := by
  calc
    _ ≤ ENNReal.ofReal (1/(4*K))+ENNReal.ofReal (1/K^2)+ENNReal.ofReal (B/K^2)+
        ENNReal.ofReal (B/K^2)+ENNReal.ofReal (A/K^2) :=
      add_le_add (add_le_add (add_le_add (add_le_add hb hp) hd) hm) ha
    _ = ENNReal.ofReal (1/(4*K)+1/K^2+B/K^2+B/K^2+A/K^2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (slice_four_cost_budget_real hK hlarge)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianScaleBudget
section
namespace OAI
namespace Falconer
open scoped ENNReal
variable {ι : Type*} [Fintype ι]
theorem slice_cube_ratio_le {K X : ℝ} (hK : 0 < K) (hX : X ≤ K) :
    X/K^3 ≤ 1/K^2 := by
  apply (div_le_iff₀ (pow_pos hK 3)).mpr
  calc
    X ≤ K := hX
    _ = (1/K^2)*K^3 := by field_simp
theorem gaussian_point_scale_cost {K C : ℝ} (hK : 0 < K)
    (hcard : (Fintype.card ι:ℝ)*C ≤ K)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : ι → ℝ≥0∞)
    (hB : ∀ i, B i ≤ ENNReal.ofReal (C*w i)) :
    (∑ i, (ENNReal.ofReal (K^6*w i))⁻¹*B i)*ENNReal.ofReal (K^3) ≤
      ENNReal.ofReal (1/K^2) := by
  have hs := pruning_real_weighted_sum (pow_pos hK 6) w hw B hB
  have he : ((Fintype.card ι:ℝ)*C/K^6)*K^3 = (Fintype.card ι:ℝ)*C/K^3 := by
    field_simp
  calc
    _ ≤ ENNReal.ofReal ((Fintype.card ι:ℝ)*C/K^6)*ENNReal.ofReal (K^3) := mul_le_mul' hs le_rfl
    _ = ENNReal.ofReal (((Fintype.card ι:ℝ)*C/K^6)*K^3) := by
      rw [← ENNReal.ofReal_mul' (by positivity : 0 ≤ K^3)]
    _ ≤ _ := by rw [he]; exact ENNReal.ofReal_le_ofReal (slice_cube_ratio_le hK hcard)
theorem gaussian_direction_scale_cost {K C S : ℝ} (hK : 0 < K) (hS : 0 ≤ S)
    (hcard : (Fintype.card ι:ℝ)*C ≤ K)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (B : ι → ℝ≥0∞)
    (hB : ∀ i, B i ≤ ENNReal.ofReal (C*w i)) :
    ENNReal.ofReal S*(∑ i, (ENNReal.ofReal (K^3*w i))⁻¹*B i) ≤
      ENNReal.ofReal (S/K^2) := by
  have hs := (pruning_real_weighted_sum (pow_pos hK 3) w hw B hB).trans
    (ENNReal.ofReal_le_ofReal (slice_cube_ratio_le hK hcard))
  calc
    _ ≤ ENNReal.ofReal S*ENNReal.ofReal (1/K^2) := mul_le_mul' le_rfl hs
    _ = _ := by rw [← ENNReal.ofReal_mul hS]; congr 1; ring
theorem gaussian_mass_scale_cost {K C S : ℝ} (hK : 0 < K) (hS : 0 ≤ S)
    (hC : C ≤ K) {Q : ℝ≥0∞} (hQ : Q ≤ ENNReal.ofReal C) :
    ENNReal.ofReal S*((ENNReal.ofReal (K^3))⁻¹*Q) ≤ ENNReal.ofReal (S/K^2) := by
  have hs : (ENNReal.ofReal (K^3))⁻¹*Q ≤ ENNReal.ofReal (1/K^2) := by
    calc
      _ ≤ (ENNReal.ofReal (K^3))⁻¹*ENNReal.ofReal C := mul_le_mul' le_rfl hQ
      _ = ENNReal.ofReal (C/K^3) := by
        rw [mul_comm]
        change ENNReal.ofReal C / ENNReal.ofReal (K^3) = _
        rw [← ENNReal.ofReal_div_of_pos (pow_pos hK 3)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (slice_cube_ratio_le hK hC)
  calc
    _ ≤ ENNReal.ofReal S*ENNReal.ofReal (1/K^2) := mul_le_mul' le_rfl hs
    _ = _ := by rw [← ENNReal.ofReal_mul hS]; congr 1; ring
theorem gaussian_active_scale_cost {K w N R : ℝ} (hK : 0 < K) (hw : 0 < w)
    (hN : 0 < N) (hR : 0 < R) (h : ℕ) :
    ENNReal.ofReal (K^6*w)*
      (ENNReal.ofReal N*ENNReal.ofReal ((2*R)^h)/
        ENNReal.ofReal (K^11*(w*(N*(2*R)^h))))*ENNReal.ofReal (K^3) =
      ENNReal.ofReal (1/K^2) := by
  have hp : 0 < (2*R)^h := pow_pos (by positivity) h
  have hd : 0 < K^11*(w*(N*(2*R)^h)) := by positivity
  rw [← ENNReal.ofReal_mul hN.le,← ENNReal.ofReal_div_of_pos hd,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ K^6*w),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (K^6*w)*((N*(2*R)^h)/(K^11*(w*(N*(2*R)^h)))))]
  congr 1
  field_simp [hK.ne',hw.ne',hN.ne',hp.ne']
theorem gaussian_four_polynomial_costs {K C S w₀ N R : ℝ}
    (hK : 0 < K) (hS : 0 ≤ S) (hw₀ : 0 < w₀) (hN : 0 < N) (hR : 0 < R)
    (hcard : (Fintype.card ι:ℝ)*C ≤ K) (hC : C ≤ K)
    (hlarge : 4*(1+2*S+1) ≤ K)
    (w v : ι → ℝ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (CP CD : ι → ℝ≥0∞) (hCP : ∀ i, CP i ≤ ENNReal.ofReal (C*w i))
    (hCD : ∀ i, CD i ≤ ENNReal.ofReal (C*v i))
    (h : ℕ) {base Q : ℝ≥0∞}
    (hbase : base ≤ ENNReal.ofReal (1/(4*K))) (hQ : Q ≤ ENNReal.ofReal C) :
    base + (∑ i, (ENNReal.ofReal (K^6*w i))⁻¹*CP i)*ENNReal.ofReal (K^3) +
      ENNReal.ofReal S*(∑ i, (ENNReal.ofReal (K^3*v i))⁻¹*CD i) +
      ENNReal.ofReal S*((ENNReal.ofReal (K^3))⁻¹*Q) +
      ENNReal.ofReal (K^6*w₀)*
        (ENNReal.ofReal N*ENNReal.ofReal ((2*R)^h)/
          ENNReal.ofReal (K^11*(w₀*(N*(2*R)^h))))*ENNReal.ofReal (K^3) <
      ENNReal.ofReal (1/K) := by
  apply slice_four_cost_budget hK hS (show (0:ℝ) ≤ 1 by norm_num) hlarge hbase
    (gaussian_point_scale_cost hK hcard w hw CP hCP)
    (gaussian_direction_scale_cost hK hS hcard v hv CD hCD)
    (gaussian_mass_scale_cost hK hS hC hQ)
  exact (gaussian_active_scale_cost hK hw₀ hN hR h).le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPolynomialSlice
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n h : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
private theorem original_cost_order (a b c d e : ℝ≥0∞) :
    (a+e)+b+c+d = a+b+c+d+e := by ac_rfl
theorem gaussian_select_polynomial_slice
    (B : Fin h → Space (n+1)) (hB : ∀ i, ‖B i‖ ≤ 1)
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {D δ ρ : ℝ} (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D) (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    (hwB : ∀ᵐ (w : Sphere (n+1)) ∂ν, ∀ i, |inner ℝ (w:Space (n+1)) (B i)| ≤ ρ)
    (r w v : ι → ℝ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (CP CD : ι → ℝ≥0∞) (Q : ℝ≥0∞)
    {K C S N R : ℝ} (hK : 0 < K) (hS : 0 ≤ S) (hN : 0 < N) (hR : 0 < R)
    (hcard : (Fintype.card ι:ℝ)*C ≤ K) (hC : C ≤ K) (hlarge : 4*(1+2*S+1) ≤ K)
    (hCP : ∀ i, CP i ≤ ENNReal.ofReal (C*w i))
    (hCD : ∀ i, CD i ≤ ENNReal.ofReal (C*v i)) (hQ : Q ≤ ENNReal.ofReal C)
    (hfactor : ENNReal.ofReal ((2:ℝ)^h)*μ univ ≤ ENNReal.ofReal S)
    (i₀ : ι) (hi₀ : D < r i₀)
    (hpoint : ∀ i, (∫⁻ p : (Fin h → Space (n+1)) × Space h,
      ((gaussianPointSliceMeasure μ p.1 p.2 δ).prod (gaussianPointSliceMeasure μ p.1 p.2 δ))
        {z | dist z.1 z.2 < 2*r i} ∂(gaussianRows (n+1) h).prod volume) ≤ CP i)
    (hdir : ∀ i, (∫⁻ A : Fin h → Space (n+1),
      ((gaussianDirectionSliceMeasure ν A δ).prod (gaussianDirectionSliceMeasure ν A δ))
        {z | dist z.1 z.2 < 2*r i} ∂gaussianRows (n+1) h) ≤ CD i)
    (hmoment : (∫⁻ A : Fin h → Space (n+1), (gaussianDirectionMass ν δ A)^2
      ∂gaussianRows (n+1) h) ≤ Q)
    (E : Set (Space (n+1) × Sphere (n+1))) (hE : MeasurableSet E)
    (J : Sphere (n+1) → Finset κ) (hJ : ∀ i, MeasurableSet {u | i ∈ J u})
    (a : κ → Space (n+1)) (hJN : ∀ u, ((J u).card : ℝ≥0∞) ≤ ENNReal.ofReal N)
    (hmean : ENNReal.ofReal (1/K) ≤ ENNReal.ofReal ((2:ℝ)^h)*
      ENNReal.ofReal (gaussianLocalBandConstant n ρ^h)*(μ.prod ν) E)
    {b : ℝ≥0∞}
    (hbase : b*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ)) ≤
      ENNReal.ofReal (1/(4*K))) :
    ∃ A ∈ gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ)),
      ∃ z ∈ coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ),
      b < gaussianPrunedPairMass μ ν δ r
        (fun i => ENNReal.ofReal (K^6*w i)) (fun i => ENNReal.ofReal (K^3*v i))
        (ENNReal.ofReal (K^3))
        (gaussianActiveRelation E J a R
          (ENNReal.ofReal (K^11*(w i₀*(N*(2*R)^h)))) true) (A,z) := by
  have hw₀ := hw i₀
  apply gaussian_select_original_slice B hB μ ν hμ hδ hδρ hwB r
    (fun i => ENNReal.ofReal (K^6*w i)) (fun i => ENNReal.ofReal (K^3*v i)) CP CD
    (fun i => ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hK 6) (hw i)))
    (fun i => ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hK 3) (hv i))) i₀ hi₀
    (ENNReal.ofReal_pos.mpr (pow_pos hK 3)) ENNReal.ofReal_ne_top
    hpoint hdir hmoment E hE J hJ a hR.le hJN
    (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) ENNReal.ofReal_ne_top
  have hc := gaussian_four_polynomial_costs hK hS (hw i₀) hN hR hcard hC hlarge
    w v hw hv CP CD hCP hCD h hbase hQ
  apply lt_of_le_of_lt _ (hc.trans_le hmean)
  calc
    _ = b*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ)) +
        (∑ i, (ENNReal.ofReal (K^6*w i))⁻¹*CP i)*ENNReal.ofReal (K^3) +
        (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*(∑ i, (ENNReal.ofReal (K^3*v i))⁻¹*CD i) +
        (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*((ENNReal.ofReal (K^3))⁻¹*Q) +
        ENNReal.ofReal (K^6*w i₀)*(ENNReal.ofReal N*ENNReal.ofReal ((2*R)^h)/
          ENNReal.ofReal (K^11*(w i₀*(N*(2*R)^h))))*ENNReal.ofReal (K^3) :=
      original_cost_order _ _ _ _ _
    _ ≤ _ := add_le_add
      (add_le_add (add_le_add le_rfl (mul_le_mul' hfactor le_rfl))
        (mul_le_mul' hfactor le_rfl)) le_rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.DyadicSliceSelection
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {n h : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
public noncomputable def gaussianPruningRadius {N : ℕ} (g : Fin (N+1)) : ℝ :=
  (1/(2:ℝ)^g.val)/2
public noncomputable def gaussianPruningWeight (h : ℕ) (s : ℝ) {N : ℕ} (g : Fin (N+1)) : ℝ :=
  ((2:ℝ)^g.val)^((h:ℝ)-s)
theorem gaussianPruningWeight_eq (h : ℕ) (s : ℝ) {N : ℕ} (g : Fin (N+1)) :
    gaussianPruningWeight h s g = (1/(2:ℝ)^g.val)^(s-(h:ℝ)) := by
  unfold gaussianPruningWeight
  rw [one_div,Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity)]
  congr 1
  ring
theorem dyadic_original_slice_selection
    (B : Fin h → Space (n+1)) (hB : ∀ i, ‖B i‖ ≤ 1)
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (N : ℕ)
    {D ρ Lt Lq t q : ℝ} (hD : D < 1/2) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D)
    (hδρ : 1/(2:ℝ)^N ≤ ρ)
    (hwB : ∀ᵐ (w : Sphere (n+1)) ∂ν, ∀ i, |inner ℝ (w:Space (n+1)) (B i)| ≤ ρ)
    (hLt : 0 ≤ Lt) (hLq : 0 ≤ Lq) (ht : (h:ℝ) < t) (hq : (h:ℝ) < q)
    (hμmass : μ univ ≤ 1) (hνmass : ν univ ≤ 1)
    (hμball : ∀ x : Space (n+1), ∀ j : ℕ, j ≤ N →
      μ (ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (Lt*(1/(2:ℝ)^j)^t))
    (hνball : ∀ x : Sphere (n+1), ∀ j : ℕ, j ≤ N →
      ν (ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (Lq*(1/(2:ℝ)^j)^q))
    (hchart : ∀ᵐ z : Sphere (n+1) × Sphere (n+1) ∂ν.prod ν,
      0 ≤ inner ℝ (z.1:Space (n+1)) (z.2:Space (n+1)))
    {K C S Nc R : ℝ} (hK : 0 < K) (hS : 0 ≤ S) (hNc : 0 < Nc) (hR : 0 < R)
    (hCpoint : (4*gaussianVectorBandConstant)^h*Lt*gaussianFrostmanFactor h t ≤ C)
    (hCdir : (2*gaussianPairBandConstant)^h*Lq*gaussianFrostmanFactor h q ≤ C)
    (hCmass : (2*gaussianPairBandConstant)^h*(|Lq*gaussianFrostmanFactor h q|+1) ≤ C)
    (hcard : ((N+1:ℕ):ℝ)*C ≤ K) (hC : C ≤ K) (hlarge : 4*(1+2*S+1) ≤ K)
    (hfactor : ENNReal.ofReal ((2:ℝ)^h)*μ univ ≤ ENNReal.ofReal S)
    (E : Set (Space (n+1) × Sphere (n+1))) (hE : MeasurableSet E)
    (J : Sphere (n+1) → Finset κ) (hJ : ∀ i, MeasurableSet {w | i ∈ J w})
    (a : κ → Space (n+1)) (hJN : ∀ w, ((J w).card : ℝ≥0∞) ≤ ENNReal.ofReal Nc)
    (hmean : ENNReal.ofReal (1/K) ≤ ENNReal.ofReal ((2:ℝ)^h)*
      ENNReal.ofReal (gaussianLocalBandConstant n ρ^h)*(μ.prod ν) E)
    {b : ℝ≥0∞}
    (hbase : b*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+1/(2:ℝ)^N)) ≤
      ENNReal.ofReal (1/(4*K))) :
    ∃ A ∈ gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ)),
      ∃ z ∈ coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+1/(2:ℝ)^N),
      b < gaussianPrunedPairMass μ ν (1/(2:ℝ)^N) (gaussianPruningRadius (N := N))
        (fun i => ENNReal.ofReal (K^6*gaussianPruningWeight h t i))
        (fun i => ENNReal.ofReal (K^3*gaussianPruningWeight h q i)) (ENNReal.ofReal (K^3))
        (gaussianActiveRelation E J a R (ENNReal.ofReal (K^11*(Nc*(2*R)^h))) true) (A,z) := by
  let r : Fin (N+1) → ℝ := gaussianPruningRadius
  let w : Fin (N+1) → ℝ := gaussianPruningWeight h t
  let v : Fin (N+1) → ℝ := gaussianPruningWeight h q
  let CP : Fin (N+1) → ℝ≥0∞ := fun i => ENNReal.ofReal (C*w i)
  let CD : Fin (N+1) → ℝ≥0∞ := fun i => ENNReal.ofReal (C*v i)
  have hp (i : Fin (N+1)) := gaussian_point_moment_weight μ hLt ht i.val N
    (Nat.le_of_lt_succ i.isLt) hμmass hμball hCpoint
  have hd (i : Fin (N+1)) := gaussian_direction_moment_weight ν hLq hq i.val N
    (Nat.le_of_lt_succ i.isLt) hνmass hνball hchart hCdir
  have hm := gaussian_direction_total_moment_bound ν hLq hq N hνmass hνball hchart hCmass
  have hi₀ : D < r 0 := by simpa only [r,gaussianPruningRadius,Fin.val_zero,pow_zero,div_one] using hD
  have hh := gaussian_select_polynomial_slice B hB μ ν hμ (by positivity) hδρ hwB r w v
    (fun i => by dsimp [w,gaussianPruningWeight]; positivity)
    (fun i => by dsimp [v,gaussianPruningWeight]; positivity)
    CP CD (ENNReal.ofReal C) hK hS hNc hR
    (by simpa only [Fintype.card_fin] using hcard) hC hlarge
    (fun _ => le_rfl) (fun _ => le_rfl) le_rfl hfactor 0 hi₀ hp hd hm
    E hE J hJ a hJN hmean hbase
  simpa only [w,v,r,gaussianPruningWeight,Fin.val_zero,pow_zero,Real.one_rpow,one_mul] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.BadRowIncidence
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
 theorem bad_row_incidence (ξ : Measure A) (ν : Measure Z) [SFinite ξ] [SFinite ν]
    (F : A × Z → ℝ≥0∞) (B : A → ℝ≥0∞) (hB : Measurable B)
    (S : Set Z) (hS : MeasurableSet S) (M t : ℝ≥0∞) (ht : t ≠ 0) (htop : t ≠ ∞)
    (hbound : ∀ p, F p ≤ M) (hsupport : ∀ p, p.2 ∉ S → F p = 0) :
    (∫⁻ p in {p : A × Z | t ≤ B p.1}, F p ∂ξ.prod ν) ≤
      (M*ν S)*((∫⁻ a, B a ∂ξ)/t) := by
  let D : Set A := {a | t ≤ B a}
  have hD : MeasurableSet D := measurableSet_le measurable_const hB
  have hp : {p : A × Z | t ≤ B p.1} = D ×ˢ univ := by ext p; simp [D]
  rw [hp,← Measure.prod_restrict]
  have hpoint : ∀ p, F p ≤ M*S.indicator (fun _ => (1:ℝ≥0∞)) p.2 := by
    intro p
    by_cases hz : p.2 ∈ S
    · simpa only [indicator_of_mem hz,mul_one] using hbound p
    · rw [hsupport p hz,indicator_of_notMem hz,mul_zero]
  calc
    _ ≤ ∫⁻ p, M*S.indicator (fun _ => (1:ℝ≥0∞)) p.2
        ∂(ξ.restrict D).prod (ν.restrict univ) := lintegral_mono hpoint
    _ = (M*ν S)*ξ D := by
      rw [Measure.restrict_univ,lintegral_prod _ (by fun_prop)]
      simp only [lintegral_const_mul M (measurable_const.indicator hS),
        lintegral_indicator_const hS,one_mul,lintegral_const,Measure.restrict_apply_univ]
    _ ≤ _ := mul_le_mul' le_rfl (meas_ge_le_lintegral_div hB.aemeasurable ht htop)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.GoodRowSelection
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
theorem good_row_selection (ξ : Measure A) (ν : Measure Z) [SFinite ξ] [SFinite ν]
    (hξ : ξ univ ≤ 1) (F : A × Z → ℝ≥0∞) (hF : Measurable F)
    (B₁ B₂ : A → ℝ≥0∞) (hB₁ : Measurable B₁) (hB₂ : Measurable B₂)
    (S : Set Z) (hS : MeasurableSet S) (M t₁ t₂ a : ℝ≥0∞)
    (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₁top : t₁ ≠ ∞) (ht₂top : t₂ ≠ ∞)
    (hbound : ∀ p, F p ≤ M) (hsupport : ∀ p, p.2 ∉ S → F p = 0)
    (hmean : a*ν S+(M*ν S)*((∫⁻ x, B₁ x ∂ξ)/t₁)+
      (M*ν S)*((∫⁻ x, B₂ x ∂ξ)/t₂) < ∫⁻ p, F p ∂ξ.prod ν) :
    ∃ x z, z ∈ S ∧ B₁ x < t₁ ∧ B₂ x < t₂ ∧ a < F (x,z) := by
  let T₁ : Set (A × Z) := {p | t₁ ≤ B₁ p.1}
  let T₂ : Set (A × Z) := {p | t₂ ≤ B₂ p.1}
  let G : Set (A × Z) := T₁ᶜ ∩ T₂ᶜ
  have hm₁ : MeasurableSet T₁ := measurableSet_le measurable_const (hB₁.comp measurable_fst)
  have hm₂ : MeasurableSet T₂ := measurableSet_le measurable_const (hB₂.comp measurable_fst)
  have hG : MeasurableSet G := hm₁.compl.inter hm₂.compl
  let f := G.indicator F
  have hf : Measurable f := hF.indicator hG
  have hlo : ∫⁻ p, F p ∂ξ.prod ν ≤
      (∫⁻ p, f p ∂ξ.prod ν)+(∫⁻ p in T₁, F p ∂ξ.prod ν)+
        (∫⁻ p in T₂, F p ∂ξ.prod ν) := by
    rw [← lintegral_indicator hm₁,← lintegral_indicator hm₂,
      ← lintegral_add_left hf,← lintegral_add_left (f := fun p => f p+T₁.indicator F p) (hf.add (hF.indicator hm₁))]
    apply lintegral_mono
    intro p
    by_cases h₁ : p ∈ T₁
    · simp only [indicator_of_mem h₁]
      exact le_add_of_le_left (le_add_left le_rfl)
    · by_cases h₂ : p ∈ T₂
      · simp only [indicator_of_mem h₂]
        exact le_add_left le_rfl
      · have hp : p ∈ G := ⟨h₁,h₂⟩
        simp only [f,indicator_of_mem hp,indicator_of_notMem h₁,indicator_of_notMem h₂,add_zero]
        exact le_rfl
  have hbad₁ := bad_row_incidence ξ ν F B₁ hB₁ S hS M t₁ ht₁ ht₁top hbound hsupport
  have hbad₂ := bad_row_incidence ξ ν F B₂ hB₂ S hS M t₂ ht₂ ht₂top hbound hsupport
  have hi : a*ν S < ∫⁻ p, f p ∂ξ.prod ν := by
    have hh := hmean.trans_le (hlo.trans (add_le_add (add_le_add le_rfl hbad₁) hbad₂))
    exact lt_of_add_lt_add_right (lt_of_add_lt_add_right hh)
  let U : Set (A × Z) := G ∩ (univ ×ˢ S)
  have hU : MeasurableSet U := hG.inter (MeasurableSet.univ.prod hS)
  have hmass : (ξ.prod ν) U ≤ ν S := by
    apply (measure_mono (inter_subset_right)).trans
    rw [Measure.prod_prod]
    simpa only [one_mul] using mul_le_mul' hξ le_rfl
  have hsu : ∀ p, p ∉ U → f p = 0 := by
    intro p hp
    by_cases hg : p ∈ G
    · have hz : p.2 ∉ S := fun hz => hp ⟨hg,mem_univ _,hz⟩
      simp only [f,indicator_of_mem hg,hsupport p hz]
    · simp only [f,indicator_of_notMem hg]
  obtain ⟨⟨x,z⟩,hp,hlarge⟩ := exists_large_slice_of_mean (ξ.prod ν) U hU f
    (Filter.Eventually.of_forall hsu) ((mul_le_mul' le_rfl hmass).trans_lt hi)
  have hg : (x,z) ∈ G := hp.1
  refine ⟨x,z,hp.2.2,lt_of_not_ge hg.1,lt_of_not_ge hg.2,?_⟩
  simpa only [f,indicator_of_mem hg] using hlarge
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.GoodRowSelectionAE
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
theorem good_row_selection_ae (ξ : Measure A) (ν : Measure Z) [SFinite ξ] [SFinite ν]
    (hξ : ξ univ ≤ 1) (F : A × Z → ℝ≥0∞) (hF : Measurable F)
    (B₁ B₂ : A → ℝ≥0∞) (hB₁ : Measurable B₁) (hB₂ : Measurable B₂)
    (S : Set Z) (hS : MeasurableSet S) (M t₁ t₂ a : ℝ≥0∞)
    (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₁top : t₁ ≠ ∞) (ht₂top : t₂ ≠ ∞)
    (hbound : ∀ p, F p ≤ M)
    (hsupport : ∀ᵐ p ∂ξ.prod ν, p.2 ∉ S → F p = 0)
    (hmean : a*ν S+(M*ν S)*((∫⁻ x, B₁ x ∂ξ)/t₁)+
      (M*ν S)*((∫⁻ x, B₂ x ∂ξ)/t₂) < ∫⁻ p, F p ∂ξ.prod ν) :
    ∃ x z, z ∈ S ∧ B₁ x < t₁ ∧ B₂ x < t₂ ∧ a < F (x,z) := by
  let F' := (univ ×ˢ S).indicator F
  have hm : Measurable F' := hF.indicator (MeasurableSet.univ.prod hS)
  have hi : (∫⁻ p, F' p ∂ξ.prod ν) = ∫⁻ p, F p ∂ξ.prod ν := by
    apply lintegral_congr_ae
    filter_upwards [hsupport] with p hp
    by_cases hs : p.2 ∈ S
    · exact indicator_of_mem (show p ∈ univ ×ˢ S from ⟨mem_univ _,hs⟩) F
    · rw [show F' p = 0 from indicator_of_notMem (fun h => hs h.2) F,hp hs]
  have hbound' : ∀ p, F' p ≤ M := by
    intro p
    by_cases hp : p.2 ∈ S
    · simpa only [F',indicator_of_mem (show p ∈ univ ×ˢ S from ⟨mem_univ _,hp⟩)] using hbound p
    · rw [show F' p = 0 from indicator_of_notMem (fun h => hp h.2) F]
      exact bot_le
  have hsupport' : ∀ p : A × Z, p.2 ∉ S → F' p = 0 := by
    intro p hp
    exact indicator_of_notMem (fun h => hp h.2) F
  obtain ⟨x,z,hz,h₁,h₂,hlarge⟩ := good_row_selection ξ ν hξ F' hm B₁ B₂ hB₁ hB₂
    S hS M t₁ t₂ a ht₁ ht₂ ht₁top ht₂top hbound' hsupport' (by rw [hi]; exact hmean)
  refine ⟨x,z,hz,h₁,h₂,?_⟩
  simpa only [F',indicator_of_mem (show (x,z) ∈ univ ×ˢ S from ⟨mem_univ _,hz⟩)] using hlarge
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianSelectPrunedPairCosts
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ} {ι : Type*} [Fintype ι]
theorem gaussian_select_pruned_pair_costs
    (B : Fin h → Space (n+1)) (hB : ∀ i, ‖B i‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {D : ℝ} (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D)
    (δ : ℝ) (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (i₀ : ι) (hi₀ : D < r i₀) (E : Set (((Fin h → Space (n+1)) × Space h) × (Space (n+1) × Sphere (n+1)))) (hE : MeasurableSet E)
    (C₁ C₂ : (Fin h → Space (n+1)) → ℝ≥0∞) (hC₁ : Measurable C₁) (hC₂ : Measurable C₂)
    (t₁ t₂ a : ℝ≥0∞) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₁top : t₁ ≠ ∞) (ht₂top : t₂ ≠ ∞)
    (hmean : a*volume (coordinateBox h (D*(ε+1)+δ))+
      (TP i₀*M*volume (coordinateBox h (D*(ε+1)+δ)))*
        ((∫⁻ A, C₁ A ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ε))/t₁)+
      (TP i₀*M*volume (coordinateBox h (D*(ε+1)+δ)))*
        ((∫⁻ A, C₂ A ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ε))/t₂) <
      ∫⁻ p, gaussianPrunedPairMass μ ν δ r TP TD M E p
        ∂((gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ε)).prod volume) :
    ∃ A ∈ gaussianRowNeighborhood B ε, ∃ z ∈ coordinateBox h (D*(ε+1)+δ),
      C₁ A < t₁ ∧ C₂ A < t₂ ∧ a < gaussianPrunedPairMass μ ν δ r TP TD M E (A,z) := by
  let G := gaussianRowNeighborhood B ε
  let ξ := (gaussianRows (n+1) h).restrict G
  let Z := coordinateBox h (D*(ε+1)+δ)
  let I := gaussianPrunedPairMass (h := h) μ ν δ r TP TD M E
  let F := (G ×ˢ univ).indicator I
  have hG : MeasurableSet G := gaussianRowNeighborhood_measurable B ε
  have hI : Measurable I := gaussianPrunedPairMass_measurable μ ν δ r TP TD M E hE
  have hF : Measurable F := hI.indicator (hG.prod MeasurableSet.univ)
  have hrow : ∀ᵐ p : (Fin h → Space (n+1)) × Space h ∂ξ.prod volume, p.1 ∈ G :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hG)
  have hFI : F =ᵐ[ξ.prod volume] I := by
    filter_upwards [hrow] with p hp
    exact indicator_of_mem (show p ∈ G ×ˢ univ from ⟨hp,mem_univ _⟩) I
  have hξ : ξ univ ≤ 1 := by
    exact (Measure.restrict_le_self univ).trans (by simp)
  have hbound : ∀ p, F p ≤ TP i₀*M := by
    intro p
    have hi : I p ≤ TP i₀*M := (gaussian_pruned_incidence_le_masses μ ν δ r TP TD M {t | (p,t) ∈ E} p).trans
      (mul_le_mul' (gaussianPointGood_mass μ δ r TP p hμ i₀ hi₀)
        (gaussianDirectionGood_mass ν δ r TD M p.1))
    by_cases hp : p.1 ∈ G
    · simpa only [F,indicator_of_mem (show p ∈ G ×ˢ univ from ⟨hp,mem_univ _⟩)] using hi
    · rw [show F p = 0 from indicator_of_notMem (fun h => hp h.1) I]
      exact bot_le
  have hsupport : ∀ᵐ p ∂ξ.prod volume, p.2 ∉ Z → F p = 0 := by
    filter_upwards [hFI,gaussianPrunedPairMass_parameter_support B hB hε μ ν hμ δ r TP TD M E]
      with p hp hs hnot
    rw [hp]
    exact hs (fun h => hnot h.2)
  obtain ⟨A,z,hz,h₁,h₂,hlarge⟩ := good_row_selection_ae ξ volume hξ F hF C₁ C₂ hC₁ hC₂
    Z (coordinateBox_measurable _) (TP i₀*M) t₁ t₂ a ht₁ ht₂ ht₁top ht₂top hbound hsupport
    (by rw [lintegral_congr_ae hFI]; exact hmean)
  have hA : A ∈ G := by
    by_contra hn
    rw [show F (A,z) = 0 from indicator_of_notMem (fun h => hn h.1) I] at hlarge
    exact (not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ _)) hlarge
  refine ⟨A,hA,z,hz,h₁,h₂,?_⟩
  simpa only [F,indicator_of_mem (show (A,z) ∈ G ×ˢ univ from ⟨hA,mem_univ _⟩)] using hlarge
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianSelectActiveCosts
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n h : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
theorem gaussian_select_active_costs
    (B : Fin h → Space (n+1)) (hB : ∀ i, ‖B i‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {D : ℝ} (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D)
    (δ : ℝ) (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (i₀ : ι) (hi₀ : D < r i₀)
    (E : Set (Space (n+1) × Sphere (n+1))) (hE : MeasurableSet E)
    (J : Sphere (n+1) → Finset κ) (hJ : ∀ i, MeasurableSet {w | i ∈ J w})
    (a : κ → Space (n+1)) {R : ℝ} (hR : 0 ≤ R)
    {Nc T : ℝ≥0∞} (hN : ∀ w, ((J w).card:ℝ≥0∞) ≤ Nc)
    (hT : T ≠ 0) (hTfin : T ≠ ∞)
    (C₁ C₂ : (Fin h → Space (n+1)) → ℝ≥0∞) (hC₁ : Measurable C₁) (hC₂ : Measurable C₂)
    (t₁ t₂ b : ℝ≥0∞) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₁top : t₁ ≠ ∞) (ht₂top : t₂ ≠ ∞)
    (hmean : (b*volume (coordinateBox h (D*(ε+1)+δ))+
      (TP i₀*M*volume (coordinateBox h (D*(ε+1)+δ)))*
        ((∫⁻ A, C₁ A ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ε))/t₁)+
      (TP i₀*M*volume (coordinateBox h (D*(ε+1)+δ)))*
        ((∫⁻ A, C₂ A ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ε))/t₂))+
      TP i₀*(Nc*ENNReal.ofReal ((2*R)^h)/T)*M <
      ∫⁻ p, gaussianPrunedIncidence μ ν δ r TP TD M E p
        ∂((gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ε)).prod volume) :
    ∃ A ∈ gaussianRowNeighborhood B ε, ∃ z ∈ coordinateBox h (D*(ε+1)+δ),
      C₁ A < t₁ ∧ C₂ A < t₂ ∧
      b < gaussianPrunedPairMass μ ν δ r TP TD M (gaussianActiveRelation E J a R T true) (A,z) := by
  have hξ : ((gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ε)).prod
      (volume : Measure (Space h)) ≤ (gaussianRows (n+1) h).prod volume :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have hl := gaussian_active_pruning_loss μ ν _ hξ δ r TP TD M E hE J hJ a hR hN hT hTfin
    (fun p => gaussianPointGood_mass μ δ r TP p hμ i₀ hi₀)
  apply gaussian_select_pruned_pair_costs B hB hε μ ν hμ δ r TP TD M i₀ hi₀
    (gaussianActiveRelation E J a R T true) (gaussianActiveRelation_measurable E hE J hJ a R T true)
    C₁ C₂ hC₁ hC₂ t₁ t₂ b ht₁ ht₂ ht₁top ht₂top
  exact lt_of_add_lt_add_right (hmean.trans_le hl)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianOriginalCosts
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n h : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
theorem gaussian_select_original_costs
    (B : Fin h → Space (n+1)) (hB : ∀ i, ‖B i‖ ≤ 1)
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {D δ ρ : ℝ} (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D) (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    (hwB : ∀ᵐ (w : Sphere (n+1)) ∂ν, ∀ i, |inner ℝ (w:Space (n+1)) (B i)| ≤ ρ)
    (r : ι → ℝ) (TP TD CP CD : ι → ℝ≥0∞)
    (hTP : ∀ i, 0 < TP i) (hTD : ∀ i, 0 < TD i)
    (i₀ : ι) (hi₀ : D < r i₀)
    {M Q : ℝ≥0∞} (hM : 0 < M) (hMtop : M ≠ ∞)
    (hpoint : ∀ i, (∫⁻ p : (Fin h → Space (n+1)) × Space h,
      ((gaussianPointSliceMeasure μ p.1 p.2 δ).prod (gaussianPointSliceMeasure μ p.1 p.2 δ))
        {z | dist z.1 z.2 < 2*r i} ∂(gaussianRows (n+1) h).prod volume) ≤ CP i)
    (hdir : ∀ i, (∫⁻ A : Fin h → Space (n+1),
      ((gaussianDirectionSliceMeasure ν A δ).prod (gaussianDirectionSliceMeasure ν A δ))
        {z | dist z.1 z.2 < 2*r i} ∂gaussianRows (n+1) h) ≤ CD i)
    (hmoment : (∫⁻ A : Fin h → Space (n+1), (gaussianDirectionMass ν δ A)^2
      ∂gaussianRows (n+1) h) ≤ Q)
    (E : Set (Space (n+1) × Sphere (n+1))) (hE : MeasurableSet E)
    (J : Sphere (n+1) → Finset κ) (hJ : ∀ i, MeasurableSet {w | i ∈ J w})
    (a : κ → Space (n+1)) {R : ℝ} (hR : 0 ≤ R)
    {Nc T : ℝ≥0∞} (hN : ∀ w, ((J w).card:ℝ≥0∞) ≤ Nc)
    (hT : T ≠ 0) (hTfin : T ≠ ∞)
    (C₁ C₂ : (Fin h → Space (n+1)) → ℝ≥0∞) (hC₁ : Measurable C₁) (hC₂ : Measurable C₂)
    (t₁ t₂ b : ℝ≥0∞) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₁top : t₁ ≠ ∞) (ht₂top : t₂ ≠ ∞)
    (hbudget : ((b*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ))+
      (TP i₀*M*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ)))*
        ((∫⁻ A, C₁ A ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))))/t₁)+
      (TP i₀*M*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ)))*
        ((∫⁻ A, C₂ A ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))))/t₂))+
      TP i₀*(Nc*ENNReal.ofReal ((2*R)^h)/T)*M)+
      (∑ i, (TP i)⁻¹*CP i)*M+
      (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*(∑ i, (TD i)⁻¹*CD i)+
      (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*(M⁻¹*Q) <
      ENNReal.ofReal ((2:ℝ)^h)*ENNReal.ofReal (gaussianLocalBandConstant n ρ^h)*(μ.prod ν) E) :
    ∃ A ∈ gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ)),
      ∃ z ∈ coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ),
      C₁ A < t₁ ∧ C₂ A < t₂ ∧
      b < gaussianPrunedPairMass μ ν δ r TP TD M (gaussianActiveRelation E J a R T true) (A,z) := by
  have hρ : 0 ≤ ρ := hδ.le.trans hδρ
  have hlo := gaussian_controlled_pruning_ledger B hB μ ν hδ hδρ hwB r TP TD CP CD
    hTP hTD hM hMtop hpoint hdir hmoment E hE
  have hh := hbudget.trans_le hlo
  have hretained := lt_of_add_lt_add_right (lt_of_add_lt_add_right (lt_of_add_lt_add_right hh))
  exact gaussian_select_active_costs B hB (by positivity) μ ν hμ δ r TP TD M i₀ hi₀ E hE J hJ a
    hR hN hT hTfin C₁ C₂ hC₁ hC₂ t₁ t₂ b ht₁ ht₂ ht₁top ht₂top hretained
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPolynomialCosts
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n h : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
private theorem polynomial_cost_order (a b c d e : ℝ≥0∞) :
    (a+e)+b+c+d = a+b+c+d+e := by ac_rfl
theorem gaussian_select_polynomial_costs
    (B : Fin h → Space (n+1)) (hB : ∀ i, ‖B i‖ ≤ 1)
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {D δ ρ : ℝ} (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D) (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    (hwB : ∀ᵐ (w : Sphere (n+1)) ∂ν, ∀ i, |inner ℝ (w:Space (n+1)) (B i)| ≤ ρ)
    (r w v : ι → ℝ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (CP CD : ι → ℝ≥0∞) (Q : ℝ≥0∞)
    {K C S N R : ℝ} (hK : 0 < K) (hS : 0 ≤ S) (hN : 0 < N) (hR : 0 < R)
    (hcard : (Fintype.card ι:ℝ)*C ≤ K) (hC : C ≤ K) (hlarge : 4*(1+2*S+1) ≤ K)
    (hCP : ∀ i, CP i ≤ ENNReal.ofReal (C*w i))
    (hCD : ∀ i, CD i ≤ ENNReal.ofReal (C*v i)) (hQ : Q ≤ ENNReal.ofReal C)
    (hfactor : ENNReal.ofReal ((2:ℝ)^h)*μ univ ≤ ENNReal.ofReal S)
    (i₀ : ι) (hi₀ : D < r i₀)
    (hpoint : ∀ i, (∫⁻ p : (Fin h → Space (n+1)) × Space h,
      ((gaussianPointSliceMeasure μ p.1 p.2 δ).prod (gaussianPointSliceMeasure μ p.1 p.2 δ))
        {z | dist z.1 z.2 < 2*r i} ∂(gaussianRows (n+1) h).prod volume) ≤ CP i)
    (hdir : ∀ i, (∫⁻ A : Fin h → Space (n+1),
      ((gaussianDirectionSliceMeasure ν A δ).prod (gaussianDirectionSliceMeasure ν A δ))
        {z | dist z.1 z.2 < 2*r i} ∂gaussianRows (n+1) h) ≤ CD i)
    (hmoment : (∫⁻ A : Fin h → Space (n+1), (gaussianDirectionMass ν δ A)^2
      ∂gaussianRows (n+1) h) ≤ Q)
    (E : Set (Space (n+1) × Sphere (n+1))) (hE : MeasurableSet E)
    (J : Sphere (n+1) → Finset κ) (hJ : ∀ i, MeasurableSet {u | i ∈ J u})
    (a : κ → Space (n+1)) (hJN : ∀ u, ((J u).card : ℝ≥0∞) ≤ ENNReal.ofReal N)
    (hmean : ENNReal.ofReal (1/K) ≤ ENNReal.ofReal ((2:ℝ)^h)*
      ENNReal.ofReal (gaussianLocalBandConstant n ρ^h)*(μ.prod ν) E)
    (C₁ C₂ : (Fin h → Space (n+1)) → ℝ≥0∞) (hC₁ : Measurable C₁) (hC₂ : Measurable C₂)
    (t₁ t₂ b : ℝ≥0∞) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₁top : t₁ ≠ ∞) (ht₂top : t₂ ≠ ∞)
    (hbase : b*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ))+
      (ENNReal.ofReal (K^6*w i₀)*ENNReal.ofReal (K^3)*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ)))*
        ((∫⁻ A, C₁ A ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))))/t₁)+
      (ENNReal.ofReal (K^6*w i₀)*ENNReal.ofReal (K^3)*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ)))*
        ((∫⁻ A, C₂ A ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))))/t₂) ≤
      ENNReal.ofReal (1/(4*K))) :
    ∃ A ∈ gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ)),
      ∃ z ∈ coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ),
      C₁ A < t₁ ∧ C₂ A < t₂ ∧ b < gaussianPrunedPairMass μ ν δ r
        (fun i => ENNReal.ofReal (K^6*w i)) (fun i => ENNReal.ofReal (K^3*v i))
        (ENNReal.ofReal (K^3))
        (gaussianActiveRelation E J a R
          (ENNReal.ofReal (K^11*(w i₀*(N*(2*R)^h)))) true) (A,z) := by
  have hw₀ := hw i₀
  apply gaussian_select_original_costs B hB μ ν hμ hδ hδρ hwB r
    (fun i => ENNReal.ofReal (K^6*w i)) (fun i => ENNReal.ofReal (K^3*v i)) CP CD
    (fun i => ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hK 6) (hw i)))
    (fun i => ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hK 3) (hv i))) i₀ hi₀
    (ENNReal.ofReal_pos.mpr (pow_pos hK 3)) ENNReal.ofReal_ne_top
    hpoint hdir hmoment E hE J hJ a hR.le hJN
    (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) ENNReal.ofReal_ne_top
    C₁ C₂ hC₁ hC₂ t₁ t₂ b ht₁ ht₂ ht₁top ht₂top
  have hc := gaussian_four_polynomial_costs hK hS (hw i₀) hN hR hcard hC hlarge
    w v hw hv CP CD hCP hCD h hbase hQ
  apply lt_of_le_of_lt _ (hc.trans_le hmean)
  calc
    _ = (b*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ))+
        (ENNReal.ofReal (K^6*w i₀)*ENNReal.ofReal (K^3)*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ)))*
          ((∫⁻ A, C₁ A ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))))/t₁)+
        (ENNReal.ofReal (K^6*w i₀)*ENNReal.ofReal (K^3)*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+δ)))*
          ((∫⁻ A, C₂ A ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))))/t₂)) +
        (∑ i, (ENNReal.ofReal (K^6*w i))⁻¹*CP i)*ENNReal.ofReal (K^3) +
        (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*(∑ i, (ENNReal.ofReal (K^3*v i))⁻¹*CD i) +
        (ENNReal.ofReal ((2:ℝ)^h)*μ univ)*((ENNReal.ofReal (K^3))⁻¹*Q) +
        ENNReal.ofReal (K^6*w i₀)*(ENNReal.ofReal N*ENNReal.ofReal ((2*R)^h)/
          ENNReal.ofReal (K^11*(w i₀*(N*(2*R)^h))))*ENNReal.ofReal (K^3) :=
      polynomial_cost_order _ _ _ _ _
    _ ≤ _ := add_le_add
      (add_le_add (add_le_add le_rfl (mul_le_mul' hfactor le_rfl))
        (mul_le_mul' hfactor le_rfl)) le_rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.DyadicSliceCosts
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {n h : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
theorem dyadic_original_slice_costs
    (B : Fin h → Space (n+1)) (hB : ∀ i, ‖B i‖ ≤ 1)
    (μ : Measure (Space (n+1))) (ν : Measure (Sphere (n+1)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (N : ℕ)
    {D ρ Lt Lq t q : ℝ} (hD : D < 1/2) (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ D)
    (hδρ : 1/(2:ℝ)^N ≤ ρ)
    (hwB : ∀ᵐ (w : Sphere (n+1)) ∂ν, ∀ i, |inner ℝ (w:Space (n+1)) (B i)| ≤ ρ)
    (hLt : 0 ≤ Lt) (hLq : 0 ≤ Lq) (ht : (h:ℝ) < t) (hq : (h:ℝ) < q)
    (hμmass : μ univ ≤ 1) (hνmass : ν univ ≤ 1)
    (hμball : ∀ x : Space (n+1), ∀ j : ℕ, j ≤ N →
      μ (ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (Lt*(1/(2:ℝ)^j)^t))
    (hνball : ∀ x : Sphere (n+1), ∀ j : ℕ, j ≤ N →
      ν (ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (Lq*(1/(2:ℝ)^j)^q))
    (hchart : ∀ᵐ z : Sphere (n+1) × Sphere (n+1) ∂ν.prod ν,
      0 ≤ inner ℝ (z.1:Space (n+1)) (z.2:Space (n+1)))
    {K C S Nc R : ℝ} (hK : 0 < K) (hS : 0 ≤ S) (hNc : 0 < Nc) (hR : 0 < R)
    (hCpoint : (4*gaussianVectorBandConstant)^h*Lt*gaussianFrostmanFactor h t ≤ C)
    (hCdir : (2*gaussianPairBandConstant)^h*Lq*gaussianFrostmanFactor h q ≤ C)
    (hCmass : (2*gaussianPairBandConstant)^h*(|Lq*gaussianFrostmanFactor h q|+1) ≤ C)
    (hcard : ((N+1:ℕ):ℝ)*C ≤ K) (hC : C ≤ K) (hlarge : 4*(1+2*S+1) ≤ K)
    (hfactor : ENNReal.ofReal ((2:ℝ)^h)*μ univ ≤ ENNReal.ofReal S)
    (E : Set (Space (n+1) × Sphere (n+1))) (hE : MeasurableSet E)
    (J : Sphere (n+1) → Finset κ) (hJ : ∀ i, MeasurableSet {w | i ∈ J w})
    (a : κ → Space (n+1)) (hJN : ∀ w, ((J w).card : ℝ≥0∞) ≤ ENNReal.ofReal Nc)
    (hmean : ENNReal.ofReal (1/K) ≤ ENNReal.ofReal ((2:ℝ)^h)*
      ENNReal.ofReal (gaussianLocalBandConstant n ρ^h)*(μ.prod ν) E)
    (C₁ C₂ : (Fin h → Space (n+1)) → ℝ≥0∞) (hC₁ : Measurable C₁) (hC₂ : Measurable C₂)
    (t₁ t₂ b : ℝ≥0∞) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) (ht₁top : t₁ ≠ ∞) (ht₂top : t₂ ≠ ∞)
    (hbase : b*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+1/(2:ℝ)^N))+
      (ENNReal.ofReal (K^6)*ENNReal.ofReal (K^3)*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+1/(2:ℝ)^N)))*
        ((∫⁻ A, C₁ A ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))))/t₁)+
      (ENNReal.ofReal (K^6)*ENNReal.ofReal (K^3)*volume (coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+1/(2:ℝ)^N)))*
        ((∫⁻ A, C₂ A ∂(gaussianRows (n+1) h).restrict (gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ))))/t₂) ≤
      ENNReal.ofReal (1/(4*K))) :
    ∃ A ∈ gaussianRowNeighborhood B ((n+1:ℝ)*(2*ρ)),
      ∃ z ∈ coordinateBox h (D*((n+1:ℝ)*(2*ρ)+1)+1/(2:ℝ)^N),
      C₁ A < t₁ ∧ C₂ A < t₂ ∧ b < gaussianPrunedPairMass μ ν (1/(2:ℝ)^N) (gaussianPruningRadius (N := N))
        (fun i => ENNReal.ofReal (K^6*gaussianPruningWeight h t i))
        (fun i => ENNReal.ofReal (K^3*gaussianPruningWeight h q i)) (ENNReal.ofReal (K^3))
        (gaussianActiveRelation E J a R (ENNReal.ofReal (K^11*(Nc*(2*R)^h))) true) (A,z) := by
  let r : Fin (N+1) → ℝ := gaussianPruningRadius
  let w : Fin (N+1) → ℝ := gaussianPruningWeight h t
  let v : Fin (N+1) → ℝ := gaussianPruningWeight h q
  let CP : Fin (N+1) → ℝ≥0∞ := fun i => ENNReal.ofReal (C*w i)
  let CD : Fin (N+1) → ℝ≥0∞ := fun i => ENNReal.ofReal (C*v i)
  have hp (i : Fin (N+1)) := gaussian_point_moment_weight μ hLt ht i.val N
    (Nat.le_of_lt_succ i.isLt) hμmass hμball hCpoint
  have hd (i : Fin (N+1)) := gaussian_direction_moment_weight ν hLq hq i.val N
    (Nat.le_of_lt_succ i.isLt) hνmass hνball hchart hCdir
  have hm := gaussian_direction_total_moment_bound ν hLq hq N hνmass hνball hchart hCmass
  have hi₀ : D < r 0 := by simpa only [r,gaussianPruningRadius,Fin.val_zero,pow_zero,div_one] using hD
  have hh := gaussian_select_polynomial_costs B hB μ ν hμ (by positivity) hδρ hwB r w v
    (fun i => by dsimp [w,gaussianPruningWeight]; positivity)
    (fun i => by dsimp [v,gaussianPruningWeight]; positivity)
    CP CD (ENNReal.ofReal C) hK hS hNc hR
    (by simpa only [Fintype.card_fin] using hcard) hC hlarge
    (fun _ => le_rfl) (fun _ => le_rfl) le_rfl hfactor 0 hi₀ hp hd hm
    E hE J hJ a hJN hmean C₁ C₂ hC₁ hC₂ t₁ t₂ b ht₁ ht₂ ht₁top ht₂top
    (by simpa only [w,gaussianPruningWeight,Fin.val_zero,pow_zero,Real.one_rpow,mul_one] using hbase)
  simpa only [w,v,r,gaussianPruningWeight,Fin.val_zero,pow_zero,Real.one_rpow,one_mul] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.EndpointRadialLosses
section
namespace OAI
namespace Falconer
 theorem exists_endpoint_radial_losses (h : ℕ) {ell a : ℝ}
    (hell : (h:ℝ) < ell) (ha : 0 < a) :
    ∃ H : ℕ, 0 < H ∧ ∃ b e : ℝ, 0 < b ∧ 0 < e ∧
      1/(H:ℝ) < a-2*b ∧ 0 < (ell-h)/(2*(H:ℝ))-2*(h:ℝ)*b-e := by
  obtain ⟨H₀,hH₀⟩ := exists_nat_gt (4/a)
  let H := H₀+1
  have hH : 0 < H := by dsimp [H]; omega
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hHa : 4/a < (H:ℝ) := by dsimp [H]; push_cast; linarith
  have hinv : 1/(H:ℝ) < a/4 := by
    apply (div_lt_iff₀ hHr).mpr
    have hh := (div_lt_iff₀ ha).mp hHa
    nlinarith
  let b := min (a/8) ((ell-h)/(32*((h:ℝ)+1)*(H:ℝ)))
  let e := (ell-h)/(16*(H:ℝ))
  have hb : 0 < b := by dsimp [b]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hb₁ : b ≤ a/8 := min_le_left _ _
  have hb₂ : b ≤ (ell-h)/(32*((h:ℝ)+1)*(H:ℝ)) := min_le_right _ _
  have hprod : 2*(h:ℝ)*b ≤ (ell-h)/(16*(H:ℝ)) := by
    have hh : (h:ℝ) ≤ (h:ℝ)+1 := by linarith
    have ht := mul_le_mul_of_nonneg_left hb₂ (show 0 ≤ 2*((h:ℝ)+1) by positivity)
    have heq : 2*((h:ℝ)+1)*((ell-h)/(32*((h:ℝ)+1)*(H:ℝ))) =
        (ell-h)/(16*(H:ℝ)) := by field_simp; ring
    rw [heq] at ht
    exact (mul_le_mul_of_nonneg_right (by linarith : 2*(h:ℝ) ≤ 2*((h:ℝ)+1)) hb.le).trans ht
  refine ⟨H,hH,b,e,hb,he,by linarith,?_⟩
  have heq : (ell-h)/(2*(H:ℝ)) = 8*e := by dsimp [e]; ring
  rw [heq]
  change 0 < 8*e-2*(h:ℝ)*b-e
  change 2*(h:ℝ)*b ≤ e at hprod
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.NormalizedTripleGram
section
namespace OAI
namespace Falconer
variable {n : ℕ}
theorem northLift_norm_le_two {p : Space n} (hp : ‖p‖ ≤ 1) : ‖northLift p‖ ≤ 2 := by
  have he := northLift_norm_sq p
  nlinarith [norm_nonneg p,norm_nonneg (northLift p)]
theorem gnomonic_tripleGram_lower {p q r : Space n}
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hr : ‖r‖ ≤ 1) :
    (1/64:ℝ)*(‖q-p‖^2*‖r-p‖^2-(inner ℝ (q-p) (r-p))^2) ≤
      tripleGram (gnomonicChart p : Space (n+1)) (gnomonicChart q : Space (n+1))
        (gnomonicChart r : Space (n+1)) := by
  have hinv (x : Space n) (hx : ‖x‖ ≤ 1) : (1/2:ℝ) ≤ ‖northLift x‖⁻¹ := by
    rw [← one_div (‖northLift x‖)]
    apply (div_le_div_iff₀ (by norm_num) (norm_pos_iff.mpr (northLift_ne_zero x))).mpr
    simpa only [one_mul] using northLift_norm_le_two hx
  have hp' := hinv p hp
  have hq' := hinv q hq
  have hr' := hinv r hr
  have hprod : (1/8:ℝ) ≤ ‖northLift p‖⁻¹*‖northLift q‖⁻¹*‖northLift r‖⁻¹ := by
    calc
      _ = (1/2:ℝ)*(1/2)*(1/2) := by norm_num
      _ ≤ _ := by gcongr
  have hsq : (1/64:ℝ) ≤ (‖northLift p‖⁻¹*‖northLift q‖⁻¹*‖northLift r‖⁻¹)^2 := by
    calc
      _ = (1/8:ℝ)^2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hprod 2
  have hw : 0 ≤ ‖q-p‖^2*‖r-p‖^2-(inner ℝ (q-p) (r-p))^2 := by
    have hc := pow_le_pow_left₀ (abs_nonneg (inner ℝ (q-p) (r-p)))
      (abs_real_inner_le_norm (q-p) (r-p)) 2
    rw [sq_abs,mul_pow] at hc
    exact sub_nonneg.mpr hc
  rw [gnomonic_tripleGram]
  exact mul_le_mul hsq (northLift_tripleGram_lower p q r) hw (sq_nonneg _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GnomonicPairGram
section
namespace OAI
namespace Falconer
variable {n : ℕ}
public noncomputable def pairGram {d : ℕ} (u v : Space d) : ℝ :=
  ‖u‖^2*‖v‖^2-(inner ℝ u v)^2
theorem pairGram_nonneg {d : ℕ} (u v : Space d) : 0 ≤ pairGram u v := by
  have hh := pow_le_pow_left₀ (abs_nonneg (inner ℝ u v))
    (abs_real_inner_le_norm u v) 2
  rw [sq_abs,mul_pow] at hh
  exact sub_nonneg.mpr hh
theorem pairGram_smul {d : ℕ} (u v : Space d) (a b : ℝ) :
    pairGram (a • u) (b • v) = (a*b)^2*pairGram u v := by
  simp only [pairGram,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,real_inner_smul_right]
  ring
theorem northLift_pairGram (p q : Space n) :
    pairGram (northLift p) (northLift q) = ‖q-p‖^2+pairGram p q := by
  rw [pairGram,northLift_norm_sq,northLift_norm_sq,northLift_inner,
    norm_sub_sq_real]
  simp only [pairGram]
  rw [real_inner_comm q p]
  ring
theorem gnomonic_pairGram (p q : Space n) :
    pairGram (gnomonicChart p : Space (n+1)) (gnomonicChart q : Space (n+1)) =
      (‖northLift p‖⁻¹*‖northLift q‖⁻¹)^2*pairGram (northLift p) (northLift q) := by
  exact pairGram_smul _ _ _ _
theorem gnomonic_pairGram_lower {p q : Space n} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    (1/16:ℝ)*‖q-p‖^2 ≤
      pairGram (gnomonicChart p : Space (n+1)) (gnomonicChart q : Space (n+1)) := by
  have hinv (x : Space n) (hx : ‖x‖ ≤ 1) : (1/2:ℝ) ≤ ‖northLift x‖⁻¹ := by
    rw [← one_div (‖northLift x‖)]
    apply (div_le_div_iff₀ (by norm_num) (norm_pos_iff.mpr (northLift_ne_zero x))).mpr
    simpa only [one_mul] using northLift_norm_le_two hx
  have hprod : (1/4:ℝ) ≤ ‖northLift p‖⁻¹*‖northLift q‖⁻¹ := by
    calc
      _ = (1/2:ℝ)*(1/2) := by norm_num
      _ ≤ _ := mul_le_mul (hinv p hp) (hinv q hq) (by norm_num)
        (inv_nonneg.mpr (norm_nonneg _))
  have hsq : (1/16:ℝ) ≤ (‖northLift p‖⁻¹*‖northLift q‖⁻¹)^2 := by
    nlinarith
  rw [gnomonic_pairGram,northLift_pairGram]
  exact mul_le_mul hsq (le_add_of_nonneg_right (pairGram_nonneg p q))
    (sq_nonneg _) (sq_nonneg _)
theorem gnomonic_pair_separation {p q : Space n} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    ‖q-p‖ ≤ 4*‖perpendicularPart (gnomonicChart p : Space (n+1))
      (gnomonicChart q : Space (n+1))‖ := by
  have hh := gnomonic_pairGram_lower hp hq
  have he := norm_perpendicularPart_sq (sphere_norm (gnomonicChart p))
    (gnomonicChart q : Space (n+1))
  simp only [pairGram,sphere_norm,one_pow,one_mul] at hh
  rw [sphere_norm] at he
  nlinarith [norm_nonneg (q-p),norm_nonneg
    (perpendicularPart (gnomonicChart p : Space (n+1)) (gnomonicChart q : Space (n+1)))]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GnomonicTripleAngle
section
namespace OAI
namespace Falconer
open NormedSpace
variable {n : ℕ}
public noncomputable def displacementAngle (p q r : Space n) : ℝ :=
  ‖perpendicularPart (normalize (q-p)) (normalize (r-p))‖
theorem displacementAngle_nonneg (p q r : Space n) : 0 ≤ displacementAngle p q r :=
  norm_nonneg _
theorem displacement_pairGram (p q r : Space n) (hq : q ≠ p) (hr : r ≠ p) :
    pairGram (q-p) (r-p) = (‖q-p‖*‖r-p‖*displacementAngle p q r)^2 := by
  have hq0 : q-p ≠ 0 := sub_ne_zero.mpr hq
  have hr0 : r-p ≠ 0 := sub_ne_zero.mpr hr
  have hnq := norm_normalize hq0
  have hnr := norm_normalize hr0
  have hh := norm_perpendicularPart_sq hnq (normalize (r-p))
  rw [hnr] at hh
  have hg : pairGram (normalize (q-p)) (normalize (r-p)) =
      (displacementAngle p q r)^2 := by
    simp only [pairGram,hnq,hnr,one_pow,one_mul]
    simpa only [one_pow,displacementAngle] using hh.symm
  rw [NormedSpace.normalize,NormedSpace.normalize,pairGram_smul] at hg
  have hqn : ‖q-p‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
  have hrn : ‖r-p‖ ≠ 0 := norm_ne_zero_iff.mpr hr0
  field_simp at hg
  nlinarith [sq_nonneg (displacementAngle p q r)]
theorem gnomonic_triple_sqrt_lower {p q r : Space n}
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hr : ‖r‖ ≤ 1)
    (hpq : q ≠ p) (hpr : r ≠ p) :
    ‖q-p‖*‖r-p‖*displacementAngle p q r/8 ≤
      Real.sqrt (tripleGram (gnomonicChart p : Space (n+1))
        (gnomonicChart q : Space (n+1)) (gnomonicChart r : Space (n+1))) := by
  have hh := gnomonic_tripleGram_lower hp hq hr
  change (1/64:ℝ)*pairGram (q-p) (r-p) ≤ _ at hh
  rw [displacement_pairGram p q r hpq hpr] at hh
  have hs := Real.sq_sqrt (tripleGram_nonnegative
    (gnomonicChart p : Space (n+1)) (gnomonicChart q : Space (n+1))
    (gnomonicChart r : Space (n+1)))
  nlinarith [Real.sqrt_nonneg (tripleGram (gnomonicChart p : Space (n+1))
    (gnomonicChart q : Space (n+1)) (gnomonicChart r : Space (n+1))),
    mul_nonneg (mul_nonneg (norm_nonneg (q-p)) (norm_nonneg (r-p)))
      (displacementAngle_nonneg p q r)]
theorem displacementAngle_lt_of_tripleGram {p q r : Space n}
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hr : ‖r‖ ≤ 1)
    {b W : ℝ} (hb : 0 < b) (hpq : b ≤ ‖q-p‖) (hpr : b ≤ ‖r-p‖)
    (hsmall : Real.sqrt (tripleGram (gnomonicChart p : Space (n+1))
      (gnomonicChart q : Space (n+1)) (gnomonicChart r : Space (n+1))) < W) :
    displacementAngle p q r < 8*W/b^2 := by
  have hqne : q ≠ p := by
    intro he
    rw [he,sub_self,norm_zero] at hpq
    linarith
  have hrne : r ≠ p := by
    intro he
    rw [he,sub_self,norm_zero] at hpr
    linarith
  have hh := (gnomonic_triple_sqrt_lower hp hq hr hqne hrne).trans_lt hsmall
  have hm : b^2*displacementAngle p q r ≤ ‖q-p‖*‖r-p‖*displacementAngle p q r := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hpq hpr hb.le (norm_nonneg _))
      (displacementAngle_nonneg p q r)
  apply (lt_div_iff₀ (sq_pos_of_pos hb)).mpr
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianMultiband
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d j : ℕ}
public noncomputable def bandCoordinateMap (w : Fin j → Space d) (V : Submodule ℝ (Space d))
    (b : V ≃ₗᵢ[ℝ] Space j) : Space j →L[ℝ] Space j :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => (innerSL ℝ (w i)).comp
      (V.subtypeL.comp b.symm.toContinuousLinearEquiv.toContinuousLinearMap)))
@[simp] theorem bandCoordinateMap_apply (w : Fin j → Space d) (V : Submodule ℝ (Space d))
    (b : V ≃ₗᵢ[ℝ] Space j) (x : Space j) (i : Fin j) :
    bandCoordinateMap w V b x i = inner ℝ (w i) (b.symm x : Space d) := rfl
theorem bandCoordinateMap_det_ne_zero (w : Fin j → Space d) (V : Submodule ℝ (Space d))
    (hspan : Submodule.span ℝ (range w) = V) (b : V ≃ₗᵢ[ℝ] Space j) :
    LinearMap.det (bandCoordinateMap w V b : Space j →ₗ[ℝ] Space j) ≠ 0 := by
  rw [ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not]
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hi (i : Fin j) : inner ℝ (w i) (b.symm x : Space d) = 0 := by
    have hh := congrArg (fun z : Space j => z i) hx
    simpa using hh
  have hall (u : Space d) (hu : u ∈ Submodule.span ℝ (range w)) :
      inner ℝ u (b.symm x : Space d) = 0 := by
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨i,rfl⟩ := hu; exact hi i
    | zero => simp
    | add u v hu hv ihu ihv => simp [inner_add_left,ihu,ihv]
    | smul a u hu ihu => simp [inner_smul_left,ihu]
  have hy : (b.symm x : Space d) = 0 := inner_self_eq_zero.mp
    (hall _ (by rw [hspan]; exact (b.symm x).property))
  have hz : b.symm x = 0 := Subtype.ext hy
  exact b.symm.injective (by simpa using hz)
theorem gaussian_projected_coordinates (V : Submodule ℝ (Space d))
    (b : V ≃ₗᵢ[ℝ] Space j) :
    (stdGaussian (Space d)).map (fun x => b (V.orthogonalProjectionOnto x)) =
      stdGaussian (Space j) := by
  change (stdGaussian (Space d)).map (b ∘ V.orthogonalProjectionOnto) = _
  rw [← Measure.map_map b.continuous.measurable V.orthogonalProjectionOnto.continuous.measurable,
    gaussian_orthogonal_projection,stdGaussian_map]
theorem gaussian_multi_vector_band (w : Fin j → Space d) (V : Submodule ℝ (Space d))
    (hw : ∀ i, w i ∈ V) (b : V ≃ₗᵢ[ℝ] Space j)
    (hdet : LinearMap.det (bandCoordinateMap w V b : Space j →ₗ[ℝ] Space j) ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) :
    stdGaussian (Space d) {x | ∀ i, |inner ℝ (w i) x| ≤ r} ≤
      ENNReal.ofReal (gaussianVolumeNormalization j*
        |(LinearMap.det (bandCoordinateMap w V b : Space j →ₗ[ℝ] Space j))⁻¹| * (2*r)^j) := by
  let F : Space d → Space j := fun x => b (V.orthogonalProjectionOnto x)
  have he : {x : Space d | ∀ i, |inner ℝ (w i) x| ≤ r} =
      F ⁻¹' {y : Space j | ∀ i, |bandCoordinateMap w V b y i| ≤ r} := by
    ext x
    simp only [mem_preimage,mem_ofPred_eq,F,bandCoordinateMap_apply,b.symm_apply_apply]
    have hi (i : Fin j) : inner ℝ (w i) (V.orthogonalProjectionOnto x : Space d) =
        inner ℝ (w i) x :=
      V.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨w i,hw i⟩ x
    simp only [hi]
  rw [he,← Measure.map_apply (by dsimp [F]; fun_prop) (by
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (by fun_prop) measurable_const),gaussian_projected_coordinates]
  exact gaussian_linear_bands _ hdet hr
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianGram
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d j : ℕ}
theorem bandCoordinateMap_adjoint_basis (w : Fin j → Space d) (V : Submodule ℝ (Space d))
    (hw : ∀ i, w i ∈ V) (b : V ≃ₗᵢ[ℝ] Space j) (i : Fin j) :
    (bandCoordinateMap w V b).adjoint (EuclideanSpace.basisFun (Fin j) ℝ i) = b ⟨w i,hw i⟩ := by
  apply ext_inner_right ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left,EuclideanSpace.basisFun_inner,
    bandCoordinateMap_apply]
  have hi := b.inner_map_map ⟨w i,hw i⟩ (b.symm x)
  simpa only [b.apply_symm_apply,Submodule.coe_inner] using hi.symm
theorem bandCoordinateMap_det_sq (w : Fin j → Space d) (V : Submodule ℝ (Space d))
    (hw : ∀ i, w i ∈ V) (b : V ≃ₗᵢ[ℝ] Space j) :
    (LinearMap.det (bandCoordinateMap w V b : Space j →ₗ[ℝ] Space j))^2 =
      (Matrix.gram ℝ w).det := by
  let L := bandCoordinateMap w V b
  have hh := L.adjoint.toLinearMap.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin j) ℝ)
  change (L.adjoint.toLinearMap.normDet : ℝ)^2 =
    (Matrix.gram ℝ (fun i => L.adjoint (EuclideanSpace.basisFun (Fin j) ℝ i))).det at hh
  have he : Matrix.gram ℝ (fun i => L.adjoint (EuclideanSpace.basisFun (Fin j) ℝ i)) =
      Matrix.gram ℝ w := by
    ext i k
    simp only [Matrix.gram_apply,L,bandCoordinateMap_adjoint_basis w V hw b,
      b.inner_map_map]
    rfl
  rw [he,LinearMap.normDet_eq_norm_det] at hh
  have hd : LinearMap.det L.adjoint.toLinearMap = LinearMap.det L.toLinearMap := by
    rw [← ContinuousLinearMap.adjoint_toLinearMap,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin j) ℝ).toBasis,
      LinearMap.toMatrix_adjoint,Matrix.det_conjTranspose]
    simp only [star_trivial,LinearMap.det_toMatrix]
  rw [hd] at hh
  simpa only [Real.norm_eq_abs,sq_abs] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianTripleBand
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_three_vector_band (v : Fin 3 → Space d)
    (hv : 0 < (Matrix.gram ℝ v).det) {r : ℝ} (hr : 0 ≤ r) :
    stdGaussian (Space d) {x | ∀ j, |inner ℝ (v j) x| ≤ r} ≤
      ENNReal.ofReal (gaussianVolumeNormalization 3*(Real.sqrt (Matrix.gram ℝ v).det)⁻¹*(2*r)^3) := by
  let V := Submodule.span ℝ (range v)
  have hlin : LinearIndependent ℝ v := Matrix.linearIndependent_of_det_gram_ne_zero (ne_of_gt hv)
  have hdim : Module.finrank ℝ V = 3 := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hlin
  let e := sliceCoordinates V hdim
  have hw (j : Fin 3) : v j ∈ V := Submodule.subset_span (mem_range_self j)
  have hd := bandCoordinateMap_det_ne_zero v V rfl e
  have hs : Real.sqrt (Matrix.gram ℝ v).det =
      |LinearMap.det (bandCoordinateMap v V e : Space 3 →ₗ[ℝ] Space 3)| := by
    rw [← bandCoordinateMap_det_sq v V hw e,Real.sqrt_sq_eq_abs]
  have hh := gaussian_multi_vector_band v V hw e hd hr
  simpa only [abs_inv,hs] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianTripleNormalization
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_cubed_band_normalization {r C : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal (r^(-(h:ℝ))))^3*ENNReal.ofReal ((C*r^3)^h) =
      ENNReal.ofReal (C^h) := by
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity),
    Real.rpow_neg hr.le,Real.rpow_natCast,mul_pow]
  congr 1
  have he : (r^3)^h = (r^h)^3 := by
    simp only [← pow_mul]
    congr 1
    omega
  rw [he]
  field_simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianTruncatedTriple
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {d h : ℕ}
public noncomputable def gaussianTripleBandConstant : ℝ :=
  2*gaussianBandConstant^2+8*gaussianVolumeNormalization 3
theorem gaussianTripleBandConstant_pos : 0 < gaussianTripleBandConstant := by
  have hv : 0 < gaussianVolumeNormalization 3 := by
    unfold gaussianVolumeNormalization
    positivity
  unfold gaussianTripleBandConstant
  positivity
theorem gaussian_three_vector_truncated (v : Fin 3 → Space d)
    (hu : ‖v 0‖ = 1) (hv : ‖v 1‖ = 1)
    {r a α : ℝ} (hr : 0 < r) (ha : 0 < a) (ha1 : a ≤ 1)
    (hsep : a ≤ ‖perpendicularPart (v 0) (v 1)‖)
    (hgram : a^2*α ≤ Real.sqrt (Matrix.gram ℝ v).det) :
    stdGaussian (Space d) {x | ∀ j, |inner ℝ (v j) x| ≤ r} ≤
      ENNReal.ofReal (gaussianTripleBandConstant*r^3/(a^2*max α r)) := by
  have hC0 := gaussianTripleBandConstant_pos
  have hC₂ : 2*gaussianBandConstant^2 ≤ gaussianTripleBandConstant := by
    have hp : 0 ≤ gaussianVolumeNormalization 3 := by
      unfold gaussianVolumeNormalization
      positivity
    unfold gaussianTripleBandConstant
    linarith
  have hC₃ : 8*gaussianVolumeNormalization 3 ≤ gaussianTripleBandConstant := by
    unfold gaussianTripleBandConstant
    nlinarith [sq_nonneg gaussianBandConstant]
  by_cases hα : α ≤ r
  · rw [max_eq_right hα]
    have hne : perpendicularPart (v 0) (v 1) ≠ 0 :=
      norm_pos_iff.mp (ha.trans_le hsep)
    have hsub : {x : Space d | ∀ j, |inner ℝ (v j) x| ≤ r} ⊆
        {x : Space d | |inner ℝ (v 0) x| ≤ r ∧ |inner ℝ (v 1) x| ≤ r} := by
      intro x hx
      exact ⟨hx 0,hx 1⟩
    apply ((measure_mono hsub).trans (gaussian_two_band_nondegenerate hu hv hr.le hne)).trans
    apply ENNReal.ofReal_le_ofReal
    have hden : a^2 ≤ ‖perpendicularPart (v 0) (v 1)‖ := by
      have : a^2 ≤ a := by nlinarith
      exact this.trans hsep
    calc
      _ ≤ gaussianTripleBandConstant*r^2/‖perpendicularPart (v 0) (v 1)‖ := by
        gcongr
      _ ≤ gaussianTripleBandConstant*r^2/a^2 := by gcongr
      _ = _ := by field_simp
  · have hαr : r < α := lt_of_not_ge hα
    have hα0 : 0 < α := hr.trans hαr
    have hg : 0 < (Matrix.gram ℝ v).det := by
      have : 0 < Real.sqrt (Matrix.gram ℝ v).det :=
        (mul_pos (sq_pos_of_pos ha) hα0).trans_le hgram
      exact Real.sqrt_pos.mp this
    rw [max_eq_left hαr.le]
    apply (gaussian_three_vector_band v hg hr.le).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = 8*gaussianVolumeNormalization 3*r^3/Real.sqrt (Matrix.gram ℝ v).det := by
        rw [div_eq_mul_inv]
        ring
      _ ≤ gaussianTripleBandConstant*r^3/(a^2*α) := by
        gcongr
theorem gaussianRows_three_vector_truncated (v : Fin 3 → Space d)
    (hu : ‖v 0‖ = 1) (hv : ‖v 1‖ = 1)
    {r a α : ℝ} (hr : 0 < r) (ha : 0 < a) (ha1 : a ≤ 1)
    (hsep : a ≤ ‖perpendicularPart (v 0) (v 1)‖)
    (hgram : a^2*α ≤ Real.sqrt (Matrix.gram ℝ v).det) :
    gaussianRows d h {A | ∀ i, ∀ j, |inner ℝ (v j) (A i)| ≤ r} ≤
      ENNReal.ofReal ((gaussianTripleBandConstant*r^3/(a^2*max α r))^h) := by
  have hC0 := gaussianTripleBandConstant_pos
  have he : {A : Fin h → Space d | ∀ i, ∀ j, |inner ℝ (v j) (A i)| ≤ r} =
      Set.pi univ (fun _ => {x : Space d | ∀ j, |inner ℝ (v j) x| ≤ r}) := by
    ext A
    simp
  rw [gaussianRows,he,Measure.pi_pi]
  calc
    _ ≤ ∏ _ : Fin h, ENNReal.ofReal
        (gaussianTripleBandConstant*r^3/(a^2*max α r)) :=
      Finset.prod_le_prod' (fun _ _ => gaussian_three_vector_truncated v hu hv hr ha ha1 hsep hgram)
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← ENNReal.ofReal_pow]
      positivity
theorem gaussianRows_three_vector_truncated_normalized (v : Fin 3 → Space d)
    (hu : ‖v 0‖ = 1) (hv : ‖v 1‖ = 1)
    {r a α : ℝ} (hr : 0 < r) (ha : 0 < a) (ha1 : a ≤ 1)
    (hsep : a ≤ ‖perpendicularPart (v 0) (v 1)‖)
    (hgram : a^2*α ≤ Real.sqrt (Matrix.gram ℝ v).det) :
    (ENNReal.ofReal (r^(-(h:ℝ))))^3 *
      gaussianRows d h {A | ∀ i, ∀ j, |inner ℝ (v j) (A i)| ≤ r} ≤
      ENNReal.ofReal ((gaussianTripleBandConstant/(a^2*max α r))^h) := by
  apply (mul_le_mul' le_rfl (gaussianRows_three_vector_truncated v hu hv hr ha ha1 hsep hgram)).trans_eq
  have he : gaussianTripleBandConstant*r^3/(a^2*max α r) =
      (gaussianTripleBandConstant/(a^2*max α r))*r^3 := by ring
  rw [he,gaussian_cubed_band_normalization hr]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GnomonicTripleKernel
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ}
theorem gnomonic_triple_kernel (p q s : Space n)
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    {b r : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hr : 0 < r)
    (hpq : b ≤ ‖q-p‖) (hps : b ≤ ‖s-p‖) :
    (ENNReal.ofReal (r^(-(h:ℝ))))^3 *
      gaussianRows (n+1) h {A | ∀ i,
        |inner ℝ (gnomonicChart p : Space (n+1)) (A i)| ≤ r ∧
        |inner ℝ (gnomonicChart q : Space (n+1)) (A i)| ≤ r ∧
        |inner ℝ (gnomonicChart s : Space (n+1)) (A i)| ≤ r} ≤
      ENNReal.ofReal ((gaussianTripleBandConstant/
        ((b/4)^2*max (displacementAngle p q s) r))^h) := by
  let v : Fin 3 → Space (n+1) :=
    ![(gnomonicChart p : Space (n+1)),(gnomonicChart q : Space (n+1)),
      (gnomonicChart s : Space (n+1))]
  have hsep : b/4 ≤ ‖perpendicularPart (v 0) (v 1)‖ := by
    have hh := gnomonic_pair_separation hp hq
    dsimp [v]
    linarith
  have hqne : q ≠ p := by
    intro he
    rw [he,sub_self,norm_zero] at hpq
    linarith
  have hsne : s ≠ p := by
    intro he
    rw [he,sub_self,norm_zero] at hps
    linarith
  have hgram : (b/4)^2*displacementAngle p q s ≤ Real.sqrt (Matrix.gram ℝ v).det := by
    have hh := gnomonic_triple_sqrt_lower hp hq hs hqne hsne
    have hmul : b^2*displacementAngle p q s ≤
        ‖q-p‖*‖s-p‖*displacementAngle p q s := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hpq hps hb.le (norm_nonneg _)) (displacementAngle_nonneg p q s)
    change _ ≤ Real.sqrt (tripleGram (gnomonicChart p : Space (n+1))
      (gnomonicChart q : Space (n+1)) (gnomonicChart s : Space (n+1)))
    nlinarith [displacementAngle_nonneg p q s]
  have hh := gaussianRows_three_vector_truncated_normalized (h := h) v
    (sphere_norm (gnomonicChart p)) (sphere_norm (gnomonicChart q))
    hr (by positivity : 0 < b/4) (by linarith : b/4 ≤ 1) hsep hgram
  simpa only [v,Fin.forall_fin_succ,Fin.forall_fin_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.head_cons,Matrix.tail_cons,and_true] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialAngleCaps
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open scoped ENNReal
variable {n : ℕ}
theorem displacementAngle_measurable (p q : Space n) :
    Measurable (displacementAngle p q) := by
  unfold displacementAngle perpendicularPart NormedSpace.normalize
  fun_prop
theorem displacementAngle_two_caps (p q z : Space n) (hq : q ≠ p) (hz : z ≠ p)
    {r : ℝ} (hr : 0 < r) (ha : displacementAngle p q z ≤ r) :
    dist (normalize (z-p)) (normalize (q-p)) < 3*r ∨
      dist (normalize (z-p)) (-normalize (q-p)) < 3*r := by
  let u := normalize (q-p)
  let v := normalize (z-p)
  have hu : ‖u‖ = 1 := norm_normalize (sub_ne_zero.mpr hq)
  have hv : ‖v‖ = 1 := norm_normalize (sub_ne_zero.mpr hz)
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  rcases perpendicular_direction_two_caps hu hv0 ha with hl | hr'
  · left
    have hh : ‖u-v‖ ≤ 2*r := by
      simpa only [hv,inv_one,one_smul,div_one] using hl
    change ‖v-u‖ < 3*r
    rw [norm_sub_rev]
    linarith
  · right
    have hh : ‖u+v‖ ≤ 2*r := by
      simpa only [hv,inv_one,neg_smul,one_smul,div_one,sub_neg_eq_add] using hr'
    change ‖v-(-u)‖ < 3*r
    rw [sub_neg_eq_add,add_comm]
    linarith
theorem radial_angle_sublevel (μ : Measure (Space n)) (G : Set (Space n × Space n))
    (p q : Space n) (hq : q ≠ p) (hdiag : ∀ z, (p,z) ∈ G → z ≠ p)
    {r K ℓ : ℝ} (hr : 0 < r)
    (hcap : ∀ u : Space n, ‖u‖ = 1 →
      μ {z | (p,z) ∈ G ∧ dist (normalize (z-p)) u < 3*r} ≤
        ENNReal.ofReal (K*(3*r)^ℓ)) :
    μ {z | (p,z) ∈ G ∧ displacementAngle p q z ≤ r} ≤
      2*ENNReal.ofReal (K*(3*r)^ℓ) := by
  let u := normalize (q-p)
  have hu : ‖u‖ = 1 := norm_normalize (sub_ne_zero.mpr hq)
  have hsub : {z | (p,z) ∈ G ∧ displacementAngle p q z ≤ r} ⊆
      {z | (p,z) ∈ G ∧ dist (normalize (z-p)) u < 3*r} ∪
      {z | (p,z) ∈ G ∧ dist (normalize (z-p)) (-u) < 3*r} := by
    rintro z ⟨hz,ha⟩
    rcases displacementAngle_two_caps p q z hq (hdiag z hz) hr ha with h | h
    · exact Or.inl ⟨hz,h⟩
    · exact Or.inr ⟨hz,h⟩
  have hh := (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (hcap u hu) (hcap (-u) (by simpa only [norm_neg] using hu))))
  exact hh.trans_eq (by ring)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ScalarPotential
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]
theorem regularized_scalar_potential (μ : Measure X) (a : X → ℝ)
    (ha : Measurable a) (ha0 : ∀ x, 0 ≤ a x)
    {K s q : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hsq : s < q) (g k : ℕ)
    (hsmall : ∀ j : ℕ, j ≤ g+k →
      μ {x | a x < 1/(2:ℝ)^j} ≤ ENNReal.ofReal (K*(1/(2:ℝ)^j)^q)) :
    (∫⁻ x in {x | a x < 1/(2:ℝ)^g},
      ENNReal.ofReal ((1/(a x+1/(2:ℝ)^(g+k)))^s) ∂μ) ≤
      ENNReal.ofReal (K*(((2:ℝ)^g)^(s-q))*(1+(2:ℝ)^s/(1-(2:ℝ)^(s-q)))) := by
  have hpre (j : ℕ) : a ⁻¹' ball (0:ℝ) (1/(2:ℝ)^j) = {x | a x < 1/(2:ℝ)^j} := by
    ext x
    simp only [mem_preimage,mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (ha0 x),mem_ofPred_eq]
  have hball (j : ℕ) (hj : j ≤ g+k) :
      (Measure.map a μ) (ball (0:ℝ) (1/(2:ℝ)^j)) ≤
        ENNReal.ofReal (K*(1/(2:ℝ)^j)^q) := by
    rw [Measure.map_apply ha measurableSet_ball,hpre]
    exact hsmall j hj
  have hh := regularized_potential_frostman (Measure.map a μ) (0:ℝ) hK hs hsq g k hball
  have hf : Measurable (fun z : ℝ =>
      ENNReal.ofReal ((1/(dist 0 z+1/(2:ℝ)^(g+k)))^s)) := by fun_prop
  have he : (∫⁻ z in ball (0:ℝ) (1/(2:ℝ)^g),
      ENNReal.ofReal ((1/(dist 0 z+1/(2:ℝ)^(g+k)))^s) ∂Measure.map a μ) =
      ∫⁻ x in {x | a x < 1/(2:ℝ)^g},
        ENNReal.ofReal ((1/(a x+1/(2:ℝ)^(g+k)))^s) ∂μ := by
    rw [← lintegral_indicator measurableSet_ball,lintegral_map
      (hf.indicator measurableSet_ball) ha,
      ← lintegral_indicator (measurableSet_lt ha measurable_const)]
    apply lintegral_congr
    intro x
    by_cases hx : a x < 1/(2:ℝ)^g
    · have hz : a x ∈ ball (0:ℝ) (1/(2:ℝ)^g) := by
        change x ∈ a ⁻¹' ball (0:ℝ) (1/(2:ℝ)^g)
        rw [hpre]
        exact hx
      rw [indicator_of_mem hz,indicator_of_mem (show x ∈ {x | a x < 1/(2:ℝ)^g} from hx)]
      simp only [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (ha0 x)]
    · have hz : a x ∉ ball (0:ℝ) (1/(2:ℝ)^g) := by
        change x ∉ a ⁻¹' ball (0:ℝ) (1/(2:ℝ)^g)
        rw [hpre]
        exact hx
      rw [indicator_of_notMem hz,indicator_of_notMem (show x ∉ {x | a x < 1/(2:ℝ)^g} from hx)]
  rw [he] at hh
  exact hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.TruncatedScalarPotential
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]
theorem inverse_max_le_two_inverse_add {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    1/max x r ≤ 2/(x+r) := by
  apply (div_le_div_iff₀ (hr.trans_le (le_max_right x r)) (by positivity)).mpr
  have h₁ := le_max_left x r
  have h₂ := le_max_right x r
  linarith
theorem truncated_scalar_potential (μ : Measure X) (a : X → ℝ)
    (ha : Measurable a) (ha0 : ∀ x, 0 ≤ a x)
    {K s q : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hsq : s < q) (g k : ℕ)
    (hsmall : ∀ j : ℕ, j ≤ g+k →
      μ {x | a x < 1/(2:ℝ)^j} ≤ ENNReal.ofReal (K*(1/(2:ℝ)^j)^q)) :
    (∫⁻ x in {x | a x < 1/(2:ℝ)^g},
      ENNReal.ofReal ((1/max (a x) (1/(2:ℝ)^(g+k)))^s) ∂μ) ≤
      ENNReal.ofReal ((2:ℝ)^s*(K*(((2:ℝ)^g)^(s-q))*(1+(2:ℝ)^s/(1-(2:ℝ)^(s-q))))) := by
  have hp (x : X) : (1/max (a x) (1/(2:ℝ)^(g+k)))^s ≤
      (2:ℝ)^s*(1/(a x+1/(2:ℝ)^(g+k)))^s := by
    have hax := ha0 x
    calc
      _ ≤ (2/(a x+1/(2:ℝ)^(g+k)))^s := Real.rpow_le_rpow (by positivity)
        (inverse_max_le_two_inverse_add (ha0 x) (by positivity)) hs
      _ = _ := by
        rw [show 2/(a x+1/(2:ℝ)^(g+k)) = 2*(1/(a x+1/(2:ℝ)^(g+k))) by ring,
          Real.mul_rpow (by norm_num) (by positivity)]
  calc
    _ ≤ ∫⁻ x in {x | a x < 1/(2:ℝ)^g},
        ENNReal.ofReal ((2:ℝ)^s)*ENNReal.ofReal ((1/(a x+1/(2:ℝ)^(g+k)))^s) ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hp x)
    _ = ENNReal.ofReal ((2:ℝ)^s)*(∫⁻ x in {x | a x < 1/(2:ℝ)^g},
        ENNReal.ofReal ((1/(a x+1/(2:ℝ)^(g+k)))^s) ∂μ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((2:ℝ)^s)*ENNReal.ofReal
        (K*(((2:ℝ)^g)^(s-q))*(1+(2:ℝ)^s/(1-(2:ℝ)^(s-q)))) :=
      mul_le_mul' le_rfl (regularized_scalar_potential μ a ha ha0 hK hs hsq g k hsmall)
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialAnglePotential
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n : ℕ}
theorem radial_angle_potential (μ : Measure (Space n)) (G : Set (Space n × Space n))
    (p q : Space n) (hq : q ≠ p) (hdiag : ∀ z, (p,z) ∈ G → z ≠ p)
    {K s ℓ : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hsℓ : s < ℓ) (g k : ℕ)
    (hcap : ∀ j : ℕ, j ≤ g+k → ∀ u : Space n, ‖u‖ = 1 →
      μ {z | (p,z) ∈ G ∧ dist (NormedSpace.normalize (z-p)) u < 3*(1/(2:ℝ)^j)} ≤
        ENNReal.ofReal (K*(3*(1/(2:ℝ)^j))^ℓ)) :
    (∫⁻ z in {z | displacementAngle p q z < 1/(2:ℝ)^g},
      ENNReal.ofReal ((1/max (displacementAngle p q z) (1/(2:ℝ)^(g+k)))^s)
        ∂μ.restrict {z | (p,z) ∈ G}) ≤
      ENNReal.ofReal ((2:ℝ)^s*((2*K*(3:ℝ)^ℓ)*(((2:ℝ)^g)^(s-ℓ))*
        (1+(2:ℝ)^s/(1-(2:ℝ)^(s-ℓ))))) := by
  have hsmall (j : ℕ) (hj : j ≤ g+k) :
      (μ.restrict {z | (p,z) ∈ G}) {z | displacementAngle p q z < 1/(2:ℝ)^j} ≤
        ENNReal.ofReal ((2*K*(3:ℝ)^ℓ)*(1/(2:ℝ)^j)^ℓ) := by
    rw [Measure.restrict_apply (measurableSet_lt (displacementAngle_measurable p q) measurable_const)]
    calc
      _ ≤ μ {z | (p,z) ∈ G ∧ displacementAngle p q z ≤ 1/(2:ℝ)^j} := by
        apply measure_mono
        rintro z ⟨hz,hG⟩
        exact ⟨hG,hz.le⟩
      _ ≤ 2*ENNReal.ofReal (K*(3*(1/(2:ℝ)^j))^ℓ) :=
        radial_angle_sublevel μ G p q hq hdiag (by positivity) (hcap j hj)
      _ = _ := by
        rw [show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,
          ← ENNReal.ofReal_mul (by norm_num),Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        ring
  exact truncated_scalar_potential (μ.restrict {z | (p,z) ∈ G})
    (displacementAngle p q) (displacementAngle_measurable p q)
    (displacementAngle_nonneg p q) (by positivity) hs hsℓ g k hsmall
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.AnchoredTriplePotential
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ}
public noncomputable def gaussianChartTripleWeight (h : ℕ) (r : ℝ) (p q z : Space n) : ℝ≥0∞ :=
  (ENNReal.ofReal (r^(-(h:ℝ))))^3 *
    gaussianRows (n+1) h {A | ∀ i,
      |inner ℝ (gnomonicChart p : Space (n+1)) (A i)| ≤ r ∧
      |inner ℝ (gnomonicChart q : Space (n+1)) (A i)| ≤ r ∧
      |inner ℝ (gnomonicChart z : Space (n+1)) (A i)| ≤ r}
theorem anchored_bad_triple_potential (μ : Measure (Space n))
    (G : Set (Space n × Space n)) (E : Set (Space n)) (hE : MeasurableSet E)
    (p q : Space n) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    {b W K ℓ : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hpq : b ≤ ‖q-p‖)
    (hK : 0 ≤ K) (hℓ : (h:ℝ) < ℓ) (g k : ℕ)
    (hW : 8*W/b^2 ≤ 1/(2:ℝ)^g)
    (hretained : ∀ z ∈ E, (p,z) ∈ G ∧ ‖z‖ ≤ 1 ∧ b ≤ ‖z-p‖ ∧
      Real.sqrt (tripleGram (gnomonicChart p : Space (n+1))
        (gnomonicChart q : Space (n+1)) (gnomonicChart z : Space (n+1))) < W)
    (hdiag : ∀ z, (p,z) ∈ G → z ≠ p)
    (hcap : ∀ j : ℕ, j ≤ g+k → ∀ u : Space n, ‖u‖ = 1 →
      μ {z | (p,z) ∈ G ∧ dist (NormedSpace.normalize (z-p)) u < 3*(1/(2:ℝ)^j)} ≤
        ENNReal.ofReal (K*(3*(1/(2:ℝ)^j))^ℓ)) :
    (∫⁻ z in E, gaussianChartTripleWeight h (1/(2:ℝ)^(g+k)) p q z ∂μ) ≤
      ENNReal.ofReal ((gaussianTripleBandConstant/(b/4)^2)^h) *
      ENNReal.ofReal ((2:ℝ)^(h:ℝ)*((2*K*(3:ℝ)^ℓ)*(((2:ℝ)^g)^((h:ℝ)-ℓ))*
        (1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-ℓ))))) := by
  let r : ℝ := 1/(2:ℝ)^(g+k)
  let F : Space n → ℝ≥0∞ := fun z => ENNReal.ofReal ((1/max (displacementAngle p q z) r)^(h:ℝ))
  let C : ℝ≥0∞ := ENNReal.ofReal ((gaussianTripleBandConstant/(b/4)^2)^h)
  have hr : 0 < r := by dsimp [r]; positivity
  have hqne : q ≠ p := by
    intro he
    rw [he,sub_self,norm_zero] at hpq
    linarith
  have hbound (z : Space n) (hz : z ∈ E) : gaussianChartTripleWeight h r p q z ≤ C*F z := by
    obtain ⟨_,hz1,hpz,_⟩ := hretained z hz
    apply (gnomonic_triple_kernel p q z hp hq hz1 hb hb1 hr hpq hpz).trans_eq
    dsimp [C,F]
    have hCpos : 0 ≤ (gaussianTripleBandConstant/(b/4)^2)^h :=
      pow_nonneg (div_nonneg gaussianTripleBandConstant_pos.le (sq_nonneg _)) h
    rw [← ENNReal.ofReal_mul hCpos,Real.rpow_natCast]
    congr 1
    rw [← mul_pow]
    congr 1
    ring
  have hsub : E ⊆ {z | displacementAngle p q z < 1/(2:ℝ)^g} ∩ {z | (p,z) ∈ G} := by
    intro z hz
    obtain ⟨hG,hz1,hpz,hw⟩ := hretained z hz
    exact ⟨(displacementAngle_lt_of_tripleGram hp hq hz1 hb hpq hpz hw).trans_le hW,hG⟩
  have hm : μ.restrict E ≤ (μ.restrict {z | (p,z) ∈ G}).restrict
      {z | displacementAngle p q z < 1/(2:ℝ)^g} := by
    rw [Measure.restrict_restrict (measurableSet_lt (displacementAngle_measurable p q) measurable_const)]
    exact Measure.restrict_mono hsub le_rfl
  calc
    _ ≤ ∫⁻ z in E, C*F z ∂μ := lintegral_mono_ae (by
      filter_upwards [ae_restrict_mem hE] with z hz
      exact hbound z hz)
    _ = C * ∫⁻ z in E, F z ∂μ := lintegral_const_mul' C _ ENNReal.ofReal_ne_top
    _ ≤ C * ∫⁻ z in {z | displacementAngle p q z < 1/(2:ℝ)^g}, F z
        ∂μ.restrict {z | (p,z) ∈ G} := mul_le_mul' le_rfl (lintegral_mono' hm le_rfl)
    _ ≤ _ := mul_le_mul' le_rfl
      (radial_angle_potential μ G p q hqne hdiag hK (Nat.cast_nonneg _) hℓ g k hcap)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GnomonicSliceLaw
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n h : ℕ}
public noncomputable def gaussianChartSliceMeasure (μ : Measure (Space n))
    (A : Fin h → Space (n+1)) (r : ℝ) : Measure (Space n) :=
  ENNReal.ofReal (r^(-(h:ℝ))) •
    μ.restrict (gnomonicChart ⁻¹' gaussianDirectionBand A r)
theorem gaussianChartSlice_map (μ : Measure (Space n))
    (A : Fin h → Space (n+1)) (r : ℝ) :
    Measure.map gnomonicChart (gaussianChartSliceMeasure μ A r) =
      gaussianDirectionSliceMeasure (Measure.map gnomonicChart μ) A r := by
  unfold gaussianChartSliceMeasure gaussianDirectionSliceMeasure
  rw [_oai_Measure_map_smul _ (gnomonicChart_continuous n).measurable.aemeasurable,
    Measure.restrict_map (gnomonicChart_continuous n).measurable (gaussianDirectionBand_measurable A r)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianChartTripleAverage
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ}
public def chartTripleBand (A : Fin h → Space (n+1)) (r : ℝ) :
    Set (Space n × Space n × Space n) :=
  (gnomonicChart ⁻¹' gaussianDirectionBand A r) ×ˢ
    ((gnomonicChart ⁻¹' gaussianDirectionBand A r) ×ˢ
      (gnomonicChart ⁻¹' gaussianDirectionBand A r))
theorem chartTripleBand_measurable (A : Fin h → Space (n+1)) (r : ℝ) :
    MeasurableSet (chartTripleBand A r) := by
  have hm := (gaussianDirectionBand_measurable A r).preimage (gnomonicChart_continuous n).measurable
  exact hm.prod (hm.prod hm)
theorem gaussian_chart_triple_identity (μ : Measure (Space n)) [SFinite μ]
    (A : Fin h → Space (n+1)) (r : ℝ) (E : Set (Space n × Space n × Space n))
    (hE : MeasurableSet E) :
    ((gaussianChartSliceMeasure μ A r).prod
      ((gaussianChartSliceMeasure μ A r).prod (gaussianChartSliceMeasure μ A r))) E =
      (ENNReal.ofReal (r^(-(h:ℝ))))^3*(μ.prod (μ.prod μ)) (E ∩ chartTripleBand A r) := by
  simp only [gaussianChartSliceMeasure,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.smul_apply,smul_eq_mul,Measure.prod_restrict,Measure.restrict_apply hE,
    chartTripleBand,pow_succ,pow_zero,one_mul,mul_assoc]
theorem gaussian_chart_triple_average (μ : Measure (Space n)) [SFinite μ]
    (r : ℝ) (E : Set (Space n × Space n × Space n)) (hE : MeasurableSet E) :
    (∫⁻ A : Fin h → Space (n+1), ((gaussianChartSliceMeasure μ A r).prod
      ((gaussianChartSliceMeasure μ A r).prod (gaussianChartSliceMeasure μ A r))) E
        ∂gaussianRows (n+1) h) =
      ∫⁻ w in E, gaussianChartTripleWeight h r w.1 w.2.1 w.2.2 ∂μ.prod (μ.prod μ) := by
  simp_rw [gaussian_chart_triple_identity μ _ r E hE]
  have hc : (ENNReal.ofReal (r^(-(h:ℝ))))^3 ≠ ∞ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ hc]
  symm
  unfold gaussianChartTripleWeight
  rw [lintegral_const_mul' _ _ hc]
  congr 1
  let S : Set ((Fin h → Space (n+1)) × (Space n × Space n × Space n)) :=
    {p | ∀ i, |inner ℝ (gnomonicChart p.2.1 : Space (n+1)) (p.1 i)| ≤ r ∧
      |inner ℝ (gnomonicChart p.2.2.1 : Space (n+1)) (p.1 i)| ≤ r ∧
      |inner ℝ (gnomonicChart p.2.2.2 : Space (n+1)) (p.1 i)| ≤ r}
  have hS : MeasurableSet S := by
    simp only [S,ofPred_forall,ofPred_and]
    apply MeasurableSet.iInter
    intro i
    have h₁ : Measurable (fun p : (Fin h → Space (n+1)) × (Space n × Space n × Space n) =>
        (gnomonicChart p.2.1 : Space (n+1))) :=
      measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp (by fun_prop))
    have h₂ : Measurable (fun p : (Fin h → Space (n+1)) × (Space n × Space n × Space n) =>
        (gnomonicChart p.2.2.1 : Space (n+1))) :=
      measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp (by fun_prop))
    have h₃ : Measurable (fun p : (Fin h → Space (n+1)) × (Space n × Space n × Space n) =>
        (gnomonicChart p.2.2.2 : Space (n+1))) :=
      measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp (by fun_prop))
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      ((measurableSet_le (by fun_prop) measurable_const).inter
        (measurableSet_le (by fun_prop) measurable_const))
  have hs (A : Fin h → Space (n+1)) : Prod.mk A ⁻¹' S = chartTripleBand A r := by
    ext w
    simp only [S,chartTripleBand,gaussianDirectionBand,mem_preimage,mem_ofPred_eq,mem_prod,forall_and]
  calc
    _ = ((gaussianRows (n+1) h).prod ((μ.prod (μ.prod μ)).restrict E)) S :=
      (Measure.prod_apply_symm hS).symm
    _ = ∫⁻ A : Fin h → Space (n+1), ((μ.prod (μ.prod μ)).restrict E) (Prod.mk A ⁻¹' S)
        ∂gaussianRows (n+1) h := Measure.prod_apply hS
    _ = _ := by
      apply lintegral_congr
      intro A
      rw [hs,Measure.restrict_apply (chartTripleBand_measurable A r),inter_comm]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianChartTripleKernelMeasurable
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ}
theorem gaussianChartTripleWeight_measurable (r : ℝ) :
    Measurable (fun w : Space n × Space n × Space n => gaussianChartTripleWeight h r w.1 w.2.1 w.2.2) := by
  let S : Set ((Space n × Space n × Space n) × (Fin h → Space (n+1))) :=
    {p | ∀ i, |inner ℝ (gnomonicChart p.1.1 : Space (n+1)) (p.2 i)| ≤ r ∧
      |inner ℝ (gnomonicChart p.1.2.1 : Space (n+1)) (p.2 i)| ≤ r ∧
      |inner ℝ (gnomonicChart p.1.2.2 : Space (n+1)) (p.2 i)| ≤ r}
  have hS : MeasurableSet S := by
    simp only [S,ofPred_forall,ofPred_and]
    apply MeasurableSet.iInter
    intro i
    have h₁ : Measurable (fun p : (Space n × Space n × Space n) × (Fin h → Space (n+1)) =>
        (gnomonicChart p.1.1 : Space (n+1))) :=
      measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp (by fun_prop))
    have h₂ : Measurable (fun p : (Space n × Space n × Space n) × (Fin h → Space (n+1)) =>
        (gnomonicChart p.1.2.1 : Space (n+1))) :=
      measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp (by fun_prop))
    have h₃ : Measurable (fun p : (Space n × Space n × Space n) × (Fin h → Space (n+1)) =>
        (gnomonicChart p.1.2.2 : Space (n+1))) :=
      measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp (by fun_prop))
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      ((measurableSet_le (by fun_prop) measurable_const).inter
        (measurableSet_le (by fun_prop) measurable_const))
  exact (measurable_measure_prodMk_left (ν := gaussianRows (n+1) h) hS).const_mul _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianBadTripleMass
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ}
theorem gaussian_bad_triple_mass (μ : Measure (Space n)) [SFinite μ]
    (G : Set (Space n × Space n)) (E : Set (Space n × Space n × Space n)) (hE : MeasurableSet E)
    {b W K ℓ : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hK : 0 ≤ K) (hℓ : (h:ℝ) < ℓ)
    (g k : ℕ) (hW : 8*W/b^2 ≤ 1/(2:ℝ)^g)
    (hretained : ∀ w ∈ E, ‖w.1‖ ≤ 1 ∧ ‖w.2.1‖ ≤ 1 ∧ ‖w.2.2‖ ≤ 1 ∧
      b ≤ ‖w.2.1-w.1‖ ∧ b ≤ ‖w.2.2-w.1‖ ∧ (w.1,w.2.2) ∈ G ∧
      Real.sqrt (tripleGram (gnomonicChart w.1 : Space (n+1))
        (gnomonicChart w.2.1 : Space (n+1)) (gnomonicChart w.2.2 : Space (n+1))) < W)
    (hdiag : ∀ p z, (p,z) ∈ G → z ≠ p)
    (hcap : ∀ p, ∀ j : ℕ, j ≤ g+k → ∀ u : Space n, ‖u‖ = 1 →
      μ {z | (p,z) ∈ G ∧ dist (NormedSpace.normalize (z-p)) u < 3*(1/(2:ℝ)^j)} ≤
        ENNReal.ofReal (K*(3*(1/(2:ℝ)^j))^ℓ)) :
    (∫⁻ A : Fin h → Space (n+1),
      ((gaussianChartSliceMeasure μ A (1/(2:ℝ)^(g+k))).prod
        ((gaussianChartSliceMeasure μ A (1/(2:ℝ)^(g+k))).prod
          (gaussianChartSliceMeasure μ A (1/(2:ℝ)^(g+k))))) E ∂gaussianRows (n+1) h) ≤
      ENNReal.ofReal ((gaussianTripleBandConstant/(b/4)^2)^h) *
      ENNReal.ofReal ((2:ℝ)^(h:ℝ)*((2*K*(3:ℝ)^ℓ)*(((2:ℝ)^g)^((h:ℝ)-ℓ))*
        (1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-ℓ))))) * (μ univ)^2 := by
  classical
  let r : ℝ := 1/(2:ℝ)^(g+k)
  let F : Space n × Space n × Space n → ℝ≥0∞ :=
    fun w => gaussianChartTripleWeight h r w.1 w.2.1 w.2.2
  let C : ℝ≥0∞ := ENNReal.ofReal ((gaussianTripleBandConstant/(b/4)^2)^h) *
    ENNReal.ofReal ((2:ℝ)^(h:ℝ)*((2*K*(3:ℝ)^ℓ)*(((2:ℝ)^g)^((h:ℝ)-ℓ))*
      (1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-ℓ)))))
  have hm : Measurable (E.indicator F) := (gaussianChartTripleWeight_measurable r).indicator hE
  have hfiber (p q : Space n) : (∫⁻ z, E.indicator F (p,q,z) ∂μ) ≤ C := by
    let T : Set (Space n) := {z | (p,q,z) ∈ E}
    have hT : MeasurableSet T := hE.preimage (by fun_prop)
    have he : (fun z => E.indicator F (p,q,z)) =
        T.indicator (fun z => gaussianChartTripleWeight h r p q z) := rfl
    rw [he,lintegral_indicator hT]
    by_cases ht : T.Nonempty
    · obtain ⟨z,hz⟩ := ht
      obtain ⟨hp,hq,_,hpq,_,_,_⟩ := hretained (p,q,z) hz
      apply anchored_bad_triple_potential μ G T hT p q hp hq hb hb1 hpq hK hℓ g k hW
      · intro y hy
        obtain ⟨_,_,hy1,_,hpy,hG,hgram⟩ := hretained (p,q,y) hy
        exact ⟨hG,hy1,hpy,hgram⟩
      · exact hdiag p
      · exact hcap p
    · have he : T = ∅ := Set.not_nonempty_iff_eq_empty.mp ht
      simp only [he,Measure.restrict_empty,lintegral_zero_measure,zero_le]
  rw [gaussian_chart_triple_average μ _ E hE,← lintegral_indicator hE,
    lintegral_prod _ hm.aemeasurable]
  calc
    _ ≤ ∫⁻ p : Space n, ∫⁻ _q : Space n, C ∂μ ∂μ := by
      apply lintegral_mono
      intro p
      calc
        _ = ∫⁻ q : Space n, ∫⁻ z : Space n, E.indicator F (p,q,z) ∂μ ∂μ :=
          lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
        _ ≤ _ := lintegral_mono (hfiber p)
    _ = _ := by
      simp only [lintegral_const]
      change C*μ univ*μ univ = C*(μ univ)^2
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.BadTriplePower
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
lemma bad_triple_distance_factor {R b C : ℝ} (hR : 0 < R) (h : ℕ) :
    (C/(R^(-b)/4)^2)^h = (16*C)^h*R^(2*(h:ℝ)*b) := by
  have he : C/(R^(-b)/4)^2 = (16*C)*R^(2*b) := by
    rw [div_pow,Real.rpow_neg hR.le]
    have hpow : (R^b)^2 = R^(2*b) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
      congr 1
      ring
    rw [← hpow]
    field_simp
    ring
  rw [he,mul_pow,← Real.rpow_natCast (R^(2*b)) h,← Real.rpow_mul hR.le]
  congr 2
  ring
theorem bad_triple_power_budget (h H : ℕ) (hH : 0 < H) {ell a b e : ℝ}
    (_hb : 0 < b) (hell : (h:ℝ) < ell)
    (hscale : 1/(H:ℝ) < a-2*b)
    (hgap : 0 < (ell-h)/(2*(H:ℝ))-2*(h:ℝ)*b-e) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      8*(2*((2:ℝ)^N)^(-a))/(((2:ℝ)^N)^(-b))^2 ≤ 1/(2:ℝ)^(N/H) ∧
      ENNReal.ofReal ((gaussianTripleBandConstant/((((2:ℝ)^N)^(-b))/4)^2)^h) *
        ENNReal.ofReal ((2:ℝ)^(h:ℝ)*((2*((2:ℝ)^N)^e*(3:ℝ)^ell)*
          (((2:ℝ)^(N/H))^((h:ℝ)-ell))*(1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-ell))))) ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-c)) := by
  let q := (ell-h)/(2*(H:ℝ))-2*(h:ℝ)*b-e
  let D := (16*gaussianTripleBandConstant)^h*(2:ℝ)^(h:ℝ)*
    (2*(3:ℝ)^ell)*(1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-ell)))
  obtain ⟨Ns,hs⟩ := Regularization.fixed_constant_absorbed (sub_pos.mpr hscale) (16:ℝ)
  obtain ⟨Nc,hc⟩ := Regularization.fixed_constant_absorbed (half_pos hgap) D
  refine ⟨q/2,half_pos hgap,2*H+Ns+Nc,?_⟩
  intro N hN
  let R : ℝ := (2:ℝ)^N
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hNh : 2*H ≤ N := by omega
  have hscale' : 16*R^(-(a-2*b)) ≤ R^(-(1/(H:ℝ))) := by
    calc
      _ ≤ R^(a-2*b-1/(H:ℝ))*R^(-(a-2*b)) :=
        mul_le_mul_of_nonneg_right (hs N (by omega)) (by positivity)
      _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring
  constructor
  · have he : 8*(2*R^(-a))/(R^(-b))^2 = 16*R^(-(a-2*b)) := by
      rw [← Real.rpow_natCast (R^(-b)) 2,← Real.rpow_mul hR.le]
      calc
        _ = 16*(R^(-a)*R^(-(-b*(2:ℝ)))) := by
          rw [div_eq_mul_inv,← Real.rpow_neg hR.le]
          ring_nf
        _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring_nf
    rw [he]
    apply hscale'.trans
    have hdiv : ((N/H:ℕ):ℝ) ≤ (N:ℝ)/(H:ℝ) := by
      apply (le_div_iff₀ hHr).mpr
      exact_mod_cast Nat.div_mul_le_self N H
    have hdy : 1/(2:ℝ)^(N/H) = (2:ℝ)^(-((N/H:ℕ):ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
    rw [hdy,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    simpa only [div_eq_mul_inv,mul_neg,one_mul] using neg_le_neg hdiv
  · have hC := gaussianTripleBandConstant_pos
    rw [← ENNReal.ofReal_mul (by positivity),bad_triple_distance_factor hR]
    apply ENNReal.ofReal_le_ofReal
    have hD : 0 ≤ D := by
      dsimp [D]
      have hpow : (2:ℝ)^((h:ℝ)-ell) < 1 := by
        exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hC := gaussianTripleBandConstant_pos
      positivity
    have hd := radial_scale_window_decay hH hNh (j := N/H) le_rfl (sub_pos.mpr hell).le
    have he : ((2:ℝ)^(N/H))^((h:ℝ)-ell) = ((2:ℝ)^(N/H))^(-(ell-h)) := by congr 1; ring
    rw [he]
    calc
      _ = D*R^(2*(h:ℝ)*b+e)*(((2:ℝ)^(N/H))^(-(ell-h))) := by
        dsimp [D]
        rw [Real.rpow_add hR]
        ring
      _ ≤ D*R^(2*(h:ℝ)*b+e)*R^(-((ell-h)/(2*(H:ℝ)))) :=
        mul_le_mul_of_nonneg_left hd (mul_nonneg hD (by positivity))
      _ = D*R^(-q) := by rw [mul_assoc,← Real.rpow_add hR]; congr 1; dsimp [q]; ring_nf
      _ ≤ R^(q/2)*R^(-q) := mul_le_mul_of_nonneg_right (hc N (by omega)) (by positivity)
      _ = R^(-(q/2)) := by rw [← Real.rpow_add hR]; congr 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointBadTriples
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ}
theorem endpoint_bad_triples (H : ℕ) (hH : 0 < H) {ell a b e : ℝ}
    (hb : 0 < b) (hell : (h:ℝ) < ell)
    (hscale : 1/(H:ℝ) < a-2*b)
    (hgap : 0 < (ell-h)/(2*(H:ℝ))-2*(h:ℝ)*b-e) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (μ : Measure (Space n)) [IsProbabilityMeasure μ]
      (G : Set (Space n × Space n))
      (E : Set (Space n × Space n × Space n)), MeasurableSet E →
      (∀ w ∈ E, ‖w.1‖ ≤ 1 ∧ ‖w.2.1‖ ≤ 1 ∧ ‖w.2.2‖ ≤ 1 ∧
        ((2:ℝ)^N)^(-b) ≤ ‖w.2.1-w.1‖ ∧ ((2:ℝ)^N)^(-b) ≤ ‖w.2.2-w.1‖ ∧
        (w.1,w.2.2) ∈ G ∧
        Real.sqrt (tripleGram (gnomonicChart w.1 : Space (n+1))
          (gnomonicChart w.2.1 : Space (n+1)) (gnomonicChart w.2.2 : Space (n+1))) <
            2*((2:ℝ)^N)^(-a)) →
      (∀ p z, (p,z) ∈ G → z ≠ p) →
      (∀ p, ∀ j : ℕ, j ≤ N → ∀ u : Space n, ‖u‖ = 1 →
        μ {z | (p,z) ∈ G ∧ dist (NormedSpace.normalize (z-p)) u < 3*(1/(2:ℝ)^j)} ≤
          ENNReal.ofReal (((2:ℝ)^N)^e*(3*(1/(2:ℝ)^j))^ell)) →
      (∫⁻ A : Fin h → Space (n+1),
        ((gaussianChartSliceMeasure μ A (1/(2:ℝ)^N)).prod
          ((gaussianChartSliceMeasure μ A (1/(2:ℝ)^N)).prod
            (gaussianChartSliceMeasure μ A (1/(2:ℝ)^N)))) E ∂gaussianRows (n+1) h) ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-c)) := by
  obtain ⟨c,hc,N₀,hN₀⟩ := bad_triple_power_budget h H hH hb hell hscale hgap
  refine ⟨c,hc,N₀,?_⟩
  intro N hN μ _ G E hE hretained hdiag hcap
  obtain ⟨hscaleN,hbudget⟩ := hN₀ N hN
  have hpow : 0 < ((2:ℝ)^N)^(-b) := by positivity
  have hpow1 : ((2:ℝ)^N)^(-b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by linarith)
  have heq : N/H+(N-N/H) = N := Nat.add_sub_of_le (Nat.div_le_self N H)
  have hh := gaussian_bad_triple_mass (h := h) (K := ((2:ℝ)^N)^e) μ G E hE hpow hpow1 (by positivity) hell
    (N/H) (N-N/H) hscaleN hretained hdiag (by simpa only [heq] using hcap)
  simp only [heq,measure_univ,one_pow,mul_one] at hh
  exact hh.trans hbudget
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialRemoveDiagonal
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem radial_remove_diagonal (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (G : Set (Space d × Space d)) (hG : MeasurableSet G) {r : ℝ} (hr : 0 ≤ r)
    (C : ℝ≥0∞)
    (hcap : ∀ x w : Space d, μ {z | (x,z) ∈ G ∧ ‖normalize (z-x)-w‖ ≤ r} ≤ C) :
    ∃ H : Set (Space d × Space d), MeasurableSet H ∧ H ⊆ G ∧
      (∀ x : Space d, (x,x) ∉ H) ∧ (μ.prod μ) Hᶜ ≤ (μ.prod μ) Gᶜ+C := by
  let D : Set (Space d × Space d) := {p | p.1 = p.2}
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hbound : (μ.prod μ) (G ∩ D) ≤ C := by
    rw [Measure.prod_apply (hG.inter hD)]
    calc
      _ ≤ ∫⁻ _x, C ∂μ := lintegral_mono (fun x => by
        apply (measure_mono ?_).trans (hcap x 0)
        rintro z ⟨hz,hz'⟩
        have hxz : x = z := hz'
        refine ⟨hz,?_⟩
        rw [← hxz,sub_self,normalize_zero_eq_zero,sub_self,norm_zero]
        exact hr)
      _ = C := by simp
  refine ⟨G \ D,hG.diff hD,sdiff_subset,?_,?_⟩
  · intro x hx
    exact hx.2 rfl
  · have hs : (G \ D)ᶜ ⊆ Gᶜ ∪ (G ∩ D) := by
      intro p hp
      by_cases hg : p ∈ G
      · exact Or.inr ⟨hg,by simpa only [mem_compl_iff,mem_sdiff,hg,true_and,not_not] using hp⟩
      · exact Or.inl hg
    exact (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add le_rfl hbound))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialPairSeparation
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
lemma original_close_pair_mass (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (r : ℝ) (K : ℝ≥0∞) (hball : ∀ x, μ (ball x r) ≤ K) :
    (μ.prod μ) {p : Space d × Space d | dist p.1 p.2 < r} ≤ K := by
  have hS : MeasurableSet {p : Space d × Space d | dist p.1 p.2 < r} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ _x, K ∂μ := lintegral_mono (fun x => by
      simpa only [preimage_ofPred_eq,Metric.ball,dist_comm] using hball x)
    _ = _ := by simp
public noncomputable def separatedRadialPairs (G : Set (Space d × Space d)) (r : ℝ) :
    Set (Space d × Space d) := {p | p ∈ G ∧ r ≤ dist p.1 p.2}
lemma separatedRadialPairs_measurable {G : Set (Space d × Space d)} (hG : MeasurableSet G)
    (r : ℝ) : MeasurableSet (separatedRadialPairs G r) :=
  hG.inter (measurableSet_le measurable_const
    (show Measurable (fun p : Space d × Space d => dist p.1 p.2) from by fun_prop))
lemma separatedRadialPairs_subset (G : Set (Space d × Space d)) (r : ℝ) :
    separatedRadialPairs G r ⊆ G := fun _ hp => hp.1
lemma separatedRadialPairs_cost (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (G : Set (Space d × Space d)) (r : ℝ) (K : ℝ≥0∞)
    (hball : ∀ x, μ (ball x r) ≤ K) :
    (μ.prod μ) (separatedRadialPairs G r)ᶜ ≤ (μ.prod μ) Gᶜ+K := by
  have hs : (separatedRadialPairs G r)ᶜ ⊆ Gᶜ ∪ {p | dist p.1 p.2 < r} := by
    intro p hp
    by_cases hg : p ∈ G
    · right
      by_contra hd
      exact hp ⟨hg,le_of_not_gt hd⟩
    · exact Or.inl hg
  exact (measure_mono hs).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (original_close_pair_mass μ r K hball)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.BadTripleRelation
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {n : ℕ}
public noncomputable def chartTripleVolume (w : Space n × Space n × Space n) : ℝ :=
  Real.sqrt (tripleGram (gnomonicChart w.1 : Space (n+1))
    (gnomonicChart w.2.1 : Space (n+1)) (gnomonicChart w.2.2 : Space (n+1)))
lemma chartTripleVolume_measurable : Measurable (chartTripleVolume (n := n)) := by
  have h₁ : Measurable (fun w : Space n × Space n × Space n =>
      (gnomonicChart w.1 : Space (n+1))) :=
    measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp measurable_fst)
  have h₂ : Measurable (fun w : Space n × Space n × Space n =>
      (gnomonicChart w.2.1 : Space (n+1))) :=
    measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp (by fun_prop))
  have h₃ : Measurable (fun w : Space n × Space n × Space n =>
      (gnomonicChart w.2.2 : Space (n+1))) :=
    measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp (by fun_prop))
  unfold chartTripleVolume tripleGram
  simp only [Matrix.det_fin_three,Matrix.gram_apply,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  fun_prop
public def badChartTriples (G : Set (Space n × Space n)) (W : ℝ) :
    Set (Space n × Space n × Space n) :=
  {w | ‖w.1‖ ≤ 1 ∧ ‖w.2.1‖ ≤ 1 ∧ ‖w.2.2‖ ≤ 1 ∧
    (w.1,w.2.1) ∈ G ∧ (w.1,w.2.2) ∈ G ∧ chartTripleVolume w < W}
lemma badChartTriples_measurable {G : Set (Space n × Space n)} (hG : MeasurableSet G)
    (W : ℝ) : MeasurableSet (badChartTriples G W) := by
  have h₁ := hG.preimage (show Measurable (fun w : Space n × Space n × Space n =>
    (w.1,w.2.1)) from by fun_prop)
  have h₂ := hG.preimage (show Measurable (fun w : Space n × Space n × Space n =>
    (w.1,w.2.2)) from by fun_prop)
  have hn₁ : MeasurableSet {w : Space n × Space n × Space n | ‖w.1‖ ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  have hn₂ : MeasurableSet {w : Space n × Space n × Space n | ‖w.2.1‖ ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  have hn₃ : MeasurableSet {w : Space n × Space n × Space n | ‖w.2.2‖ ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  exact hn₁.inter (hn₂.inter (hn₃.inter
    (h₁.inter (h₂.inter (measurableSet_lt chartTripleVolume_measurable measurable_const)))))
lemma badChartTriples_retained (G : Set (Space n × Space n)) (W b : ℝ)
    (hsep : ∀ p z, (p,z) ∈ G → b ≤ dist p z) :
    ∀ w ∈ badChartTriples G W, ‖w.1‖ ≤ 1 ∧ ‖w.2.1‖ ≤ 1 ∧ ‖w.2.2‖ ≤ 1 ∧
      b ≤ ‖w.2.1-w.1‖ ∧ b ≤ ‖w.2.2-w.1‖ ∧ (w.1,w.2.2) ∈ G ∧
      chartTripleVolume w < W := by
  intro w hw
  obtain ⟨h₁,h₂,h₃,hpq,hpz,hvol⟩ := hw
  refine ⟨h₁,h₂,h₃,?_,?_,hpz,hvol⟩
  · simpa only [dist_eq_norm,norm_sub_rev] using hsep _ _ hpq
  · simpa only [dist_eq_norm,norm_sub_rev] using hsep _ _ hpz
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianChartPairAverage
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ}
public noncomputable def gaussianChartPairWeight (h : ℕ) (r : ℝ) (p q : Space n) : ℝ≥0∞ :=
  (ENNReal.ofReal (r^(-(h:ℝ))))^2 * gaussianRows (n+1) h
    {A | ∀ i, |inner ℝ (gnomonicChart p : Space (n+1)) (A i)| ≤ r ∧
      |inner ℝ (gnomonicChart q : Space (n+1)) (A i)| ≤ r}
theorem gaussian_chart_pair_average (μ : Measure (Space n)) [SFinite μ]
    (r : ℝ) (E : Set (Space n × Space n)) (hE : MeasurableSet E) :
    (∫⁻ A : Fin h → Space (n+1), ((gaussianChartSliceMeasure μ A r).prod
      (gaussianChartSliceMeasure μ A r)) E ∂gaussianRows (n+1) h) =
      ∫⁻ w in E, gaussianChartPairWeight h r w.1 w.2 ∂μ.prod μ := by
  let D : (Fin h → Space (n+1)) → Set (Space n) :=
    fun A => gnomonicChart ⁻¹' gaussianDirectionBand A r
  have hD (A : Fin h → Space (n+1)) : MeasurableSet (D A) :=
    (gaussianDirectionBand_measurable A r).preimage (gnomonicChart_continuous n).measurable
  have he (A : Fin h → Space (n+1)) :
      ((gaussianChartSliceMeasure μ A r).prod (gaussianChartSliceMeasure μ A r)) E =
        (ENNReal.ofReal (r^(-(h:ℝ))))^2*(μ.prod μ) (E ∩ (D A ×ˢ D A)) := by
    simp only [gaussianChartSliceMeasure,Measure.prod_smul_left,Measure.prod_smul_right,
      Measure.smul_apply,smul_eq_mul,Measure.prod_restrict,Measure.restrict_apply hE,D,pow_two,mul_assoc]
  simp_rw [he]
  have hc : (ENNReal.ofReal (r^(-(h:ℝ))))^2 ≠ ∞ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ hc]
  unfold gaussianChartPairWeight
  rw [lintegral_const_mul' _ _ hc]
  congr 1
  let S : Set ((Fin h → Space (n+1)) × (Space n × Space n)) :=
    {p | ∀ i, |inner ℝ (gnomonicChart p.2.1 : Space (n+1)) (p.1 i)| ≤ r ∧
      |inner ℝ (gnomonicChart p.2.2 : Space (n+1)) (p.1 i)| ≤ r}
  have hS : MeasurableSet S := by
    simp only [S,ofPred_forall,ofPred_and]
    apply MeasurableSet.iInter
    intro i
    have h₁ : Measurable (fun p : (Fin h → Space (n+1)) × (Space n × Space n) =>
        (gnomonicChart p.2.1 : Space (n+1))) :=
      measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp (by fun_prop))
    have h₂ : Measurable (fun p : (Fin h → Space (n+1)) × (Space n × Space n) =>
        (gnomonicChart p.2.2 : Space (n+1))) :=
      measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp (by fun_prop))
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hs (A : Fin h → Space (n+1)) : Prod.mk A ⁻¹' S = D A ×ˢ D A := by
    ext w
    simp only [S,D,gaussianDirectionBand,mem_preimage,mem_ofPred_eq,mem_prod,forall_and]
  calc
    _ = ∫⁻ A : Fin h → Space (n+1), ((μ.prod μ).restrict E) (Prod.mk A ⁻¹' S)
        ∂gaussianRows (n+1) h := by
      apply lintegral_congr
      intro A
      rw [hs,Measure.restrict_apply ((hD A).prod (hD A)),inter_comm]
    _ = ((gaussianRows (n+1) h).prod ((μ.prod μ).restrict E)) S := (Measure.prod_apply hS).symm
    _ = _ := Measure.prod_apply_symm hS
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ChartCostMeasurable
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n h : ℕ}
lemma chart_pair_cost_measurable (μ : Measure (Space n)) [SFinite μ]
    (r : ℝ) (E : Set (Space n × Space n)) (hE : MeasurableSet E) :
    Measurable (fun A : Fin h → Space (n+1) =>
      ((gaussianChartSliceMeasure μ A r).prod (gaussianChartSliceMeasure μ A r)) E) := by
  let B : Set ((Fin h → Space (n+1)) × (Space n × Space n)) :=
    {p | p.2 ∈ E ∧ ∀ i, |inner ℝ (gnomonicChart p.2.1 : Space (n+1)) (p.1 i)| ≤ r ∧
      |inner ℝ (gnomonicChart p.2.2 : Space (n+1)) (p.1 i)| ≤ r}
  have hb : MeasurableSet B := by
    have hc : MeasurableSet {p : (Fin h → Space (n+1)) × (Space n × Space n) | ∀ i, |inner ℝ (gnomonicChart p.2.1 : Space (n+1)) (p.1 i)| ≤ r ∧
        |inner ℝ (gnomonicChart p.2.2 : Space (n+1)) (p.1 i)| ≤ r} := by
      simp only [ofPred_forall,ofPred_and]
      apply MeasurableSet.iInter
      intro i
      have h₁ : Measurable (fun p : (Fin h → Space (n+1)) × (Space n × Space n) =>
          (gnomonicChart p.2.1 : Space (n+1))) :=
        measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp (by fun_prop))
      have h₂ : Measurable (fun p : (Fin h → Space (n+1)) × (Space n × Space n) =>
          (gnomonicChart p.2.2 : Space (n+1))) :=
        measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp (by fun_prop))
      exact (measurableSet_le (by fun_prop) measurable_const).inter
        (measurableSet_le (by fun_prop) measurable_const)
    exact (hE.preimage measurable_snd).inter hc
  have hm := (measurable_measure_prodMk_left (ν := μ.prod μ) hb).const_mul
    ((ENNReal.ofReal (r^(-(h:ℝ))))^2)
  convert hm using 1
  ext A
  simp only [gaussianChartSliceMeasure,Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.smul_apply,smul_eq_mul,Measure.prod_restrict,Measure.restrict_apply hE,pow_two,mul_assoc]
  have hs : E ∩ ((gnomonicChart ⁻¹' gaussianDirectionBand A r) ×ˢ
      (gnomonicChart ⁻¹' gaussianDirectionBand A r)) = Prod.mk A ⁻¹' B := by
    ext w
    simp only [B,mem_preimage,mem_ofPred_eq,mem_inter_iff,mem_prod,gaussianDirectionBand,forall_and]
  rw [hs]
theorem chart_triple_cost_measurable (μ : Measure (Space n)) [SFinite μ]
    (r : ℝ) (E : Set (Space n × Space n × Space n)) (hE : MeasurableSet E) :
    Measurable (fun A : Fin h → Space (n+1) =>
      ((gaussianChartSliceMeasure μ A r).prod
        ((gaussianChartSliceMeasure μ A r).prod (gaussianChartSliceMeasure μ A r))) E) := by
  let B : Set ((Fin h → Space (n+1)) × (Space n × Space n × Space n)) :=
    {p | p.2 ∈ E ∧ ∀ i, |inner ℝ (gnomonicChart p.2.1 : Space (n+1)) (p.1 i)| ≤ r ∧
      |inner ℝ (gnomonicChart p.2.2.1 : Space (n+1)) (p.1 i)| ≤ r ∧
      |inner ℝ (gnomonicChart p.2.2.2 : Space (n+1)) (p.1 i)| ≤ r}
  have hb : MeasurableSet B := by
    have hc : MeasurableSet {p : (Fin h → Space (n+1)) × (Space n × Space n × Space n) | ∀ i, |inner ℝ (gnomonicChart p.2.1 : Space (n+1)) (p.1 i)| ≤ r ∧
        |inner ℝ (gnomonicChart p.2.2.1 : Space (n+1)) (p.1 i)| ≤ r ∧
        |inner ℝ (gnomonicChart p.2.2.2 : Space (n+1)) (p.1 i)| ≤ r} := by
      simp only [ofPred_forall,ofPred_and]
      apply MeasurableSet.iInter
      intro i
      have h₁ : Measurable (fun p : (Fin h → Space (n+1)) × (Space n × Space n × Space n) =>
          (gnomonicChart p.2.1 : Space (n+1))) :=
        measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp (by fun_prop))
      have h₂ : Measurable (fun p : (Fin h → Space (n+1)) × (Space n × Space n × Space n) =>
          (gnomonicChart p.2.2.1 : Space (n+1))) :=
        measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp (by fun_prop))
      have h₃ : Measurable (fun p : (Fin h → Space (n+1)) × (Space n × Space n × Space n) =>
          (gnomonicChart p.2.2.2 : Space (n+1))) :=
        measurable_subtype_coe.comp ((gnomonicChart_continuous n).measurable.comp (by fun_prop))
      exact (measurableSet_le (by fun_prop) measurable_const).inter
        ((measurableSet_le (by fun_prop) measurable_const).inter
          (measurableSet_le (by fun_prop) measurable_const))
    exact (hE.preimage measurable_snd).inter hc
  have hm := (measurable_measure_prodMk_left (ν := μ.prod (μ.prod μ)) hb).const_mul
    ((ENNReal.ofReal (r^(-(h:ℝ))))^3)
  convert hm using 1
  ext A
  rw [gaussian_chart_triple_identity μ A r E hE]
  have hs : E ∩ chartTripleBand A r = Prod.mk A ⁻¹' B := by
    ext w
    simp only [B,chartTripleBand,mem_preimage,mem_ofPred_eq,mem_inter_iff,mem_prod,
      gaussianDirectionBand,forall_and]
  rw [hs]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.EndpointSliceCosts
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n h : ℕ}
public noncomputable def endpointPairCost (ν : Measure (Space n)) (δ : ℝ)
    (G : Set (Space n × Space n)) (A : Fin h → Space (n+1)) : ℝ≥0∞ :=
  ((gaussianChartSliceMeasure ν A δ).prod (gaussianChartSliceMeasure ν A δ)) Gᶜ
public noncomputable def endpointTripleCost (ν : Measure (Space n)) (δ W : ℝ)
    (G : Set (Space n × Space n)) (A : Fin h → Space (n+1)) : ℝ≥0∞ :=
  ((gaussianChartSliceMeasure ν A δ).prod
    ((gaussianChartSliceMeasure ν A δ).prod (gaussianChartSliceMeasure ν A δ)))
    (badChartTriples G W)
theorem endpointPairCost_measurable (ν : Measure (Space n)) [SFinite ν] (δ : ℝ)
    {G : Set (Space n × Space n)} (hG : MeasurableSet G) :
    Measurable (endpointPairCost (h := h) ν δ G) := chart_pair_cost_measurable ν δ Gᶜ hG.compl
theorem endpointTripleCost_measurable (ν : Measure (Space n)) [SFinite ν] (δ W : ℝ)
    {G : Set (Space n × Space n)} (hG : MeasurableSet G) :
    Measurable (endpointTripleCost (h := h) ν δ W G) :=
  chart_triple_cost_measurable ν δ (badChartTriples G W) (badChartTriples_measurable hG W)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.AnchoredPairFailure
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n : ℕ}
public def firstAnchoredPair (E : Set (Space n × Space n)) :
    Set (Space n × Space n × Space n) := {w | (w.1,w.2.1) ∈ E}
public def secondAnchoredPair (E : Set (Space n × Space n)) :
    Set (Space n × Space n × Space n) := {w | (w.1,w.2.2) ∈ E}
lemma firstAnchoredPair_measurable {E : Set (Space n × Space n)} (hE : MeasurableSet E) :
    MeasurableSet (firstAnchoredPair E) := hE.preimage (by fun_prop)
lemma secondAnchoredPair_measurable {E : Set (Space n × Space n)} (hE : MeasurableSet E) :
    MeasurableSet (secondAnchoredPair E) := hE.preimage (by fun_prop)
lemma firstAnchoredPair_mass (μ : Measure (Space n)) [IsFiniteMeasure μ]
    {E : Set (Space n × Space n)} (hE : MeasurableSet E) :
    (μ.prod (μ.prod μ)) (firstAnchoredPair E) = μ univ*(μ.prod μ) E := by
  rw [Measure.prod_apply (firstAnchoredPair_measurable hE)]
  have hs (x : Space n) : Prod.mk x ⁻¹' firstAnchoredPair E = (Prod.mk x ⁻¹' E) ×ˢ univ := by ext w; simp [firstAnchoredPair]
  simp_rw [hs,Measure.prod_prod,mul_comm _ (μ univ)]
  rw [lintegral_const_mul' _ _ (measure_ne_top _ _),← Measure.prod_apply hE]
lemma secondAnchoredPair_mass (μ : Measure (Space n)) [IsFiniteMeasure μ]
    {E : Set (Space n × Space n)} (hE : MeasurableSet E) :
    (μ.prod (μ.prod μ)) (secondAnchoredPair E) = μ univ*(μ.prod μ) E := by
  rw [Measure.prod_apply (secondAnchoredPair_measurable hE)]
  have hs (x : Space n) : Prod.mk x ⁻¹' secondAnchoredPair E = univ ×ˢ (Prod.mk x ⁻¹' E) := by ext w; simp [secondAnchoredPair]
  simp_rw [hs,Measure.prod_prod]
  rw [lintegral_const_mul' _ _ (measure_ne_top _ _),← Measure.prod_apply hE]
public def endpointExceptionalTriples (G : Set (Space n × Space n)) (W : ℝ) :
    Set (Space n × Space n × Space n) :=
  badChartTriples G W ∪ (firstAnchoredPair Gᶜ ∪ secondAnchoredPair Gᶜ)
lemma endpointExceptionalTriples_measurable {G : Set (Space n × Space n)}
    (hG : MeasurableSet G) (W : ℝ) : MeasurableSet (endpointExceptionalTriples G W) :=
  (badChartTriples_measurable hG W).union
    ((firstAnchoredPair_measurable hG.compl).union (secondAnchoredPair_measurable hG.compl))
lemma endpointExceptionalTriples_mass (μ : Measure (Space n)) [IsFiniteMeasure μ]
    {G : Set (Space n × Space n)} (hG : MeasurableSet G) (W : ℝ) :
    (μ.prod (μ.prod μ)) (endpointExceptionalTriples G W) ≤
      (μ.prod (μ.prod μ)) (badChartTriples G W)+2*μ univ*(μ.prod μ) Gᶜ := by
  apply (measure_union_le _ _).trans
  apply add_le_add le_rfl
  apply (measure_union_le _ _).trans_eq
  rw [firstAnchoredPair_mass μ hG.compl,secondAnchoredPair_mass μ hG.compl]
  ring
lemma endpointExceptionalTriples_volume {G : Set (Space n × Space n)} {W : ℝ}
    {w : Space n × Space n × Space n} (hw : w ∉ endpointExceptionalTriples G W)
    (h₁ : ‖w.1‖ ≤ 1) (h₂ : ‖w.2.1‖ ≤ 1) (h₃ : ‖w.2.2‖ ≤ 1) :
    W ≤ chartTripleVolume w := by
  have hpq : (w.1,w.2.1) ∈ G := by
    by_contra hn
    exact hw (Or.inr (Or.inl hn))
  have hpz : (w.1,w.2.2) ∈ G := by
    by_contra hn
    exact hw (Or.inr (Or.inr hn))
  by_contra hv
  exact hw (Or.inl ⟨h₁,h₂,h₃,hpq,hpz,lt_of_not_ge hv⟩)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.CubicIncidence
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]
private theorem cube_rpow (x : ℝ≥0∞) (a : ℝ) : (x^a)^3 = x^(a*3) := by
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num
theorem cubic_incidence_moment (μ : Measure X) (F : X → ℝ≥0∞) (hF : AEMeasurable F μ) :
    (∫⁻ x, F x ∂μ)^3 ≤ (∫⁻ x, (F x)^3 ∂μ)*(μ Set.univ)^2 := by
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (show (3:ℝ).HolderConjugate (3/2) by norm_num [Real.holderConjugate_iff]) hF
    (aemeasurable_const : AEMeasurable (fun _ : X => (1:ℝ≥0∞)) μ)
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_one] at hH
  have hp := pow_le_pow_left' hH 3
  apply hp.trans_eq
  rw [mul_pow]
  rw [cube_rpow,cube_rpow]
  norm_num [ENNReal.rpow_natCast]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.CommonTripleIncidence
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
public def commonTripleRelation (E : Set (X × W)) : Set (X × (W × W × W)) :=
  {p | (p.1,p.2.1) ∈ E ∧ (p.1,p.2.2.1) ∈ E ∧ (p.1,p.2.2.2) ∈ E}
theorem commonTripleRelation_measurable (E : Set (X × W)) (hE : MeasurableSet E) :
    MeasurableSet (commonTripleRelation E) := by
  exact (hE.preimage (show Measurable (fun p : X × (W × W × W) => (p.1,p.2.1)) from by fun_prop)).inter
    ((hE.preimage (show Measurable (fun p : X × (W × W × W) => (p.1,p.2.2.1)) from by fun_prop)).inter
      (hE.preimage (show Measurable (fun p : X × (W × W × W) => (p.1,p.2.2.2)) from by fun_prop)))
omit [MeasurableSpace X] in
theorem commonTripleRelation_fiber (ν : Measure W) [SFinite ν]
    (E : Set (X × W)) (x : X) :
    (ν.prod (ν.prod ν)) (Prod.mk x ⁻¹' commonTripleRelation E) =
      (ν (Prod.mk x ⁻¹' E))^3 := by
  have he : Prod.mk x ⁻¹' commonTripleRelation E =
      (Prod.mk x ⁻¹' E) ×ˢ ((Prod.mk x ⁻¹' E) ×ˢ (Prod.mk x ⁻¹' E)) := rfl
  rw [he,Measure.prod_prod,Measure.prod_prod]
  ring
theorem common_triple_incidence_moment
    (μ : Measure X) (ν : Measure W) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set (X × W)) (hE : MeasurableSet E) :
    ((μ.prod ν) E)^3 ≤
      (μ.prod (ν.prod (ν.prod ν))) (commonTripleRelation E)*(μ univ)^2 := by
  have hf : Measurable (fun x : X => ν (Prod.mk x ⁻¹' E)) := measurable_measure_prodMk_left hE
  have hh := cubic_incidence_moment μ (fun x : X => ν (Prod.mk x ⁻¹' E)) hf.aemeasurable
  rw [Measure.prod_apply hE,Measure.prod_apply (commonTripleRelation_measurable E hE)]
  simpa only [commonTripleRelation_fiber] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SelectCommonTriple
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SelectBoundedCommonTriple
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
theorem exists_good_common_triple_bounded (μ : Measure X) (ν : Measure W)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set (X × W)) (hE : MeasurableSet E)
    (B : Set (W × W × W)) (hB : MeasurableSet B)
    {M a : ℝ} (hM : 0 < M) (ha : 0 < a)
    (hμ : μ univ ≤ ENNReal.ofReal M) (hν : ν univ ≤ ENNReal.ofReal M)
    (hI : ENNReal.ofReal a ≤ (μ.prod ν) E)
    (hbad : (ν.prod (ν.prod ν)) B ≤ ENNReal.ofReal (a^3/(4*M^3))) :
    ∃ w ∉ B, ENNReal.ofReal (a^3/(2*M^5)) < μ {x | (x,w) ∈ commonTripleRelation E} := by
  let ξ := ν.prod (ν.prod ν)
  let F := commonTripleRelation E ∩ (univ ×ˢ Bᶜ)
  have hF : MeasurableSet F := (commonTripleRelation_measurable E hE).inter
    (MeasurableSet.univ.prod hB.compl)
  have hξ : ξ univ ≤ ENNReal.ofReal (M^3) := by
    simp only [ξ,← univ_prod_univ,Measure.prod_prod]
    calc
      _ ≤ ENNReal.ofReal M*(ENNReal.ofReal M*ENNReal.ofReal M) := mul_le_mul' hν (mul_le_mul' hν hν)
      _ = _ := by rw [ENNReal.ofReal_pow hM.le]; ring
  by_contra! hn
  have hfiber (w : W × W × W) : μ ((fun x => (x,w)) ⁻¹' F) ≤ ENNReal.ofReal (a^3/(2*M^5)) := by
    by_cases hw : w ∈ B
    · have he : (fun x => (x,w)) ⁻¹' F = ∅ := by
        ext x
        simp only [F,mem_preimage,mem_inter_iff,mem_prod,mem_univ,mem_compl_iff,hw,
          not_true_eq_false,and_false,mem_empty_iff_false]
      simp only [he,measure_empty,zero_le]
    · exact (measure_mono (fun _ hx => hx.1)).trans (hn w hw)
  have hgood : (μ.prod ξ) F ≤ ENNReal.ofReal ((a^3/(2*M^5))*M^3) := by
    rw [Measure.prod_apply_symm hF]
    calc
      _ ≤ ∫⁻ _w, ENNReal.ofReal (a^3/(2*M^5)) ∂ξ := lintegral_mono hfiber
      _ = ENNReal.ofReal (a^3/(2*M^5))*ξ univ := by rw [lintegral_const,mul_comm]
      _ ≤ ENNReal.ofReal (a^3/(2*M^5))*ENNReal.ofReal (M^3) := mul_le_mul' le_rfl hξ
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have hsub : commonTripleRelation E ⊆ F ∪ (univ ×ˢ B) := by
    intro p hp
    by_cases hb : p.2 ∈ B
    · exact Or.inr ⟨mem_univ _,hb⟩
    · exact Or.inl ⟨hp,mem_univ _,hb⟩
  have htotal : (μ.prod ξ) (commonTripleRelation E) ≤
      ENNReal.ofReal ((a^3/(2*M^5))*M^3+M*(a^3/(4*M^3))) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
    apply add_le_add hgood
    rw [Measure.prod_prod]
    exact (mul_le_mul' hμ hbad).trans_eq (ENNReal.ofReal_mul hM.le).symm
  have hmain : ENNReal.ofReal (a^3) ≤
      ENNReal.ofReal (((a^3/(2*M^5))*M^3+M*(a^3/(4*M^3)))*M^2) := by
    rw [ENNReal.ofReal_pow ha.le]
    apply (pow_le_pow_left' hI 3).trans
    apply (common_triple_incidence_moment μ ν E hE).trans
    apply (mul_le_mul' htotal (pow_le_pow_left' hμ 2)).trans_eq
    rw [← ENNReal.ofReal_pow hM.le,← ENNReal.ofReal_mul (by positivity)]
  have heq : ((a^3/(2*M^5))*M^3+M*(a^3/(4*M^3)))*M^2 = 3*a^3/4 := by
    field_simp
    ring
  rw [heq] at hmain
  have hlt : ENNReal.ofReal (3*a^3/4) < ENNReal.ofReal (a^3) :=
    ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by nlinarith [pow_pos ha 3])
  exact (not_lt_of_ge hmain) hlt
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.SelectTransverseChartTriple
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {n : ℕ}
theorem exists_transverse_common_chart_triple
    (μ : Measure X) (ν : Measure (Space n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set (X × Space n)) (hE : MeasurableSet E)
    (hbounded : ∀ u ∈ E, ‖u.2‖ ≤ 1)
    (G : Set (Space n × Space n)) (hG : MeasurableSet G) (W : ℝ)
    {M a : ℝ} (hM : 0 < M) (ha : 0 < a)
    (hμ : μ univ ≤ ENNReal.ofReal M) (hν : ν univ ≤ ENNReal.ofReal M)
    (hI : ENNReal.ofReal a ≤ (μ.prod ν) E)
    (hbad : (ν.prod (ν.prod ν)) (badChartTriples G W)+
      2*ν univ*(ν.prod ν) Gᶜ ≤ ENNReal.ofReal (a^3/(4*M^3))) :
    ∃ w : Space n × Space n × Space n, W ≤ chartTripleVolume w ∧
      (w.1,w.2.1) ∈ G ∧ (w.1,w.2.2) ∈ G ∧
      ENNReal.ofReal (a^3/(2*M^5)) < μ {x | (x,w) ∈ commonTripleRelation E} := by
  obtain ⟨w,hw,hcommon⟩ := exists_good_common_triple_bounded μ ν E hE
    (endpointExceptionalTriples G W) (endpointExceptionalTriples_measurable hG W)
    hM ha hμ hν hI ((endpointExceptionalTriples_mass ν hG W).trans hbad)
  have hn : {x | (x,w) ∈ commonTripleRelation E}.Nonempty := by
    by_contra h
    have he : {x | (x,w) ∈ commonTripleRelation E} = ∅ := not_nonempty_iff_eq_empty.mp h
    rw [he,measure_empty] at hcommon
    exact (not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ _)) hcommon
  obtain ⟨x,hx⟩ := hn
  change (x,w.1) ∈ E ∧ (x,w.2.1) ∈ E ∧ (x,w.2.2) ∈ E at hx
  have hw₁ : ‖w.1‖ ≤ 1 := hbounded (x,w.1) hx.1
  have hw₂ : ‖w.2.1‖ ≤ 1 := hbounded (x,w.2.1) hx.2.1
  have hw₃ : ‖w.2.2‖ ≤ 1 := hbounded (x,w.2.2) hx.2.2
  have hvol : W ≤ chartTripleVolume w := endpointExceptionalTriples_volume hw hw₁ hw₂ hw₃
  refine ⟨w,hvol,?_,?_,hcommon⟩
  · by_contra hp
    apply hw
    change w ∈ badChartTriples G W ∨ (w.1,w.2.1) ∈ Gᶜ ∨ (w.1,w.2.2) ∈ Gᶜ
    exact Or.inr (Or.inl hp)
  · by_contra hp
    apply hw
    change w ∈ badChartTriples G W ∨ (w.1,w.2.1) ∈ Gᶜ ∨ (w.1,w.2.2) ∈ Gᶜ
    exact Or.inr (Or.inr hp)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.EuclideanCross
section
namespace OAI
namespace Falconer
open scoped Matrix
public noncomputable def euclideanCross (u v : Space 3) : Space 3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))
theorem euclidean_inner_dot (u v : Space 3) :
    inner ℝ u v = (WithLp.ofLp u) ⬝ᵥ (WithLp.ofLp v) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem inner_self_euclideanCross (u v : Space 3) : inner ℝ u (euclideanCross u v) = 0 := by
  rw [euclidean_inner_dot]
  exact dot_self_cross _ _
theorem inner_euclideanCross_self (u v : Space 3) : inner ℝ v (euclideanCross u v) = 0 := by
  rw [euclidean_inner_dot]
  exact dot_cross_self _ _
theorem euclideanCross_cyclic (u v w : Space 3) :
    inner ℝ u (euclideanCross v w) = inner ℝ v (euclideanCross w u) := by
  rw [euclidean_inner_dot,euclidean_inner_dot]
  exact triple_product_permutation _ _ _
theorem euclideanCross_norm_sq (u v : Space 3) :
    ‖euclideanCross u v‖^2 = pairGram u v := by
  rw [← real_inner_self_eq_norm_sq,euclidean_inner_dot]
  change (WithLp.ofLp u ⨯₃ WithLp.ofLp v) ⬝ᵥ
    (WithLp.ofLp u ⨯₃ WithLp.ofLp v) = _
  rw [cross_dot_cross,← euclidean_inner_dot,← euclidean_inner_dot,
    ← euclidean_inner_dot,← euclidean_inner_dot,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  unfold pairGram
  simp only [real_inner_comm]
  ring
theorem euclideanCross_norm_le_one {u v : Space 3} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖euclideanCross u v‖ ≤ 1 := by
  have hh := euclideanCross_norm_sq u v
  have hp : ‖u‖^2*‖v‖^2 ≤ 1 := by
    calc
      _ ≤ (1:ℝ)^2*1^2 := by gcongr
      _ = _ := by norm_num
  unfold pairGram at hh
  nlinarith [sq_nonneg (inner ℝ u v),norm_nonneg (euclideanCross u v)]
theorem gram_eq_rowMatrix_mul_transpose (v : Fin 3 → Space 3) :
    Matrix.gram ℝ v = Matrix.of (fun i j => (v i j : ℝ)) *
      (Matrix.of (fun i j => (v i j : ℝ)))ᵀ := by
  ext i j
  simp only [Matrix.gram_apply,euclidean_inner_dot,Matrix.mul_apply,Matrix.transpose_apply,
    dotProduct,Matrix.of_apply]
theorem euclideanCross_triple_sq (u v w : Space 3) :
    (inner ℝ u (euclideanCross v w))^2 = tripleGram u v w := by
  have hs : inner ℝ u (euclideanCross v w) =
      Matrix.det (Matrix.of (fun i j => ((![u,v,w] i) j : ℝ))) := by
    rw [euclidean_inner_dot]
    change (WithLp.ofLp u) ⬝ᵥ ((WithLp.ofLp v) ⨯₃ (WithLp.ofLp w)) = _
    rw [triple_product_eq_det]
    rfl
  rw [hs,tripleGram,gram_eq_rowMatrix_mul_transpose,Matrix.det_mul,Matrix.det_transpose,pow_two]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.TripleColumns
section
namespace OAI
namespace Falconer
open scoped BigOperators
public noncomputable def tripleCofactors (u v w : Space 3) : Fin 3 → Space 3 :=
  ![euclideanCross v w,euclideanCross w u,euclideanCross u v]
theorem tripleCofactors_inner (u v w : Space 3) (i j : Fin 3) :
    inner ℝ (tripleCofactors u v w i) (![u,v,w] j) =
      if i = j then inner ℝ u (euclideanCross v w) else 0 := by
  have h0 : inner ℝ (euclideanCross v w) u = inner ℝ u (euclideanCross v w) := real_inner_comm _ _
  have h1 : inner ℝ (euclideanCross w u) v = inner ℝ u (euclideanCross v w) :=
    (real_inner_comm _ _).trans (euclideanCross_cyclic u v w).symm
  have h2 : inner ℝ (euclideanCross u v) w = inner ℝ u (euclideanCross v w) :=
    (real_inner_comm _ _).trans ((euclideanCross_cyclic v w u).symm.trans
      (euclideanCross_cyclic u v w).symm)
  have hz₁ (a b : Space 3) : inner ℝ (euclideanCross a b) a = 0 :=
    (real_inner_comm _ _).trans (inner_self_euclideanCross a b)
  have hz₂ (a b : Space 3) : inner ℝ (euclideanCross a b) b = 0 :=
    (real_inner_comm _ _).trans (inner_euclideanCross_self a b)
  fin_cases i <;> fin_cases j <;> simp [tripleCofactors,h0,h1,h2,hz₁,hz₂]
public noncomputable def tripleColumnLinear (u v w : Space 3) : Space 3 →ₗ[ℝ] Space 3 where
  toFun x := ∑ i : Fin 3, x i • (![u,v,w] i)
  map_add' x y := by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [PiLp.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]
public noncomputable def tripleDualCoordinates (u v w x : Space 3) : Space 3 :=
  WithLp.toLp 2 (fun i => inner ℝ (tripleCofactors u v w i) x /
    inner ℝ u (euclideanCross v w))
theorem tripleDualCoordinates_column (u v w : Space 3)
    (ht : inner ℝ u (euclideanCross v w) ≠ 0) (x : Space 3) :
    tripleDualCoordinates u v w (tripleColumnLinear u v w x) = x := by
  apply PiLp.ext
  intro i
  change (inner ℝ (tripleCofactors u v w i)
    (∑ j : Fin 3, x j • (![u,v,w] j)))/inner ℝ u (euclideanCross v w) = x i
  simp only [inner_sum,inner_smul_right,tripleCofactors_inner]
  simp [mul_ite,ht]
theorem tripleColumnLinear_injective (u v w : Space 3)
    (ht : inner ℝ u (euclideanCross v w) ≠ 0) :
    Function.Injective (tripleColumnLinear u v w) :=
  Function.LeftInverse.injective (tripleDualCoordinates_column u v w ht)
public noncomputable def tripleColumnEquiv (u v w : Space 3)
    (ht : inner ℝ u (euclideanCross v w) ≠ 0) : Space 3 ≃L[ℝ] Space 3 :=
  (LinearEquiv.ofBijective (tripleColumnLinear u v w)
    ⟨tripleColumnLinear_injective u v w ht,
      LinearMap.injective_iff_surjective.mp (tripleColumnLinear_injective u v w ht)⟩).toContinuousLinearEquiv
@[simp] theorem tripleColumnEquiv_apply (u v w : Space 3)
    (ht : inner ℝ u (euclideanCross v w) ≠ 0) (x : Space 3) :
    tripleColumnEquiv u v w ht x = tripleColumnLinear u v w x := rfl
theorem tripleColumnEquiv_symm_apply (u v w : Space 3)
    (ht : inner ℝ u (euclideanCross v w) ≠ 0) (x : Space 3) :
    (tripleColumnEquiv u v w ht).symm x = tripleDualCoordinates u v w x := by
  have hh := tripleDualCoordinates_column u v w ht ((tripleColumnEquiv u v w ht).symm x)
  rw [← tripleColumnEquiv_apply u v w ht,ContinuousLinearEquiv.apply_symm_apply] at hh
  exact hh.symm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.TripleFrameBound
section
namespace OAI
namespace Falconer
open scoped BigOperators
theorem tripleCofactors_norm_le_one {u v w : Space 3}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (i : Fin 3) :
    ‖tripleCofactors u v w i‖ ≤ 1 := by
  fin_cases i
  · exact euclideanCross_norm_le_one hv hw
  · exact euclideanCross_norm_le_one hw hu
  · exact euclideanCross_norm_le_one hu hv
theorem tripleDualCoordinates_norm {u v w : Space 3}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (x : Space 3) :
    ‖tripleDualCoordinates u v w x‖ ≤ (3/|inner ℝ u (euclideanCross v w)|)*‖x‖ := by
  have hh := coordinate_norm_le_card_mul (tripleDualCoordinates u v w x)
    (r := ‖x‖/|inner ℝ u (euclideanCross v w)|) (by
      intro i
      change |inner ℝ (tripleCofactors u v w i) x / inner ℝ u (euclideanCross v w)| ≤ _
      rw [abs_div]
      apply div_le_div_of_nonneg_right _ (abs_nonneg _)
      exact (abs_real_inner_le_norm _ _).trans (by
        have hi := tripleCofactors_norm_le_one hu hv hw i
        nlinarith [norm_nonneg x]))
  norm_num only [Nat.cast_ofNat] at hh
  exact hh.trans_eq (by ring)
theorem tripleColumnLinear_norm {u v w : Space 3}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (x : Space 3) :
    ‖tripleColumnLinear u v w x‖ ≤ 3*‖x‖ := by
  have hn (i : Fin 3) : ‖![u,v,w] i‖ ≤ 1 := by
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  calc
    _ ≤ ∑ i : Fin 3, ‖x i • (![u,v,w] i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs]
      have hx : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
      exact (mul_le_mul hx (hn i) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    _ = _ := by simp
theorem exists_transverse_triple_frame {u v w : Space 3}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgram : Δ ≤ Real.sqrt (tripleGram u v w)) :
    ∃ e : Space 3 ≃L[ℝ] Space 3,
      (∀ x, e x = tripleColumnLinear u v w x) ∧
      (∀ i j : Fin 3, j ≠ i → (e.symm (![u,v,w] i)) j = 0) ∧
      ‖e.toContinuousLinearMap‖ ≤ 3 ∧ ‖e.symm.toContinuousLinearMap‖ ≤ 3/Δ := by
  have heq : Real.sqrt (tripleGram u v w) = |inner ℝ u (euclideanCross v w)| := by
    rw [← euclideanCross_triple_sq,Real.sqrt_sq_eq_abs]
  have ht : inner ℝ u (euclideanCross v w) ≠ 0 := by
    have hh := hΔ.trans_le hgram
    rw [heq] at hh
    exact abs_pos.mp hh
  let e := tripleColumnEquiv u v w ht
  refine ⟨e,fun _ => rfl,?_,?_,?_⟩
  · intro i j hji
    rw [tripleColumnEquiv_symm_apply]
    change inner ℝ (tripleCofactors u v w j) (![u,v,w] i) /
      inner ℝ u (euclideanCross v w) = 0
    rw [tripleCofactors_inner,if_neg hji,zero_div]
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    exact tripleColumnLinear_norm hu hv hw
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖e.symm x‖ ≤ _
    rw [tripleColumnEquiv_symm_apply]
    apply (tripleDualCoordinates_norm hu hv hw x).trans
    have hh : 3/|inner ℝ u (euclideanCross v w)| ≤ 3/Δ := by
      rw [← heq]
      gcongr
    exact mul_le_mul_of_nonneg_right hh (norm_nonneg x)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.IntegerRectangle
section
namespace OAI
namespace Falconer
theorem integer_near_real_bounds (z : ℤ) (x r : ℝ) (L : ℕ)
    (hz : |(z:ℝ)-x| ≤ r) (hL : r+1/2 ≤ (L:ℝ)) :
    round x-(L:ℤ) ≤ z ∧ z ≤ round x+(L:ℤ) := by
  have hh : |(z:ℝ)-(round x:ℝ)| ≤ (L:ℝ) :=
    ((abs_sub_le (z:ℝ) x (round x:ℝ)).trans
      (add_le_add hz (abs_sub_round x))).trans hL
  have hi : |z-round x| ≤ (L:ℤ) := by exact_mod_cast hh
  have h := abs_le.mp hi
  constructor <;> omega
theorem integer_rectangle_card (T : Finset (ℤ × ℤ)) (x y r : ℝ) (L : ℕ)
    (hL : r+1/2 ≤ (L:ℝ))
    (hT : ∀ z ∈ T, |(z.1:ℝ)-x| ≤ r ∧ |(z.2:ℝ)-y| ≤ r) :
    T.card ≤ (2*L+1)^2 := by
  have hsub : T ⊆
      (Finset.Icc (round x-(L:ℤ)) (round x+(L:ℤ))).product
        (Finset.Icc (round y-(L:ℤ)) (round y+(L:ℤ))) := by
    intro z hz
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr (integer_near_real_bounds z.1 x r L (hT z hz).1 hL),
        Finset.mem_Icc.mpr (integer_near_real_bounds z.2 y r L (hT z hz).2 hL)⟩
  have hx : (Finset.Icc (round x-(L:ℤ)) (round x+(L:ℤ))).card = 2*L+1 := by
    rw [Int.card_Icc]
    omega
  have hy : (Finset.Icc (round y-(L:ℤ)) (round y+(L:ℤ))).card = 2*L+1 := by
    rw [Int.card_Icc]
    omega
  exact (Finset.card_le_card hsub).trans_eq (by
    rw [Finset.product_eq_sprod,Finset.card_product,hx,hy,pow_two])
theorem integer_rectangle_cover_card {ι : Type*} [DecidableEq ι]
    (T : Finset (ℤ × ℤ)) (A : Finset ι) (x y : ι → ℝ) (r : ℝ) (L : ℕ)
    (hL : r+1/2 ≤ (L:ℝ))
    (hcover : ∀ z ∈ T, ∃ a ∈ A, |(z.1:ℝ)-x a| ≤ r ∧ |(z.2:ℝ)-y a| ≤ r) :
    T.card ≤ A.card*(2*L+1)^2 := by
  classical
  let F : ι → Finset (ℤ × ℤ) := fun a =>
    T.filter (fun z => |(z.1:ℝ)-x a| ≤ r ∧ |(z.2:ℝ)-y a| ≤ r)
  have hsub : T ⊆ A.biUnion F := by
    intro z hz
    obtain ⟨a,ha,hza⟩ := hcover z hz
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hz,hza⟩⟩
  calc
    _ ≤ (A.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ A, (F a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, (2*L+1)^2 := Finset.sum_le_sum (fun a _ =>
      integer_rectangle_card (F a) (x a) (y a) r L hL
        (fun z hz => (Finset.mem_filter.mp hz).2))
    _ = _ := by simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.TransverseGridCoordinates
section
namespace OAI
namespace Falconer
variable {d : ℕ}
theorem inverse_coordinate_tube_bound (e : Space d ≃L[ℝ] Space d)
    (v x a : Space d) (j : Fin d) (hj : (e.symm v) j = 0) :
    |(e.symm x) j-(e.symm a) j| ≤
      ‖e.symm.toContinuousLinearMap‖*‖perpendicularPart v (x-a)‖ := by
  have he : (e.symm (perpendicularPart v (x-a))) j = (e.symm x) j-(e.symm a) j := by
    simp only [perpendicularPart,map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply,
      smul_eq_mul,hj,mul_zero,sub_zero]
  calc
    _ = ‖(e.symm (perpendicularPart v (x-a))) j‖ := by rw [he,Real.norm_eq_abs]
    _ ≤ ‖e.symm (perpendicularPart v (x-a))‖ := PiLp.norm_apply_le _ _
    _ ≤ _ := e.symm.toContinuousLinearMap.le_opNorm _
public noncomputable def tripleGridPoint (δ : ℝ) (z : ℤ × ℤ × ℤ) : Space 3 :=
  WithLp.toLp 2 ![δ*(z.1:ℝ),δ*(z.2.1:ℝ),δ*(z.2.2:ℝ)]
@[simp] theorem tripleGridPoint_zero (δ : ℝ) (z : ℤ × ℤ × ℤ) :
    tripleGridPoint δ z 0 = δ*(z.1:ℝ) := rfl
@[simp] theorem tripleGridPoint_one (δ : ℝ) (z : ℤ × ℤ × ℤ) :
    tripleGridPoint δ z 1 = δ*(z.2.1:ℝ) := rfl
@[simp] theorem tripleGridPoint_two (δ : ℝ) (z : ℤ × ℤ × ℤ) :
    tripleGridPoint δ z 2 = δ*(z.2.2:ℝ) := rfl
theorem transverse_grid_coordinate (e : Space 3 ≃L[ℝ] Space 3)
    (v a : Space 3) (z : ℤ × ℤ × ℤ) (j : Fin 3)
    {δ C : ℝ} (hδ : 0 < δ) (hj : (e.symm v) j = 0)
    (htube : ‖perpendicularPart v (e (tripleGridPoint δ z)-a)‖ ≤ C*δ) :
    |tripleGridPoint δ z j/δ-(e.symm a) j/δ| ≤
      ‖e.symm.toContinuousLinearMap‖*C := by
  have hh := inverse_coordinate_tube_bound e v (e (tripleGridPoint δ z)) a j hj
  rw [e.symm_apply_apply] at hh
  have hb := hh.trans (mul_le_mul_of_nonneg_left htube (norm_nonneg _))
  rw [← sub_div,abs_div,abs_of_pos hδ]
  apply (div_le_iff₀ hδ).mpr
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.TripleGridRounding
section
namespace OAI
namespace Falconer
open Set Metric
public noncomputable def tripleRound (δ : ℝ) (x : Space 3) : ℤ × ℤ × ℤ :=
  (round (x 0/δ),round (x 1/δ),round (x 2/δ))
theorem round_mesh_error {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |t-δ*(round (t/δ):ℝ)| ≤ δ/2 := by
  have he : t-δ*(round (t/δ):ℝ) = δ*(t/δ-(round (t/δ):ℝ)) := by field_simp
  rw [he,abs_mul,abs_of_pos hδ]
  have hh := mul_le_mul_of_nonneg_left (abs_sub_round (t/δ)) hδ.le
  nlinarith
theorem tripleRound_distance {δ : ℝ} (hδ : 0 < δ) (x : Space 3) :
    dist x (tripleGridPoint δ (tripleRound δ x)) ≤ 3*δ/2 := by
  rw [dist_eq_norm]
  have hh := coordinate_norm_le_card_mul (x-tripleGridPoint δ (tripleRound δ x))
    (r := δ/2) (by
      intro i
      fin_cases i <;> exact round_mesh_error hδ _)
  norm_num only [Nat.cast_ofNat] at hh
  linarith
public noncomputable def tripleIntegerBox (L : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(L:ℤ)) (L:ℤ)).product
    ((Finset.Icc (-(L:ℤ)) (L:ℤ)).product (Finset.Icc (-(L:ℤ)) (L:ℤ)))
theorem round_bound {δ R : ℝ} (hδ : 0 < δ) (L : ℕ) (hL : R/δ+1 ≤ (L:ℝ))
    (t : ℝ) (ht : |t| ≤ R) : -(L:ℤ) ≤ round (t/δ) ∧ round (t/δ) ≤ (L:ℤ) := by
  have hh : |(round (t/δ):ℝ)| ≤ (L:ℝ) := by
    have hs := abs_sub_round (t/δ)
    have htri := abs_sub_le (round (t/δ):ℝ) (t/δ) 0
    rw [sub_zero,sub_zero,abs_sub_comm (round (t/δ):ℝ)] at htri
    have hd : |t/δ| ≤ R/δ := by
      rw [abs_div,abs_of_pos hδ]
      exact div_le_div_of_nonneg_right ht hδ.le
    linarith
  have hi : |round (t/δ)| ≤ (L:ℤ) := by exact_mod_cast hh
  exact abs_le.mp hi
theorem tripleRound_mem_box {δ R : ℝ} (hδ : 0 < δ) (L : ℕ)
    (hL : R/δ+1 ≤ (L:ℝ)) (x : Space 3) (hx : ‖x‖ ≤ R) :
    tripleRound δ x ∈ tripleIntegerBox L := by
  have hb (i : Fin 3) : -(L:ℤ) ≤ round (x i/δ) ∧ round (x i/δ) ≤ (L:ℤ) :=
    round_bound hδ L hL (x i) ((PiLp.norm_apply_le x i).trans hx)
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hb 0),
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hb 1),Finset.mem_Icc.mpr (hb 2)⟩⟩
public noncomputable def roundedTripleGrid (E : Set (Space 3)) (δ : ℝ) (L : ℕ) :
    Finset (ℤ × ℤ × ℤ) := by
  classical
  exact (tripleIntegerBox L).filter (fun z => ∃ x ∈ E, tripleRound δ x = z)
theorem roundedTripleGrid_mem {E : Set (Space 3)} {δ R : ℝ} (hδ : 0 < δ)
    (L : ℕ) (hL : R/δ+1 ≤ (L:ℝ)) (hE : ∀ x ∈ E, ‖x‖ ≤ R)
    {x : Space 3} (hx : x ∈ E) : tripleRound δ x ∈ roundedTripleGrid E δ L := by
  classical
  exact Finset.mem_filter.mpr ⟨tripleRound_mem_box hδ L hL x (hE x hx),x,hx,rfl⟩
theorem roundedTripleGrid_original {E : Set (Space 3)} {δ : ℝ} {L : ℕ}
    {z : ℤ × ℤ × ℤ} (hz : z ∈ roundedTripleGrid E δ L) :
    ∃ x ∈ E, tripleRound δ x = z := by
  classical
  exact (Finset.mem_filter.mp hz).2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FiniteTripleCounting
section
namespace OAI
namespace Falconer
open scoped BigOperators
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
theorem finite_triangle_square_bound (f : X → Y → ℝ) (g : Y → Z → ℝ) (h : Z → X → ℝ) :
    (∑ x, ∑ y, ∑ z, f x y*g y z*h z x)^2 ≤
      (∑ x, ∑ y, (f x y)^2)*(∑ y, ∑ z, (g y z)^2)*(∑ z, ∑ x, (h z x)^2) := by
  let G : Y → ℝ := fun y => ∑ z, (g y z)^2
  let H : X → ℝ := fun x => ∑ z, (h z x)^2
  have hrow (x : X) (y : Y) : (∑ z, g y z*h z x)^2 ≤ G y*H x :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => g y z) (fun z => h z x)
  have hrows : (∑ x, ∑ y, (∑ z, g y z*h z x)^2) ≤ (∑ y, G y)*(∑ x, H x) := by
    calc
      _ ≤ ∑ x, ∑ y, G y*H x :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hrow x y))
      _ = _ := by simp only [← Finset.sum_mul,← Finset.mul_sum]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : X × Y => f p.1 p.2) (fun p : X × Y => ∑ z, g p.2 z*h z p.1)
  simp only [Fintype.sum_prod_type] at hCS
  have hnonneg : 0 ≤ ∑ x, ∑ y, (f x y)^2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hh := hCS.trans (mul_le_mul_of_nonneg_left hrows hnonneg)
  refine (le_of_eq ?_).trans (hh.trans_eq ?_)
  · congr 1
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  · dsimp [G,H]
    rw [Finset.sum_comm (f := fun x : X => fun z : Z => (h z x)^2)]
    ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.LoomisWhitneyThree
section
namespace OAI
namespace Falconer
open scoped BigOperators
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
theorem finite_loomis_whitney_three (S : Finset (X × Y × Z)) :
    (S.card : ℝ)^2 ≤
      ((S.image (fun p => (p.1,p.2.1))).card : ℝ)*
      ((S.image (fun p => (p.2.1,p.2.2))).card : ℝ)*
      ((S.image (fun p => (p.2.2,p.1))).card : ℝ) := by
  classical
  let A := S.image (fun p => (p.1,p.2.1))
  let B := S.image (fun p => (p.2.1,p.2.2))
  let C := S.image (fun p => (p.2.2,p.1))
  let f : X → Y → ℝ := fun x y => if (x,y) ∈ A then 1 else 0
  let g : Y → Z → ℝ := fun y z => if (y,z) ∈ B then 1 else 0
  let h : Z → X → ℝ := fun z x => if (z,x) ∈ C then 1 else 0
  have hpoint (p : X × Y × Z) :
      (if p ∈ S then (1:ℝ) else 0) ≤ f p.1 p.2.1*g p.2.1 p.2.2*h p.2.2 p.1 := by
    by_cases hp : p ∈ S
    · have ha : (p.1,p.2.1) ∈ A := Finset.mem_image.mpr ⟨p,hp,rfl⟩
      have hb : (p.2.1,p.2.2) ∈ B := Finset.mem_image.mpr ⟨p,hp,rfl⟩
      have hc : (p.2.2,p.1) ∈ C := Finset.mem_image.mpr ⟨p,hp,rfl⟩
      simp only [hp,ite_true,f,g,h,ha,hb,hc,one_mul,le_refl]
    · simp only [hp,ite_false]
      dsimp [f,g,h]
      positivity
  have hcount : (S.card:ℝ) ≤ ∑ x, ∑ y, ∑ z, f x y*g y z*h z x := by
    calc
      _ = ∑ p : X × Y × Z, if p ∈ S then (1:ℝ) else 0 := by simp
      _ ≤ ∑ p : X × Y × Z, f p.1 p.2.1*g p.2.1 p.2.2*h p.2.2 p.1 :=
        Finset.sum_le_sum (fun p _ => hpoint p)
      _ = _ := by simp only [Fintype.sum_prod_type]
  have ha : (∑ x, ∑ y, (f x y)^2) = (A.card:ℝ) := by
    rw [← Fintype.sum_prod_type (fun p : X × Y => (f p.1 p.2)^2)]
    simp [f]
  have hb : (∑ y, ∑ z, (g y z)^2) = (B.card:ℝ) := by
    rw [← Fintype.sum_prod_type (fun p : Y × Z => (g p.1 p.2)^2)]
    simp [g]
  have hc : (∑ z, ∑ x, (h z x)^2) = (C.card:ℝ) := by
    rw [← Fintype.sum_prod_type (fun p : Z × X => (h p.1 p.2)^2)]
    simp [h]
  have ht := finite_triangle_square_bound f g h
  rw [ha,hb,hc] at ht
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hcount 2).trans ht
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.FiniteLoomisWhitney
section
namespace OAI
namespace Falconer
variable {X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
theorem finite_loomis_whitney_three_arbitrary (S : Finset (X × Y × Z)) :
    (S.card : ℝ)^2 ≤
      ((S.image (fun p => (p.1,p.2.1))).card : ℝ)*
      ((S.image (fun p => (p.2.1,p.2.2))).card : ℝ)*
      ((S.image (fun p => (p.2.2,p.1))).card : ℝ) := by
  classical
  let A := S.image (fun p => p.1)
  let B := S.image (fun p => p.2.1)
  let C := S.image (fun p => p.2.2)
  let lift : {p // p ∈ S} → A × B × C := fun p =>
    (⟨p.val.1,Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩⟩,
      ⟨p.val.2.1,Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩⟩,
      ⟨p.val.2.2,Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩⟩)
  let T := S.attach.image lift
  have hlift : Function.Injective lift := by
    intro p q he
    apply Subtype.ext
    exact congrArg (fun z : A × B × C => (z.1.val,z.2.1.val,z.2.2.val)) he
  have hc : T.card = S.card := by
    dsimp only [T]
    rw [Finset.card_image_of_injective _ hlift,Finset.card_attach]
  have hxy : (T.image (fun p => (p.1,p.2.1))).card =
      (S.image (fun p => (p.1,p.2.1))).card := by
    let f : A × B → X × Y := fun p => (p.1.val,p.2.val)
    have hf : Function.Injective f := by
      rintro ⟨a,b⟩ ⟨a',b'⟩ he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
    rw [← Finset.card_image_of_injective _ hf]
    congr 1
    dsimp [T]
    rw [Finset.image_image,Finset.image_image]
    change S.attach.image (fun p => (p.val.1,p.val.2.1)) = _
    calc
      _ = (S.attach.image Subtype.val).image (fun p : X × Y × Z => (p.1,p.2.1)) :=
        (Finset.image_image (s := S.attach) (f := Subtype.val)
          (g := fun p : X × Y × Z => (p.1,p.2.1))).symm
      _ = _ := by rw [Finset.attach_image_val]
  have hyz : (T.image (fun p => (p.2.1,p.2.2))).card =
      (S.image (fun p => (p.2.1,p.2.2))).card := by
    let f : B × C → Y × Z := fun p => (p.1.val,p.2.val)
    have hf : Function.Injective f := by
      rintro ⟨a,b⟩ ⟨a',b'⟩ he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
    rw [← Finset.card_image_of_injective _ hf]
    congr 1
    dsimp [T]
    rw [Finset.image_image,Finset.image_image]
    change S.attach.image (fun p => (p.val.2.1,p.val.2.2)) = _
    calc
      _ = (S.attach.image Subtype.val).image (fun p : X × Y × Z => (p.2.1,p.2.2)) :=
        (Finset.image_image (s := S.attach) (f := Subtype.val)
          (g := fun p : X × Y × Z => (p.2.1,p.2.2))).symm
      _ = _ := by rw [Finset.attach_image_val]
  have hzx : (T.image (fun p => (p.2.2,p.1))).card =
      (S.image (fun p => (p.2.2,p.1))).card := by
    let f : C × A → Z × X := fun p => (p.1.val,p.2.val)
    have hf : Function.Injective f := by
      rintro ⟨a,b⟩ ⟨a',b'⟩ he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
    rw [← Finset.card_image_of_injective _ hf]
    congr 1
    dsimp [T]
    rw [Finset.image_image,Finset.image_image]
    change S.attach.image (fun p => (p.val.2.2,p.val.1)) = _
    calc
      _ = (S.attach.image Subtype.val).image (fun p : X × Y × Z => (p.2.2,p.1)) :=
        (Finset.image_image (s := S.attach) (f := Subtype.val)
          (g := fun p : X × Y × Z => (p.2.2,p.1))).symm
      _ = _ := by rw [Finset.attach_image_val]
  have hh := finite_loomis_whitney_three T
  rw [hc,hxy,hyz,hzx] at hh
  exact hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.TransverseTubeCount
section
namespace OAI
namespace Falconer
theorem transverse_grid_tube_count (e : Space 3 ≃L[ℝ] Space 3)
    (v : Fin 3 → Space 3) (A : Fin 3 → Finset (Space 3))
    (S : Finset (ℤ × ℤ × ℤ)) {δ C : ℝ} (hδ : 0 < δ)
    (haxis : ∀ i j : Fin 3, j ≠ i → (e.symm (v i)) j = 0)
    (L : ℕ) (hL : ‖e.symm.toContinuousLinearMap‖*C+1/2 ≤ (L:ℝ))
    (hcover : ∀ i : Fin 3, ∀ z ∈ S, ∃ a ∈ A i,
      ‖perpendicularPart (v i) (e (tripleGridPoint δ z)-a)‖ ≤ C*δ) :
    (S.card:ℝ)^2 ≤ ((A 0).card:ℝ)*((A 1).card:ℝ)*((A 2).card:ℝ)*(2*(L:ℝ)+1)^6 := by
  classical
  have hxy : (S.image (fun z => (z.1,z.2.1))).card ≤ (A 2).card*(2*L+1)^2 := by
    apply integer_rectangle_cover_card _ (A 2)
      (fun a => (e.symm a) 0/δ) (fun a => (e.symm a) 1/δ)
      (‖e.symm.toContinuousLinearMap‖*C) L hL
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a,ha,ht⟩ := hcover 2 w hw
    refine ⟨a,ha,?_,?_⟩
    · have hh := transverse_grid_coordinate e (v 2) a w 0 hδ (haxis 2 0 (by decide)) ht
      simpa [hδ.ne'] using hh
    · have hh := transverse_grid_coordinate e (v 2) a w 1 hδ (haxis 2 1 (by decide)) ht
      simpa [hδ.ne'] using hh
  have hyz : (S.image (fun z => (z.2.1,z.2.2))).card ≤ (A 0).card*(2*L+1)^2 := by
    apply integer_rectangle_cover_card _ (A 0)
      (fun a => (e.symm a) 1/δ) (fun a => (e.symm a) 2/δ)
      (‖e.symm.toContinuousLinearMap‖*C) L hL
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a,ha,ht⟩ := hcover 0 w hw
    refine ⟨a,ha,?_,?_⟩
    · have hh := transverse_grid_coordinate e (v 0) a w 1 hδ (haxis 0 1 (by decide)) ht
      simpa [hδ.ne'] using hh
    · have hh := transverse_grid_coordinate e (v 0) a w 2 hδ (haxis 0 2 (by decide)) ht
      simpa [hδ.ne'] using hh
  have hzx : (S.image (fun z => (z.2.2,z.1))).card ≤ (A 1).card*(2*L+1)^2 := by
    apply integer_rectangle_cover_card _ (A 1)
      (fun a => (e.symm a) 2/δ) (fun a => (e.symm a) 0/δ)
      (‖e.symm.toContinuousLinearMap‖*C) L hL
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a,ha,ht⟩ := hcover 1 w hw
    refine ⟨a,ha,?_,?_⟩
    · have hh := transverse_grid_coordinate e (v 1) a w 2 hδ (haxis 1 2 (by decide)) ht
      simpa [hδ.ne'] using hh
    · have hh := transverse_grid_coordinate e (v 1) a w 0 hδ (haxis 1 0 (by decide)) ht
      simpa [hδ.ne'] using hh
  have hxy' : ((S.image (fun z => (z.1,z.2.1))).card:ℝ) ≤
      ((A 2).card:ℝ)*(2*(L:ℝ)+1)^2 := by exact_mod_cast hxy
  have hyz' : ((S.image (fun z => (z.2.1,z.2.2))).card:ℝ) ≤
      ((A 0).card:ℝ)*(2*(L:ℝ)+1)^2 := by exact_mod_cast hyz
  have hzx' : ((S.image (fun z => (z.2.2,z.1))).card:ℝ) ≤
      ((A 1).card:ℝ)*(2*(L:ℝ)+1)^2 := by exact_mod_cast hzx
  calc
    _ ≤ ((S.image (fun z => (z.1,z.2.1))).card:ℝ)*
        ((S.image (fun z => (z.2.1,z.2.2))).card:ℝ)*
        ((S.image (fun z => (z.2.2,z.1))).card:ℝ) := finite_loomis_whitney_three_arbitrary S
    _ ≤ (((A 2).card:ℝ)*(2*(L:ℝ)+1)^2)*
        (((A 0).card:ℝ)*(2*(L:ℝ)+1)^2)*
        (((A 1).card:ℝ)*(2*(L:ℝ)+1)^2) := by gcongr
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.PhysicalTubeCover
section
namespace OAI
namespace Falconer
open Set Metric
theorem physical_three_tube_cover (e : Space 3 ≃L[ℝ] Space 3)
    (he : ‖e.toContinuousLinearMap‖ ≤ 3) (v : Fin 3 → Space 3)
    (hv : ∀ i, ‖v i‖ = 1)
    (haxis : ∀ i j : Fin 3, j ≠ i → (e.symm (v i)) j = 0)
    (E : Set (Space 3)) (A : Fin 3 → Finset (Space 3)) (R : ℝ)
    (hE : ∀ x ∈ E, ‖x‖ ≤ R) {δ C : ℝ} (hδ : 0 < δ)
    (L : ℕ) (hL : ‖e.symm.toContinuousLinearMap‖*(C+5)+1/2 ≤ (L:ℝ))
    (hcover : ∀ i : Fin 3, ∀ x ∈ E, ∃ a ∈ A i,
      ‖perpendicularPart (v i) (x-a)‖ ≤ C*δ) :
    ∃ P : Finset (Space 3), (∀ x ∈ E, ∃ p ∈ P, dist x p ≤ 5*δ) ∧
      (P.card:ℝ)^2 ≤ ((A 0).card:ℝ)*((A 1).card:ℝ)*((A 2).card:ℝ)*(2*(L:ℝ)+1)^6 := by
  classical
  let E' := e.symm '' E
  obtain ⟨N,hN⟩ := exists_nat_ge (‖e.symm.toContinuousLinearMap‖*R/δ+1)
  have hE' : ∀ y ∈ E', ‖y‖ ≤ ‖e.symm.toContinuousLinearMap‖*R := by
    rintro y ⟨x,hx,rfl⟩
    exact (e.symm.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left (hE x hx) (norm_nonneg _))
  let S := roundedTripleGrid E' δ N
  have hclose (y : Space 3) :
      dist (e y) (e (tripleGridPoint δ (tripleRound δ y))) ≤ 5*δ := by
    calc
      _ = ‖e (y-tripleGridPoint δ (tripleRound δ y))‖ := by rw [dist_eq_norm,map_sub]
      _ ≤ ‖e.toContinuousLinearMap‖*‖y-tripleGridPoint δ (tripleRound δ y)‖ :=
        e.toContinuousLinearMap.le_opNorm _
      _ ≤ 3*(3*δ/2) := by
        apply mul_le_mul he
          (by simpa only [dist_eq_norm] using tripleRound_distance hδ y)
          (norm_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  have hgrid : ∀ i : Fin 3, ∀ z ∈ S, ∃ a ∈ A i,
      ‖perpendicularPart (v i) (e (tripleGridPoint δ z)-a)‖ ≤ (C+5)*δ := by
    intro i z hz
    obtain ⟨y,hy,hz'⟩ := roundedTripleGrid_original hz
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨a,ha,hta⟩ := hcover i x hx
    have hd := hclose (e.symm x)
    rw [e.apply_symm_apply,hz',dist_comm] at hd
    have herr : ‖perpendicularPart (v i) (e (tripleGridPoint δ z)-a)-
        perpendicularPart (v i) (x-a)‖ ≤ 5*δ := by
      rw [← perpendicularPart_sub,sub_sub_sub_cancel_right]
      exact (norm_perpendicularPart_le (hv i) _).trans (by simpa only [dist_eq_norm] using hd)
    refine ⟨a,ha,?_⟩
    calc
      _ = ‖(perpendicularPart (v i) (e (tripleGridPoint δ z)-a)-
          perpendicularPart (v i) (x-a))+perpendicularPart (v i) (x-a)‖ := by congr 1; abel
      _ ≤ ‖perpendicularPart (v i) (e (tripleGridPoint δ z)-a)-
          perpendicularPart (v i) (x-a)‖+‖perpendicularPart (v i) (x-a)‖ := norm_add_le _ _
      _ ≤ 5*δ+C*δ := add_le_add herr hta
      _ = _ := by ring
  let P := S.image (fun z => e (tripleGridPoint δ z))
  refine ⟨P,?_,?_⟩
  · intro x hx
    have hy : e.symm x ∈ E' := mem_image_of_mem _ hx
    have hz : tripleRound δ (e.symm x) ∈ S := roundedTripleGrid_mem hδ N hN hE' hy
    refine ⟨e (tripleGridPoint δ (tripleRound δ (e.symm x))),Finset.mem_image.mpr ⟨_,hz,rfl⟩,?_⟩
    simpa only [e.apply_symm_apply] using hclose (e.symm x)
  · have hcard : (P.card:ℝ) ≤ S.card := by exact_mod_cast Finset.card_image_le
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2).trans
      (transverse_grid_tube_count e v A S hδ haxis L hL hgrid)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.TransversePhysicalCount
section
namespace OAI
namespace Falconer
open Set Metric
theorem three_transverse_tube_cover (v : Fin 3 → Space 3)
    (hv : ∀ i, ‖v i‖ = 1) {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hgram : Δ ≤ Real.sqrt (tripleGram (v 0) (v 1) (v 2)))
    (E : Set (Space 3)) (A : Fin 3 → Finset (Space 3)) (R : ℝ)
    (hE : ∀ x ∈ E, ‖x‖ ≤ R) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hcover : ∀ i : Fin 3, ∀ x ∈ E, ∃ a ∈ A i,
      ‖perpendicularPart (v i) (x-a)‖ ≤ C*δ) :
    ∃ P : Finset (Space 3), (∀ x ∈ E, ∃ p ∈ P, dist x p ≤ 5*δ) ∧
      (P.card:ℝ)^2 ≤ ((A 0).card:ℝ)*((A 1).card:ℝ)*((A 2).card:ℝ)*((6*C+35)/Δ)^6 := by
  obtain ⟨e,_,haxis,he,hei⟩ := exists_transverse_triple_frame
    (le_of_eq (hv 0)) (le_of_eq (hv 1)) (le_of_eq (hv 2)) hΔ hgram
  have heq : ![v 0,v 1,v 2] = v := by
    funext i
    fin_cases i <;> rfl
  rw [heq] at haxis
  let L := Nat.ceil (3*(C+5)/Δ+1/2)
  have hL : ‖e.symm.toContinuousLinearMap‖*(C+5)+1/2 ≤ (L:ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    have hh := mul_le_mul_of_nonneg_right hei (show 0 ≤ C+5 by linarith)
    calc
      _ ≤ (3/Δ)*(C+5)+1/2 := add_le_add_left hh _
      _ = _ := by ring
  have hsize : 2*(L:ℝ)+1 ≤ (6*C+35)/Δ := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 3*(C+5)/Δ+1/2 by positivity)
    change (L:ℝ) < 3*(C+5)/Δ+1/2+1 at hc
    have hm := mul_lt_mul_of_pos_right hc hΔ
    have hd : (3*(C+5)/Δ)*Δ = 3*(C+5) := div_mul_cancel₀ _ hΔ.ne'
    apply (le_div_iff₀ hΔ).mpr
    nlinarith
  obtain ⟨P,hP,hcard⟩ := physical_three_tube_cover e he v hv haxis E A R hE hδ L hL hcover
  refine ⟨P,hP,?_⟩
  exact hcard.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hsize 6) (by positivity))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ThreeTubeMass
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ThreeTubePullback
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]
theorem three_tube_pullback_mass_sq (μ : Measure X) (f : X → Space 3)
    (v : Fin 3 → Space 3) (hv : ∀ i, ‖v i‖ = 1)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hgram : Δ ≤ Real.sqrt (tripleGram (v 0) (v 1) (v 2)))
    (E : Set X) (A : Fin 3 → Finset X) (R : ℝ)
    (hE : ∀ x ∈ E, ‖f x‖ ≤ R) {δ C H s : ℝ} (hδ : 0 < δ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hball : ∀ p : Space 3, μ (f ⁻¹' ball p (6*δ)) ≤ ENNReal.ofReal (H*(6*δ)^s))
    (hcover : ∀ i : Fin 3, ∀ x ∈ E, ∃ a ∈ A i,
      ‖perpendicularPart (v i) (f x-f a)‖ ≤ C*δ) :
    (μ E).toReal^2 ≤ ((A 0).card:ℝ)*((A 1).card:ℝ)*((A 2).card:ℝ)*
      ((6*C+35)/Δ)^6*(H*(6*δ)^s)^2 := by
  classical
  let A' (i : Fin 3) := (A i).image f
  have hE' : ∀ y ∈ f '' E, ‖y‖ ≤ R := by
    rintro y ⟨x,hx,rfl⟩
    exact hE x hx
  have hc : ∀ i : Fin 3, ∀ y ∈ f '' E, ∃ a ∈ A' i,
      ‖perpendicularPart (v i) (y-a)‖ ≤ C*δ := by
    rintro i y ⟨x,hx,rfl⟩
    obtain ⟨a,ha,ht⟩ := hcover i x hx
    exact ⟨f a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,ht⟩
  obtain ⟨P,hP,hcard⟩ := three_transverse_tube_cover v hv hΔ hΔ1 hgram (f '' E) A' R hE' hδ hC hc
  have hB : 0 ≤ H*(6*δ)^s := by positivity
  have hmass : μ E ≤ ENNReal.ofReal ((P.card:ℝ)*(H*(6*δ)^s)) := by
    calc
      _ ≤ μ (⋃ p ∈ P, f ⁻¹' ball p (6*δ)) := by
        apply measure_mono
        intro x hx
        obtain ⟨p,hp,hd⟩ := hP (f x) ⟨x,hx,rfl⟩
        exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hp,by change dist (f x) p < 6*δ; linarith⟩⟩
      _ ≤ ∑ p ∈ P, μ (f ⁻¹' ball p (6*δ)) := measure_biUnion_finset_le P _
      _ ≤ ∑ _p ∈ P, ENNReal.ofReal (H*(6*δ)^s) := Finset.sum_le_sum (fun p _ => hball p)
      _ = (P.card:ℝ≥0∞)*ENNReal.ofReal (H*(6*δ)^s) := by
        simp only [Finset.sum_const,nsmul_eq_mul]
      _ = _ := by rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hB)] at hreal
  calc
    _ ≤ ((P.card:ℝ)*(H*(6*δ)^s))^2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2
    _ = (P.card:ℝ)^2*(H*(6*δ)^s)^2 := by ring
    _ ≤ ((A' 0).card:ℝ)*((A' 1).card:ℝ)*((A' 2).card:ℝ)*
        ((6*C+35)/Δ)^6*(H*(6*δ)^s)^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ ≤ _ := by gcongr <;> exact Finset.card_image_le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.TripleGramStability
section
namespace OAI
namespace Falconer
open scoped BigOperators
private theorem product_three_difference {a b c d e f ε : ℝ}
    (_ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hd : |d| ≤ 1) (he : |e| ≤ 1) (_hf : |f| ≤ 1)
    (had : |a-d| ≤ ε) (hbe : |b-e| ≤ ε) (hcf : |c-f| ≤ ε) :
    |a*b*c-d*e*f| ≤ 3*ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans had
  have h₁ : |(a-d)*b*c| ≤ ε := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ ε*1*1 := by gcongr
      _ = _ := by ring
  have h₂ : |d*(b-e)*c| ≤ ε := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ 1*ε*1 := by gcongr
      _ = _ := by ring
  have h₃ : |d*e*(c-f)| ≤ ε := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ 1*1*ε := by gcongr
      _ = _ := by ring
  have hi : a*b*c-d*e*f = ((a-d)*b*c+d*(b-e)*c)+d*e*(c-f) := by ring
  rw [hi]
  have hh := (abs_add_le ((a-d)*b*c+d*(b-e)*c) (d*e*(c-f))).trans
    (add_le_add (abs_add_le ((a-d)*b*c) (d*(b-e)*c)) le_rfl)
  linarith
private def determinantTerms (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 6 → ℝ :=
  ![A 0 0*A 1 1*A 2 2,-(A 0 0*A 1 2*A 2 1),-(A 0 1*A 1 0*A 2 2),
    A 0 1*A 1 2*A 2 0,A 0 2*A 1 0*A 2 1,-(A 0 2*A 1 1*A 2 0)]
private theorem determinant_eq_sum (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.det = ∑ i, determinantTerms A i := by
  rw [Matrix.det_fin_three]
  simp only [determinantTerms,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  ring
theorem determinant_three_stability (A B : Matrix (Fin 3) (Fin 3) ℝ) {ε : ℝ}
    (hA : ∀ i j, |A i j| ≤ 1) (hB : ∀ i j, |B i j| ≤ 1)
    (hAB : ∀ i j, |A i j-B i j| ≤ ε) : |A.det-B.det| ≤ 18*ε := by
  have hp (i j k l m n : Fin 3) :
      |A i j*A k l*A m n-B i j*B k l*B m n| ≤ 3*ε :=
    product_three_difference (hA i j) (hA k l) (hA m n)
      (hB i j) (hB k l) (hB m n) (hAB i j) (hAB k l) (hAB m n)
  have ht (i : Fin 6) : |determinantTerms A i-determinantTerms B i| ≤ 3*ε := by
    fin_cases i
    · exact hp 0 0 1 1 2 2
    · change |-(A 0 0*A 1 2*A 2 1)-(-(B 0 0*B 1 2*B 2 1))| ≤ _
      rw [neg_sub_neg,abs_sub_comm]
      exact hp 0 0 1 2 2 1
    · change |-(A 0 1*A 1 0*A 2 2)-(-(B 0 1*B 1 0*B 2 2))| ≤ _
      rw [neg_sub_neg,abs_sub_comm]
      exact hp 0 1 1 0 2 2
    · exact hp 0 1 1 2 2 0
    · exact hp 0 2 1 0 2 1
    · change |-(A 0 2*A 1 1*A 2 0)-(-(B 0 2*B 1 1*B 2 0))| ≤ _
      rw [neg_sub_neg,abs_sub_comm]
      exact hp 0 2 1 1 2 0
  rw [determinant_eq_sum,determinant_eq_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin 6, |determinantTerms A i-determinantTerms B i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 6, 3*ε := Finset.sum_le_sum (fun i _ => ht i)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
theorem gram_three_stability {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Fin 3 → E) {ε : ℝ}
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hclose : ∀ i, ‖u i-v i‖ ≤ ε) :
    |(Matrix.gram ℝ u).det-(Matrix.gram ℝ v).det| ≤ 36*ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hclose 0)
  have hb (a : Fin 3 → E) (ha : ∀ i, ‖a i‖ ≤ 1) (i j : Fin 3) :
      |inner ℝ (a i) (a j)| ≤ 1 := by
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (ha i) (ha j) (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  have hd (i j : Fin 3) : |inner ℝ (u i) (u j)-inner ℝ (v i) (v j)| ≤ 2*ε := by
    have he : inner ℝ (u i) (u j)-inner ℝ (v i) (v j) =
        inner ℝ (u i-v i) (u j)+inner ℝ (v i) (u j-v j) := by
      rw [inner_sub_left,inner_sub_right]
      ring
    rw [he]
    apply (abs_add_le _ _).trans
    have h₁ : |inner ℝ (u i-v i) (u j)| ≤ ε := by
      apply (abs_real_inner_le_norm _ _).trans
      exact (mul_le_mul (hclose i) (hu j) (norm_nonneg _) hε).trans_eq (mul_one _)
    have h₂ : |inner ℝ (v i) (u j-v j)| ≤ ε := by
      apply (abs_real_inner_le_norm _ _).trans
      exact (mul_le_mul (hv i) (hclose j) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    linarith
  have hh := determinant_three_stability (Matrix.gram ℝ u) (Matrix.gram ℝ v)
    (hb u hu) (hb v hv) hd
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SliceTubeGeometry
section
namespace OAI
namespace Falconer
open NormedSpace
variable {d : ℕ}
theorem slice_projected_tube_width (V : Submodule ℝ (Space d)) {w : Sphere d}
    {δ : ℝ} (hδ : δ < 1) (hw : w ∈ directionSliceBand V δ) (x a : Space d) :
    ‖perpendicularPart (normalize (V.starProjection (w:Space d)))
      (V.starProjection x-V.starProjection a)‖ ≤ ‖perpendicularPart (w:Space d) (x-a)‖ := by
  let v := V.starProjection (w:Space d)
  let u := normalize v
  let t := inner ℝ (w:Space d) (x-a)
  let e := perpendicularPart (w:Space d) (x-a)
  have hv : v ≠ 0 := norm_pos_iff.mp
    ((sub_pos.mpr hδ).trans_le (directionSliceBand_projection_lower V hw))
  have hu : ‖u‖ = 1 := norm_normalize hv
  have hperp : perpendicularPart u v = 0 := by
    have hv' : v = ‖v‖ • u := (norm_smul_normalize v).symm
    rw [hv',perpendicularPart_smul]
    simp [perpendicularPart,hu]
  have hsplit : V.starProjection x-V.starProjection a = t • v+V.starProjection e := by
    dsimp [v,t,e,perpendicularPart]
    simp only [map_sub,map_smul]
    module
  change ‖perpendicularPart u (V.starProjection x-V.starProjection a)‖ ≤ ‖e‖
  rw [hsplit]
  have he : perpendicularPart u (t • v+V.starProjection e) = perpendicularPart u (V.starProjection e) := by
    calc
      _ = t • perpendicularPart u v+perpendicularPart u (V.starProjection e) := by
        simp only [perpendicularPart,inner_add_right,inner_smul_right,add_smul]
        module
      _ = _ := by rw [hperp,smul_zero,zero_add]
  rw [he]
  exact (norm_perpendicularPart_le hu _).trans (V.norm_starProjection_apply_le e)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.OrientedSlice
section
namespace OAI
namespace Falconer
open NormedSpace
variable {d m : ℕ}
theorem slice_isometry_normalize (V : Submodule ℝ (Space d))
    (e : V ≃ₗᵢ[ℝ] Space m) (x : V) : e (normalize x) = normalize (e x) := by
  simp only [NormedSpace.normalize,map_smul,e.norm_map]
theorem slice_isometry_perpendicular (V : Submodule ℝ (Space d))
    (e : V ≃ₗᵢ[ℝ] Space m) (w x : V) :
    e (perpendicularPart w x) = perpendicularPart (e w) (e x) := by
  simp only [perpendicularPart,map_sub,map_smul,e.inner_map_map]
theorem exists_oriented_slice_coordinates (V : Submodule ℝ (Space d))
    (hm : Module.finrank ℝ V = m) (hmpos : 0 < m) (w₀ : Space d)
    (hw₀ : V.starProjection w₀ ≠ 0) :
    ∃ e : V ≃ₗᵢ[ℝ] Space m,
      normalize (e (V.orthogonalProjectionOnto w₀)) =
        EuclideanSpace.basisFun (Fin m) ℝ ⟨0,hmpos⟩ := by
  let e₀ := sliceCoordinates V hm
  have hv : e₀ (V.orthogonalProjectionOnto w₀) ≠ 0 := by
    intro hzero
    have hp : V.orthogonalProjectionOnto w₀ = 0 := e₀.injective (by simpa using hzero)
    exact hw₀ (congrArg Subtype.val hp)
  obtain ⟨R,hR⟩ := exists_unit_axis_isometry hmpos (norm_normalize hv)
  refine ⟨e₀.trans R,?_⟩
  change normalize (R (e₀ (V.orthogonalProjectionOnto w₀))) = _
  have hRN (v : Space m) : R (normalize v) = normalize (R v) := by
    simp only [NormedSpace.normalize,map_smul,R.norm_map]
  rw [← hRN]
  exact hR
theorem oriented_slice_direction_distance (V : Submodule ℝ (Space d))
    (e : V ≃ₗᵢ[ℝ] Space m) {w w₀ : Sphere d} {δ δ₀ ρ : ℝ}
    (hδ : δ < 1) (hδ₀ : δ₀ < 1)
    (hw : w ∈ directionSliceBand V δ) (hw₀ : w₀ ∈ directionSliceBand V δ₀)
    (hclose : dist (w:Space d) (w₀:Space d) ≤ ρ) :
    dist (normalize (e (V.orthogonalProjectionOnto (w:Space d))))
      (normalize (e (V.orthogonalProjectionOnto (w₀:Space d)))) ≤ 2*δ+ρ+2*δ₀ := by
  rw [← slice_isometry_normalize V e,← slice_isometry_normalize V e,e.dist_map,dist_eq_norm]
  change ‖normalize (V.starProjection (w:Space d))-
    normalize (V.starProjection (w₀:Space d))‖ ≤ _
  calc
    _ ≤ ‖normalize (V.starProjection (w:Space d))-(w:Space d)‖+
        ‖(w:Space d)-normalize (V.starProjection (w₀:Space d))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2*δ+(‖(w:Space d)-(w₀:Space d)‖+
        ‖(w₀:Space d)-normalize (V.starProjection (w₀:Space d))‖) :=
      add_le_add (directionSliceBand_normalize_error V hδ hw)
        (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ 2*δ+(ρ+2*δ₀) := add_le_add le_rfl
      (add_le_add hclose (by simpa only [norm_sub_rev] using
        directionSliceBand_normalize_error V hδ₀ hw₀))
    _ = _ := by ring
theorem oriented_slice_tube_width (V : Submodule ℝ (Space d))
    (e : V ≃ₗᵢ[ℝ] Space m) {w : Sphere d} {δ : ℝ}
    (hδ : δ < 1) (hw : w ∈ directionSliceBand V δ) (x a : Space d) :
    ‖perpendicularPart (normalize (e (V.orthogonalProjectionOnto (w:Space d))))
      (e (V.orthogonalProjectionOnto x)-e (V.orthogonalProjectionOnto a))‖ ≤
      ‖perpendicularPart (w:Space d) (x-a)‖ := by
  rw [← slice_isometry_normalize V e,← map_sub,← slice_isometry_perpendicular V e,e.norm_map]
  exact slice_projected_tube_width V hδ hw x a
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SliceTripleStability
section
namespace OAI
namespace Falconer
open NormedSpace
variable {d m : ℕ}
theorem gram_slice_isometry (V : Submodule ℝ (Space d))
    (e : V ≃ₗᵢ[ℝ] Space m) (u : Fin 3 → V) :
    (Matrix.gram ℝ (fun i => (u i : Space d))).det =
      (Matrix.gram ℝ (fun i => e (u i))).det := by
  congr 1
  ext i j
  exact (e.inner_map_map (u i) (u j)).symm
theorem slice_triple_gram_stability (V : Submodule ℝ (Space d))
    (e : V ≃ₗᵢ[ℝ] Space m) (w : Fin 3 → Sphere d) {δ : ℝ}
    (hδ : δ < 1) (hw : ∀ i, w i ∈ directionSliceBand V δ) :
    |(Matrix.gram ℝ (fun i => (w i : Space d))).det -
      (Matrix.gram ℝ (fun i => normalize (e (V.orthogonalProjectionOnto (w i : Space d))))).det|
      ≤ 72*δ := by
  let u : Fin 3 → V := fun i => normalize (V.orthogonalProjectionOnto (w i : Space d))
  have hp (i : Fin 3) : V.orthogonalProjectionOnto (w i : Space d) ≠ 0 := by
    intro hz
    have hlo := directionSliceBand_projection_lower V (hw i)
    have he : V.starProjection (w i : Space d) = 0 := congrArg Subtype.val hz
    rw [he,norm_zero] at hlo
    linarith
  have hn (i : Fin 3) : ‖(u i : Space d)‖ ≤ 1 := by
    change ‖normalize (V.orthogonalProjectionOnto (w i : Space d))‖ ≤ 1
    rw [norm_normalize (hp i)]
  have hc (i : Fin 3) : ‖(w i : Space d)-(u i : Space d)‖ ≤ 2*δ := by
    rw [norm_sub_rev]
    exact directionSliceBand_normalize_error V hδ (hw i)
  have hh := gram_three_stability (fun i => (w i : Space d)) (fun i => (u i : Space d))
    (fun i => (sphere_norm (w i)).le) hn hc
  rw [gram_slice_isometry V e u] at hh
  have he : (fun i => e (u i)) =
      (fun i => normalize (e (V.orthogonalProjectionOnto (w i : Space d)))) := by
    funext i
    exact slice_isometry_normalize V e _
  rw [he] at hh
  linarith
theorem slice_triple_gram_lower (V : Submodule ℝ (Space d))
    (e : V ≃ₗᵢ[ℝ] Space 3) (w : Fin 3 → Sphere d) {δ Δ : ℝ}
    (hδ : δ < 1) (hw : ∀ i, w i ∈ directionSliceBand V δ)
    (hΔ : 0 ≤ Δ)
    (hgram : 2*Δ ≤ Real.sqrt ((Matrix.gram ℝ (fun i => (w i : Space d))).det))
    (hsmall : 72*δ ≤ 3*Δ^2) :
    Δ ≤ Real.sqrt ((Matrix.gram ℝ (fun i =>
      normalize (e (V.orthogonalProjectionOnto (w i : Space d))))).det) := by
  have hg0 : 0 ≤ (Matrix.gram ℝ (fun i => (w i : Space d))).det :=
    (Matrix.posSemidef_gram ℝ _).det_nonneg
  have hs0 : 0 ≤ (Matrix.gram ℝ (fun i =>
      normalize (e (V.orthogonalProjectionOnto (w i : Space d))))).det :=
    (Matrix.posSemidef_gram ℝ _).det_nonneg
  have hs := slice_triple_gram_stability V e w hδ hw
  have hsq := Real.sq_sqrt hg0
  have hsq' := Real.sq_sqrt hs0
  have hlow := (abs_le.mp hs).2
  have hroot := Real.sqrt_nonneg ((Matrix.gram ℝ (fun i =>
      normalize (e (V.orthogonalProjectionOnto (w i : Space d))))).det)
  nlinarith [Real.sqrt_nonneg ((Matrix.gram ℝ (fun i => (w i : Space d))).det)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SliceThreeTubeMass
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem slice_three_tube_mass_sq (μ : Measure (Space d))
    (V : Submodule ℝ (Space d)) (e : V ≃ₗᵢ[ℝ] Space 3)
    (w : Fin 3 → Sphere d) {η Δ : ℝ} (hη : η < 1)
    (hband : ∀ i, w i ∈ directionSliceBand V η)
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hgram : 2*Δ ≤ Real.sqrt ((Matrix.gram ℝ (fun i => (w i : Space d))).det))
    (herror : 72*η ≤ 3*Δ^2)
    (E : Set (Space d)) (A : Fin 3 → Finset (Space d)) (R : ℝ)
    (hE : ∀ x ∈ E, ‖x‖ ≤ R) {δ C H s : ℝ} (hδ : 0 < δ)
    (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hball : ∀ p : Space 3, μ {x | dist (e (V.orthogonalProjectionOnto x)) p < 6*δ} ≤
      ENNReal.ofReal (H*(6*δ)^s))
    (hcover : ∀ i : Fin 3, ∀ x ∈ E, ∃ a ∈ A i,
      ‖perpendicularPart (w i : Space d) (x-a)‖ ≤ C*δ) :
    (μ E).toReal^2 ≤ ((A 0).card:ℝ)*((A 1).card:ℝ)*((A 2).card:ℝ)*
      ((6*C+35)/Δ)^6*(H*(6*δ)^s)^2 := by
  let f : Space d → Space 3 := fun x => e (V.orthogonalProjectionOnto x)
  let v : Fin 3 → Space 3 := fun i => normalize (f (w i))
  have hv (i : Fin 3) : ‖v i‖ = 1 := by
    have hp : V.orthogonalProjectionOnto (w i : Space d) ≠ 0 := by
      intro hz
      have hh := directionSliceBand_projection_lower V (hband i)
      have he : V.starProjection (w i : Space d) = 0 := congrArg Subtype.val hz
      rw [he,norm_zero] at hh
      linarith
    exact norm_normalize (fun hz => hp (e.injective (by simpa only [map_zero] using hz)))
  have hg : Δ ≤ Real.sqrt (tripleGram (v 0) (v 1) (v 2)) := by
    have hh := slice_triple_gram_lower V e w hη hband hΔ.le hgram herror
    have he : ![v 0,v 1,v 2] = v := by ext i; fin_cases i <;> rfl
    change Δ ≤ Real.sqrt (Matrix.gram ℝ ![v 0,v 1,v 2]).det
    rw [he]
    exact hh
  have hnE : ∀ x ∈ E, ‖f x‖ ≤ R := by
    intro x hx
    exact ((e.norm_map _).le.trans (V.norm_orthogonalProjectionOnto_apply_le x)).trans (hE x hx)
  apply three_tube_pullback_mass_sq μ f v hv hΔ hΔ1 hg E A R hnE hδ hC hH hball
  intro i x hx
  obtain ⟨a,ha,ht⟩ := hcover i x hx
  exact ⟨a,ha,(oriented_slice_tube_width V e hη (hband i) x a).trans ht⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.EndpointSliceObstruction
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem endpoint_slice_obstruction (μ : Measure (Space d))
    (V : Submodule ℝ (Space d)) (e : V ≃ₗᵢ[ℝ] Space 3)
    (w : Fin 3 → Sphere d) {η δ a κ C s : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hη : η < 1) (hband : ∀ i, w i ∈ directionSliceBand V η)
    (hgram : 2*δ^a ≤ Real.sqrt ((Matrix.gram ℝ (fun i => (w i : Space d))).det))
    (herror : 72*η ≤ 3*(δ^a)^2)
    (hbudget : (δ^(-1-κ))^3*((6*C+35)/δ^a)^6*(δ^(-κ)*(6*δ)^s)^2 < (δ^κ)^2)
    (E : Set (Space d)) (A : Fin 3 → Finset (Space d)) (R : ℝ)
    (hE : ∀ x ∈ E, ‖x‖ ≤ R)
    (hball : ∀ p : Space 3, μ {x | dist (e (V.orthogonalProjectionOnto x)) p < 6*δ} ≤
      ENNReal.ofReal (δ^(-κ)*(6*δ)^s))
    (hcover : ∀ i : Fin 3, ∀ x ∈ E, ∃ b ∈ A i,
      ‖perpendicularPart (w i : Space d) (x-b)‖ ≤ C*δ)
    (hcard : ∀ i, ((A i).card:ℝ) ≤ δ^(-1-κ))
    (hmass : δ^κ ≤ (μ E).toReal) : False := by
  have hΔ : 0 < δ^a := Real.rpow_pos_of_pos hδ a
  have hΔ1 : δ^a ≤ 1 := Real.rpow_le_one hδ.le hδ1 ha
  have hm := slice_three_tube_mass_sq μ V e w hη hband hΔ hΔ1 hgram herror
    E A R hE hδ hC (Real.rpow_nonneg hδ.le _) hball hcover
  have hc : ((A 0).card:ℝ)*((A 1).card:ℝ)*((A 2).card:ℝ) ≤ (δ^(-1-κ))^3 := by
    calc
      _ ≤ δ^(-1-κ)*δ^(-1-κ)*δ^(-1-κ) := by gcongr <;> apply hcard
      _ = _ := by ring
  have hup : (μ E).toReal^2 ≤
      (δ^(-1-κ))^3*((6*C+35)/δ^a)^6*(δ^(-κ)*(6*δ)^s)^2 := by
    apply hm.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
  have hlo := pow_le_pow_left₀ (Real.rpow_nonneg hδ.le κ) hmass 2
  exact (not_lt_of_ge (hlo.trans hup)) hbudget
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.EndpointChartObstruction
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {n : ℕ}
theorem endpoint_chart_incidence_obstruction
    (α : Measure (Space (n+1))) (β : Measure (Space n))
    [IsFiniteMeasure α] [IsFiniteMeasure β]
    (V : Submodule ℝ (Space (n+1))) (e : V ≃ₗᵢ[ℝ] Space 3)
    (E : Set (Space (n+1) × Space n)) (hE : MeasurableSet E)
    (G : Set (Space n × Space n)) (hG : MeasurableSet G)
    (J : Space n → Finset (Space (n+1)))
    {δ η a κ C s R M b : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : 0 ≤ a) (hC : 0 ≤ C) (hη : η < 1)
    (hM : 0 < M) (hb : 0 < b)
    (hα : α univ ≤ ENNReal.ofReal M) (hβ : β univ ≤ ENNReal.ofReal M)
    (hchart : ∀ u ∈ E, ‖u.2‖ ≤ 1)
    (hbounded : ∀ u ∈ E, ‖u.1‖ ≤ R)
    (hband : ∀ u ∈ E, gnomonicChart u.2 ∈ directionSliceBand V η)
    (hball : ∀ p : Space 3, α {x | dist (e (V.orthogonalProjectionOnto x)) p < 6*δ} ≤
      ENNReal.ofReal (δ^(-κ)*(6*δ)^s))
    (hcover : ∀ u ∈ E, ∃ v ∈ J u.2,
      ‖perpendicularPart (gnomonicChart u.2 : Space (n+1)) (u.1-v)‖ ≤ C*δ)
    (hcard : ∀ p, ((J p).card:ℝ) ≤ δ^(-1-κ))
    (hbad : (β.prod (β.prod β)) (badChartTriples G (2*δ^a))+
      2*β univ*(β.prod β) Gᶜ ≤ ENNReal.ofReal (b^3/(4*M^3)))
    (hmass : δ^κ ≤ b^3/(2*M^5))
    (herror : 72*η ≤ 3*(δ^a)^2)
    (hbudget : (δ^(-1-κ))^3*((6*C+35)/δ^a)^6*(δ^(-κ)*(6*δ)^s)^2 < (δ^κ)^2) :
    (α.prod β) E < ENNReal.ofReal b := by
  classical
  by_contra! hI
  obtain ⟨w,hvol,_,_,hcommon⟩ := exists_transverse_common_chart_triple α β E hE hchart
    G hG (2*δ^a) hM hb hα hβ hI hbad
  let Q : Set (Space (n+1)) := {x | (x,w) ∈ commonTripleRelation E}
  let v : Fin 3 → Sphere (n+1) := ![gnomonicChart w.1,gnomonicChart w.2.1,gnomonicChart w.2.2]
  let L : Fin 3 → Finset (Space (n+1)) := ![J w.1,J w.2.1,J w.2.2]
  have hQ (x : Space (n+1)) (hx : x ∈ Q) :
      (x,w.1) ∈ E ∧ (x,w.2.1) ∈ E ∧ (x,w.2.2) ∈ E := hx
  have hn : Q.Nonempty := by
    by_contra hn
    have he : Q = ∅ := not_nonempty_iff_eq_empty.mp hn
    change ENNReal.ofReal (b^3/(2*M^5)) < α Q at hcommon
    rw [he,measure_empty] at hcommon
    exact not_lt_of_ge (bot_le : (0 : ℝ≥0∞) ≤ _) hcommon
  obtain ⟨x,hx⟩ := hn
  have hvband : ∀ i, v i ∈ directionSliceBand V η := by
    intro i
    fin_cases i
    · exact hband (x,w.1) (hQ x hx).1
    · exact hband (x,w.2.1) (hQ x hx).2.1
    · exact hband (x,w.2.2) (hQ x hx).2.2
  have hvgram : 2*δ^a ≤ Real.sqrt ((Matrix.gram ℝ (fun i => (v i : Space (n+1)))).det) := hvol
  have hQbound : ∀ y ∈ Q, ‖y‖ ≤ R := fun y hy => hbounded (y,w.1) (hQ y hy).1
  have hQcover : ∀ i : Fin 3, ∀ y ∈ Q, ∃ c ∈ L i,
      ‖perpendicularPart (v i : Space (n+1)) (y-c)‖ ≤ C*δ := by
    intro i y hy
    fin_cases i
    · exact hcover (y,w.1) (hQ y hy).1
    · exact hcover (y,w.2.1) (hQ y hy).2.1
    · exact hcover (y,w.2.2) (hQ y hy).2.2
  have hLcard : ∀ i, ((L i).card:ℝ) ≤ δ^(-1-κ) := by
    intro i
    fin_cases i
    · exact hcard w.1
    · exact hcard w.2.1
    · exact hcard w.2.2
  have hQmass : δ^κ ≤ (α Q).toReal := hmass.trans (by
    have hh := ENNReal.toReal_mono (measure_ne_top α Q) hcommon.le
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ b^3/(2*M^5))] using hh)
  exact endpoint_slice_obstruction α V e v hδ hδ1 ha hC hη hvband hvgram herror hbudget
    Q L R hQbound hball hQcover hLcard hQmass
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.GnomonicPrunedLaw
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n h : ℕ}
lemma gaussianDirectionGood_measurable_fixed {d : ℕ} {ι : Type*} [Fintype ι]
    (ν : Measure (Sphere d)) [SFinite ν] (δ : ℝ) (r : ι → ℝ)
    (T : ι → ℝ≥0∞) (M : ℝ≥0∞) (A : Fin h → Space d) :
    MeasurableSet (gaussianDirectionGood ν δ r T M A) := by
  let f : Sphere d → (Fin h → Space d) × Sphere d := fun w => (A,w)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  have hj : MeasurableSet {p : (Fin h → Space d) × Sphere d |
      p.2 ∈ gaussianDirectionGood ν δ r T M p.1} :=
    gaussianDirectionGood_measurable_joint (h := h) ν δ r T M
  change MeasurableSet (f ⁻¹' {p : (Fin h → Space d) × Sphere d |
    p.2 ∈ gaussianDirectionGood ν δ r T M p.1})
  exact hj.preimage hf
public instance gaussianChartSliceMeasure_finite (ν₀ : Measure (Space n)) [IsFiniteMeasure ν₀]
    (A : Fin h → Space (n+1)) (δ : ℝ) :
    IsFiniteMeasure (gaussianChartSliceMeasure ν₀ A δ) := by
  refine ⟨?_⟩
  change ENNReal.ofReal (δ^(-(h:ℝ)))*(ν₀.restrict (gnomonicChart ⁻¹' gaussianDirectionBand A δ)) univ < ∞
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
theorem gnomonic_restricted_slice_map (ν₀ : Measure (Space n))
    (A : Fin h → Space (n+1)) (δ : ℝ) (D : Set (Sphere (n+1)))
    (hD : MeasurableSet D) :
    Measure.map gnomonicChart
      ((gaussianChartSliceMeasure ν₀ A δ).restrict (gnomonicChart ⁻¹' D)) =
      (gaussianDirectionSliceMeasure (Measure.map gnomonicChart ν₀) A δ).restrict D := by
  rw [← Measure.restrict_map (gnomonicChart_continuous n).measurable hD,
    gaussianChartSlice_map]
theorem gnomonic_restricted_slice_mass (ν₀ : Measure (Space n))
    (A : Fin h → Space (n+1)) (δ : ℝ) (D : Set (Sphere (n+1)))
    (hD : MeasurableSet D) :
    ((gaussianChartSliceMeasure ν₀ A δ).restrict (gnomonicChart ⁻¹' D)) univ =
      ((gaussianDirectionSliceMeasure (Measure.map gnomonicChart ν₀) A δ).restrict D) univ := by
  rw [← gnomonic_restricted_slice_map ν₀ A δ D hD,
    Measure.map_apply (gnomonicChart_continuous n).measurable MeasurableSet.univ,
    preimage_univ]
theorem gnomonic_incidence_transport {X : Type*} [MeasurableSpace X]
    (α : Measure X) (β : Measure (Space n)) [SFinite α] [SFinite β]
    (E : Set (X × Sphere (n+1))) (hE : MeasurableSet E) :
    (α.prod β) {p | (p.1,gnomonicChart p.2) ∈ E} =
      (α.prod (Measure.map gnomonicChart β)) E := by
  have hm : Measurable (Prod.map (id : X → X) (gnomonicChart : Space n → Sphere (n+1))) :=
    measurable_id.prodMap (gnomonicChart_continuous n).measurable
  have hmap : Measure.map (Prod.map (id : X → X) gnomonicChart) (α.prod β) =
      α.prod (Measure.map gnomonicChart β) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map α β measurable_id (gnomonicChart_continuous n).measurable).symm
  rw [← hmap,Measure.map_apply hm hE]
  rfl
theorem gnomonic_pruned_mass (ν₀ : Measure (Space n)) [IsFiniteMeasure ν₀]
    {ι : Type*} [Fintype ι] (A : Fin h → Space (n+1)) (δ : ℝ)
    (r : ι → ℝ) (T : ι → ℝ≥0∞) (M : ℝ≥0∞) :
    ((gaussianChartSliceMeasure ν₀ A δ).restrict
      (gnomonicChart ⁻¹' gaussianDirectionGood (Measure.map gnomonicChart ν₀) δ r T M A))
      univ ≤ M := by
  have hD : MeasurableSet (gaussianDirectionGood (Measure.map gnomonicChart ν₀) δ r T M A) :=
    gaussianDirectionGood_measurable_fixed (Measure.map (gnomonicChart : Space n → Sphere (n+1)) ν₀) δ r T M A
  rw [gnomonic_restricted_slice_mass ν₀ A δ _ hD]
  exact gaussianDirectionGood_mass (Measure.map gnomonicChart ν₀) δ r T M A
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.EndpointChartSelection
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n h : ℕ} {X : Type*} [MeasurableSpace X]
theorem restricted_chart_exceptional_triples
    (ν₀ : Measure (Space n)) [IsFiniteMeasure ν₀]
    (A : Fin h → Space (n+1)) (δ : ℝ) (D : Set (Space n))
    (G : Set (Space n × Space n)) (W : ℝ)
    {M P T : ℝ≥0∞}
    (hmass : ((gaussianChartSliceMeasure ν₀ A δ).restrict D) univ ≤ M)
    (hpair : ((gaussianChartSliceMeasure ν₀ A δ).prod
      (gaussianChartSliceMeasure ν₀ A δ)) Gᶜ ≤ P)
    (htriple : ((gaussianChartSliceMeasure ν₀ A δ).prod
      ((gaussianChartSliceMeasure ν₀ A δ).prod (gaussianChartSliceMeasure ν₀ A δ)))
      (badChartTriples G W) ≤ T) :
    let β := (gaussianChartSliceMeasure ν₀ A δ).restrict D
    (β.prod (β.prod β)) (badChartTriples G W)+2*β univ*(β.prod β) Gᶜ ≤ T+2*M*P := by
  intro β
  have hβ : β ≤ gaussianChartSliceMeasure ν₀ A δ := Measure.restrict_le_self
  have hp : (β.prod β) Gᶜ ≤ P := (Measure.prod_mono hβ hβ _).trans hpair
  have ht : (β.prod (β.prod β)) (badChartTriples G W) ≤ T :=
    (Measure.prod_mono hβ (Measure.prod_mono hβ hβ) _).trans htriple
  exact add_le_add ht (mul_le_mul' (mul_le_mul' le_rfl hmass) hp)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SliceBallTransfer
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianKernelCoordinates
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
variable {d h : ℕ}
theorem gaussian_point_kernel_pair_distance (A : Fin h → Space d) (z : Space h)
    {K r s : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    {x y : Space d} (hx : x ∈ gaussianPointBand A z r) (hy : y ∈ gaussianPointBand A z r)
    (hxy : ‖(gaussianRowMap A).ker.starProjection x-
      (gaussianRowMap A).ker.starProjection y‖ ≤ s) :
    ‖x-y‖ ≤ s+K*((h:ℝ)*(2*r)) := by
  have he : x-y = (gaussianRowMap A).ker.starProjection (x-y)+
      (gaussianRowMap A).kerᗮ.starProjection (x-y) := by
    rw [Submodule.starProjection_orthogonal_val]
    abel
  calc
    _ ≤ ‖(gaussianRowMap A).ker.starProjection (x-y)‖+
        ‖(gaussianRowMap A).kerᗮ.starProjection (x-y)‖ := by
      conv_lhs => rw [he]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add (by simpa only [map_sub] using hxy)
      (gaussian_point_band_kernel_difference A z hK hbound hx hy)
theorem gaussian_direction_kernel_normalize_error (A : Fin h → Space d)
    {K r : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    (hr : K*((h:ℝ)*r) < 1) {w : Sphere d} (hw : w ∈ gaussianDirectionBand A r) :
    ‖normalize ((gaussianRowMap A).ker.starProjection (w:Space d))-(w:Space d)‖ ≤
      2*(K*((h:ℝ)*r)) :=
  directionSliceBand_normalize_error _ hr (gaussian_direction_band_kernel_distance A hK hbound hw)
theorem gaussian_direction_kernel_nonzero (A : Fin h → Space d)
    {K r : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    (hr : K*((h:ℝ)*r) < 1) {w : Sphere d} (hw : w ∈ gaussianDirectionBand A r) :
    (gaussianRowMap A).ker.starProjection (w:Space d) ≠ 0 := by
  apply norm_pos_iff.mp
  exact (sub_pos.mpr hr).trans_le (directionSliceBand_projection_lower _
    (gaussian_direction_band_kernel_distance A hK hbound hw))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianTubeGeometry
section
namespace OAI
namespace Falconer
variable {d h : ℕ}
theorem gaussian_active_anchor (A : Fin h → Space d) (z : Space h)
    {w : Sphere d} {x a : Space d} {δ ε L M : ℝ} (_hM : 0 ≤ M)
    (hA : ∀ i, ‖A i‖ ≤ M) (hw : w ∈ gaussianDirectionBand A δ)
    (hx : x ∈ gaussianPointBand A z δ)
    (htube : ‖perpendicularPart (w:Space d) (x-a)‖ ≤ ε)
    (hlength : |inner ℝ (w:Space d) (x-a)| ≤ L) :
    a ∈ gaussianPointBand A z (δ+L*δ+ε*M) := by
  let t := inner ℝ (w:Space d) (x-a)
  let e := perpendicularPart (w:Space d) (x-a)
  have he : a = x-t • (w:Space d)-e := by dsimp [t,e,perpendicularPart]; module
  intro i
  have hi : inner ℝ a (A i)-z i =
      (inner ℝ x (A i)-z i)-t*inner ℝ (w:Space d) (A i)-inner ℝ e (A i) := by
    rw [he,inner_sub_left,inner_sub_left,real_inner_smul_left]
    ring
  have ht : |t*inner ℝ (w:Space d) (A i)| ≤ L*δ := by
    rw [abs_mul]
    exact mul_le_mul hlength (hw i) (abs_nonneg _) ((abs_nonneg _).trans hlength)
  have hp : |inner ℝ e (A i)| ≤ ε*M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul htube (hA i) (norm_nonneg _)
      ((norm_nonneg _).trans htube))
  rw [hi]
  exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
    (add_le_add (add_le_add (hx i) ht) hp)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianActiveCover
section
namespace OAI
namespace Falconer
open Set NormedSpace
open scoped ENNReal
variable {d h : ℕ} {ι : Type*}
public noncomputable def gaussianActiveAnchors (A : Fin h → Space d) (z : Space h)
    (J : Finset ι) (a : ι → Space d) (R : ℝ) : Finset ι := by
  classical
  exact J.filter (fun i => a i ∈ gaussianPointBand A z R)
theorem gaussianActiveAnchors_card (A : Fin h → Space d) (z : Space h)
    (J : Finset ι) (a : ι → Space d) (R : ℝ) :
    (gaussianActiveAnchors A z J a R).card = gaussianActiveAnchorCount A J a R z := rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CappedActiveCover
section
namespace OAI
namespace Falconer
open Set NormedSpace
open scoped ENNReal
variable {d h m : ℕ} {κ : Type*}
public noncomputable def cappedActiveAnchors (A : Fin h → Space d) (z : Space h)
    (J : Finset κ) (a : κ → Space d) (R t : ℝ) : Finset κ :=
  if ((gaussianActiveAnchors A z J a R).card : ℝ) ≤ t then
    gaussianActiveAnchors A z J a R else ∅
theorem cappedActiveAnchors_card (A : Fin h → Space d) (z : Space h)
    (J : Finset κ) (a : κ → Space d) (R : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((cappedActiveAnchors A z J a R t).card : ℝ) ≤ t := by
  unfold cappedActiveAnchors
  split_ifs with hc
  · exact hc
  · simpa only [Finset.card_empty,Nat.cast_zero] using ht
theorem cappedActiveAnchors_eq (A : Fin h → Space d) (z : Space h)
    (J : Finset κ) (a : κ → Space d) (R : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hc : (gaussianActiveAnchorCount A J a R z : ℝ≥0∞) ≤ ENNReal.ofReal t) :
    cappedActiveAnchors A z J a R t = gaussianActiveAnchors A z J a R := by
  apply if_pos
  apply (ENNReal.ofReal_le_ofReal_iff ht).mp
  simpa only [ENNReal.ofReal_natCast,gaussianActiveAnchors_card] using hc
theorem gaussian_capped_coordinate_cover
    (A : Fin h → Space d) (z : Space h)
    (e : (gaussianRowMap A).ker ≃ₗᵢ[ℝ] Space m)
    (E : Set (Space d × Sphere d)) (J : Sphere d → Finset κ) (a : κ → Space d)
    {δ ε D M K t : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (hA : ∀ i, ‖A i‖ ≤ M)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    (hsmall : K*((h:ℝ)*δ) < 1)
    (hbounded : ∀ u ∈ E, ‖u.1‖ ≤ D)
    (hanchor : ∀ w, ∀ i ∈ J w, ‖a i‖ ≤ D)
    (hcover : ∀ u ∈ E, ∃ i ∈ J u.2, ‖perpendicularPart (u.2:Space d) (u.1-a i)‖ ≤ ε)
    {x : Space d} {w : Sphere d}
    (hx : x ∈ gaussianPointBand A z δ) (hw : w ∈ gaussianDirectionBand A δ)
    (hE : ((A,z),(x,w)) ∈ gaussianActiveRelation E J a (δ+(2*D)*δ+ε*M) (ENNReal.ofReal t) true) :
    ∃ i ∈ cappedActiveAnchors A z (J w) a (δ+(2*D)*δ+ε*M) t,
      ‖perpendicularPart (normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d))))
        (e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)-
          e ((gaussianRowMap A).ker.orthogonalProjectionOnto (a i)))‖ ≤ ε := by
  classical
  obtain ⟨i,hi,hperp⟩ := hcover (x,w) hE.1
  have hlength := bounded_anchor_longitudinal (w := w) (hbounded (x,w) hE.1) (hanchor w i hi)
  have hactive : i ∈ gaussianActiveAnchors A z (J w) a (δ+(2*D)*δ+ε*M) :=
    Finset.mem_filter.mpr ⟨hi,gaussian_active_anchor A z hM hA hw hx hperp hlength⟩
  refine ⟨i,?_,?_⟩
  · rw [cappedActiveAnchors_eq A z (J w) a _ ht hE.2]
    exact hactive
  · exact (oriented_slice_tube_width (gaussianRowMap A).ker e hsmall
      (gaussian_direction_band_kernel_distance A hK hbound hw) x (a i)).trans hperp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CappedOriginalCover
section
namespace OAI
namespace Falconer
open Set
open scoped ENNReal
variable {d h : ℕ} {ι : Type*}
theorem gaussian_capped_original_cover
    (A : Fin h → Space d) (z : Space h)
    (E : Set (Space d × Sphere d)) (J : Sphere d → Finset ι) (a : ι → Space d)
    {δ ε D M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hA : ∀ i, ‖A i‖ ≤ M)
    (hbounded : ∀ u ∈ E, ‖u.1‖ ≤ D)
    (hanchor : ∀ w, ∀ i ∈ J w, ‖a i‖ ≤ D)
    (hcover : ∀ u ∈ E, ∃ i ∈ J u.2, ‖perpendicularPart (u.2:Space d) (u.1-a i)‖ ≤ ε)
    {x : Space d} {w : Sphere d}
    (hx : x ∈ gaussianPointBand A z δ) (hw : w ∈ gaussianDirectionBand A δ)
    (hE : ((A,z),(x,w)) ∈ gaussianActiveRelation E J a (δ+(2*D)*δ+ε*M) (ENNReal.ofReal t) true) :
    ∃ c ∈ (cappedActiveAnchors A z (J w) a (δ+(2*D)*δ+ε*M) t).image a,
      ‖perpendicularPart (w:Space d) (x-c)‖ ≤ ε := by
  classical
  obtain ⟨i,hi,hperp⟩ := hcover (x,w) hE.1
  have hlength := bounded_anchor_longitudinal (w := w) (hbounded (x,w) hE.1) (hanchor w i hi)
  have hactive : i ∈ gaussianActiveAnchors A z (J w) a (δ+(2*D)*δ+ε*M) :=
    Finset.mem_filter.mpr ⟨hi,gaussian_active_anchor A z hM hA hw hx hperp hlength⟩
  have hi' : i ∈ cappedActiveAnchors A z (J w) a (δ+(2*D)*δ+ε*M) t := by
    rw [cappedActiveAnchors_eq A z (J w) a _ ht hE.2]
    exact hactive
  exact ⟨a i,Finset.mem_image.mpr ⟨i,hi',rfl⟩,hperp⟩
theorem capped_original_cover_card
    (A : Fin h → Space d) (z : Space h) (J : Finset ι) (a : ι → Space d)
    (R : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (((cappedActiveAnchors A z J a R t).image a).card:ℝ) ≤ t := by
  classical
  exact (Nat.cast_le.mpr Finset.card_image_le).trans (cappedActiveAnchors_card A z J a R ht)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.PlanarChartRepair
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def boundedPlanarPoint (x : Space 2) : Space 2 :=
  if ‖x‖ ≤ 1/4 then x else 0
public noncomputable def chartedPlanarDirection (w : Space 2) : Space 2 :=
  if ‖w‖ = 1 ∧ dist w (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4 then w
  else EuclideanSpace.basisFun (Fin 2) ℝ 0
theorem boundedPlanarPoint_measurable : Measurable boundedPlanarPoint := by
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_id measurable_const
theorem chartedPlanarDirection_measurable : Measurable chartedPlanarDirection := by
  have hn : Measurable (fun w : Space 2 => ‖w‖) := continuous_norm.measurable
  have hd : Measurable (fun w : Space 2 => dist w (EuclideanSpace.basisFun (Fin 2) ℝ 0)) :=
    (continuous_id.dist continuous_const).measurable
  have hQ : MeasurableSet {w : Space 2 | ‖w‖ = 1 ∧
      dist w (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4} :=
    (measurableSet_eq_fun hn measurable_const).inter
      (measurableSet_le hd measurable_const)
  exact Measurable.ite hQ measurable_id measurable_const
theorem boundedPlanarPoint_norm (x : Space 2) : ‖boundedPlanarPoint x‖ ≤ 1/4 := by
  unfold boundedPlanarPoint
  split_ifs with hx
  · exact hx
  · simp
theorem chartedPlanarDirection_unit (w : Space 2) : ‖chartedPlanarDirection w‖ = 1 := by
  unfold chartedPlanarDirection
  split_ifs with hw
  · exact hw.1
  · exact (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
theorem chartedPlanarDirection_chart (w : Space 2) :
    dist (chartedPlanarDirection w) (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4 := by
  unfold chartedPlanarDirection
  split_ifs with hw
  · exact hw.2
  · simp
theorem boundedPlanarPoint_eq {x : Space 2} (hx : ‖x‖ ≤ 1/4) : boundedPlanarPoint x = x :=
  if_pos hx
theorem chartedPlanarDirection_eq {w : Space 2}
    (hw : ‖w‖ = 1 ∧ dist w (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4) :
    chartedPlanarDirection w = w := if_pos hw
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PlanarGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Topology
open scoped Classical
theorem planar_measure_projection_gain
    (hpublished : PublishedPlanarFurstenberg) {b f : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/2) (hbf : b < f) (hf : f < 1) (C : ℝ) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (X W : Type) [MeasurableSpace X] [MeasurableSpace W]
      (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure W)
      (p : X → Space 2) (m : W → ℝ) (E : X → W → Prop),
      Measurable p → Measurable m → MeasurableSet {z : X × W | E z.1 z.2} →
      (∀ x, |p x 0| ≤ 1/4 ∧ |p x 1| ≤ 1/4) → (∀ w, |m w| ≤ 1/2) →
      (∀ c r, δ ≤ r → (μ : Measure X).real {x | dist (p x) c ≤ r} ≤ δ^(-η)*r^f) →
      (∀ a r, δ ≤ r → (ν : Measure W).real {w | |m w-a| ≤ r} ≤ δ^(-η)*r^b) →
    ∀ A : W → Finset ℝ,
      (∀ w, ((A w).card : ℝ) ≤ δ^(-b-η)) →
      (∀ x w, E x w → ∃ a ∈ A w, |p x 1-m w*p x 0-a| ≤ C*δ) →
      (∫ w, ∫ x, if E x w then (1 : ℝ) else 0 ∂(μ : Measure X) ∂(ν : Measure W)) ≤ δ^η := by
  obtain ⟨ε, δF, hε, hδF, _, hObs⟩ :=
    planar_measure_incidence_obstruction hpublished hb hb' hbf hf
  obtain ⟨J, hJ⟩ := exists_nat_ge (C+2)
  let η := min (ε/100) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hηε : η ≤ ε/100 := min_le_left _ _
  have hmargin : 4*η < ε := by linarith
  have hready := eventually_planarSamplingReady (f := f) hb hη hη1 hmargin J
  obtain ⟨δ₁, hδ₁, hδready⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset' (show (0 : ℝ) < 1 by norm_num)).mp hready
  refine ⟨η, min δF δ₁, hη, lt_min hδF hδ₁, ?_⟩
  intro δ hδ hδsmall X W _ _ μ ν p m E hp hm hE hpchart hmchart hpball hmball A hA hcover
  have hr : PlanarSamplingReady δ b f η ε J := hδready ⟨hδ, hδsmall.trans_le (min_le_right _ _)⟩
  have hδ1 : δ ≤ 1 := hr.scale_small.trans (by norm_num)
  obtain ⟨hn, hnsize, hnsize'⟩ := sampling_ceil_size hδ hδ1 hb.le
  obtain ⟨hl, hlsize, hlsize'⟩ := sampling_ceil_size hδ hδ1 (hb.trans hbf).le
  by_contra hnot
  have hmean : δ^η ≤ (∫ w, ∫ x, if E x w then (1 : ℝ) else 0
      ∂(μ : Measure X) ∂(ν : Measure W)) := (lt_of_not_ge hnot).le
  apply hObs δ hδ (hδsmall.trans_le (min_le_left _ _)) X W μ ν p m E hp hm hE hpchart hmchart
    (δ^(-η)) (-10*Real.log δ) (δ^η) (Nat.ceil (δ^(-b))) (Nat.ceil (δ^(-f)))
    (Nat.ceil (δ⁻¹+1)) (Nat.ceil δ⁻¹) J A
    (Real.rpow_nonneg hδ.le _) hr.budget (Real.rpow_pos_of_pos hδ _) hn hl
    (Nat.le_ceil _) (Nat.le_ceil _) hnsize hnsize' hlsize hlsize' hpball hmball
    hmean hr.tail hr.point_loss hr.direction_loss hr.count
  · intro w
    calc
      (((A w).card * (2*J+1) : ℕ) : ℝ) = ((A w).card : ℝ)*(2*J+1) := by norm_cast
      _ ≤ δ^(-b-η)*(2*J+1) := mul_le_mul_of_nonneg_right (hA w) (by positivity)
      _ ≤ δ^(-b-ε/4) := hr.cover
  · intro x w hx
    obtain ⟨a, ha, he⟩ := hcover x w hx
    refine ⟨a, ha, he.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith : C ≤ (J : ℝ)-2) hδ.le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.PlanarUnitTubeGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Topology
open scoped Classical
theorem planar_unit_tube_gain
    (hpublished : PublishedPlanarFurstenberg) {b f : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/2) (hbf : b < f) (hf : f < 1) (C : ℝ) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (X W : Type) [MeasurableSpace X] [MeasurableSpace W]
      (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure W)
      (p : X → Space 2) (q : W → Space 2) (E : X → W → Prop),
      Measurable p → Measurable q → MeasurableSet {z : X × W | E z.1 z.2} →
      (∀ x, ‖p x‖ ≤ 1/4) → (∀ w, ‖q w‖ = 1) →
      (∀ w, dist (q w) (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4) →
      (∀ c r, δ ≤ r → (μ : Measure X).real {x | dist (p x) c ≤ r} ≤ δ^(-η)*r^f) →
      (∀ c r, δ ≤ r → (ν : Measure W).real {w | dist (q w) c ≤ 2*r} ≤ δ^(-η)*r^b) →
    ∀ (κ : Type) (J : W → Finset κ) (a : κ → Space 2),
      (∀ w, ((J w).card : ℝ) ≤ δ^(-b-η)) →
      (∀ x w, E x w → ∃ i ∈ J w, ‖perpendicularPart (q w) (p x-a i)‖ ≤ C*δ) →
      (∫ w, ∫ x, if E x w then (1 : ℝ) else 0 ∂(μ : Measure X) ∂(ν : Measure W)) ≤ δ^η := by
  classical
  obtain ⟨η,δ₀,hη,hδ₀,hgain⟩ := planar_measure_projection_gain hpublished hb hb' hbf hf ((3/2)*C)
  refine ⟨η,δ₀,hη,hδ₀,?_⟩
  intro δ hδ hδsmall X W _ _ μ ν p q E hp hq hE hpbound hqunit hqchart hpball hqball κ J a hJ hcover
  have hpos (w : W) : 0 < q w 0 := (planarSlope_small_of_axis_close (hqchart w)).1
  have hslope (w : W) : |planarSlope (q w)| ≤ 1/2 :=
    (planarSlope_small_of_axis_close (hqchart w)).2
  let A : W → Finset ℝ := fun w => (J w).image (fun i => planarIntercept (q w) (a i))
  refine hgain δ hδ hδsmall X W μ ν p (fun w => planarSlope (q w)) E hp
    (by unfold planarSlope; fun_prop) hE
    (fun x => ⟨(PiLp.norm_apply_le (p x) 0).trans (hpbound x),
      (PiLp.norm_apply_le (p x) 1).trans (hpbound x)⟩) hslope hpball ?_ A ?_ ?_
  · intro c r hr
    exact (measureReal_mono (μ := (ν : Measure W))
      (planar_slope_ball_subset q hqunit hpos c r)).trans (hqball _ r hr)
  · intro w
    exact (Nat.cast_le.mpr (Finset.card_image_le)).trans (hJ w)
  · intro x w hx
    obtain ⟨i,hi,ht⟩ := hcover x w hx
    refine ⟨planarIntercept (q w) (a i),Finset.mem_image.mpr ⟨i,hi,rfl⟩,?_⟩
    simpa only [mul_assoc] using planar_tube_strip (hpos w).ne' (hslope w) ht
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.PlanarAETubeGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Topology
open scoped Classical
theorem planar_ae_tube_gain
    (hpublished : PublishedPlanarFurstenberg) {b f : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/2) (hbf : b < f) (hf : f < 1) (C : ℝ) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (X W : Type) [MeasurableSpace X] [MeasurableSpace W]
      (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure W)
      (p : X → Space 2) (q : W → Space 2) (E : X → W → Prop),
      Measurable p → Measurable q → MeasurableSet {z : X × W | E z.1 z.2} →
      (∀ᵐ x ∂(μ : Measure X), ‖p x‖ ≤ 1/4) →
      (∀ᵐ w ∂(ν : Measure W), ‖q w‖ = 1 ∧
        dist (q w) (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4) →
      (∀ c r, δ ≤ r → (μ : Measure X).real {x | dist (p x) c ≤ r} ≤ δ^(-η)*r^f) →
      (∀ c r, δ ≤ r → (ν : Measure W).real {w | dist (q w) c ≤ 2*r} ≤ δ^(-η)*r^b) →
    ∀ (κ : Type) (J : W → Finset κ) (a : κ → Space 2),
      (∀ w, ((J w).card : ℝ) ≤ δ^(-b-η)) →
      (∀ x w, E x w → ∃ i ∈ J w, ‖perpendicularPart (q w) (p x-a i)‖ ≤ C*δ) →
      (∫ w, ∫ x, if E x w then (1 : ℝ) else 0 ∂(μ : Measure X) ∂(ν : Measure W)) ≤ δ^η := by
  classical
  obtain ⟨η,δ₀,hη,hδ₀,hgain⟩ := planar_unit_tube_gain hpublished hb hb' hbf hf C
  refine ⟨η,δ₀,hη,hδ₀,?_⟩
  intro δ hδ hδsmall X W _ _ μ ν p q E hp hq hE hpb hqb hpball hqball κ J a hJ hcover
  let F : X → W → Prop := fun x w => E x w ∧ ‖p x‖ ≤ 1/4 ∧
    (‖q w‖ = 1 ∧ dist (q w) (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4)
  have hP : MeasurableSet {x | ‖p x‖ ≤ 1/4} := measurableSet_le hp.norm measurable_const
  have hQ : MeasurableSet {w | ‖q w‖ = 1 ∧
      dist (q w) (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4} :=
    (measurableSet_eq_fun hq.norm measurable_const).inter
      (measurableSet_le (hq.dist measurable_const) measurable_const)
  have hF : MeasurableSet {z : X × W | F z.1 z.2} :=
    hE.inter ((hP.preimage measurable_fst).inter (hQ.preimage measurable_snd))
  have hpb' (c : Space 2) (r : ℝ) (hr : δ ≤ r) :
      (μ : Measure X).real {x | dist (boundedPlanarPoint (p x)) c ≤ r} ≤ δ^(-η)*r^f := by
    have he : {x | dist (boundedPlanarPoint (p x)) c ≤ r} =ᵐ[(μ : Measure X)]
        {x | dist (p x) c ≤ r} := by
      filter_upwards [hpb] with x hx
      apply propext; change dist (boundedPlanarPoint (p x)) c ≤ r ↔ dist (p x) c ≤ r; rw [boundedPlanarPoint_eq hx]
    rw [measureReal_congr he]
    exact hpball c r hr
  have hqb' (c : Space 2) (r : ℝ) (hr : δ ≤ r) :
      (ν : Measure W).real {w | dist (chartedPlanarDirection (q w)) c ≤ 2*r} ≤ δ^(-η)*r^b := by
    have he : {w | dist (chartedPlanarDirection (q w)) c ≤ 2*r} =ᵐ[(ν : Measure W)]
        {w | dist (q w) c ≤ 2*r} := by
      filter_upwards [hqb] with w hw
      apply propext; change dist (chartedPlanarDirection (q w)) c ≤ 2 * r ↔ dist (q w) c ≤ 2 * r; rw [chartedPlanarDirection_eq hw]
    rw [measureReal_congr he]
    exact hqball c r hr
  have hsmall : (∫ w, ∫ x, @ite ℝ (F x w) (Classical.propDecidable (F x w)) 1 0
      ∂(μ : Measure X) ∂(ν : Measure W)) ≤ δ^η := by
    apply hgain δ hδ hδsmall X W μ ν (fun x => boundedPlanarPoint (p x))
      (fun w => chartedPlanarDirection (q w)) F
      (boundedPlanarPoint_measurable.comp hp) (chartedPlanarDirection_measurable.comp hq) hF
      (fun x => boundedPlanarPoint_norm (p x)) (fun w => chartedPlanarDirection_unit (q w))
      (fun w => chartedPlanarDirection_chart (q w)) hpb' hqb' κ J a hJ
    intro x w hx
    obtain ⟨i,hi,ht⟩ := hcover x w hx.1
    refine ⟨i,hi,?_⟩
    rw [boundedPlanarPoint_eq hx.2.1,chartedPlanarDirection_eq hx.2.2]
    exact ht
  have he : (∫ w, ∫ x, @ite ℝ (F x w) (Classical.propDecidable (F x w)) 1 0
      ∂(μ : Measure X) ∂(ν : Measure W)) =
      (∫ w, ∫ x, if E x w then (1 : ℝ) else 0 ∂(μ : Measure X) ∂(ν : Measure W)) := by
    apply integral_congr_ae
    filter_upwards [hqb] with w hw
    apply integral_congr_ae
    filter_upwards [hpb] with x hx
    simp only [F,hx,hw,and_true]
  rw [he] at hsmall
  exact hsmall
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SliceIncidence
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Classical
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
theorem slice_iterated_incidence (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (E : Set (X × Y)) (hE : MeasurableSet E) :
    (∫ y, ∫ x, if (x,y) ∈ E then (1 : ℝ) else 0 ∂μ ∂ν) = (μ.prod ν).real E := by
  have hi : Integrable (E.indicator (fun _ : X × Y => (1 : ℝ))) (μ.prod ν) :=
    (integrable_const 1).indicator hE
  have he := integral_prod_symm (E.indicator (fun _ : X × Y => (1 : ℝ))) hi
  rw [integral_indicator_const (1 : ℝ) hE,smul_eq_mul,mul_one] at he
  exact he.symm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PlanarSelectedGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal Topology
variable {d h : ℕ} {κ : Type*}
public def selectedActiveRelation (A : Fin h → Space d) (z : Space h) (δ : ℝ)
    (E : Set (Space d × Sphere d)) (J : Sphere d → Finset κ) (a : κ → Space d)
    (R T : ℝ) : Set (Space d × Sphere d) :=
  {u | ((A,z),u) ∈ gaussianActiveRelation E J a R (ENNReal.ofReal T) true} ∩
    (gaussianPointBand A z δ ×ˢ gaussianDirectionBand A δ)
theorem selectedActiveRelation_measurable [Fintype κ] [DecidableEq κ]
    (A : Fin h → Space d) (z : Space h) (δ : ℝ)
    (E : Set (Space d × Sphere d)) (hE : MeasurableSet E)
    (J : Sphere d → Finset κ) (hJ : ∀ i, MeasurableSet {w | i ∈ J w})
    (a : κ → Space d) (R T : ℝ) :
    MeasurableSet (selectedActiveRelation A z δ E J a R T) := by
  have hs := (gaussianActiveRelation_measurable E hE J hJ a R (ENNReal.ofReal T) true).preimage
    (show Measurable (fun u : Space d × Sphere d => ((A,z),u)) from by fun_prop)
  exact hs.inter ((gaussianPointBand_measurable A z δ).prod (gaussianDirectionBand_measurable A δ))
theorem planar_selected_slice_gain
    (hpublished : PublishedPlanarFurstenberg) {b f : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/2) (hbf : b < f) (hf : f < 1) (C : ℝ) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (d h : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ]
      (A : Fin h → Space d) (z : Space h) (e : (gaussianRowMap A).ker ≃ₗᵢ[ℝ] Space 2)
      (α : ProbabilityMeasure (Space d)) (β : ProbabilityMeasure (Sphere d))
      (E : Set (Space d × Sphere d)) (J : Sphere d → Finset κ) (a : κ → Space d)
      (M K T : ℝ),
    MeasurableSet E → (∀ i, MeasurableSet {w | i ∈ J w}) →
    0 ≤ M → 0 ≤ K → 0 ≤ T → T ≤ δ^(-b-η) →
    (∀ i, ‖A i‖ ≤ M) →
    (∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖) →
    K*((h:ℝ)*δ) < 1 →
    (∀ u ∈ E, ‖u.1‖ ≤ 1/4) → (∀ w, ∀ i ∈ J w, ‖a i‖ ≤ 1/4) →
    (∀ u ∈ E, ∃ i ∈ J u.2, ‖perpendicularPart (u.2:Space d) (u.1-a i)‖ ≤ C*δ) →
    (∀ᵐ x ∂(α : Measure (Space d)), ‖x‖ ≤ 1/4) →
    (∀ᵐ w : Sphere d ∂(β : Measure (Sphere d)),
      ‖normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d)))‖ = 1 ∧
      dist (normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d))))
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≤ 1/4) →
    (∀ c r, δ ≤ r → (α : Measure (Space d)).real
      {x | dist (e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) c ≤ r} ≤ δ^(-η)*r^f) →
    (∀ c r, δ ≤ r → (β : Measure (Sphere d)).real
      {w | dist (normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d)))) c ≤ 2*r}
        ≤ δ^(-η)*r^b) →
    ((α : Measure (Space d)).prod (β : Measure (Sphere d))).real
      (selectedActiveRelation A z δ E J a (δ+(2*(1/4))*δ+(C*δ)*M) T) ≤ δ^η := by
  classical
  obtain ⟨η,δ₀,hη,hδ₀,hgain⟩ := planar_ae_tube_gain hpublished hb hb' hbf hf C
  refine ⟨η,δ₀,hη,hδ₀,?_⟩
  intro δ hδ hδsmall d h κ _ _ A z e α β E J a M K T hE hJ hM hK hT hTbound
    hA hbound hsmall hbounded hanchors hcover hα hβ hpball hqball
  let R := δ+(2*(1/4))*δ+(C*δ)*M
  let F := selectedActiveRelation A z δ E J a R T
  have hF : MeasurableSet F := selectedActiveRelation_measurable A z δ E hE J hJ a R T
  rw [← slice_iterated_incidence (α : Measure (Space d)) (β : Measure (Sphere d)) F hF]
  refine hgain δ hδ hδsmall (Space d) (Sphere d) α β
    (fun x => e ((gaussianRowMap A).ker.orthogonalProjectionOnto x))
    (fun w : Sphere d => normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d))))
    (fun x w => (x,w) ∈ F) (by fun_prop)
    (by unfold NormedSpace.normalize; fun_prop) hF ?_ hβ hpball hqball κ
    (fun w => cappedActiveAnchors A z (J w) a R T)
    (fun i => e ((gaussianRowMap A).ker.orthogonalProjectionOnto (a i))) ?_ ?_
  · filter_upwards [hα] with x hx
    rw [e.norm_map]
    exact ((gaussianRowMap A).ker.norm_starProjection_apply_le x).trans hx
  · intro w
    exact (cappedActiveAnchors_card A z (J w) a R hT).trans hTbound
  · intro x w hx
    exact gaussian_capped_coordinate_cover A z e E J a hM hK hT hA hbound hsmall
      hbounded hanchors hcover hx.2.1 hx.2.2 hx.1
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianBandRestriction
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d h : ℕ} {ι : Type*}
theorem gaussian_pruned_incidence_inter_bands
    (μ : Measure (Space d)) (ν : Measure (Sphere d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (δ : ℝ) (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (E : Set (Space d × Sphere d)) (p : (Fin h → Space d) × Space h) :
    gaussianPrunedIncidence μ ν δ r TP TD M
      (E ∩ (gaussianPointBand p.1 p.2 δ ×ˢ gaussianDirectionBand p.1 δ)) p =
      gaussianPrunedIncidence μ ν δ r TP TD M E p := by
  let α := (gaussianPointSliceMeasure μ p.1 p.2 δ).restrict (gaussianPointGood μ δ r TP p)
  let β := (gaussianDirectionSliceMeasure ν p.1 δ).restrict (gaussianDirectionGood ν δ r TD M p.1)
  have hp : ∀ᵐ x ∂α, x ∈ gaussianPointBand p.1 p.2 δ :=
    ae_restrict_of_ae (Measure.ae_smul_measure (ae_restrict_mem (gaussianPointBand_measurable _ _ _)) _)
  have hw : ∀ᵐ w ∂β, w ∈ gaussianDirectionBand p.1 δ :=
    ae_restrict_of_ae (Measure.ae_smul_measure (ae_restrict_mem (gaussianDirectionBand_measurable _ _)) _)
  change (α.prod β) _ = (α.prod β) E
  apply measure_congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp,Measure.quasiMeasurePreserving_snd.ae hw] with t ht hu
  exact propext ⟨fun h => h.1,fun h => ⟨h,ht,hu⟩⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.SelectedChartRelation
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n h : ℕ} {ι κ : Type*}
public def selectedChartRelation (A : Fin h → Space (n+1)) (z : Space h) (δ : ℝ)
    (E : Set (Space (n+1) × Sphere (n+1))) (J : Sphere (n+1) → Finset κ)
    (a : κ → Space (n+1)) (R T : ℝ) : Set (Space (n+1) × Space n) :=
  {u | (u.1,gnomonicChart u.2) ∈ selectedActiveRelation A z δ E J a R T ∧ ‖u.2‖ ≤ 1}
theorem selectedChartRelation_measurable [Fintype κ] [DecidableEq κ]
    (A : Fin h → Space (n+1)) (z : Space h) (δ : ℝ)
    (E : Set (Space (n+1) × Sphere (n+1))) (hE : MeasurableSet E)
    (J : Sphere (n+1) → Finset κ) (hJ : ∀ i, MeasurableSet {w | i ∈ J w})
    (a : κ → Space (n+1)) (R T : ℝ) :
    MeasurableSet (selectedChartRelation A z δ E J a R T) := by
  have hm : Measurable (fun u : Space (n+1) × Space n => (u.1,gnomonicChart u.2)) :=
    measurable_fst.prodMk ((gnomonicChart_continuous n).measurable.comp measurable_snd)
  have hn : MeasurableSet {u : Space (n+1) × Space n | ‖u.2‖ ≤ 1} :=
    measurableSet_le (measurable_norm.comp measurable_snd) measurable_const
  exact ((selectedActiveRelation_measurable A z δ E hE J hJ a R T).preimage hm).inter hn
theorem selected_chart_incidence_eq [Fintype ι] [Fintype κ] [DecidableEq κ]
    (μ : Measure (Space (n+1))) (ν₀ : Measure (Space n))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν₀]
    (hν₀ : ∀ᵐ p ∂ν₀, ‖p‖ ≤ 1)
    (A : Fin h → Space (n+1)) (z : Space h) (δ : ℝ)
    (r : ι → ℝ) (TP TD : ι → ℝ≥0∞) (M : ℝ≥0∞)
    (E : Set (Space (n+1) × Sphere (n+1))) (hE : MeasurableSet E)
    (J : Sphere (n+1) → Finset κ) (hJ : ∀ i, MeasurableSet {w | i ∈ J w})
    (a : κ → Space (n+1)) (R T : ℝ) :
    let α := (gaussianPointSliceMeasure μ A z δ).restrict (gaussianPointGood μ δ r TP (A,z))
    let β := (gaussianChartSliceMeasure ν₀ A δ).restrict
      (gnomonicChart ⁻¹' gaussianDirectionGood (Measure.map gnomonicChart ν₀) δ r TD M A)
    (α.prod β) (selectedChartRelation A z δ E J a R T) =
      gaussianPrunedPairMass μ (Measure.map gnomonicChart ν₀) δ r TP TD M
        (gaussianActiveRelation E J a R (ENNReal.ofReal T) true) (A,z) := by
  intro α β
  have hD : MeasurableSet (gaussianDirectionGood (Measure.map gnomonicChart ν₀) δ r TD M A) :=
    gaussianDirectionGood_measurable_fixed (Measure.map (gnomonicChart : Space n → Sphere (n+1)) ν₀) δ r TD M A
  have hm : Measure.map gnomonicChart β =
      (gaussianDirectionSliceMeasure (Measure.map gnomonicChart ν₀) A δ).restrict
        (gaussianDirectionGood (Measure.map gnomonicChart ν₀) δ r TD M A) :=
    gnomonic_restricted_slice_map ν₀ A δ _ hD
  have hnorm : ∀ᵐ p ∂β, ‖p‖ ≤ 1 :=
    ae_restrict_of_ae (Measure.ae_smul_measure (ae_restrict_of_ae hν₀) _)
  have heq : (α.prod β) (selectedChartRelation A z δ E J a R T) =
      (α.prod β) {u | (u.1,gnomonicChart u.2) ∈ selectedActiveRelation A z δ E J a R T} := by
    apply measure_congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hnorm] with u hu
    exact propext ⟨fun hx => hx.1,fun hx => ⟨hx,hu⟩⟩
  rw [heq,gnomonic_incidence_transport α β _ (selectedActiveRelation_measurable A z δ E hE J hJ a R T),hm]
  change gaussianPrunedIncidence μ (Measure.map gnomonicChart ν₀) δ r TP TD M
    (selectedActiveRelation A z δ E J a R T) (A,z) = _
  exact gaussian_pruned_incidence_inter_bands μ (Measure.map gnomonicChart ν₀) δ r TP TD M _ (A,z)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.SelectedChartGeometry
section
namespace OAI
namespace Falconer
open Set
open scoped ENNReal
variable {n h : ℕ} {ι : Type*}
theorem selectedChartRelation_point_bound
    (A : Fin h → Space (n+1)) (z : Space h) (δ : ℝ)
    (E : Set (Space (n+1) × Sphere (n+1))) (J : Sphere (n+1) → Finset ι)
    (v : ι → Space (n+1)) (R T : ℝ) {D : ℝ}
    (hE : ∀ u ∈ E, ‖u.1‖ ≤ D) :
    ∀ u ∈ selectedChartRelation A z δ E J v R T, ‖u.1‖ ≤ D := by
  intro u hu
  exact hE (u.1,gnomonicChart u.2) hu.1.1.1
theorem selectedChartRelation_kernel_band
    (A : Fin h → Space (n+1)) (z : Space h) (δ : ℝ)
    (E : Set (Space (n+1) × Sphere (n+1))) (J : Sphere (n+1) → Finset ι)
    (v : ι → Space (n+1)) (R T : ℝ)
    (hprojection : ∀ x : Space (n+1), ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ 2*‖gaussianRowMap A x‖) :
    ∀ u ∈ selectedChartRelation A z δ E J v R T,
      gnomonicChart u.2 ∈ directionSliceBand (gaussianRowMap A).ker (2*(h:ℝ)*δ) := by
  intro u hu
  have hw : gnomonicChart u.2 ∈ gaussianDirectionBand A δ := hu.1.2.2
  have hh := gaussian_direction_band_kernel_distance A (by norm_num) hprojection hw
  change ‖(gaussianRowMap A).kerᗮ.starProjection (gnomonicChart u.2 : Space (n+1))‖ ≤ 2*(h:ℝ)*δ
  convert hh using 1
  ring
theorem selectedChartRelation_original_cover
    (A : Fin h → Space (n+1)) (z : Space h) (δ : ℝ)
    (E : Set (Space (n+1) × Sphere (n+1))) (J : Sphere (n+1) → Finset ι)
    (v : ι → Space (n+1)) {C M T D : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hA : ∀ i, ‖A i‖ ≤ M) (hbounded : ∀ u ∈ E, ‖u.1‖ ≤ D)
    (hanchor : ∀ w, ∀ i ∈ J w, ‖v i‖ ≤ D)
    (hcover : ∀ u ∈ E, ∃ i ∈ J u.2, ‖perpendicularPart (u.2:Space (n+1)) (u.1-v i)‖ ≤ C*δ) :
    ∀ u ∈ selectedChartRelation A z δ E J v (δ+(2*D)*δ+(C*δ)*M) T,
      ∃ c ∈ (cappedActiveAnchors A z (J (gnomonicChart u.2)) v (δ+(2*D)*δ+(C*δ)*M) T).image v,
        ‖perpendicularPart (gnomonicChart u.2 : Space (n+1)) (u.1-c)‖ ≤ C*δ := by
  intro u hu
  exact gaussian_capped_original_cover A z E J v hM hT hA hbounded hanchor hcover
    hu.1.2.1 hu.1.2.2 hu.1.1
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.TruncatedDyadicBalls
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {m : ℕ}
theorem truncated_dyadic_ball_bound
    (μ : Measure X) (p : X → Space m) (N : ℕ) {a H s : ℝ}
    (ha : 1 ≤ a) (hH : 1 ≤ H) (hs : 0 ≤ s) (hmass : μ univ ≤ 1)
    (hdyadic : ∀ g ≤ N, 2*a*(1/(2:ℝ)^N) ≤ 1/(2:ℝ)^g → ∀ c : Space m,
      μ {x | dist (p x) c ≤ (1/(2:ℝ)^g)/(2*a)} ≤
        ENNReal.ofReal (H*(1/(2:ℝ)^g)^s)) :
    ∀ (c : Space m) (r : ℝ), 1/(2:ℝ)^N ≤ r →
      μ {x | dist (p x) c ≤ r} ≤ ENNReal.ofReal (H*(4*a*r)^s) := by
  intro c r hr
  have hap : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hrp : 0 < r := (by positivity : 0 < 1/(2:ℝ)^N).trans_le hr
  by_cases hsmall : 2*a*r ≤ 1
  · have hmin : 1/(2:ℝ)^N ≤ 2*a*r := hr.trans (by nlinarith)
    obtain ⟨g,hg,hgr,hrg⟩ := Regularization.dyadic_radius_bracket hmin hsmall
    have hcut : 2*a*(1/(2:ℝ)^N) ≤ 1/(2:ℝ)^g :=
      (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2*a)).trans hgr
    have hrad : r ≤ (1/(2:ℝ)^g)/(2*a) := (le_div_iff₀ (by positivity)).mpr (by
      simpa only [mul_assoc,mul_comm,mul_left_comm] using hgr)
    calc
      _ ≤ μ {x | dist (p x) c ≤ (1/(2:ℝ)^g)/(2*a)} := measure_mono (fun x hx => hx.trans hrad)
      _ ≤ ENNReal.ofReal (H*(1/(2:ℝ)^g)^s) := hdyadic g hg hcut c
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by nlinarith [hrg]) hs) (by linarith))
  · apply (measure_mono (subset_univ _) |>.trans hmass).trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hpow : 1 ≤ (4*a*r)^s := Real.one_le_rpow (by linarith) hs
    nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SliceMapBalls
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
omit [BorelSpace X] in
theorem map_ball_bound_of_pair_control (μ : Measure X) (f : X → Y) (hf : Measurable f)
    (S : Set X) (hS : ∀ᵐ x ∂μ, x ∈ S) {r R : ℝ} {C : ℝ≥0∞}
    (hpair : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) < 2*r → dist x y < R)
    (hball : ∀ x, μ (ball x R) ≤ C) (a : Y) :
    (Measure.map f μ) (ball a r) ≤ C := by
  rw [Measure.map_apply hf measurableSet_ball]
  by_cases he : (S ∩ f ⁻¹' ball a r).Nonempty
  · obtain ⟨x,hxS,hxa⟩ := he
    apply (measure_mono_ae ?_).trans (hball x)
    filter_upwards [hS] with y hy hya
    exact hpair y hy x hxS ((dist_triangle (f y) a (f x)).trans_lt
      (by linarith [show dist (f y) a < r from hya,show dist (f x) a < r from hxa,
        dist_comm a (f x)]))
  · have hz : μ (f ⁻¹' ball a r) = 0 := by
      apply measure_mono_null (t := Sᶜ)
      · intro x hx hxS
        exact he ⟨x,hxS,hx⟩
      · exact ae_iff.mp hS
    rw [hz]
    exact zero_le
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianMapBalls
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open scoped ENNReal
variable {d h : ℕ}
theorem gaussian_point_kernel_ball_bound (A : Fin h → Space d) (z : Space h)
    (μ : Measure (Space d)) {δ K s R : ℝ} {C : ℝ≥0∞} (hK : 0 ≤ K)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    (hμ : ∀ᵐ x ∂μ, x ∈ gaussianPointBand A z δ)
    (hball : ∀ x, μ (ball x R) ≤ C) (hR : 2*s+K*((h:ℝ)*(2*δ)) ≤ R) (a : Space d) :
    (Measure.map (gaussianRowMap A).ker.starProjection μ) (ball a s) ≤ C := by
  apply map_ball_bound_of_pair_control μ _
    (gaussianRowMap A).ker.starProjection.continuous.measurable _ hμ _ hball a
  intro x hx y hy hxy
  have hp := gaussian_point_kernel_pair_distance A z hK hbound hx hy
    (le_refl ‖(gaussianRowMap A).ker.starProjection x-(gaussianRowMap A).ker.starProjection y‖)
  rw [dist_eq_norm] at hxy ⊢
  exact hp.trans_lt (by linarith)
theorem gaussian_direction_kernel_ball_bound (A : Fin h → Space d)
    (ν : Measure (Sphere d)) {δ K s R : ℝ} {C : ℝ≥0∞} (hK : 0 ≤ K)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    (hsmall : K*((h:ℝ)*δ) < 1)
    (hν : ∀ᵐ w ∂ν, w ∈ gaussianDirectionBand A δ)
    (hball : ∀ w, ν (ball w R) ≤ C) (hR : 2*s+4*(K*((h:ℝ)*δ)) ≤ R) (a : Space d) :
    (Measure.map (fun w : Sphere d => normalize ((gaussianRowMap A).ker.starProjection (w:Space d))) ν)
      (ball a s) ≤ C := by
  apply map_ball_bound_of_pair_control ν _ (by unfold NormedSpace.normalize; fun_prop) _ hν _ hball a
  intro w hw v hv hdist
  have hwe := gaussian_direction_kernel_normalize_error A hK hbound hsmall hw
  have hve := gaussian_direction_kernel_normalize_error A hK hbound hsmall hv
  change ‖(w:Space d)-(v:Space d)‖ < R
  rw [dist_eq_norm] at hdist
  have htriangle : ‖(w:Space d)-(v:Space d)‖ ≤
      ‖(w:Space d)-normalize ((gaussianRowMap A).ker.starProjection (w:Space d))‖ +
      ‖normalize ((gaussianRowMap A).ker.starProjection (w:Space d))-
        normalize ((gaussianRowMap A).ker.starProjection (v:Space d))‖ +
      ‖normalize ((gaussianRowMap A).ker.starProjection (v:Space d))-(v:Space d)‖ := by
    calc
      _ ≤ ‖(w:Space d)-normalize ((gaussianRowMap A).ker.starProjection (w:Space d))‖ +
          ‖normalize ((gaussianRowMap A).ker.starProjection (w:Space d))-(v:Space d)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        have ht := norm_sub_le_norm_sub_add_norm_sub
          (normalize ((gaussianRowMap A).ker.starProjection (w:Space d)))
          (normalize ((gaussianRowMap A).ker.starProjection (v:Space d))) (v:Space d)
        exact (add_le_add le_rfl ht).trans_eq (add_assoc _ _ _).symm
  have hwe' : ‖(w:Space d)-normalize ((gaussianRowMap A).ker.starProjection (w:Space d))‖ ≤
      2*(K*((h:ℝ)*δ)) := (norm_sub_rev _ _).le.trans hwe
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianPrunedBalls
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open scoped ENNReal
variable {d h m : ℕ} {ι : Type*}
theorem gaussian_pruned_point_kernel_ball
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (A : Fin h → Space d) (z : Space h)
    (δ : ℝ) (r : ι → ℝ) (TP : ι → ℝ≥0∞) (i : ι)
    {K s : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    (hs : 2*s+K*((h:ℝ)*(2*δ)) ≤ r i) (a : Space d) :
    (Measure.map (gaussianRowMap A).ker.starProjection
      ((gaussianPointSliceMeasure μ A z δ).restrict (gaussianPointGood μ δ r TP (A,z))))
        (ball a s) ≤ TP i := by
  apply gaussian_point_kernel_ball_bound A z _ hK hbound _ (fun x => gaussianPointGood_ball μ δ r TP (A,z) i x) hs a
  exact ae_restrict_of_ae (Measure.ae_smul_measure (ae_restrict_mem (gaussianPointBand_measurable _ _ _)) _)
theorem gaussian_pruned_direction_kernel_ball
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (A : Fin h → Space d)
    (δ : ℝ) (r : ι → ℝ) (TD : ι → ℝ≥0∞) (M : ℝ≥0∞) (i : ι)
    {K s : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    (hsmall : K*((h:ℝ)*δ) < 1) (hs : 2*s+4*(K*((h:ℝ)*δ)) ≤ r i) (a : Space d) :
    (Measure.map (fun w : Sphere d => normalize ((gaussianRowMap A).ker.starProjection (w:Space d)))
      ((gaussianDirectionSliceMeasure ν A δ).restrict (gaussianDirectionGood ν δ r TD M A)))
        (ball a s) ≤ TD i := by
  apply gaussian_direction_kernel_ball_bound A _ hK hbound hsmall _
    (fun w => gaussianDirectionGood_ball ν δ r TD M A i w) hs a
  exact ae_restrict_of_ae (Measure.ae_smul_measure (ae_restrict_mem (gaussianDirectionBand_measurable _ _)) _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.OrientedSliceBalls
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open scoped ENNReal
variable {d h m : ℕ} {ι : Type*}
theorem oriented_point_ball_eq (V : Submodule ℝ (Space d))
    (e : V ≃ₗᵢ[ℝ] Space m) (μ : Measure (Space d)) (c : Space m) (r : ℝ) :
    μ {x | dist (e (V.orthogonalProjectionOnto x)) c < r} =
      (Measure.map V.starProjection μ) (ball (e.symm c : Space d) r) := by
  rw [Measure.map_apply V.starProjection.continuous.measurable measurableSet_ball]
  congr 1
  ext x
  change dist (e (V.orthogonalProjectionOnto x)) c < r ↔
    dist (V.orthogonalProjectionOnto x) (e.symm c) < r
  rw [← e.dist_map (V.orthogonalProjectionOnto x) (e.symm c),e.apply_symm_apply]
theorem oriented_direction_ball_eq (V : Submodule ℝ (Space d))
    (e : V ≃ₗᵢ[ℝ] Space m) (ν : Measure (Sphere d)) (c : Space m) (r : ℝ) :
    ν {w | dist (normalize (e (V.orthogonalProjectionOnto (w:Space d)))) c < r} =
      (Measure.map (fun w : Sphere d => normalize (V.starProjection (w:Space d))) ν)
        (ball (e.symm c : Space d) r) := by
  rw [Measure.map_apply (show Measurable
    (fun w : Sphere d => normalize (V.starProjection (w:Space d))) from
      by unfold NormedSpace.normalize; fun_prop) measurableSet_ball]
  congr 1
  ext w
  change dist (normalize (e (V.orthogonalProjectionOnto (w:Space d)))) c < r ↔
    dist (normalize (V.orthogonalProjectionOnto (w:Space d))) (e.symm c) < r
  rw [← slice_isometry_normalize V e]
  rw [← e.dist_map (normalize (V.orthogonalProjectionOnto (w:Space d))) (e.symm c),e.apply_symm_apply]
theorem gaussian_pruned_oriented_point_closed_ball
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (A : Fin h → Space d) (z : Space h)
    (e : (gaussianRowMap A).ker ≃ₗᵢ[ℝ] Space m)
    (δ : ℝ) (r : ι → ℝ) (TP : ι → ℝ≥0∞) (i : ι)
    {K s : ℝ} (hK : 0 ≤ K) (hspos : 0 < s)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    (hs : 4*s+K*((h:ℝ)*(2*δ)) ≤ r i) (c : Space m) :
    ((gaussianPointSliceMeasure μ A z δ).restrict (gaussianPointGood μ δ r TP (A,z)))
      {x | dist (e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) c ≤ s} ≤ TP i := by
  have hss : s < 2*s := by linarith
  calc
    _ ≤ ((gaussianPointSliceMeasure μ A z δ).restrict (gaussianPointGood μ δ r TP (A,z)))
      {x | dist (e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) c < 2*s} :=
      measure_mono (show {x | dist (e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) c ≤ s} ⊆
        {x | dist (e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) c < 2*s} from
          fun x hx => lt_of_le_of_lt hx hss)
    _ = _ := oriented_point_ball_eq (gaussianRowMap A).ker e _ c (2*s)
    _ ≤ _ := gaussian_pruned_point_kernel_ball μ A z δ r TP i hK hbound (by linarith) _
theorem gaussian_pruned_oriented_direction_closed_ball
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (A : Fin h → Space d)
    (e : (gaussianRowMap A).ker ≃ₗᵢ[ℝ] Space m)
    (δ : ℝ) (r : ι → ℝ) (TD : ι → ℝ≥0∞) (M : ℝ≥0∞) (i : ι)
    {K s : ℝ} (hK : 0 ≤ K) (hspos : 0 < s)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    (hsmall : K*((h:ℝ)*δ) < 1) (hs : 4*s+4*(K*((h:ℝ)*δ)) ≤ r i) (c : Space m) :
    ((gaussianDirectionSliceMeasure ν A δ).restrict (gaussianDirectionGood ν δ r TD M A))
      {w | dist (normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d)))) c ≤ s} ≤ TD i := by
  have hss : s < 2*s := by linarith
  calc
    _ ≤ ((gaussianDirectionSliceMeasure ν A δ).restrict (gaussianDirectionGood ν δ r TD M A))
      {w | dist (normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d)))) c < 2*s} :=
      measure_mono (show {w : Sphere d | dist (normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d)))) c ≤ s} ⊆
        {w : Sphere d | dist (normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d)))) c < 2*s} from
          fun w hw => lt_of_le_of_lt hw hss)
    _ = _ := oriented_direction_ball_eq (gaussianRowMap A).ker e _ c (2*s)
    _ ≤ _ := gaussian_pruned_direction_kernel_ball ν A δ r TD M i hK hbound hsmall (by linarith) _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SliceScaling
section
namespace OAI
namespace Falconer
open NormedSpace
variable {m : ℕ}
theorem slice_scaled_distance {L : ℝ} (hL : 0 < L) (x c : Space m) :
    dist (L⁻¹ • x) c = L⁻¹*dist x (L • c) := by
  have he : L⁻¹ • x-c = L⁻¹ • (x-L • c) := by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hL.ne',one_smul]
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL),dist_eq_norm]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianDyadicGeometry
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d h m : ℕ} {ι : Type*}
theorem gaussian_scaled_point_test
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (A : Fin h → Space d) (z : Space h)
    (e : (gaussianRowMap A).ker ≃ₗᵢ[ℝ] Space m)
    (δ : ℝ) (r : ι → ℝ) (TP : ι → ℝ≥0∞) (i : ι)
    {K L a u : ℝ} (hK : 0 ≤ K) (hL : 0 < L) (ha : 0 < a) (hu : 0 < u)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    (haK : 4*L+2*K*(h:ℝ) ≤ a) (hδ : δ ≤ u/(2*a)) (hr : r i = u/2) (c : Space m) :
    ((gaussianPointSliceMeasure μ A z δ).restrict (gaussianPointGood μ δ r TP (A,z)))
      {x | dist (L⁻¹ • e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) c ≤ u/(2*a)} ≤ TP i := by
  have hs : 0 < u/(2*a) := by positivity
  have he : a*(u/(2*a)) = u/2 := by field_simp
  have h₁ := mul_le_mul_of_nonneg_right haK hs.le
  have h₂ := mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ 2*K*(h:ℝ))
  have hrad : 4*(L*(u/(2*a)))+K*((h:ℝ)*(2*δ)) ≤ r i := by
    rw [hr]
    nlinarith
  apply (measure_mono (show
    {x | dist (L⁻¹ • e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) c ≤ u/(2*a)} ⊆
    {x | dist (e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) (L • c) ≤ L*(u/(2*a))} from ?_)).trans
      (gaussian_pruned_oriented_point_closed_ball μ A z e δ r TP i hK (mul_pos hL hs) hbound hrad _)
  intro x hx
  change dist (L⁻¹ • e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) c ≤ u/(2*a) at hx
  rw [slice_scaled_distance hL,mul_comm,← div_eq_mul_inv] at hx
  change dist (e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) (L • c) ≤ L*(u/(2*a))
  simpa only [mul_comm] using (div_le_iff₀ hL).mp hx
theorem gaussian_normalized_direction_test
    (ν : Measure (Sphere d)) [IsFiniteMeasure ν] (A : Fin h → Space d)
    (e : (gaussianRowMap A).ker ≃ₗᵢ[ℝ] Space m)
    (δ : ℝ) (r : ι → ℝ) (TD : ι → ℝ≥0∞) (M : ℝ≥0∞) (i : ι)
    {K a u : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (hu : 0 < u)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    (hsmall : K*((h:ℝ)*δ) < 1) (haK : 4+4*K*(h:ℝ) ≤ a)
    (hδ : δ ≤ u/(2*a)) (hr : r i = u/2) (c : Space m) :
    ((gaussianDirectionSliceMeasure ν A δ).restrict (gaussianDirectionGood ν δ r TD M A))
      {w | dist (normalize (e ((gaussianRowMap A).ker.orthogonalProjectionOnto (w:Space d)))) c ≤ u/(2*a)} ≤ TD i := by
  have hs : 0 < u/(2*a) := by positivity
  have he : a*(u/(2*a)) = u/2 := by field_simp
  have h₁ := mul_le_mul_of_nonneg_right haK hs.le
  have h₂ := mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ 4*K*(h:ℝ))
  have hrad : 4*(u/(2*a))+4*(K*((h:ℝ)*δ)) ≤ r i := by
    rw [hr]
    nlinarith
  exact gaussian_pruned_oriented_direction_closed_ball ν A e δ r TD M i hK hs hbound hsmall hrad c
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.UnnormalizedSliceBalls
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {d h m : ℕ}
theorem truncated_dyadic_ball_bound_mass
    (μ : Measure X) (p : X → Space m) (N : ℕ) {a H s : ℝ}
    (ha : 1 ≤ a) (hH : 0 ≤ H) (hs : 0 ≤ s) (hmass : μ univ ≤ ENNReal.ofReal H)
    (hdyadic : ∀ g ≤ N, 2*a*(1/(2:ℝ)^N) ≤ 1/(2:ℝ)^g → ∀ c : Space m,
      μ {x | dist (p x) c ≤ (1/(2:ℝ)^g)/(2*a)} ≤
        ENNReal.ofReal (H*(1/(2:ℝ)^g)^s)) :
    ∀ (c : Space m) (r : ℝ), 1/(2:ℝ)^N ≤ r →
      μ {x | dist (p x) c ≤ r} ≤ ENNReal.ofReal (H*(4*a*r)^s) := by
  intro c r hr
  have hrp : 0 < r := (by positivity : 0 < 1/(2:ℝ)^N).trans_le hr
  by_cases hsmall : 2*a*r ≤ 1
  · have hmin : 1/(2:ℝ)^N ≤ 2*a*r := hr.trans (by nlinarith)
    obtain ⟨g,hg,hgr,hrg⟩ := Regularization.dyadic_radius_bracket hmin hsmall
    have hcut : 2*a*(1/(2:ℝ)^N) ≤ 1/(2:ℝ)^g :=
      (mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 2*a)).trans hgr
    have hrad : r ≤ (1/(2:ℝ)^g)/(2*a) := (le_div_iff₀ (by linarith)).mpr (by
      simpa only [mul_assoc,mul_comm,mul_left_comm] using hgr)
    calc
      _ ≤ μ {x | dist (p x) c ≤ (1/(2:ℝ)^g)/(2*a)} := measure_mono (fun x hx => hx.trans hrad)
      _ ≤ ENNReal.ofReal (H*(1/(2:ℝ)^g)^s) := hdyadic g hg hcut c
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by nlinarith [hrg]) hs) hH)
  · apply ((measure_mono (subset_univ _)).trans hmass).trans
    apply ENNReal.ofReal_le_ofReal
    have hp : 1 ≤ (4*a*r)^s := Real.one_le_rpow (by linarith) hs
    nlinarith
theorem gaussian_point_unnormalized_frostman
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (A : Fin h → Space d) (z : Space h)
    (e : (gaussianRowMap A).ker ≃ₗᵢ[ℝ] Space m) (N : ℕ)
    (r : Fin (N+1) → ℝ) (TP : Fin (N+1) → ℝ≥0∞)
    (hr : ∀ g, r g = (1/(2:ℝ)^g.val)/2)
    {K a P f : ℝ} (hK : 0 ≤ K) (ha : 1 ≤ a) (hP : 0 ≤ P) (hf : 0 ≤ f)
    (hbound : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ K*‖gaussianRowMap A x‖)
    (haK : 4+2*K*(h:ℝ) ≤ a)
    (hTP : ∀ g, TP g ≤ ENNReal.ofReal (P*(1/(2:ℝ)^g.val)^f))
    (hmass : ((gaussianPointSliceMeasure μ A z (1/(2:ℝ)^N)).restrict
      (gaussianPointGood μ (1/(2:ℝ)^N) r TP (A,z))) univ ≤ ENNReal.ofReal P) :
    ∀ c s, 1/(2:ℝ)^N ≤ s →
      ((gaussianPointSliceMeasure μ A z (1/(2:ℝ)^N)).restrict
        (gaussianPointGood μ (1/(2:ℝ)^N) r TP (A,z)))
      {x | dist (e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) c ≤ s} ≤
        ENNReal.ofReal (P*(4*a*s)^f) := by
  apply truncated_dyadic_ball_bound_mass _ _ N ha hP hf hmass
  intro g hg hcut c
  let j : Fin (N+1) := ⟨g,by omega⟩
  have hδ : 1/(2:ℝ)^N ≤ (1/(2:ℝ)^g)/(2*a) :=
    (le_div_iff₀ (by linarith)).mpr (by simpa only [mul_comm,mul_left_comm,mul_assoc] using hcut)
  have hb := gaussian_scaled_point_test μ A z e (1/(2:ℝ)^N) r TP j hK
    (by norm_num : (0:ℝ) < 1) (by linarith) (by positivity) hbound
    (by simpa only [mul_one] using haK) hδ (hr j) c
  simp only [inv_one,one_smul] at hb
  exact hb.trans (hTP j)
theorem gaussian_point_endpoint_ball
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (A : Fin h → Space d) (z : Space h)
    (e : (gaussianRowMap A).ker ≃ₗᵢ[ℝ] Space 3) (N : ℕ)
    {P s a κ : ℝ} (hP : 0 ≤ P) (hs : 0 ≤ s) (ha : 1 ≤ a)
    (haK : 4+4*(h:ℝ) ≤ a)
    (hprojection : ∀ x : Space d, ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ 2*‖gaussianRowMap A x‖)
    (hmass : ((gaussianPointSliceMeasure μ A z (1/(2:ℝ)^N)).restrict
      (gaussianPointGood μ (1/(2:ℝ)^N) (fun g : Fin (N+1) => (1/(2:ℝ)^g.val)/2)
        (fun g => ENNReal.ofReal (P*(1/(2:ℝ)^g.val)^s)) (A,z))) univ ≤ ENNReal.ofReal P)
    (hcoef : P*(4*a)^s ≤ (1/(2:ℝ)^N)^(-κ)) :
    ∀ p : Space 3, ((gaussianPointSliceMeasure μ A z (1/(2:ℝ)^N)).restrict
      (gaussianPointGood μ (1/(2:ℝ)^N) (fun g : Fin (N+1) => (1/(2:ℝ)^g.val)/2)
        (fun g => ENNReal.ofReal (P*(1/(2:ℝ)^g.val)^s)) (A,z)))
      {x | dist (e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) p < 6*(1/(2:ℝ)^N)} ≤
      ENNReal.ofReal ((1/(2:ℝ)^N)^(-κ)*(6*(1/(2:ℝ)^N))^s) := by
  intro p
  let δ : ℝ := 1/(2:ℝ)^N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hh := gaussian_point_unnormalized_frostman μ A z e N _ _ (fun _ => rfl)
    (by norm_num) ha hP hs hprojection (by nlinarith [haK]) (fun _ => le_rfl)
    hmass p (6*δ) (by linarith)
  have hsub : {x : Space d | dist (e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) p < 6*δ} ⊆
      {x : Space d | dist (e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) p ≤ 6*δ} := by
    intro x hx
    change dist (e ((gaussianRowMap A).ker.orthogonalProjectionOnto x)) p ≤ 6*δ
    exact le_of_lt hx
  apply ((measure_mono hsub).trans hh).trans
  apply ENNReal.ofReal_le_ofReal
  rw [show 4*a*(6*δ) = (4*a)*(6*δ) by ring,Real.mul_rpow (by linarith) (by positivity)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by positivity) s)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianEndpointExclusion
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n h N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem gaussian_endpoint_slice_exclusion
    (μ : Measure (Space (n+1))) (ν₀ : Measure (Space n))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν₀]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) (hν₀ : ∀ᵐ p ∂ν₀, ‖p‖ ≤ 1)
    (A : Fin h → Space (n+1)) (z : Space h)
    (e : (gaussianRowMap A).ker ≃ₗᵢ[ℝ] Space 3)
    (E : Set (Space (n+1) × Sphere (n+1))) (hE : MeasurableSet E)
    (J : Sphere (n+1) → Finset ι) (hJ : ∀ i, MeasurableSet {w | i ∈ J w})
    (v : ι → Space (n+1)) (TD : Fin (N+1) → ℝ≥0∞)
    (G : Set (Space n × Space n)) (hG : MeasurableSet G)
    {P M Mdir Mrow T a κ C s a₀ b : ℝ} {Bpair Btriple : ℝ≥0∞}
    (hP : 0 ≤ P) (hPM : P ≤ M) (hMdir : Mdir ≤ M) (hM : 0 < M) (hMrow : 0 ≤ Mrow)
    (hT : 0 ≤ T) (ha : 0 ≤ a) (hC : 0 ≤ C) (hs : 0 ≤ s) (hb : 0 < b)
    (ha₀ : 1 ≤ a₀) (haK : 4+4*(h:ℝ) ≤ a₀)
    (hA : ∀ i, ‖A i‖ ≤ Mrow)
    (hprojection : ∀ x : Space (n+1), ‖(gaussianRowMap A).kerᗮ.starProjection x‖ ≤ 2*‖gaussianRowMap A x‖)
    (hsmall : 2*(h:ℝ)*(1/(2:ℝ)^N) < 1)
    (hbounded : ∀ u ∈ E, ‖u.1‖ ≤ 1/4)
    (hanchor : ∀ w, ∀ i ∈ J w, ‖v i‖ ≤ 1/4)
    (hcover : ∀ u ∈ E, ∃ i ∈ J u.2,
      ‖perpendicularPart (u.2:Space (n+1)) (u.1-v i)‖ ≤ C*(1/(2:ℝ)^N))
    (hpair : ((gaussianChartSliceMeasure ν₀ A (1/(2:ℝ)^N)).prod
      (gaussianChartSliceMeasure ν₀ A (1/(2:ℝ)^N))) Gᶜ ≤ Bpair)
    (htriple : ((gaussianChartSliceMeasure ν₀ A (1/(2:ℝ)^N)).prod
      ((gaussianChartSliceMeasure ν₀ A (1/(2:ℝ)^N)).prod
        (gaussianChartSliceMeasure ν₀ A (1/(2:ℝ)^N))))
      (badChartTriples G (2*(1/(2:ℝ)^N)^a)) ≤ Btriple)
    (hbad : Btriple+2*ENNReal.ofReal M*Bpair ≤ ENNReal.ofReal (b^3/(4*M^3)))
    (hmass : (1/(2:ℝ)^N)^κ ≤ b^3/(2*M^5))
    (hcount : T ≤ (1/(2:ℝ)^N)^(-1-κ))
    (hcoef : P*(4*a₀)^s ≤ (1/(2:ℝ)^N)^(-κ))
    (herror : 144*(h:ℝ)*(1/(2:ℝ)^N) ≤ 3*((1/(2:ℝ)^N)^a)^2)
    (hbudget : ((1/(2:ℝ)^N)^(-1-κ))^3*((6*C+35)/(1/(2:ℝ)^N)^a)^6*
      ((1/(2:ℝ)^N)^(-κ)*(6*(1/(2:ℝ)^N))^s)^2 < ((1/(2:ℝ)^N)^κ)^2) :
    gaussianPrunedPairMass μ (Measure.map gnomonicChart ν₀) (1/(2:ℝ)^N)
      (fun g : Fin (N+1) => (1/(2:ℝ)^g.val)/2)
      (fun g => ENNReal.ofReal (P*(1/(2:ℝ)^g.val)^s)) TD (ENNReal.ofReal Mdir)
      (gaussianActiveRelation E J v
        ((1/(2:ℝ)^N)+(2*(1/4))*(1/(2:ℝ)^N)+(C*(1/(2:ℝ)^N))*Mrow)
        (ENNReal.ofReal T) true) (A,z) < ENNReal.ofReal b := by
  classical
  let δ : ℝ := 1/(2:ℝ)^N
  let r : Fin (N+1) → ℝ := fun g => (1/(2:ℝ)^g.val)/2
  let TP : Fin (N+1) → ℝ≥0∞ := fun g => ENNReal.ofReal (P*(1/(2:ℝ)^g.val)^s)
  let α := (gaussianPointSliceMeasure μ A z δ).restrict (gaussianPointGood μ δ r TP (A,z))
  let D := gnomonicChart ⁻¹' gaussianDirectionGood (Measure.map gnomonicChart ν₀) δ r TD (ENNReal.ofReal Mdir) A
  let β := (gaussianChartSliceMeasure ν₀ A δ).restrict D
  let R := δ+(2*(1/4))*δ+(C*δ)*Mrow
  let F := selectedChartRelation A z δ E J v R T
  let L : Space n → Finset (Space (n+1)) := fun p =>
    (cappedActiveAnchors A z (J (gnomonicChart p)) v R T).image v
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : (1:ℝ) ≤ (2:ℝ)^N)
  have hαP : α univ ≤ ENNReal.ofReal P := by
    have hh := gaussianPointGood_mass μ δ r TP (A,z) hμ 0 (by norm_num [r])
    simpa only [TP,Fin.val_zero,pow_zero,div_one,Real.one_rpow,mul_one] using hh
  have hα : α univ ≤ ENNReal.ofReal M := hαP.trans (ENNReal.ofReal_le_ofReal hPM)
  have hβ : β univ ≤ ENNReal.ofReal M :=
    (gnomonic_pruned_mass ν₀ A δ r TD (ENNReal.ofReal Mdir)).trans (ENNReal.ofReal_le_ofReal hMdir)
  have hF : MeasurableSet F := selectedChartRelation_measurable A z δ E hE J hJ v R T
  have hcost := restricted_chart_exceptional_triples ν₀ A δ D G (2*δ^a) hβ hpair htriple
  have hball := gaussian_point_endpoint_ball μ A z e N hP hs ha₀ haK hprojection hαP hcoef
  have hboundF := selectedChartRelation_point_bound A z δ E J v R T hbounded
  have hbandF := selectedChartRelation_kernel_band A z δ E J v R T hprojection
  have hcoverF := selectedChartRelation_original_cover A z δ E J v hMrow hT hA hbounded hanchor hcover
  have hcardL : ∀ p, ((L p).card:ℝ) ≤ δ^(-1-κ) := fun p =>
    (capped_original_cover_card A z (J (gnomonicChart p)) v R hT).trans hcount
  have hh := endpoint_chart_incidence_obstruction α β (gaussianRowMap A).ker e F hF G hG L
    hδ hδ1
    ha hC hsmall hM hb hα hβ (fun _ hu => hu.2) hboundF hbandF hball hcoverF hcardL
    (hcost.trans hbad) hmass (by nlinarith [herror]) hbudget
  rw [selected_chart_incidence_eq μ ν₀ hν₀ A z δ r TP TD (ENNReal.ofReal Mdir) E hE J hJ v R T] at hh
  exact hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ControlledEndpointGain
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
theorem controlled_endpoint_angular_gain {h N : ℕ} {t : ℝ}
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : Measure (Space (h+3))) (ν : Measure (Sphere (h+3)))
    (ν₀ : Measure (Space (h+2)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ν₀]
    (hνeq : Measure.map gnomonicChart ν₀ = ν)
    (B : Space h →ₗᵢ[ℝ] Space (h+3)) (w₀ : Sphere (h+3))
    (E : Set (Space (h+3) × Sphere (h+3)))
    (J : Sphere (h+3) → Finset κ) (v : κ → Space (h+3))
    (G : Set (Space (h+2) × Space (h+2))) (hG : MeasurableSet G)
    {ρ Lt Lq K C₀ Nc a κ₀ C a₀ b Bpair Btriple : ℝ}
    (hρ : 0 ≤ ρ) (hδρ : 1/(2:ℝ)^N ≤ ρ)
    (hB : ∀ i, inner ℝ (w₀:Space (h+3)) (B (EuclideanSpace.basisFun (Fin h) ℝ i)) = 0)
    (hν : ∀ᵐ w ∂ν, dist w w₀ ≤ ρ)
    (hstable : (h:ℝ)*((h+3:ℝ)*(2*ρ)) ≤ 1/2)
    (hsmall : 2*(h:ℝ)*(1/(2:ℝ)^N) < 1)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) (hν₀ : ∀ᵐ p ∂ν₀, ‖p‖ ≤ 1)
    (hμmass : μ univ ≤ 1) (hνmass : ν univ ≤ 1)
    (hLt : 0 ≤ Lt) (hLq : 0 ≤ Lq) (ht : (h:ℝ) < t)
    (hμball : ∀ x : Space (h+3), ∀ j : ℕ, j ≤ N →
      μ (Metric.ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (Lt*(1/(2:ℝ)^j)^t))
    (hνball : ∀ x : Sphere (h+3), ∀ j : ℕ, j ≤ N →
      ν (Metric.ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (Lq*(1/(2:ℝ)^j)^(h+1:ℝ)))
    (hpair : ∀ᵐ u : Sphere (h+3) × Sphere (h+3) ∂ν.prod ν,
      0 ≤ inner ℝ (u.1:Space (h+3)) (u.2:Space (h+3)))
    (hK : 1 ≤ K) (hNc : 0 < Nc)
    (hCpoint : (4*gaussianVectorBandConstant)^h*Lt*gaussianFrostmanFactor h t ≤ C₀)
    (hCdir : (2*gaussianPairBandConstant)^h*Lq*gaussianFrostmanFactor h (h+1:ℝ) ≤ C₀)
    (hCmass : (2*gaussianPairBandConstant)^h*(|Lq*gaussianFrostmanFactor h (h+1:ℝ)|+1) ≤ C₀)
    (hcard : ((N+1:ℕ):ℝ)*C₀ ≤ K) (hC₀ : C₀ ≤ K)
    (hlarge : 4*(1+2*(2:ℝ)^h+1) ≤ K)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hb : 0 < b)
    (hBp : 0 < Bpair) (hBt : 0 < Btriple)
    (ha₀ : 1 ≤ a₀) (haK : 4+4*(h:ℝ) ≤ a₀)
    (hbad : ENNReal.ofReal Btriple+2*ENNReal.ofReal (K^6)*ENNReal.ofReal Bpair ≤
      ENNReal.ofReal (b^3/(4*(K^6)^3)))
    (hmass : (1/(2:ℝ)^N)^κ₀ ≤ b^3/(2*(K^6)^5))
    (hcount : K^11*(Nc*(2*((1/(2:ℝ)^N)+(2*(1/4))*(1/(2:ℝ)^N)+
      (C*(1/(2:ℝ)^N))*((h+3:ℝ)*(2*ρ)+1)))^h) ≤ (1/(2:ℝ)^N)^(-1-κ₀))
    (hcoef : K^6*(4*a₀)^(t-(h:ℝ)) ≤ (1/(2:ℝ)^N)^(-κ₀))
    (herror : 144*(h:ℝ)*(1/(2:ℝ)^N) ≤ 3*((1/(2:ℝ)^N)^a)^2)
    (hbudget : ((1/(2:ℝ)^N)^(-1-κ₀))^3*((6*C+35)/(1/(2:ℝ)^N)^a)^6*
      ((1/(2:ℝ)^N)^(-κ₀)*(6*(1/(2:ℝ)^N))^(t-(h:ℝ)))^2 < ((1/(2:ℝ)^N)^κ₀)^2)
    (hbase :
      ENNReal.ofReal b*volume (coordinateBox h ((1/4)*((h+3:ℝ)*(2*ρ)+1)+1/(2:ℝ)^N))+
      (ENNReal.ofReal (K^6)*ENNReal.ofReal (K^3)*
        volume (coordinateBox h ((1/4)*((h+3:ℝ)*(2*ρ)+1)+1/(2:ℝ)^N)))*
        ((∫⁻ A, endpointPairCost ν₀ (1/(2:ℝ)^N) G A
          ∂(gaussianRows (h+3) h).restrict
            (gaussianRowNeighborhood (fun i => B (EuclideanSpace.basisFun (Fin h) ℝ i)) ((h+3:ℝ)*(2*ρ))))/
              ENNReal.ofReal Bpair)+
      (ENNReal.ofReal (K^6)*ENNReal.ofReal (K^3)*
        volume (coordinateBox h ((1/4)*((h+3:ℝ)*(2*ρ)+1)+1/(2:ℝ)^N)))*
        ((∫⁻ A, endpointTripleCost ν₀ (1/(2:ℝ)^N) (2*(1/(2:ℝ)^N)^a) G A
          ∂(gaussianRows (h+3) h).restrict
            (gaussianRowNeighborhood (fun i => B (EuclideanSpace.basisFun (Fin h) ℝ i)) ((h+3:ℝ)*(2*ρ))))/
              ENNReal.ofReal Btriple) ≤ ENNReal.ofReal (1/(4*K)))
    (hE : MeasurableSet E) (hJ : ∀ i, MeasurableSet {w | i ∈ J w})
    (hJN : ∀ w, ((J w).card : ℝ≥0∞) ≤ ENNReal.ofReal Nc)
    (hEb : ∀ u ∈ E, ‖u.1‖ ≤ 1/4) (hanchors : ∀ w, ∀ i ∈ J w, ‖v i‖ ≤ 1/4)
    (hcover : ∀ u ∈ E, ∃ i ∈ J u.2,
      ‖perpendicularPart (u.2:Space (h+3)) (u.1-v i)‖ ≤ C*(1/(2:ℝ)^N)) :
    ENNReal.ofReal ((2:ℝ)^h)*ENNReal.ofReal (gaussianLocalBandConstant (h+2) ρ^h)*
      (μ.prod ν) E < ENNReal.ofReal (1/K) := by
  classical
  let δ : ℝ := 1/(2:ℝ)^N
  let ε : ℝ := (h+3:ℝ)*(2*ρ)
  let Mrow : ℝ := ε+1
  let R : ℝ := δ+(2*(1/4))*δ+(C*δ)*Mrow
  let T : ℝ := K^11*(Nc*(2*R)^h)
  let rows : Fin h → Space (h+3) := fun i => B (EuclideanSpace.basisFun (Fin h) ℝ i)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hMrow : 0 ≤ Mrow := by dsimp [Mrow]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hrows (i : Fin h) : ‖rows i‖ ≤ 1 := by
    rw [show rows i = B (EuclideanSpace.basisFun (Fin h) ℝ i) from rfl,B.norm_map]
    exact ((EuclideanSpace.basisFun (Fin h) ℝ).norm_eq_one i).le
  have hwB : ∀ᵐ (w : Sphere (h+3)) ∂ν, ∀ i, |inner ℝ (w:Space (h+3)) (rows i)| ≤ ρ := by
    filter_upwards [hν] with w hw i
    exact transverse_frame_chart_bound B (w₀:Space (h+3)) hB hw i
  by_contra hnot
  have hmean := le_of_not_gt hnot
  have hfactor : ENNReal.ofReal ((2:ℝ)^h)*μ univ ≤ ENNReal.ofReal ((2:ℝ)^h) := by
    simpa only [mul_one] using mul_le_mul' le_rfl hμmass
  have hcast : ((h+2:ℕ):ℝ)+1 = (h+3:ℝ) := by push_cast; ring
  obtain ⟨A,hA,z,_,hp,htc,hbig⟩ := dyadic_original_slice_costs rows hrows μ ν N
    (by norm_num : (1/4:ℝ) < 1/2) hμ hδρ hwB hLt hLq ht (by linarith : (h:ℝ) < h+1)
    hμmass hνmass hμball hνball hpair hKpos (by positivity : 0 ≤ (2:ℝ)^h) hNc hR
    hCpoint hCdir hCmass hcard hC₀ hlarge hfactor E hE J hJ v hJN hmean
    (endpointPairCost ν₀ δ G) (endpointTripleCost ν₀ δ (2*δ^a) G)
    (endpointPairCost_measurable ν₀ δ hG) (endpointTripleCost_measurable ν₀ δ (2*δ^a) hG)
    (ENNReal.ofReal Bpair) (ENNReal.ofReal Btriple) (ENNReal.ofReal b)
    (ne_of_gt (ENNReal.ofReal_pos.mpr hBp)) (ne_of_gt (ENNReal.ofReal_pos.mpr hBt))
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (by simpa only [hcast] using hbase)
  rw [hcast] at hA
  have hdim : Module.finrank ℝ (gaussianRowMap A).ker = 3 := by
    simpa only [Nat.add_assoc,Nat.add_sub_cancel_left] using row_kernel_finrank A B hA hstable
  let e := sliceCoordinates (gaussianRowMap A).ker hdim
  have hdirMass : K^3 ≤ K^6 := pow_le_pow_right₀ hK (by norm_num)
  have hupper := gaussian_endpoint_slice_exclusion μ ν₀ hμ hν₀ A z e E hE J hJ v
    (fun g : Fin (N+1) => ENNReal.ofReal (K^3*(1/(2:ℝ)^g.val))) G hG
    (by positivity : 0 ≤ K^6) le_rfl hdirMass (by positivity : 0 < K^6) hMrow
    (by positivity) ha hC (sub_nonneg.mpr ht.le) hb ha₀ haK
    (gaussianRowNeighborhood_norm rows hrows hA) (row_kernel_projection_bound A B hA hstable)
    hsmall hEb hanchors hcover hp.le htc.le hbad hmass hcount hcoef herror hbudget
  rw [← hνeq] at hbig
  have hq : (h+1:ℝ)-(h:ℝ) = 1 := by ring
  simp only [gaussianPruningWeight_eq,hq,Real.rpow_one] at hbig
  exact (not_lt_of_ge hupper.le) hbig
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ActiveCoverScale
section
namespace OAI
namespace Falconer
theorem gaussian_active_cover_scale {δ ε κ q Nc D : ℝ} (h : ℕ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hεκ : ε ≤ κ) (hD : 0 ≤ D)
    (hNc : Nc ≤ δ^(-q-ε)) :
    (δ^(-κ))^11*(Nc*(2*(D*δ))^h) ≤
      (2*D)^h*(δ^(-κ))^12*δ^(-(q-(h:ℝ))) := by
  have hε : δ^(-ε) ≤ δ^(-κ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg hεκ)
  have hpower : δ^(-q-ε)*δ^h = δ^(-ε)*δ^(-(q-(h:ℝ))) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hδ,← Real.rpow_add hδ]
    congr 1
    ring
  calc
    _ ≤ (δ^(-κ))^11*(δ^(-q-ε)*(2*(D*δ))^h) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNc (by positivity)) (by positivity)
    _ = (2*D)^h*(δ^(-κ))^11*(δ^(-ε)*δ^(-(q-(h:ℝ)))) := by
      rw [show 2*(D*δ) = (2*D)*δ by ring,mul_pow]
      calc
        _ = (2*D)^h*(δ^(-κ))^11*(δ^(-q-ε)*δ^h) := by ring
        _ = _ := by rw [hpower]
    _ ≤ (2*D)^h*(δ^(-κ))^11*(δ^(-κ)*δ^(-(q-(h:ℝ)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hε (Real.rpow_nonneg hδ.le _)) (by positivity)
    _ = _ := by ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EndpointApplicationNumerics
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ENNReal
theorem endpoint_stable_small {h : ℕ} {δ ρ : ℝ} (hδ : δ ≤ ρ)
    (hs : (h:ℝ)*((h+3:ℝ)*(2*ρ)) ≤ 1/2) : 2*(h:ℝ)*δ < 1 := by
  have hh : 0 ≤ (h:ℝ) := Nat.cast_nonneg h
  have hn : (h+3:ℝ) ≥ 1 := by linarith
  have hb : (h:ℝ)*ρ ≤ 1/4 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hδ hh]
theorem endpoint_active_cover_power {h : ℕ} {δ ε u C ρ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hεu : ε ≤ u) (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hcount : (2*(1+2*(1/4)+C*((h+3:ℝ)*(2*ρ)+1)))^h*δ^(-1-12*u) ≤ δ^(-1-40*u)) :
    (δ^(-u))^11*(δ^(-(h+1:ℝ)-ε)*
      (2*(δ+(2*(1/4))*δ+(C*δ)*((h+3:ℝ)*(2*ρ)+1)))^h) ≤ δ^(-1-40*u) := by
  let D : ℝ := 1+2*(1/4)+C*((h+3:ℝ)*(2*ρ)+1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hh := gaussian_active_cover_scale h hδ hδ1 hεu hD
    (le_refl (δ^(-(h+1:ℝ)-ε)))
  have hr : δ+(2*(1/4))*δ+(C*δ)*((h+3:ℝ)*(2*ρ)+1) = D*δ := by dsimp [D]; ring
  rw [hr]
  have hq : -((h+1:ℝ)-(h:ℝ)) = -1 := by ring
  rw [hq] at hh
  simp only [gaussian_scale_power hδ,Nat.cast_ofNat] at hh
  have hp : δ^(-(12*u))*δ^((-1:ℝ)) = δ^(-1-12*u) := by
    rw [← Real.rpow_add hδ]; congr 1; ring
  rw [mul_assoc,hp] at hh
  simpa only [gaussian_scale_power hδ,Nat.cast_ofNat] using hh.trans hcount
theorem endpoint_bad_mass_ennreal {δ u τ : ℝ} (hδ : 0 < δ)
    (hbad : δ^τ+2*δ^(-6*u)*δ^τ ≤ (δ^(2*u))^3/(4*(δ^(-6*u))^3)) :
    ENNReal.ofReal (δ^τ)+2*ENNReal.ofReal ((δ^(-u))^6)*ENNReal.ofReal (δ^τ) ≤
      ENNReal.ofReal ((δ^(2*u))^3/(4*((δ^(-u))^6)^3)) := by
  have hp : (δ^(-u))^6 = δ^(-6*u) := by
    simpa only [Nat.cast_ofNat,neg_mul] using gaussian_scale_power hδ 6
  rw [hp]
  calc
    _ = ENNReal.ofReal (δ^τ+2*δ^(-6*u)*δ^τ) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2*δ^(-6*u)),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbad
theorem endpoint_selection_row_budget {δ u τ c₁ c₂ V : ℝ}
    (hδ : 0 < δ) (hV : 0 ≤ V) (Z A₁ A₂ : ℝ≥0∞)
    (hZ : Z ≤ ENNReal.ofReal V)
    (hA₁ : A₁ ≤ ENNReal.ofReal (δ^c₁)) (hA₂ : A₂ ≤ ENNReal.ofReal (δ^c₂))
    (hbase : V*δ^(2*u)+V*δ^(c₁-τ-9*u)+V*δ^(c₂-τ-9*u) ≤ δ^u/4) :
    ENNReal.ofReal (δ^(2*u))*Z+
      (ENNReal.ofReal ((δ^(-u))^6)*ENNReal.ofReal ((δ^(-u))^3)*Z)*(A₁/ENNReal.ofReal (δ^τ))+
      (ENNReal.ofReal ((δ^(-u))^6)*ENNReal.ofReal ((δ^(-u))^3)*Z)*(A₂/ENNReal.ofReal (δ^τ)) ≤
      ENNReal.ofReal (1/(4*δ^(-u))) := by
  have hh := endpoint_row_base_ennreal hδ hV Z A₁ A₂ hZ hA₁ hA₂ hbase
  have hp (j : ℕ) : (δ^(-u))^j = δ^(-((j:ℝ)*u)) := gaussian_scale_power hδ j
  have hi : δ^u/4 = 1/(4*δ^(-u)) := by rw [Real.rpow_neg hδ.le]; field_simp
  rw [hp 6,hp 3]
  simpa only [Nat.cast_ofNat,neg_mul,hi] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SmallGnomonicCap
section
namespace OAI
namespace Falconer
open Metric MeasureTheory
variable {n : ℕ}
lemma gnomonic_cap_coordinates_norm_le (w : Sphere (n+1)) {ρ : ℝ}
    (hw : dist w (gnomonicChart (0 : Space n)) ≤ ρ) (hρ : ρ ≤ 1/2) :
    ‖gnomonicCoordinates w‖ ≤ 2*ρ := by
  have hw0 := gnomonic_cap_first_coordinate w (hw.trans hρ)
  have hp : 0 < (w:Space (n+1)) 0 := by linarith
  let v : Space (n+1) := (w:Space (n+1))-northLift 0
  let t : Space n := WithLp.toLp 2 (fun i => v i.succ)
  have ht : ‖t‖ ≤ ‖v‖ := by
    have hs : ‖t‖^2 ≤ ‖v‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
      simp only [t]
      exact le_add_of_nonneg_left (sq_nonneg (v 0))
    nlinarith [norm_nonneg t,norm_nonneg v]
  have hv : ‖v‖ ≤ ρ := by
    simpa only [v,Subtype.dist_eq,gnomonicChart_zero_coe,dist_eq_norm] using hw
  have he : gnomonicCoordinates w = ((w:Space (n+1)) 0)⁻¹ • t := by
    ext i
    simp only [gnomonicCoordinates_apply,PiLp.smul_apply,smul_eq_mul,t,
      v,PiLp.sub_apply,northLift_succ,PiLp.zero_apply,sub_zero,div_eq_mul_inv]
    ring
  have hi : ((w:Space (n+1)) 0)⁻¹ ≤ 2 := by
    rw [← one_div]
    apply (div_le_iff₀ hp).mpr
    linarith
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_left (ht.trans hv) (inv_nonneg.mpr hp.le)).trans
    (mul_le_mul_of_nonneg_right hi (by linarith [norm_nonneg v]))
lemma small_gnomonic_cap_law (ν : Measure (Sphere (n+1)))
    (hν : ∀ᵐ w ∂ν, dist w (gnomonicChart (0 : Space n)) ≤ 1/8) :
    ∀ᵐ p ∂Measure.map gnomonicCoordinates ν, ‖p‖ ≤ 1/4 := by
  rw [ae_map_iff gnomonicCoordinates_measurable.aemeasurable
    (measurableSet_le measurable_norm measurable_const)]
  filter_upwards [hν] with w hw
  have hh := gnomonic_cap_coordinates_norm_le w hw (by norm_num : (1/8:ℝ) ≤ 1/2)
  norm_num at hh ⊢
  exact hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.CoordinateIntegral
section
namespace OAI
namespace Falconer
open MeasureTheory Set
public noncomputable def coordinateEquiv (n : ℕ) : Space (n+1) ≃ᵐ Space n × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin (n+1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)).trans
      (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ))).trans
        (MeasurableEquiv.prodComm : ℝ × Space n ≃ᵐ Space n × ℝ))
public noncomputable def coordinateJoin {n : ℕ} (x : Space n) (u : ℝ) : Space (n+1) :=
  (coordinateEquiv n).symm (x,u)
theorem coordinateJoin_eq {n : ℕ} (x : Space n) (u : ℝ) :
    coordinateJoin x u = WithLp.toLp 2 (Fin.cons u (WithLp.ofLp x)) := by
  change WithLp.toLp 2 (Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) 0 u
    (WithLp.ofLp x)) = _
  rw [Fin.insertNth_zero]
  simp only [cast_eq]
theorem coordinateEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (coordinateEquiv n) (volume : Measure (Space (n+1)))
      ((volume : Measure (Space n)).prod volume) := by
  have h₀ := PiLp.volume_preserving_ofLp (Fin (n+1))
  have h₁ := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have h₂ := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin n))
  have h₃ : MeasurePreserving Prod.swap
      ((volume : Measure ℝ).prod (volume : Measure (Space n)))
      ((volume : Measure (Space n)).prod volume) := Measure.measurePreserving_swap
  exact h₃.comp (h₂.comp (h₁.comp h₀))
theorem coordinate_integral {n : ℕ} (f : Space (n+1) → ℂ) :
    (∫ z, f z) = ∫ z : Space n × ℝ, f (coordinateJoin z.1 z.2)
      ∂(volume : Measure (Space n)).prod volume := by
  have h := (coordinateEquiv_measurePreserving n).symm
  exact (h.integral_comp' f).symm
theorem coordinate_iterated_integral {n : ℕ} (f : Space (n+1) → ℂ)
    (hf : Integrable f) :
    (∫ z, f z) = ∫ x : Space n, ∫ u : ℝ, f (coordinateJoin x u) := by
  have h := (coordinateEquiv_measurePreserving n).symm
  have hi : Integrable (fun z : Space n × ℝ => f (coordinateJoin z.1 z.2))
      ((volume : Measure (Space n)).prod volume) :=
    h.integrable_comp_of_integrable hf
  rw [coordinate_integral,integral_prod _ hi]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ChartCoordinates
section
namespace OAI
namespace Falconer
theorem coordinateJoin_inner {n : ℕ} (x y : Space n) (u v : ℝ) :
    inner ℝ (coordinateJoin x u) (coordinateJoin y v) = u*v + inner ℝ x y := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_succ]
  simp [coordinateJoin_eq]
  ring
theorem coordinateJoin_norm_sq {n : ℕ} (x : Space n) (u : ℝ) :
    ‖coordinateJoin x u‖^2 = u^2+‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,coordinateJoin_inner,real_inner_self_eq_norm_sq]
  ring
public noncomputable def chartPole (n : ℕ) : Space (n+2) :=
  coordinateJoin (0 : Space (n+1)) 1
public noncomputable def chartAxis (n : ℕ) : Space (n+2) :=
  coordinateJoin (coordinateJoin (0 : Space n) 1) 0
public noncomputable def transverseLift {n : ℕ} (x : Space n) : Space (n+2) :=
  coordinateJoin (coordinateJoin x 0) 0
@[simp] theorem chartPole_norm (n : ℕ) : ‖chartPole n‖ = 1 := by
  have h := coordinateJoin_norm_sq (0 : Space (n+1)) 1
  norm_num at h
  dsimp [chartPole]
  rcases h with h | h
  · exact h
  · nlinarith [norm_nonneg (coordinateJoin (0 : Space (n+1)) 1)]
@[simp] theorem chartAxis_norm (n : ℕ) : ‖chartAxis n‖ = 1 := by
  have h₁ := coordinateJoin_norm_sq (0 : Space n) 1
  have h₂ := coordinateJoin_norm_sq (coordinateJoin (0 : Space n) 1) 0
  dsimp [chartAxis]
  norm_num at h₁ h₂
  rcases h₁ with h₁ | h₁
  · nlinarith
  · nlinarith [norm_nonneg (coordinateJoin (0 : Space n) 1)]
@[simp] theorem transverseLift_norm {n : ℕ} (x : Space n) : ‖transverseLift x‖ = ‖x‖ := by
  have h₁ := coordinateJoin_norm_sq x 0
  have h₂ := coordinateJoin_norm_sq (coordinateJoin x 0) 0
  dsimp [transverseLift]
  norm_num at h₁ h₂
  nlinarith [norm_nonneg (coordinateJoin (coordinateJoin x 0) 0),norm_nonneg x]
@[simp] theorem chartPole_inner_transverse {n : ℕ} (x : Space n) :
    inner ℝ (chartPole n) (transverseLift x) = 0 := by
  simp [chartPole,transverseLift,coordinateJoin_inner]
@[simp] theorem chartPole_inner_axis (n : ℕ) :
    inner ℝ (chartPole n) (chartAxis n) = 0 := by
  simp [chartPole,chartAxis,coordinateJoin_inner]
@[simp] theorem transverseLift_inner_axis {n : ℕ} (x : Space n) :
    inner ℝ (transverseLift x) (chartAxis n) = 0 := by
  simp [transverseLift,chartAxis,coordinateJoin_inner]
theorem northLift_coordinateJoin {n : ℕ} (x : Space n) (u : ℝ) :
    northLift (coordinateJoin x u) =
      (chartPole n + transverseLift x) + u • chartAxis n := by
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [northLift,chartPole,transverseLift,chartAxis,coordinateJoin_eq]
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp [northLift,chartPole,transverseLift,chartAxis,coordinateJoin_eq]
    · simp [northLift,chartPole,transverseLift,chartAxis,coordinateJoin_eq]
theorem gnomonicChart_coordinateJoin {n : ℕ} (x : Space n) (u : ℝ) :
    (gnomonicChart (coordinateJoin x u) : Space (n+2)) =
      normalizedLine (chartPole n + transverseLift x) (chartAxis n) u := by
  simp only [gnomonicChart,normalizedLine,northLift_coordinateJoin]
theorem gnomonicDensity_coordinateJoin {n : ℕ} (x : Space n) (u : ℝ) :
    gnomonicDensity (coordinateJoin x u) = chartDensityKernel (n+2) (‖x‖,u) := by
  simp only [gnomonicDensity,chartDensityKernel,coordinateJoin_norm_sq]
  congr 1
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.GnomonicAffinePlate
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
variable {n : ℕ}
theorem coordinateJoin_one_eq_northLift (p : Space n) : coordinateJoin p 1 = northLift p := by
  rw [coordinateJoin_eq]
  rfl
theorem normalized_affine_chart_inner_le (v p : Space n) (s : ℝ) (hv : ‖v‖ = 1) :
    |inner ℝ (NormedSpace.normalize (coordinateJoin v (-s))) (gnomonicChart p : Space (n+1))| ≤
      |inner ℝ v p-s| := by
  have hn : 1 ≤ ‖coordinateJoin v (-s)‖ := by
    have hh := coordinateJoin_norm_sq v (-s)
    rw [hv] at hh
    nlinarith [norm_nonneg (coordinateJoin v (-s)),sq_nonneg s]
  have hp : 1 ≤ ‖northLift p‖ := by
    have hh := northLift_norm_sq p
    nlinarith [norm_nonneg (northLift p),sq_nonneg ‖p‖]
  have hn0 : 0 < ‖coordinateJoin v (-s)‖ := by linarith
  have hp0 : 0 < ‖northLift p‖ := by linarith
  have hni : ‖coordinateJoin v (-s)‖⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ hn0).mpr (by simpa only [one_mul] using hn)
  have hpi : ‖northLift p‖⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ hp0).mpr (by simpa only [one_mul] using hp)
  have hi : inner ℝ (coordinateJoin v (-s)) (northLift p) = inner ℝ v p-s := by
    rw [← coordinateJoin_one_eq_northLift,coordinateJoin_inner]
    ring
  change |inner ℝ (‖coordinateJoin v (-s)‖⁻¹ • coordinateJoin v (-s))
    (‖northLift p‖⁻¹ • northLift p)| ≤ _
  rw [inner_smul_left,inner_smul_right,conj_trivial,hi,abs_mul,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hn0.le),abs_of_nonneg (inv_nonneg.mpr hp0.le)]
  calc
    _ ≤ 1*(1*|inner ℝ v p-s|) :=
      mul_le_mul hni (mul_le_mul_of_nonneg_right hpi (abs_nonneg _))
        (by positivity) zero_le_one
    _ = _ := by ring
theorem gnomonic_affine_plate_transport (μ : Measure (Space n)) (v : Space n) (s r : ℝ)
    (hv : ‖v‖ = 1) :
    ∃ w : Sphere (n+1),
      μ {p | |inner ℝ v p-s| ≤ r} ≤
        (Measure.map gnomonicChart μ) {u | |inner ℝ (w:Space (n+1)) (u:Space (n+1))| ≤ r} := by
  have hn : coordinateJoin v (-s) ≠ 0 := by
    intro hz
    have hh := coordinateJoin_norm_sq v (-s)
    rw [hz,norm_zero,hv] at hh
    nlinarith [sq_nonneg s]
  let w : Sphere (n+1) := ⟨NormedSpace.normalize (coordinateJoin v (-s)),by
    rw [Metric.mem_sphere,dist_zero_right,norm_normalize hn]⟩
  refine ⟨w,?_⟩
  rw [Measure.map_apply (gnomonicChart_continuous n).measurable
    (measurableSet_le (by fun_prop) measurable_const)]
  apply measure_mono
  intro p hp
  exact (normalized_affine_chart_inner_le v p s hv).trans hp
theorem gnomonicCoordinates_map_affine_plate (ν : Measure (Sphere (n+1)))
    (hν : ∀ᵐ (w : Sphere (n+1)) ∂ν, 0 < (w:Space (n+1)) 0)
    (v : Space n) (s r : ℝ) (hv : ‖v‖ = 1) :
    ∃ w : Sphere (n+1),
      (Measure.map gnomonicCoordinates ν) {p | |inner ℝ v p-s| ≤ r} ≤
        ν {u : Sphere (n+1) | |inner ℝ (w:Space (n+1)) (u:Space (n+1))| ≤ r} := by
  obtain ⟨w,hw⟩ := gnomonic_affine_plate_transport
    (Measure.map gnomonicCoordinates ν) v s r hv
  rw [gnomonicCoordinates_map_recover ν hν] at hw
  exact ⟨w,hw⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ChartFiniteScaleBounds
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem dyadic_ball_all_radius {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (N : ℕ) {L q : ℝ} (hL : 1 ≤ L) (hq : 0 ≤ q) (hμ : μ univ ≤ 1)
    (hball : ∀ x : X, ∀ j : ℕ, j ≤ N → μ (ball x (1/(2:ℝ)^j)) ≤
      ENNReal.ofReal (L*(1/(2:ℝ)^j)^q))
    (x : X) {r : ℝ} (hr : 1/(2:ℝ)^N ≤ r) :
    μ (ball x r) ≤ ENNReal.ofReal (L*(2*r)^q) := by
  have hr0 : 0 < r := (by positivity : 0 < 1/(2:ℝ)^N).trans_le hr
  by_cases hr1 : r ≤ 1
  · obtain ⟨j,hj,hrj,hjr⟩ := Regularization.dyadic_radius_bracket hr hr1
    apply ((measure_mono (ball_subset_ball hrj)).trans (hball x j hj)).trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hjr hq) (by linarith))
  · have hp : 1 ≤ (2*r)^q := Real.one_le_rpow (by linarith) hq
    apply ((measure_mono (subset_univ _)).trans hμ).trans
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
theorem gnomonic_dyadic_ball_bound {n : ℕ}
    (ν : Measure (Sphere (n+1))) (N : ℕ) {L q : ℝ} (hL : 1 ≤ L) (hq : 0 ≤ q)
    (hν : ν univ ≤ 1) (hνpos : ∀ᵐ (w : Sphere (n+1)) ∂ν, 0 < (w:Space (n+1)) 0)
    (hball : ∀ x : Sphere (n+1), ∀ j : ℕ, j ≤ N → ν (ball x (1/(2:ℝ)^j)) ≤
      ENNReal.ofReal (L*(1/(2:ℝ)^j)^q))
    (p : Space n) {r : ℝ} (hr : 1/(2:ℝ)^N ≤ r) :
    (Measure.map gnomonicCoordinates ν) (ball p r) ≤ ENNReal.ofReal ((L*4^q)*r^q) := by
  have hr0 : 0 < r := (by positivity : 0 < 1/(2:ℝ)^N).trans_le hr
  have hh := (gnomonicCoordinates_map_ball ν hνpos p r).trans
    (dyadic_ball_all_radius ν N hL hq hν hball (gnomonicChart p) (hr.trans (by linarith)))
  apply hh.trans_eq
  congr 1
  rw [show 2*(2*r) = 4*r by ring,Real.mul_rpow (by norm_num) hr0.le]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.GaussianChartPairKernel
section
namespace OAI
namespace Falconer
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ}
 theorem gaussian_chart_pair_kernel {p q : Space n} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    gaussianChartPairWeight h r p q ≤
      ENNReal.ofReal ((4*gaussianPairBandConstant)^h) *
        ENNReal.ofReal ((1/(dist p q+r))^(h:ℝ)) := by
  have hC0 := gaussianPairBandConstant_pos
  let u : Space (n+1) := (gnomonicChart p : Space (n+1))
  let v : Space (n+1) := (gnomonicChart q : Space (n+1))
  have hu : ‖u‖ = 1 := sphere_norm (gnomonicChart p)
  have hv : ‖v‖ = 1 := sphere_norm (gnomonicChart q)
  have hsep : dist p q ≤ 4*‖perpendicularPart u v‖ := by
    simpa only [dist_eq_norm,norm_sub_rev,u,v] using gnomonic_pair_separation hp hq
  have hsingle : stdGaussian (Space (n+1)) {x | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ r} ≤
      ENNReal.ofReal (4*gaussianPairBandConstant*r^2/(dist p q+r)) := by
    apply (gaussian_two_band hu hv hr).trans
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hC : 0 ≤ gaussianPairBandConstant*r^2 := by positivity
    calc
      _ ≤ (gaussianPairBandConstant*r^2)*(4*(‖perpendicularPart u v‖+r)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        linarith
      _ = _ := by ring
  have hrows : gaussianRows (n+1) h
      {A | ∀ i, |inner ℝ u (A i)| ≤ r ∧ |inner ℝ v (A i)| ≤ r} ≤
      ENNReal.ofReal ((4*gaussianPairBandConstant*r^2/(dist p q+r))^h) := by
    have he : {A : Fin h → Space (n+1) | ∀ i,
        |inner ℝ u (A i)| ≤ r ∧ |inner ℝ v (A i)| ≤ r} =
        Set.pi univ (fun _ => {x | |inner ℝ u x| ≤ r ∧ |inner ℝ v x| ≤ r}) := by ext A; simp
    rw [gaussianRows,he,Measure.pi_pi]
    calc
      _ ≤ ∏ _ : Fin h, ENNReal.ofReal (4*gaussianPairBandConstant*r^2/(dist p q+r)) :=
        Finset.prod_le_prod' (fun _ _ => hsingle)
      _ = _ := by
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← ENNReal.ofReal_pow (by positivity)]
  apply (mul_le_mul' le_rfl hrows).trans_eq
  have he : (4*gaussianPairBandConstant*r^2/(dist p q+r))^h =
      ((4*gaussianPairBandConstant)*r^2)^h*(1/(dist p q+r))^(h:ℝ) := by
    rw [Real.rpow_natCast,div_pow,one_div,inv_pow,div_eq_mul_inv]
  rw [he,ENNReal.ofReal_mul (by positivity),← mul_assoc,
    gaussian_squared_band_normalization hr (by positivity)]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ChartPairTransfer
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ}
theorem chart_exceptional_pair_transfer (μ : Measure (Space n)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) (E : Set (Space n × Space n)) (hE : MeasurableSet E)
    {K q : ℝ} (hK : 0 ≤ K) (hq : (h:ℝ) < q) (g N : ℕ) (hg : g ≤ N)
    (hball : ∀ x : Space n, ∀ j : ℕ, j ≤ N →
      μ (ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (K*(1/(2:ℝ)^j)^q)) :
    (∫⁻ A : Fin h → Space (n+1), ((gaussianChartSliceMeasure μ A (1/(2:ℝ)^N)).prod
      (gaussianChartSliceMeasure μ A (1/(2:ℝ)^N))) E ∂gaussianRows (n+1) h) ≤
      ENNReal.ofReal ((4*gaussianPairBandConstant)^h) *
        (ENNReal.ofReal (((2:ℝ)^g)^(h:ℝ))*(μ.prod μ) E +
          ENNReal.ofReal (K*((2:ℝ)^g)^((h:ℝ)-q)*
            (1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q))))) := by
  let r := 1/(2:ℝ)^N
  let B : Set (Space n × Space n) := {p | dist p.1 p.2 < 1/(2:ℝ)^g}
  let f : Space n × Space n → ℝ≥0∞ :=
    fun p => ENNReal.ofReal ((1/(dist p.1 p.2+r))^(h:ℝ))
  let C := ENNReal.ofReal ((4*gaussianPairBandConstant)^h)
  let D := ENNReal.ofReal (((2:ℝ)^g)^(h:ℝ))
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hmass : ∀ᵐ p : Space n × Space n ∂(μ.prod μ).restrict E,
      ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 := by
    apply ae_restrict_of_ae
    exact (Measure.quasiMeasurePreserving_fst.ae hμ).and (Measure.quasiMeasurePreserving_snd.ae hμ)
  have hpoint : ∀ p, f p ≤ B.indicator f p+D := by
    intro p
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp]
      exact le_add_right le_rfl
    · rw [indicator_of_notMem hp,zero_add]
      have hd : 1/(2:ℝ)^g ≤ dist p.1 p.2 := le_of_not_gt hp
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow (by positivity) _ (Nat.cast_nonneg _)
      apply (div_le_iff₀ (by dsimp [r]; positivity : 0 < dist p.1 p.2+r)).mpr
      have hr : 0 ≤ r := by dsimp [r]; positivity
      calc
        1 = (2:ℝ)^g*(1/(2:ℝ)^g) := by field_simp
        _ ≤ (2:ℝ)^g*(dist p.1 p.2+r) := by gcongr; linarith
  rw [gaussian_chart_pair_average μ _ E hE]
  calc
    _ ≤ ∫⁻ p in E, C*f p ∂μ.prod μ := lintegral_mono_ae (by
      filter_upwards [hmass] with p hp
      exact gaussian_chart_pair_kernel hp.1 hp.2 (by positivity))
    _ = C*∫⁻ p in E, f p ∂μ.prod μ := lintegral_const_mul' C _ ENNReal.ofReal_ne_top
    _ ≤ C*(∫⁻ p in E, B.indicator f p+D ∂μ.prod μ) :=
      mul_le_mul' le_rfl (lintegral_mono hpoint)
    _ = C*((∫⁻ p in E, B.indicator f p ∂μ.prod μ)+D*(μ.prod μ) E) := by
      rw [lintegral_add_left (hf.indicator hB),lintegral_const,Measure.restrict_apply_univ]
    _ ≤ C*((∫⁻ p in B, f p ∂μ.prod μ)+D*(μ.prod μ) E) := by
      apply mul_le_mul' le_rfl
      apply add_le_add _ le_rfl
      rw [← lintegral_indicator hB]
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := by
      have hh := regularized_pair_potential μ hK (Nat.cast_nonneg _) hq g N hg (by simp) hball
      change C*((∫⁻ p in B, f p ∂μ.prod μ)+D*(μ.prod μ) E) ≤ _
      rw [add_comm]
      exact mul_le_mul' le_rfl (add_le_add le_rfl hh)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ChartPairPower
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {n h : ℕ}
 theorem chart_pair_power (h : ℕ) {q c₀ : ℝ} (hq : (h:ℝ) < q) (hc₀ : 0 < c₀) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (μ : Measure (Space n)) [IsProbabilityMeasure μ],
      (∀ᵐ x ∂μ, ‖x‖ ≤ 1) → ∀ E : Set (Space n × Space n), MeasurableSet E →
      (μ.prod μ) E ≤ ENNReal.ofReal (((2:ℝ)^N)^(-c₀)) →
      (∀ x : Space n, ∀ j : ℕ, j ≤ N →
        μ (ball x (1/(2:ℝ)^j)) ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*(1/(2:ℝ)^j)^q)) →
      (∫⁻ A : Fin h → Space (n+1), ((gaussianChartSliceMeasure μ A (1/(2:ℝ)^N)).prod
        (gaussianChartSliceMeasure μ A (1/(2:ℝ)^N))) E ∂gaussianRows (n+1) h) ≤
          ENNReal.ofReal (((2:ℝ)^N)^(-c)) := by
  obtain ⟨H₀,hH₀⟩ := exists_nat_gt (2*(h:ℝ)/c₀)
  let H := H₀+1
  have hH : 0 < H := by dsimp [H]; omega
  have hHr : (0:ℝ) < H := by exact_mod_cast hH
  have hfar : 0 < c₀-(h:ℝ)/(H:ℝ) := by
    have hh : 2*(h:ℝ)/c₀ < (H:ℝ) := by dsimp [H]; push_cast; linarith
    have hh' := (div_lt_iff₀ hc₀).mp hh
    apply sub_pos.mpr
    apply (div_lt_iff₀ hHr).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  let ε := (q-h)/(4*(H:ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hnear : 0 < (q-h)/(2*(H:ℝ))-ε := by
    have heq : (q-h)/(2*(H:ℝ)) = 2*ε := by dsimp [ε]; ring
    rw [heq]
    linarith
  let C := (4*gaussianPairBandConstant)^h
  let L := 1+(2:ℝ)^(h:ℝ)/(1-(2:ℝ)^((h:ℝ)-q))
  have hC : 0 ≤ C := by have := gaussianPairBandConstant_pos; dsimp [C]; positivity
  have hL : 0 ≤ L := by
    have hh : (2:ℝ)^((h:ℝ)-q) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    dsimp [L]
    positivity
  let c := min (c₀-(h:ℝ)/(H:ℝ)) ((q-h)/(2*(H:ℝ))-ε)/2
  have hc : 0 < c := half_pos (lt_min hfar hnear)
  have hcf : c < c₀-(h:ℝ)/(H:ℝ) := by dsimp [c]; have := min_le_left (c₀-(h:ℝ)/(H:ℝ)) ((q-h)/(2*(H:ℝ))-ε); linarith
  have hcn : c < (q-h)/(2*(H:ℝ))-ε := by dsimp [c]; have := min_le_right (c₀-(h:ℝ)/(H:ℝ)) ((q-h)/(2*(H:ℝ))-ε); linarith
  obtain ⟨Nc,hcost⟩ := weak_radial_two_costs hC (mul_nonneg hC hL) hcf hcn
  refine ⟨ε,c,hε,hc,2*H+Nc,?_⟩
  intro N hN μ _ hμ E hE hmass hball
  let R : ℝ := (2:ℝ)^N
  have hR : 0 < R := by dsimp [R]; positivity
  have hf : ((2:ℝ)^(N/H))^(h:ℝ) ≤ R^((h:ℝ)/(H:ℝ)) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hdiv : ((N/H:ℕ):ℝ) ≤ (N:ℝ)/(H:ℝ) := by
      apply (le_div_iff₀ hHr).mpr
      exact_mod_cast Nat.div_mul_le_self N H
    have hh := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg (α := ℝ) h)
    exact hh.trans_eq (by ring)
  have hn := radial_scale_window_decay hH (by omega : 2*H ≤ N)
    (j := N/H) le_rfl (sub_pos.mpr hq).le
  have hn' : ((2:ℝ)^(N/H))^((h:ℝ)-q) ≤ R^(-((q-h)/(2*(H:ℝ)))) := by
    convert hn using 1
    ring_nf
  apply (chart_exceptional_pair_transfer μ hμ E hE (by positivity) hq (N/H) N
    (Nat.div_le_self N H) hball).trans
  apply (mul_le_mul' le_rfl (add_le_add
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hf) hmass)
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn' (by positivity)) hL)))).trans
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = C*R^(-(c₀-(h:ℝ)/(H:ℝ)))+(C*L)*R^(-((q-h)/(2*(H:ℝ))-ε)) := by
      change C*(R^((h:ℝ)/(H:ℝ))*R^(-c₀)+
        R^ε*R^(-((q-h)/(2*(H:ℝ))))*L) = _
      have he₁ : R^((h:ℝ)/(H:ℝ))*R^(-c₀) = R^(-(c₀-(h:ℝ)/(H:ℝ))) := by
        rw [← Real.rpow_add hR]
        congr 1
        ring
      have he₂ : R^ε*R^(-((q-h)/(2*(H:ℝ)))) = R^(-((q-h)/(2*(H:ℝ))-ε)) := by
        rw [← Real.rpow_add hR]
        congr 1
        ring
      rw [he₁,he₂]
      ring
    _ ≤ _ := hcost N (by omega)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.SmallChartCube
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
public noncomputable def smallChartCube (d : ℕ) : DyadicCube d :=
  ⟨WithLp.toLp 2 (fun _ => -(1/2:ℝ)),1⟩
lemma smallChartCube_side (d : ℕ) : (smallChartCube d).side = 1 := rfl
lemma smallChartCube_center (d : ℕ) : (smallChartCube d).center = 0 := by
  ext i
  change -(1/2:ℝ)+1/2 = 0
  ring
lemma mem_smallChartCube {d : ℕ} {x : Space d} (hx : ‖x‖ ≤ 1/4) :
    x ∈ (smallChartCube d).carrier := by
  intro i
  have hi : |x i| ≤ 1/4 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx
  change -(1/2:ℝ) ≤ x i ∧ x i < -(1/2:ℝ)+1
  constructor <;> linarith [abs_le.mp hi]
lemma smallChartCube_norm {d : ℕ} {x : Space d} (hx : x ∈ (smallChartCube d).carrier) :
    ‖x‖ ≤ Real.sqrt d+1 := by
  have hc := (smallChartCube d).center_mem (by norm_num [smallChartCube])
  have hd := (smallChartCube d).dist_le (by norm_num [smallChartCube]) hx hc
  rw [smallChartCube_center,dist_zero_right,smallChartCube_side,mul_one] at hd
  linarith
lemma smallChartCube_full {d : ℕ} (μ : Measure (Space d))
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1/4) : μ (smallChartCube d).carrierᶜ = 0 := by
  apply measure_mono_null (show (smallChartCube d).carrierᶜ ⊆ {x | ¬ ‖x‖ ≤ 1/4} from ?_)
    (ae_iff.mp hμ)
  intro x hx hb
  exact hx (mem_smallChartCube hb)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialCapExtension
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem radial_cap_extension (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (G : Set (Space d × Space d)) {δ K ell : ℝ} (hK : 1 ≤ K) (hell : 0 ≤ ell)
    (hcap : ∀ x w : Space d, ∀ r : ℝ, δ ≤ r → r ≤ 1 →
      μ {z | (x,z) ∈ G ∧ ‖normalize (z-x)-w‖ ≤ r} ≤ ENNReal.ofReal (K*r^ell)) :
    ∀ x w : Space d, ∀ r : ℝ, δ ≤ r →
      μ {z | (x,z) ∈ G ∧ dist (normalize (z-x)) w < r} ≤ ENNReal.ofReal (K*r^ell) := by
  intro x w r hr
  by_cases hr1 : r ≤ 1
  · apply (measure_mono ?_).trans (hcap x w r hr hr1)
    intro z hz
    exact ⟨hz.1,by simpa only [dist_eq_norm] using hz.2.le⟩
  · have hr1' : 1 ≤ r := (lt_of_not_ge hr1).le
    have hp : 1 ≤ K*r^ell := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hr1' hell)
    exact (prob_le_one).trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialAllRadiusBound
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem radial_all_radius_bound (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (G : Set (Space d × Space d)) (N K : ℕ) {e ell ell₁ : ℝ}
    (hell : 0 ≤ ell) (hell₁ : ell ≤ ell₁) (he : 0 ≤ e) (hK : ell ≤ e*K)
    (hconst : (2:ℝ)^ell₁ ≤ ((2:ℝ)^N)^e)
    (hcap : ∀ j ∈ Finset.Icc (N/K) N, ∀ x w : Space d,
      μ {z | (x,z) ∈ G ∧ ‖normalize (z-x)-w‖ ≤ ((2:ℝ)^j)⁻¹} ≤
        ENNReal.ofReal (((2:ℝ)^j)^(-ell₁))) :
    ∀ x w : Space d, ∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
      μ {z | (x,z) ∈ G ∧ ‖normalize (z-x)-w‖ ≤ r} ≤
        ENNReal.ofReal (((2:ℝ)^N)^e*r^ell) := by
  intro x w r hr hr1
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hR0 : 0 < (2:ℝ)^N := by positivity
  by_cases hs : r ≤ ((2:ℝ)^(N/K))⁻¹
  · obtain ⟨j,hjB,hjN,hjr,hrj⟩ := radial_dyadic_bracket_above N (N/K) hr hs
    have hbound := hcap j (Finset.mem_Icc.mpr ⟨hjB,hjN⟩) x w
    apply (measure_mono (show {z | (x,z) ∈ G ∧ ‖normalize (z-x)-w‖ ≤ r} ⊆
      {z | (x,z) ∈ G ∧ ‖normalize (z-x)-w‖ ≤ ((2:ℝ)^j)⁻¹} from
      fun z hz => ⟨hz.1,hz.2.trans hjr⟩)).trans
    apply hbound.trans
    apply ENNReal.ofReal_le_ofReal
    calc
      ((2:ℝ)^j)^(-ell₁) = (((2:ℝ)^j)⁻¹)^ell₁ := by rw [Real.inv_rpow (by positivity),Real.rpow_neg (by positivity)]
      _ ≤ (2*r)^ell₁ := Real.rpow_le_rpow (by positivity) hrj.le (hell.trans hell₁)
      _ = (2:ℝ)^ell₁*r^ell₁ := Real.mul_rpow (by norm_num) hr0.le
      _ ≤ ((2:ℝ)^N)^e*r^ell := by
        apply mul_le_mul hconst (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hell₁) (by positivity) (by positivity)
  · have hb : ((2:ℝ)^(N/K))⁻¹ ≤ r := (lt_of_not_ge hs).le
    have hexp : (N/K:ℕ)*(ell:ℝ) ≤ (N:ℝ)*e := by
      have hdiv : ((N/K:ℕ):ℝ)*(K:ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.div_mul_le_self N K
      calc
        _ ≤ ((N/K:ℕ):ℝ)*(e*K) := mul_le_mul_of_nonneg_left hK (by positivity)
        _ = (((N/K:ℕ):ℝ)*(K:ℝ))*e := by ring
        _ ≤ (N:ℝ)*e := mul_le_mul_of_nonneg_right hdiv he
    have hone : (1:ℝ) ≤ ((2:ℝ)^N)^e*(((2:ℝ)^(N/K))⁻¹)^ell := by
      rw [Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity),
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      exact Real.one_le_rpow (by norm_num) (by linarith)
    calc
      _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal (1:ℝ) := by simp
      _ ≤ ENNReal.ofReal (((2:ℝ)^N)^e*r^ell) := ENNReal.ofReal_le_ofReal
        (hone.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb hell) (by positivity)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.DyadicScaleBallBounds
section
namespace OAI
namespace Falconer.Regularization
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem dyadic_scale_ball_extension (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (N : ℕ) {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hball : ∀ x : Space d, ∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
      μ (ball x r) ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*r^s))
    (x : Space d) {r : ℝ} (hr : ((2:ℝ)^N)⁻¹ ≤ r) :
    μ (ball x r) ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*r^s) := by
  by_cases hr1 : r ≤ 1
  · exact hball x r hr hr1
  have h1 : 1 ≤ ((2:ℝ)^N)^ε := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hε
  have h2 : 1 ≤ r^s := Real.one_le_rpow (le_of_not_ge hr1) hs
  calc
    _ ≤ 1 := prob_le_one
    _ = ENNReal.ofReal (1:ℝ) := by simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)
theorem dyadic_scale_cell_bound (hd : 0 < d) (Q : DyadicCube d) (hQ : Q.side = 1)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s)
    (hball : ∀ x : Space d, ∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
      μ (ball x r) ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*r^s))
    {a : ℕ} (ha : a ≤ N) (p : CellPath d) (hp : p.length = a) :
    (μ (Q.descendant p).carrier).toReal ≤
      (2*Real.sqrt d)^s*((2:ℝ)^N)^ε*((2:ℝ)^N)^(-s*(a:ℝ)/(N:ℝ)) := by
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  have hsqrt : 1 ≤ Real.sqrt (d:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  have hlow : ((2:ℝ)^N)⁻¹ ≤ 2*Real.sqrt d*(Q.descendant p).side := by
    rw [Q.descendant_side,hQ,hp]
    have hpow : ((2:ℝ)^N)⁻¹ ≤ ((2:ℝ)^a)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
    have hc : (1:ℝ) ≤ 2*Real.sqrt d := by linarith
    exact hpow.trans (by simpa only [one_div,one_mul] using
      mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (by positivity : (0:ℝ) ≤ 2^a)))
  have hmeasure : μ (Q.descendant p).carrier ≤
      ENNReal.ofReal (((2:ℝ)^N)^ε*(2*Real.sqrt d*(Q.descendant p).side)^s) := by
    apply (measure_mono ?_).trans
      (dyadic_scale_ball_extension μ N hε hs hball (Q.descendant p).center hlow)
    intro z hz
    have hh := (Q.descendant p).dist_le (Q.descendant_side_pos hside p).le hz
      ((Q.descendant p).center_mem (Q.descendant_side_pos hside p))
    exact mem_ball.mpr (by nlinarith [Q.descendant_side_pos hside p])
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
  have hsidep := Q.descendant_side_pos hside p
  rw [ENNReal.toReal_ofReal (by positivity)] at hh
  apply hh.trans_eq
  rw [Q.descendant_side,hQ,hp,show
    2*Real.sqrt d*(1/(2:ℝ)^a) = (2*Real.sqrt d)/(2:ℝ)^a by ring,
    Real.div_rpow (by positivity) (by positivity),dyadic_rpow_scale hN a s]
  ring
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.RadialBlockDepths
section
namespace OAI
namespace Falconer
public def radialBlockSize (N J : ℕ) : ℕ := N/(J+2)
public def radialBlockDepth (N J j : ℕ) : ℕ :=
  N-J*radialBlockSize N J+j*radialBlockSize N J
theorem radialBlockSize_total (N J : ℕ) : (J+2)*radialBlockSize N J ≤ N :=
  Nat.mul_div_le N (J+2)
theorem radialBlockDepth_le (N J : ℕ) {j : ℕ} (hj : j ≤ J) :
    radialBlockDepth N J j ≤ N := by
  have hh := radialBlockSize_total N J
  have hm := Nat.mul_le_mul_right (radialBlockSize N J) hj
  have hJB : J*radialBlockSize N J ≤ N := by nlinarith
  have he := Nat.sub_add_cancel hJB
  unfold radialBlockDepth
  omega
theorem radialBlockDepth_final (N J : ℕ) : radialBlockDepth N J J = N := by
  have hh := radialBlockSize_total N J
  unfold radialBlockDepth
  have hle : J*radialBlockSize N J ≤ N := by nlinarith
  exact Nat.sub_add_cancel hle
theorem radialBlockDepth_step (N J j : ℕ) :
    radialBlockDepth N J (j+1) = radialBlockDepth N J j+radialBlockSize N J := by
  unfold radialBlockDepth
  ring
theorem radialBlockDepth_mono (N J : ℕ) : Monotone (radialBlockDepth N J) := by
  intro i j hij
  unfold radialBlockDepth
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _
theorem radialBlockDepth_two_blocks (N J j : ℕ) :
    2*radialBlockSize N J ≤ radialBlockDepth N J j := by
  have hh := radialBlockSize_total N J
  have hJB : J*radialBlockSize N J ≤ N := by nlinarith
  have he := Nat.sub_add_cancel hJB
  unfold radialBlockDepth
  nlinarith
theorem radialBlockDepth_initial_upper {N : ℕ} (hN : 0 < N) (J : ℕ) :
    (radialBlockDepth N J 0:ℝ)/(N:ℝ) ≤ 2/((J:ℝ)+2)+(J:ℝ)/(N:ℝ) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hJ : (0:ℝ) < (J:ℝ)+2 := by positivity
  have ht := Nat.lt_mul_div_succ N (by omega : 0 < J+2)
  have ht' : (N:ℝ) < ((J:ℝ)+2)*((radialBlockSize N J:ℝ)+1) := by
    exact_mod_cast ht
  have htotal := radialBlockSize_total N J
  have hjb : J*radialBlockSize N J ≤ N := by nlinarith
  have he : (radialBlockDepth N J 0:ℝ) = (N:ℝ)-(J:ℝ)*(radialBlockSize N J:ℝ) := by
    simp only [radialBlockDepth,zero_mul,Nat.add_zero,Nat.cast_sub hjb,Nat.cast_mul]
  rw [he]
  apply (div_le_iff₀ hN').mpr
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) J]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialFreezingScales
section
namespace OAI
namespace Falconer
theorem reserved_block_freezing {d A q s : ℝ} (hd : 1 ≤ d) (hA : 0 < A)
    (hq : 0 < q) (hq1 : q ≤ 1) (hs : 0 < s) (hscale : s ≤ A*q^2) :
    Real.sqrt d*s < 8*d*A*q ∧
      8*(Real.sqrt d*s)^2/(8*d*A*q) ≤ s*q := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hr : 0 < 8*d*A*q := by positivity
  have hsq : q^2 ≤ q := by nlinarith
  have hb : s ≤ A*q := hscale.trans (mul_le_mul_of_nonneg_left hsq hA.le)
  constructor
  · have hroot : Real.sqrt d ≤ d := by
      nlinarith [Real.sq_sqrt hd0.le,Real.sqrt_nonneg d]
    have he : Real.sqrt d*s ≤ d*A*q := by
      calc
        _ ≤ d*s := mul_le_mul_of_nonneg_right hroot hs.le
        _ ≤ d*(A*q) := mul_le_mul_of_nonneg_left hb hd0.le
        _ = _ := by ring
    have hh : 0 < d*A*q := by positivity
    linarith
  · apply (div_le_iff₀ hr).mpr
    calc
      8*(Real.sqrt d*s)^2 = (8*d*s)*s := by
        rw [mul_pow,Real.sq_sqrt hd0.le]
        ring
      _ ≤ (8*d*s)*(A*q^2) := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = (s*q)*(8*d*A*q) := by ring
theorem dyadic_reserved_block_freezing {d : ℕ} (hd : 0 < d)
    {A : ℝ} (hA : 0 < A) {a b : ℕ} (hab : 2*b ≤ a) :
    Real.sqrt d*(A/(2:ℝ)^a) < 8*(d:ℝ)*A/(2:ℝ)^b ∧
      8*(Real.sqrt d*(A/(2:ℝ)^a))^2/(8*(d:ℝ)*A/(2:ℝ)^b) ≤ A/(2:ℝ)^(a+b) := by
  let q : ℝ := ((2:ℝ)^b)⁻¹
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hscale : A/(2:ℝ)^a ≤ A*q^2 := by
    have hh : A/(2:ℝ)^a ≤ A/(2:ℝ)^(2*b) :=
      div_le_div_of_nonneg_left hA.le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hab)
    have he : (2:ℝ)^(2*b) = ((2:ℝ)^b)^2 := by rw [Nat.mul_comm 2 b,pow_mul]
    simpa only [q,he,div_eq_mul_inv,inv_pow] using hh
  have hh := reserved_block_freezing (by exact_mod_cast hd : (1:ℝ) ≤ d)
    hA hq hq1 (show 0 < A/(2:ℝ)^a by positivity) hscale
  have he : (A/(2:ℝ)^a)*q = A/(2:ℝ)^(a+b) := by
    simp only [q,pow_add,div_eq_mul_inv,mul_inv_rev]
    ring
  simpa only [q,← div_eq_mul_inv,he] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.RadialBlockRadius
section
namespace OAI
namespace Falconer
theorem radial_block_radius_bound {A : ℝ} (hA : 0 ≤ A) (d N J : ℕ) :
    8*(d:ℝ)*A/(2:ℝ)^(radialBlockSize N J) ≤
      16*(d:ℝ)*A*((2:ℝ)^N)^(-1/((J:ℝ)+2)) := by
  have hJ : (0:ℝ) < (J:ℝ)+2 := by positivity
  have hh := Nat.lt_mul_div_succ N (by omega : 0 < J+2)
  have hb : (N:ℝ) < ((J:ℝ)+2)*((radialBlockSize N J:ℝ)+1) := by exact_mod_cast hh
  have hb' : -(radialBlockSize N J:ℝ) ≤ 1-(N:ℝ)/((J:ℝ)+2) := by
    have ht : (N:ℝ)/((J:ℝ)+2) < (radialBlockSize N J:ℝ)+1 :=
      (div_lt_iff₀ hJ).mpr (by simpa only [mul_comm] using hb)
    linarith
  have he : ((2:ℝ)^N)^(-1/((J:ℝ)+2)) = (2:ℝ)^(-(N:ℝ)/((J:ℝ)+2)) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  have hp : ((2:ℝ)^(radialBlockSize N J))⁻¹ ≤
      2*((2:ℝ)^N)^(-1/((J:ℝ)+2)) := by
    rw [← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ ≤ (2:ℝ)^(1-(N:ℝ)/((J:ℝ)+2)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hb'
      _ = _ := by
        rw [he,Real.rpow_sub (by norm_num),Real.rpow_one]
        rw [show -(N:ℝ)/((J:ℝ)+2) = -((N:ℝ)/((J:ℝ)+2)) by ring,
          Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        rfl
  calc
    _ = (8*(d:ℝ)*A)*((2:ℝ)^(radialBlockSize N J))⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ (8*(d:ℝ)*A)*(2*((2:ℝ)^N)^(-1/((J:ℝ)+2))) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring
theorem eventually_radial_block_radius_le_one {A : ℝ} (hA : 0 ≤ A) (d J : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 8*(d:ℝ)*A/(2:ℝ)^(radialBlockSize N J) ≤ 1 := by
  have hpow : 0 < (1:ℝ)/((J:ℝ)+2) := by positivity
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hpow (16*(d:ℝ)*A)
  refine ⟨N₀,fun N hN => (radial_block_radius_bound hA d N J).trans ?_⟩
  calc
    _ ≤ (((2:ℝ)^N)^(1/((J:ℝ)+2)))*(((2:ℝ)^N)^(-1/((J:ℝ)+2))) :=
      mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
    _ = 1 := by
      rw [← Real.rpow_add (by positivity),show
        (1/((J:ℝ)+2))+(-1/((J:ℝ)+2)) = 0 by ring,Real.rpow_zero]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialNearBallBounds
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem radial_near_ball_bound (hd : 2 ≤ d) (ν : Measure (Space d))
    [IsProbabilityMeasure ν] (N J : ℕ) {ε : ℝ}
    (hball : ∀ x : Space d, ∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
      ν (ball x r) ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*r^((d:ℝ)-1)))
    (hr1 : 8*(d:ℝ)/(2:ℝ)^(radialBlockSize N J) ≤ 1) (x : Space d) :
    ν (ball x (8*(d:ℝ)/(2:ℝ)^(radialBlockSize N J))) ≤
      ENNReal.ofReal ((16*(d:ℝ))^((d:ℝ)-1)*
        ((2:ℝ)^N)^(-(((d:ℝ)-1)/((J:ℝ)+2)-ε))) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 ≤ (d:ℝ)-1 := by linarith
  have hR : 0 < (2:ℝ)^N := by positivity
  have hlo : ((2:ℝ)^N)⁻¹ ≤ 8*(d:ℝ)/(2:ℝ)^(radialBlockSize N J) := by
    have hh : ((2:ℝ)^N)⁻¹ ≤ ((2:ℝ)^(radialBlockSize N J))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self N (J+2)))
    apply hh.trans
    have hb : (1:ℝ) ≤ 8*(d:ℝ) := by linarith
    simpa only [one_mul,div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr (by positivity : (0:ℝ) ≤ 2^(radialBlockSize N J)))
  apply (hball x _ hlo hr1).trans
  apply ENNReal.ofReal_le_ofReal
  have hb := radial_block_radius_bound (A := 1) (by norm_num) d N J
  simp only [mul_one] at hb
  calc
    _ ≤ ((2:ℝ)^N)^ε*((16*(d:ℝ))*((2:ℝ)^N)^(-1/((J:ℝ)+2)))^((d:ℝ)-1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb hs) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hR.le]
      rw [show ((2:ℝ)^N)^ε*((16*(d:ℝ))^((d:ℝ)-1)*
        ((2:ℝ)^N)^((-1/((J:ℝ)+2))*((d:ℝ)-1))) =
        (16*(d:ℝ))^((d:ℝ)-1)*(((2:ℝ)^N)^ε*
          ((2:ℝ)^N)^((-1/((J:ℝ)+2))*((d:ℝ)-1))) by ring,
        ← Real.rpow_add hR]
      congr 2
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialPinScaleBounds
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem radial_slab_scale_range {D η : ℝ} (hD : 1 ≤ D) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((2:ℝ)^N)⁻¹ ≤ D*((2:ℝ)^N)^(-η) ∧ D*((2:ℝ)^N)^(-η) ≤ 1 := by
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hη D
  refine ⟨N₀,fun N hN => ?_⟩
  have hR : 0 < (2:ℝ)^N := by positivity
  have hR1 : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
  constructor
  · calc
      _ = ((2:ℝ)^N)^(-(1:ℝ)) := (Real.rpow_neg_one _).symm
      _ ≤ ((2:ℝ)^N)^(-η) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
      _ ≤ D*((2:ℝ)^N)^(-η) := le_mul_of_one_le_left (by positivity) hD
  · calc
      _ ≤ ((2:ℝ)^N)^η*((2:ℝ)^N)^(-η) :=
        mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
      _ = 1 := by rw [← Real.rpow_add hR]; simp
theorem radial_pin_slab_bound (ν : Measure (Space d)) (N : ℕ)
    {ε ζ D η : ℝ} (hD : 0 ≤ D)
    (hlo : ((2:ℝ)^N)⁻¹ ≤ D*((2:ℝ)^N)^(-η))
    (hhi : D*((2:ℝ)^N)^(-η) ≤ 1)
    (hslab : ∀ w : Space d, ‖w‖ = 1 → ∀ a r : ℝ,
      ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
        ν {x | |inner ℝ w x-a| ≤ r} ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*r^ζ)) :
    ∀ w : Space d, ‖w‖ = 1 → ∀ a : ℝ,
      ν {x | |inner ℝ w x-a| ≤ D*((2:ℝ)^N)^(-η)} ≤
        ENNReal.ofReal (D^ζ*((2:ℝ)^N)^(-(η*ζ-ε))) := by
  intro w hw a
  apply (hslab w hw a _ hlo hhi).trans_eq
  congr 1
  rw [Real.mul_rpow hD (by positivity),← Real.rpow_mul (by positivity)]
  rw [show ((2:ℝ)^N)^ε*(D^ζ*((2:ℝ)^N)^(-η*ζ)) =
    D^ζ*(((2:ℝ)^N)^ε*((2:ℝ)^N)^(-η*ζ)) by ring,
    ← Real.rpow_add (by positivity)]
  congr 2
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileTelescoping
section
namespace OAI
namespace Falconer
open scoped ENNReal BigOperators
theorem profile_loss_product_ennreal {R : ℝ} (hR : 0 < R) (m : ℕ → ℝ) (A β : ℝ) (J : ℕ) :
    (∏ j ∈ Finset.range J, ENNReal.ofReal (R^(A-β*(m (j+1)-m j)))) =
      ENNReal.ofReal (R^((J:ℝ)*A-β*(m J-m 0))) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.prod_range_succ,ih,← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      ← Real.rpow_add hR]
    congr 2
    push_cast
    ring
theorem profile_loss_product_bound {R : ℝ} (hR : 1 ≤ R) (m : ℕ → ℝ)
    {A β s b ℓ : ℝ} (hβ : 0 ≤ β) (J : ℕ)
    (hmJ : s ≤ m J) (hm0 : m 0 ≤ b) (hgap : (J:ℝ)*A-β*(s-b) ≤ -ℓ) :
    (∏ j ∈ Finset.range J, ENNReal.ofReal (R^(A-β*(m (j+1)-m j)))) ≤
      ENNReal.ofReal (R^(-ℓ)) := by
  rw [profile_loss_product_ennreal (lt_of_lt_of_le zero_lt_one hR)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_exponent_le hR
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub hmJ hm0) hβ
  linarith
theorem density_profile_factor {R : ℝ} (hR : 0 < R) (a b β u v : ℝ) :
    (ENNReal.ofReal (R^(-a)))⁻¹*ENNReal.ofReal (R^(b-β*(v-u))) =
      ENNReal.ofReal (R^(a+b-β*(v-u))) := by
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hR _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hR.le _)),
    ← Real.rpow_neg hR.le,neg_neg,← Real.rpow_add hR]
  congr 2
  ring
theorem profile_fraction_eq {R : ℝ} (hR : 0 < R) (e β u v : ℝ) :
    R^e/(R^(v-u))^β = R^(e-β*(v-u)) := by
  rw [← Real.rpow_mul hR.le,← Real.rpow_sub hR]
  congr 1
  ring
theorem density_profile_product_bound {R : ℝ} (hR : 1 ≤ R)
    (m : ℕ → ℝ) {a b β s t ℓ : ℝ} (hβ : 0 ≤ β) (J : ℕ)
    (hmJ : s ≤ m J) (hm0 : m 0 ≤ t)
    (hgap : (J:ℝ)*(a+b)-β*(s-t) ≤ -ℓ) :
    (∏ j ∈ Finset.range J,
      (ENNReal.ofReal (R^(-a)))⁻¹*ENNReal.ofReal (R^(b-β*(m (j+1)-m j)))) ≤
      ENNReal.ofReal (R^(-ℓ)) := by
  simp_rw [density_profile_factor (lt_of_lt_of_le zero_lt_one hR)]
  exact profile_loss_product_bound hR m hβ J hmJ hm0 hgap
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialProfileProduct
section
namespace OAI
namespace Falconer.Regularization
open MeasureTheory
open scoped ENNReal BigOperators
variable {d : ℕ}
theorem sourceProfile_depth_upper (Q : DyadicCube d) (μ : Measure (Space d))
    {N B : ℕ} (hN : 0 < N) (hB : 0 < B) (p : CellPath d)
    {a : ℕ} (ha : a ≤ N) : sourceProfile Q μ N B p a ≤ (d:ℝ)*(a:ℝ)/(N:ℝ) := by
  have hh := regularizedProfile_increment hN
    (show regularizationLeaves Q μ N ⊆ cubePaths d N from Finset.filter_subset _ _)
    (regularizationLabel Q μ N B) hB p (u := 0) (v := (a:ℝ))
    le_rfl (Nat.cast_nonneg _) (Nat.cast_le.mpr ha)
  simpa only [sourceProfile,regularizedProfile_zero,sub_zero] using hh.2
theorem radial_profile_product_bound (Q : DyadicCube d) (μ : Measure (Space d))
    {N B : ℕ} (hN : 0 < N) (hB : 0 < B) (p : CellPath d)
    (J : ℕ) {e f β s loss ℓ : ℝ} (hβ : 0 ≤ β)
    (hfinal : s-loss ≤ sourceProfile Q μ N B p N)
    (hgap : (J:ℝ)*(e+f)-β*(s-loss-
      (d:ℝ)*(2/((J:ℝ)+2)+(J:ℝ)/(N:ℝ))) ≤ -ℓ) :
    (∏ j ∈ Finset.range J,
      (ENNReal.ofReal (((2:ℝ)^N)^(-e)))⁻¹ *
        ENNReal.ofReal (((2:ℝ)^N)^(f-β*(
          sourceProfile Q μ N B p (radialBlockDepth N J (j+1))-
            sourceProfile Q μ N B p (radialBlockDepth N J j))))) ≤
      ENNReal.ofReal (((2:ℝ)^N)^(-ℓ)) := by
  let m := fun j => sourceProfile Q μ N B p (radialBlockDepth N J j)
  apply density_profile_product_bound (one_le_pow₀ (by norm_num)) m hβ J
    (s := s-loss) (t := (d:ℝ)*(2/((J:ℝ)+2)+(J:ℝ)/(N:ℝ)))
  · simpa only [m,radialBlockDepth_final] using hfinal
  · have hh := sourceProfile_depth_upper Q μ hN hB p (radialBlockDepth_le N J (Nat.zero_le _))
    have hn := radialBlockDepth_initial_upper hN J
    exact hh.trans (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))
  · exact hgap
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialProfileGap
section
namespace OAI
namespace Falconer
theorem eventually_radial_profile_gap (d J : ℕ) {e f β loss ℓ : ℝ}
    (hgap : (J:ℝ)*(e+f)-β*((d:ℝ)-1-loss-2*(d:ℝ)/((J:ℝ)+2)) < -ℓ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < N ∧
      (J:ℝ)*(e+f)-β*((d:ℝ)-1-loss-
        (d:ℝ)*(2/((J:ℝ)+2)+(J:ℝ)/(N:ℝ))) ≤ -ℓ := by
  let margin := -ℓ-((J:ℝ)*(e+f)-β*((d:ℝ)-1-loss-2*(d:ℝ)/((J:ℝ)+2)))
  have hm : 0 < margin := sub_pos.mpr hgap
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (max 1 (β*(d:ℝ)*(J:ℝ)/margin))
  refine ⟨N₀,fun N hN => ?_⟩
  have hn : (1:ℝ) < N := (le_max_left _ _).trans_lt (hN₀.trans_le (by exact_mod_cast hN))
  have hn0 : 0 < N := by exact_mod_cast (zero_lt_one.trans hn)
  have hn' : (0:ℝ) < N := zero_lt_one.trans hn
  have hr : β*(d:ℝ)*(J:ℝ)/margin < (N:ℝ) :=
    (le_max_right _ _).trans_lt (hN₀.trans_le (by exact_mod_cast hN))
  have hb : β*(d:ℝ)*(J:ℝ)/(N:ℝ) < margin := by
    apply (div_lt_iff₀ hn').mpr
    have hh := (div_lt_iff₀ hm).mp hr
    nlinarith
  refine ⟨hn0,?_⟩
  have he : (J:ℝ)*(e+f)-β*((d:ℝ)-1-loss-
      (d:ℝ)*(2/((J:ℝ)+2)+(J:ℝ)/(N:ℝ))) =
      ((J:ℝ)*(e+f)-β*((d:ℝ)-1-loss-2*(d:ℝ)/((J:ℝ)+2)))+
        β*(d:ℝ)*(J:ℝ)/(N:ℝ) := by ring
  rw [he]
  dsimp [margin] at hb
  linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialRegularClasses
section
namespace OAI
namespace Falconer.Regularization
open Set MeasureTheory Metric
open scoped ENNReal
variable {d : ℕ}
theorem radial_regular_classes (hd : 2 ≤ d) (Q : DyadicCube d) (hQ : Q.side = 1)
    {ε lam : ℝ} (hε : 0 ≤ ε) (hεlam : ε < lam) :
    ∃ H N₀ : ℕ, 0 < H ∧ (H:ℝ) ≤ 1/lam+2 ∧
      (∀ N ≥ N₀, 0 < N ∧ 0 < N/H ∧ ((N/H:ℕ):ℝ) ≤ lam*(N:ℝ) ∧
        (2:ℝ)^(N/(N/H)+2) ≤ ((2:ℝ)^N)^lam) ∧ ∀ N ≥ N₀,
      ∀ (μ : Measure (Space d)) [IsProbabilityMeasure μ], μ Q.carrierᶜ = 0 →
      (∀ x : Space d, ∀ r : ℝ, ((2:ℝ)^N)⁻¹ ≤ r → r ≤ 1 →
        μ (ball x r) ≤ ENNReal.ofReal (((2:ℝ)^N)^ε*r^((d:ℝ)-1))) →
      let B := N/H
      let t := ENNReal.ofReal (((2:ℝ)^N)^(-lam))
      let L := regularizationLeaves Q μ N
      let F := regularizationLabel Q μ N B
      (regularizationIndex Q μ N B t).card ≤ N^(4*H+2) ∧
      μ (⋃ T ∈ regularizationIndex Q μ N B t, regularizationSet Q μ N B T)ᶜ ≤
        ((2:ℝ≥0∞)^(2*N))⁻¹+(N^(4*H+2):ℕ)*t ∧
      ∀ T ∈ regularizationIndex Q μ N B t,
        t ≤ classMeasure Q μ L F T univ ∧
        ∃ p ∈ regularizationLeaves Q μ N, regularizationLabel Q μ N B p = T ∧
          RegularizedProfileData Q (normalizedClass Q μ L F T)
            N ((d:ℝ)-1) lam (sourceUnitProfile Q μ N B p) := by
  have hlam : 0 < lam := hε.trans_lt hεlam
  have hs : 0 ≤ (d:ℝ)-1 := by
    have hh : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    linarith
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  obtain ⟨H,N₁,hH,hHb,hscales⟩ := PlanarFalconer.exists_bounded_regularization_control hlam
  obtain ⟨N₂,hconst⟩ := fixed_constant_absorbed (sub_pos.mpr hεlam) ((2*Real.sqrt d)^((d:ℝ)-1))
  obtain ⟨N₃,hN₃⟩ := exists_nat_gt ((d:ℝ)/lam)
  refine ⟨H,max (max H (d+3)) (max N₁ (max N₂ N₃)),hH,hHb,?_,?_⟩
  · intro N hN
    have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hh := hscales N hN₁
    exact ⟨hh.1,hh.2.1,hh.2.2.2.1,hh.2.2.2.2⟩
  intro N hN μ _ hcarry hball
  dsimp only
  have hNH : H ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hdN : d+3 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN₃' : N₃ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hscale := hscales N hN₁
  have hsmall : ((d:ℝ)-1)/(N:ℝ) ≤ lam := by
    apply (div_le_iff₀ (by exact_mod_cast hscale.1 : 0 < (N:ℝ))).mpr
    have hh : (d:ℝ)/lam < (N:ℝ) := hN₃.trans_le (by exact_mod_cast hN₃')
    have hh' := (div_lt_iff₀ hlam).mp hh
    nlinarith
  have hcell : ∀ j ≤ N, ∀ P : CellPath d, P.length = j →
      (μ (Q.descendant P).carrier).toReal ≤
        ((2:ℝ)^N)^lam*((2:ℝ)^N)^(-((d:ℝ)-1)*(j:ℝ)/(N:ℝ)) := by
    intro j hj P hP
    have hh := dyadic_scale_cell_bound (by omega : 0 < d) Q hQ μ hscale.1 hε hs hball hj P hP
    apply hh.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ (((2:ℝ)^N)^(lam-ε))*(((2:ℝ)^N)^ε) :=
        mul_le_mul_of_nonneg_right (hconst N hN₂) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  refine ⟨regularization_count_polynomial Q μ hH hNH hdN _,
    regularization_discarded_global Q hside μ hcarry hH hNH hdN _,?_⟩
  intro T hT
  refine ⟨(Finset.mem_filter.mp hT).2,?_⟩
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hT).1
  subst T
  refine ⟨p,hp,rfl,?_⟩
  apply sourceClass_profile_data Q hside μ hscale.1 hscale.2.1 hs hsmall
    hscale.2.2.2.1 hscale.2.2.2.2 hp
  intro j hj
  exact sourceProfile_frostman_lower Q hside μ hscale.1 hscale.2.1
    hscale.2.2.2.1 hscale.2.2.2.2 hp (retained_label_real_mass_lower Q μ hT) hcell hj
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FiniteOverlap
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators
variable {X ι : Type*} [MeasurableSpace X]
open scoped Classical
theorem finite_measure_sum_le_overlap (μ : Measure X) (I : Finset ι) (U : ι → Set X)
    (hU : ∀ i ∈ I, MeasurableSet (U i)) (L : ℕ)
    (hoverlap : ∀ x, (I.filter (fun i => x ∈ U i)).card ≤ L) :
    ∑ i ∈ I, μ (U i) ≤ (L:ℝ≥0∞)*μ univ := by
  classical
  have hp (x : X) : (∑ i ∈ I, (U i).indicator (fun _ => (1:ℝ≥0∞)) x) =
      ((I.filter (fun i => x ∈ U i)).card:ℝ≥0∞) := by
    simp only [Set.indicator_apply]
    rw [← Finset.sum_filter]
    simp
  calc
    _ = ∑ i ∈ I, ∫⁻ x, (U i).indicator (fun _ => (1:ℝ≥0∞)) x ∂μ :=
      Finset.sum_congr rfl (fun i hi => (lintegral_indicator_one (hU i hi)).symm)
    _ = ∫⁻ x, ∑ i ∈ I, (U i).indicator (fun _ => (1:ℝ≥0∞)) x ∂μ := by
      rw [lintegral_finsetSum' I (fun i hi => (measurable_const.indicator (hU i hi)).aemeasurable)]
    _ ≤ ∫⁻ _x, (L:ℝ≥0∞) ∂μ := lintegral_mono (fun x => by
      rw [hp]
      exact Nat.cast_le.mpr (hoverlap x))
    _ = _ := lintegral_const _
theorem heavy_family_card_bound (μ : Measure X) (I : Finset ι) (U : ι → Set X)
    (hU : ∀ i ∈ I, MeasurableSet (U i)) (L : ℕ)
    (hoverlap : ∀ x, (I.filter (fun i => x ∈ U i)).card ≤ L)
    (F : ℝ≥0∞) (hheavy : ∀ i ∈ I, F ≤ μ (U i)) :
    (I.card:ℝ≥0∞)*F ≤ (L:ℝ≥0∞)*μ univ := by
  calc
    _ = ∑ _i ∈ I, F := by simp
    _ ≤ ∑ i ∈ I, μ (U i) := Finset.sum_le_sum hheavy
    _ ≤ _ := finite_measure_sum_le_overlap μ I U hU L hoverlap
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.PublishedLoomisWhitney
section
namespace OAI
namespace Falconer
open scoped BigOperators
public abbrev dropGridCoordinate {n : ℕ} (i : Fin (n+1)) (z : Fin (n+1) → ℤ) : Fin n → ℤ :=
  fun j => z (i.succAbove j)
public def PublishedFiniteLoomisWhitney : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ S : Finset (Fin (n+1) → ℤ),
    S.card^n ≤ ∏ i : Fin (n+1), (S.image (dropGridCoordinate i)).card
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.IntegerBox
section
namespace OAI
namespace Falconer
open scoped BigOperators
variable {n : ℕ}
theorem integer_box_card (T : Finset (Fin n → ℤ)) (x : Fin n → ℝ) (r : ℝ) (L : ℕ)
    (hL : r+1/2 ≤ (L:ℝ)) (hT : ∀ z ∈ T, ∀ j, |(z j:ℝ)-x j| ≤ r) :
    T.card ≤ (2*L+1)^n := by
  classical
  let B (j : Fin n) := Finset.Icc (round (x j)-(L:ℤ)) (round (x j)+(L:ℤ))
  have hsub : T ⊆ Fintype.piFinset B := by
    intro z hz
    apply Fintype.mem_piFinset.mpr
    intro j
    exact Finset.mem_Icc.mpr (integer_near_real_bounds (z j) (x j) r L (hT z hz j) hL)
  have hB (j : Fin n) : (B j).card = 2*L+1 := by
    dsimp [B]
    rw [Int.card_Icc]
    omega
  exact (Finset.card_le_card hsub).trans_eq (by simp only [Fintype.card_piFinset,hB,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin])
theorem integer_box_cover_card {ι : Type*} [DecidableEq ι]
    (T : Finset (Fin n → ℤ)) (A : Finset ι) (x : ι → Fin n → ℝ) (r : ℝ) (L : ℕ)
    (hL : r+1/2 ≤ (L:ℝ))
    (hcover : ∀ z ∈ T, ∃ a ∈ A, ∀ j, |(z j:ℝ)-x a j| ≤ r) :
    T.card ≤ A.card*(2*L+1)^n := by
  classical
  let F : ι → Finset (Fin n → ℤ) := fun a => T.filter (fun z => ∀ j, |(z j:ℝ)-x a j| ≤ r)
  have hs : T ⊆ A.biUnion F := by
    intro z hz
    obtain ⟨a,ha,hza⟩ := hcover z hz
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hz,hza⟩⟩
  calc
    _ ≤ (A.biUnion F).card := Finset.card_le_card hs
    _ ≤ ∑ a ∈ A, (F a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, (2*L+1)^n := Finset.sum_le_sum (fun a _ =>
      integer_box_card (F a) (x a) r L hL (fun z hz => (Finset.mem_filter.mp hz).2))
    _ = _ := by simp
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.GeneralTransverseGrid
section
namespace OAI
namespace Falconer
open scoped BigOperators
variable {n : ℕ}
public noncomputable def euclideanIntegerGrid (δ : ℝ) (z : Fin (n+1) → ℤ) : Space (n+1) :=
  WithLp.toLp 2 (fun j => δ*(z j:ℝ))
theorem general_transverse_grid_count (hLW : PublishedFiniteLoomisWhitney) (hn : 1 ≤ n)
    (e : Space (n+1) ≃L[ℝ] Space (n+1))
    (v : Fin (n+1) → Space (n+1)) (A : Fin (n+1) → Finset (Space (n+1)))
    (S : Finset (Fin (n+1) → ℤ)) {δ C : ℝ} (hδ : 0 < δ)
    (haxis : ∀ i j : Fin (n+1), j ≠ i → (e.symm (v i)) j = 0)
    (L : ℕ) (hL : ‖e.symm.toContinuousLinearMap‖*C+1/2 ≤ (L:ℝ))
    (hcover : ∀ i : Fin (n+1), ∀ z ∈ S, ∃ a ∈ A i,
      ‖perpendicularPart (v i) (e (euclideanIntegerGrid δ z)-a)‖ ≤ C*δ) :
    S.card^n ≤ (∏ i : Fin (n+1), (A i).card)*(2*L+1)^(n*(n+1)) := by
  classical
  have hp (i : Fin (n+1)) : (S.image (dropGridCoordinate i)).card ≤ (A i).card*(2*L+1)^n := by
    apply integer_box_cover_card _ (A i) (fun a j => (e.symm a) (i.succAbove j)/δ)
      (‖e.symm.toContinuousLinearMap‖*C) L hL
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a,ha,ht⟩ := hcover i y hy
    refine ⟨a,ha,?_⟩
    intro j
    have hh := inverse_coordinate_tube_bound e (v i) (e (euclideanIntegerGrid δ y)) a
      (i.succAbove j) (haxis i (i.succAbove j) (Fin.succAbove_ne i j))
    rw [e.symm_apply_apply] at hh
    have hb := hh.trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    change |(y (i.succAbove j):ℝ)-(e.symm a) (i.succAbove j)/δ| ≤ _
    change |δ*(y (i.succAbove j):ℝ)-(e.symm a) (i.succAbove j)| ≤ _ at hb
    have hd : |(δ*(y (i.succAbove j):ℝ)-(e.symm a) (i.succAbove j))/δ| ≤
        ‖e.symm.toContinuousLinearMap‖*C := by
      rw [abs_div,abs_of_pos hδ]
      apply (div_le_iff₀ hδ).mpr
      nlinarith
    have he : (δ*(y (i.succAbove j):ℝ)-(e.symm a) (i.succAbove j))/δ =
        (y (i.succAbove j):ℝ)-(e.symm a) (i.succAbove j)/δ := by field_simp
    rwa [he] at hd
  calc
    _ ≤ ∏ i : Fin (n+1), (S.image (dropGridCoordinate i)).card := hLW n hn S
    _ ≤ ∏ i : Fin (n+1), (A i).card*(2*L+1)^n := Finset.prod_le_prod' (fun i _ => hp i)
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.GeneralGridRounding
section
namespace OAI
namespace Falconer
open Set Metric
variable {n : ℕ}
public noncomputable def euclideanRound (δ : ℝ) (x : Space (n+1)) : Fin (n+1) → ℤ :=
  fun j => round (x j/δ)
theorem euclideanRound_distance {δ : ℝ} (hδ : 0 < δ) (x : Space (n+1)) :
    dist x (euclideanIntegerGrid δ (euclideanRound δ x)) ≤ ((n+1:ℕ):ℝ)*δ/2 := by
  rw [dist_eq_norm]
  have hh := coordinate_norm_le_card_mul (x-euclideanIntegerGrid δ (euclideanRound δ x))
    (r := δ/2) (fun i => round_mesh_error hδ (x i))
  nlinarith
public noncomputable def integerGridBox (n L : ℕ) : Finset (Fin (n+1) → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(L:ℤ)) (L:ℤ))
theorem euclideanRound_mem_box {δ R : ℝ} (hδ : 0 < δ) (L : ℕ)
    (hL : R/δ+1 ≤ (L:ℝ)) (x : Space (n+1)) (hx : ‖x‖ ≤ R) :
    euclideanRound δ x ∈ integerGridBox n L := by
  apply Fintype.mem_piFinset.mpr
  intro i
  exact Finset.mem_Icc.mpr (round_bound hδ L hL (x i) ((PiLp.norm_apply_le x i).trans hx))
public noncomputable def roundedEuclideanGrid (E : Set (Space (n+1))) (δ : ℝ) (L : ℕ) :
    Finset (Fin (n+1) → ℤ) := by
  classical
  exact (integerGridBox n L).filter (fun z => ∃ x ∈ E, euclideanRound δ x = z)
theorem roundedEuclideanGrid_mem {E : Set (Space (n+1))} {δ R : ℝ} (hδ : 0 < δ)
    (L : ℕ) (hL : R/δ+1 ≤ (L:ℝ)) (hE : ∀ x ∈ E, ‖x‖ ≤ R)
    {x : Space (n+1)} (hx : x ∈ E) : euclideanRound δ x ∈ roundedEuclideanGrid E δ L := by
  classical
  exact Finset.mem_filter.mpr ⟨euclideanRound_mem_box hδ L hL x (hE x hx),x,hx,rfl⟩
theorem roundedEuclideanGrid_original {E : Set (Space (n+1))} {δ : ℝ} {L : ℕ}
    {z : Fin (n+1) → ℤ} (hz : z ∈ roundedEuclideanGrid E δ L) :
    ∃ x ∈ E, euclideanRound δ x = z := by
  classical
  exact (Finset.mem_filter.mp hz).2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.GridBallOverlap
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n : ℕ}
open scoped Classical
theorem grid_ball_overlap (S : Finset (Fin (n+1) → ℤ)) {δ C : ℝ}
    (hδ : 0 < δ) (L : ℕ) (hL : C+1/2 ≤ (L:ℝ)) (x : Space (n+1)) :
    (S.filter (fun z => ‖x-euclideanIntegerGrid δ z‖ ≤ C*δ)).card ≤ (2*L+1)^(n+1) := by
  apply integer_box_card _ (fun j => x j/δ) C L hL
  intro z hz j
  have hb := (PiLp.norm_apply_le (x-euclideanIntegerGrid δ z) j).trans (Finset.mem_filter.mp hz).2
  change |x j-δ*(z j:ℝ)| ≤ C*δ at hb
  have hd : |(x j-δ*(z j:ℝ))/δ| ≤ C := by
    rw [abs_div,abs_of_pos hδ]
    exact (div_le_iff₀ hδ).mpr hb
  have he : (x j-δ*(z j:ℝ))/δ = x j/δ-(z j:ℝ) := by field_simp
  rw [he,abs_sub_comm] at hd
  exact hd
theorem grid_ball_heavy_card (μ : Measure (Space (n+1)))
    (f : Space (n+1) → Space (n+1)) (hf : Measurable f)
    (S : Finset (Fin (n+1) → ℤ)) {δ C : ℝ} (hδ : 0 < δ)
    (L : ℕ) (hL : C+1/2 ≤ (L:ℝ)) (F : ℝ≥0∞)
    (hheavy : ∀ z ∈ S, F ≤ μ {x | ‖f x-euclideanIntegerGrid δ z‖ ≤ C*δ}) :
    (S.card:ℝ≥0∞)*F ≤ ((2*L+1)^(n+1):ℕ)*μ univ := by
  apply heavy_family_card_bound μ S
    (fun z => {x | ‖f x-euclideanIntegerGrid δ z‖ ≤ C*δ})
    (fun z _ => measurableSet_le (by fun_prop) measurable_const)
    ((2*L+1)^(n+1)) (fun x => grid_ball_overlap S hδ L hL (f x)) F hheavy
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.HeavyProjectedCover
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n : ℕ}
theorem heavy_projected_grid_cover (μ : Measure (Space (n+1)))
    (f : Space (n+1) → Space (n+1)) (hf : Measurable f)
    (T : Set (Space (n+1))) {R δ C : ℝ} (hδ : 0 < δ)
    (hT : ∀ z ∈ T, ‖f z‖ ≤ R) (F : ℝ≥0∞)
    (hheavy : ∀ z ∈ T, F ≤ μ {y | ‖f y-f z‖ ≤ C*δ})
    (L : ℕ) (hL : C+((n+1:ℕ):ℝ)+1/2 ≤ (L:ℝ)) :
    ∃ P : Finset (Space (n+1)),
      (∀ z ∈ T, ∃ p ∈ P, ‖f z-p‖ ≤ ((n+1:ℕ):ℝ)*δ) ∧
      (P.card:ℝ≥0∞)*F ≤ ((2*L+1)^(n+1):ℕ)*μ univ := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_ge (R/δ+1)
  let I := integerGridBox n N
  let U (q : Fin (n+1) → ℤ) : Set (Space (n+1)) :=
    {y | ‖f y-euclideanIntegerGrid δ q‖ ≤ (C+((n+1:ℕ):ℝ))*δ}
  let H := I.filter (fun q => F ≤ μ (U q))
  let P := H.image (euclideanIntegerGrid δ)
  have hm := grid_ball_heavy_card μ f hf H hδ L hL F
    (fun q hq => (Finset.mem_filter.mp hq).2)
  refine ⟨P,?_,?_⟩
  · intro z hz
    let q := euclideanRound δ (f z)
    have hqI : q ∈ I := euclideanRound_mem_box hδ N hN (f z) (hT z hz)
    have hclose : ‖f z-euclideanIntegerGrid δ q‖ ≤ ((n+1:ℕ):ℝ)*δ := by
      have he := euclideanRound_distance hδ (f z)
      rw [dist_eq_norm] at he
      have hd : 0 ≤ ((n+1:ℕ):ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
      exact he.trans (by linarith)
    have hsub : {y | ‖f y-f z‖ ≤ C*δ} ⊆ U q := by
      intro y hy
      change ‖f y-euclideanIntegerGrid δ q‖ ≤ _
      calc
        _ ≤ ‖f y-f z‖+‖f z-euclideanIntegerGrid δ q‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C*δ+((n+1:ℕ):ℝ)*δ := add_le_add hy hclose
        _ = _ := by ring
    have hqH : q ∈ H := Finset.mem_filter.mpr ⟨hqI,(hheavy z hz).trans (measure_mono hsub)⟩
    exact ⟨_,Finset.mem_image.mpr ⟨q,hqH,rfl⟩,hclose⟩
  · have hc : (P.card:ℝ≥0∞) ≤ (H.card:ℝ≥0∞) := by exact_mod_cast Finset.card_image_le
    exact (mul_le_mul' hc le_rfl).trans hm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialFreezing
section
namespace OAI
namespace Falconer
open NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem normalize_distance_scaled {u v : E} {r : ℝ}
    (hu : r ≤ ‖u‖) (hv : v ≠ 0) :
    r*dist (normalize u) (normalize v) ≤ 2*dist u v := by
  have he : ‖u‖ • (normalize u-normalize v) =
      u-v+(‖v‖-‖u‖) • normalize v := by
    rw [smul_sub,norm_smul_normalize,sub_smul,norm_smul_normalize]
    abel
  have hb := norm_add_le (u-v) ((‖v‖-‖u‖) • normalize v)
  rw [← he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    norm_smul,Real.norm_eq_abs,norm_normalize hv,mul_one] at hb
  have hn := abs_norm_sub_norm_le v u
  rw [norm_sub_rev v u] at hn
  rw [dist_eq_norm,dist_eq_norm]
  have hh := mul_le_mul_of_nonneg_right hu (norm_nonneg (normalize u-normalize v))
  linarith
theorem perpendicular_normalize_self (v : E) : perpendicularPart (normalize v) v = 0 := by
  by_cases hv : v = 0
  · simp [hv,perpendicularPart,NormedSpace.normalize]
  · have he : v = ‖v‖ • normalize v := (norm_smul_normalize v).symm
    calc
      _ = perpendicularPart (normalize v) (‖v‖ • normalize v) := congrArg _ he
      _ = ‖v‖ • perpendicularPart (normalize v) (normalize v) := perpendicularPart_smul _ _ _
      _ = 0 := by simp [perpendicularPart,norm_normalize hv]
theorem frozen_radial_tube_error (x c z y : E) {r D W : ℝ}
    (hr : 0 < r) (hcx : r ≤ ‖c-x‖) (hzx : z ≠ x)
    (hzc : ‖z-c‖ ≤ D) (hyc : ‖y-c‖ ≤ D)
    (htube : ‖perpendicularPart (normalize (z-x)) (y-x)‖ ≤ W) :
    ‖perpendicularPart (normalize (c-x)) (y-z)‖ ≤ W+8*D^2/r := by
  have hc0 : c-x ≠ 0 := norm_pos_iff.mp (hr.trans_le hcx)
  have hz0 : z-x ≠ 0 := sub_ne_zero.mpr hzx
  have hD : 0 ≤ D := (norm_nonneg _).trans hzc
  have hd : ‖normalize (c-x)-normalize (z-x)‖ ≤ 2*D/r := by
    apply (le_div_iff₀ hr).mpr
    have hh := normalize_distance_scaled hcx hz0
    have he : dist (c-x) (z-x) = ‖z-c‖ := by
      rw [dist_eq_norm,sub_sub_sub_cancel_right,norm_sub_rev]
    rw [he,dist_eq_norm] at hh
    nlinarith
  have hyz : ‖y-z‖ ≤ 2*D := by
    have hh := norm_sub_le_norm_sub_add_norm_sub y c z
    rw [norm_sub_rev c z] at hh
    linarith
  have hshift : perpendicularPart (normalize (z-x)) (y-z) =
      perpendicularPart (normalize (z-x)) (y-x) := by
    have he : y-z = (y-x)-(z-x) := by abel
    rw [he,perpendicularPart_sub,perpendicular_normalize_self,sub_zero]
  have herr := perpendicularPart_direction_error (norm_normalize hc0) (norm_normalize hz0) (y-z)
  have hu : ‖perpendicularPart (normalize (c-x)) (y-z) -
      perpendicularPart (normalize (z-x)) (y-z)‖ ≤ 8*D^2/r := by
    apply herr.trans
    calc
      _ ≤ 2*(2*D/r)*(2*D) := by gcongr
      _ = _ := by ring
  calc
    _ = ‖(perpendicularPart (normalize (c-x)) (y-z)-
        perpendicularPart (normalize (z-x)) (y-z))+
          perpendicularPart (normalize (z-x)) (y-z)‖ := by congr 1; abel
    _ ≤ ‖perpendicularPart (normalize (c-x)) (y-z)-
        perpendicularPart (normalize (z-x)) (y-z)‖+
          ‖perpendicularPart (normalize (z-x)) (y-z)‖ := norm_add_le _ _
    _ ≤ 8*D^2/r+W := add_le_add hu (by rw [hshift]; exact htube)
    _ = _ := add_comm _ _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.FrozenHeavyCover
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {n : ℕ}
theorem perpendicularPart_idempotent (v z : Space (n+1)) (hv : ‖v‖ = 1) :
    perpendicularPart v (perpendicularPart v z) = perpendicularPart v z := by
  simp [perpendicularPart,inner_sub_right,inner_smul_right,hv]
theorem frozen_heavy_tube_cover (μ : Measure (Space (n+1))) (x c : Space (n+1))
    {r D δ C B : ℝ} (hr : 0 < r) (hcx : r ≤ ‖c-x‖) (hδ : 0 < δ)
    (hfreeze : 8*D^2/r ≤ δ) (hsource : ∀ᵐ y ∂μ, ‖y-c‖ ≤ D)
    (T : Set (Space (n+1)))
    (hT : ∀ z ∈ T, z ≠ x ∧ ‖z-c‖ ≤ D ∧ ‖z‖ ≤ B)
    (F : ℝ≥0∞)
    (hheavy : ∀ z ∈ T, F ≤ μ {y |
      ‖perpendicularPart (normalize (z-x)) (y-x)‖ ≤ C*δ})
    (L : ℕ) (hL : C+1+((n+1:ℕ):ℝ)+1/2 ≤ (L:ℝ)) :
    ∃ P : Finset (Space (n+1)),
      (∀ z ∈ T, ∃ p ∈ P,
        ‖perpendicularPart (normalize (c-x)) (z-p)‖ ≤ ((n+1:ℕ):ℝ)*δ) ∧
      (P.card:ℝ≥0∞)*F ≤ ((2*L+1)^(n+1):ℕ)*μ univ := by
  let v := normalize (c-x)
  have hv : ‖v‖ = 1 := norm_normalize (norm_pos_iff.mp (hr.trans_le hcx))
  let f : Space (n+1) → Space (n+1) := perpendicularPart v
  have hf : Measurable f := by unfold f perpendicularPart; fun_prop
  have hbd : ∀ z ∈ T, ‖f z‖ ≤ B := fun z hz =>
    (norm_perpendicularPart_le hv z).trans (hT z hz).2.2
  have hmass : ∀ z ∈ T, F ≤ μ {y | ‖f y-f z‖ ≤ (C+1)*δ} := by
    intro z hz
    apply (hheavy z hz).trans
    apply measure_mono_ae
    filter_upwards [hsource] with y hy
    intro ht
    have hh := frozen_radial_tube_error x c z y hr hcx (hT z hz).1 (hT z hz).2.1 hy ht
    change ‖perpendicularPart v y-perpendicularPart v z‖ ≤ _
    rw [← perpendicularPart_sub]
    exact hh.trans (by nlinarith)
  obtain ⟨P,hP,hcard⟩ := heavy_projected_grid_cover μ f hf T hδ hbd F hmass L hL
  refine ⟨P,?_,hcard⟩
  intro z hz
  obtain ⟨p,hp,hclose⟩ := hP z hz
  refine ⟨p,hp,?_⟩
  have he : perpendicularPart v (z-p) = perpendicularPart v (f z-p) := by
    rw [perpendicularPart_sub,perpendicularPart_sub]
    dsimp [f]
    rw [perpendicularPart_idempotent v z hv]
  rw [he]
  exact (norm_perpendicularPart_le hv _).trans hclose
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.TroublesomeCovers
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {n : ℕ}
theorem troublesome_pair_covers (μ : Measure (Space (n+1))) [IsProbabilityMeasure μ]
    (c : Space (n+1)) {r D δ C B F : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hF : 0 < F)
    (hfreeze : 8*D^2/r ≤ δ) (hsource : ∀ᵐ y ∂μ, ‖y-c‖ ≤ D)
    (L : ℕ) (hL : C+1+((n+1:ℕ):ℝ)+1/2 ≤ (L:ℝ)) :
    ∃ A : Space (n+1) → Finset (Space (n+1)),
      (∀ z p, (z,p) ∈ troublesomePair μ c r D B (C*δ) (ENNReal.ofReal F) →
        ∃ a ∈ A p, ‖perpendicularPart (NormedSpace.normalize (c-p)) (z-a)‖ ≤
          ((n+1:ℕ):ℝ)*δ) ∧
      ∀ p, ((A p).card:ℝ) ≤ ((2*L+1)^(n+1):ℕ)/F := by
  classical
  have hall (p : Space (n+1)) : ∃ P : Finset (Space (n+1)),
      (∀ z, (z,p) ∈ troublesomePair μ c r D B (C*δ) (ENNReal.ofReal F) →
        ∃ a ∈ P, ‖perpendicularPart (NormedSpace.normalize (c-p)) (z-a)‖ ≤
          ((n+1:ℕ):ℝ)*δ) ∧ (P.card:ℝ) ≤ ((2*L+1)^(n+1):ℕ)/F := by
    by_cases hp : ∃ z, (z,p) ∈ troublesomePair μ c r D B (C*δ) (ENNReal.ofReal F)
    · obtain ⟨z,hz⟩ := hp
      obtain ⟨P,hP,hcard⟩ := frozen_heavy_tube_cover μ p c hr hz.1 hδ hfreeze hsource
        {z | (z,p) ∈ troublesomePair μ c r D B (C*δ) (ENNReal.ofReal F)}
        (fun z hz => ⟨hz.2.1,hz.2.2.1,hz.2.2.2.1⟩) (ENNReal.ofReal F)
        (fun z hz => hz.2.2.2.2.le) L hL
      refine ⟨P,hP,?_⟩
      apply (le_div_iff₀ hF).mpr
      have hfinite : ((((2*L+1)^(n+1):ℕ):ℝ≥0∞)*μ univ) ≠ ∞ := by
        rw [measure_univ,mul_one]
        exact ENNReal.natCast_ne_top _
      have hc := ENNReal.toReal_mono hfinite hcard
      simpa only [measure_univ,mul_one,ENNReal.toReal_mul,ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal hF.le] using hc
    · refine ⟨∅,fun z hz => False.elim (hp ⟨z,hz⟩),?_⟩
      simp only [Finset.card_empty,Nat.cast_zero]
      exact div_nonneg (Nat.cast_nonneg _) hF.le
  choose A hA using hall
  exact ⟨A,fun z p hz => (hA p).1 z hz,fun p => (hA p).2⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.CommonTupleIncidence
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
public def commonTupleRelation (k : ℕ) (E : Set (X × W)) : Set (X × (Fin k → W)) :=
  {p | ∀ i, (p.1,p.2 i) ∈ E}
theorem commonTupleRelation_measurable (k : ℕ) (E : Set (X × W)) (hE : MeasurableSet E) :
    MeasurableSet (commonTupleRelation k E) := by
  simp only [commonTupleRelation, ofPred_forall]
  exact MeasurableSet.iInter (fun i => hE.preimage (by fun_prop))
omit [MeasurableSpace X] in
theorem commonTupleRelation_fiber (k : ℕ) (ν : Measure W) [SigmaFinite ν]
    (E : Set (X × W)) (x : X) :
    (Measure.pi (fun _ : Fin k => ν)) (Prod.mk x ⁻¹' commonTupleRelation k E) =
      (ν (Prod.mk x ⁻¹' E))^k := by
  have he : Prod.mk x ⁻¹' commonTupleRelation k E = Set.pi univ (fun _ => Prod.mk x ⁻¹' E) := by
    ext w
    simp only [commonTupleRelation,mem_preimage,mem_ofPred_eq,mem_pi,mem_univ,true_implies]
  rw [he,Measure.pi_pi]
  simp
theorem common_tuple_incidence_moment (μ : Measure X) (ν : Measure W)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {k : ℕ} (hk : 2 ≤ k)
    (E : Set (X × W)) (hE : MeasurableSet E) :
    ((μ.prod ν) E)^k ≤
      (μ.prod (Measure.pi (fun _ : Fin k => ν))) (commonTupleRelation k E)*(μ univ)^(k-1) := by
  have hf : Measurable (fun x : X => ν (Prod.mk x ⁻¹' E)) := measurable_measure_prodMk_left hE
  have hh := incidence_moment μ (fun x : X => ν (Prod.mk x ⁻¹' E)) hf.aemeasurable hk
  rw [Measure.prod_apply hE,Measure.prod_apply (commonTupleRelation_measurable k E hE)]
  simpa only [commonTupleRelation_fiber] using hh
theorem exists_good_common_tuple (μ : Measure X) (ν : Measure W)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {k : ℕ} (hk : 2 ≤ k)
    (E : Set (X × W)) (hE : MeasurableSet E)
    (B : Set (Fin k → W)) (hB : MeasurableSet B) (t : ℝ≥0∞)
    (hgap : (μ univ)^(k-1)*(t*(ν univ)^k + μ univ*(Measure.pi (fun _ : Fin k => ν)) B) <
      ((μ.prod ν) E)^k) :
    ∃ w ∉ B, t < μ {x | (x,w) ∈ commonTupleRelation k E} := by
  classical
  let ξ := Measure.pi (fun _ : Fin k => ν)
  let F := commonTupleRelation k E ∩ (univ ×ˢ Bᶜ)
  have hF : MeasurableSet F := (commonTupleRelation_measurable k E hE).inter
    (MeasurableSet.univ.prod hB.compl)
  have hξ : ξ univ = (ν univ)^k := by
    have he : (univ : Set (Fin k → W)) = Set.pi univ (fun _ => (univ : Set W)) := by ext; simp
    rw [he,Measure.pi_pi]
    simp
  by_contra! hn
  have hfiber (w : Fin k → W) : μ ((fun x => (x,w)) ⁻¹' F) ≤ t := by
    by_cases hw : w ∈ B
    · have he : (fun x => (x,w)) ⁻¹' F = ∅ := by
        ext x
        simp only [F,mem_preimage,mem_inter_iff,mem_prod,mem_univ,mem_compl_iff,hw,
          not_true_eq_false,and_false,mem_empty_iff_false]
      simp only [he,measure_empty,zero_le]
    · exact (measure_mono (fun _ hx => hx.1)).trans (hn w hw)
  have hgood : (μ.prod ξ) F ≤ t*(ν univ)^k := by
    rw [Measure.prod_apply_symm hF]
    calc
      _ ≤ ∫⁻ _w, t ∂ξ := lintegral_mono hfiber
      _ = _ := by rw [lintegral_const,hξ,mul_comm]
  have hsub : commonTupleRelation k E ⊆ F ∪ (univ ×ˢ B) := by
    intro p hp
    by_cases hb : p.2 ∈ B
    · exact Or.inr ⟨mem_univ _,hb⟩
    · exact Or.inl ⟨hp,mem_univ _,hb⟩
  have hu : (μ.prod ξ) (commonTupleRelation k E) ≤ t*(ν univ)^k+μ univ*ξ B := by
    apply ((measure_mono hsub).trans (measure_union_le _ _)).trans
    exact add_le_add hgood (by rw [Measure.prod_prod])
  have hm := common_tuple_incidence_moment μ ν hk E hE
  have hle := hm.trans (mul_le_mul' hu le_rfl)
  rw [mul_comm] at hle
  exact (not_lt_of_ge hle) hgap
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.GeneralFrameBound
section
namespace OAI
namespace Falconer
open scoped BigOperators
variable {d : ℕ}
theorem euclideanColumnLinear_norm (v : Fin d → Space d) (hv : ∀ i, ‖v i‖ ≤ 1)
    (x : Space d) : ‖euclideanColumnLinear v x‖ ≤ (d:ℝ)*‖x‖ := by
  change ‖∑ i : Fin d, x i • v i‖ ≤ _
  calc
    _ ≤ ∑ i : Fin d, ‖x i • v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact (mul_le_mul (PiLp.norm_apply_le x i) (hv i) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    _ = _ := by simp
theorem euclideanDualCoordinates_norm (v : Fin d → Space d) (hv : ∀ i, ‖v i‖ ≤ 1)
    (x : Space d) : ‖euclideanDualCoordinates v x‖ ≤
      ((d:ℝ)^2*(d.factorial:ℝ)/|(euclideanColumnMatrix v).det|)*‖x‖ := by
  let B : ℝ := (d.factorial:ℝ)/|(euclideanColumnMatrix v).det|
  have hB : 0 ≤ B := div_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hM (i j : Fin d) : |euclideanColumnMatrix v i j| ≤ 1 :=
    (PiLp.norm_apply_le (v j) i).trans (hv j)
  have hi (i : Fin d) : |euclideanDualCoordinates v x i| ≤ (d:ℝ)*B*‖x‖ := by
    change |∑ j : Fin d, (euclideanColumnMatrix v)⁻¹ i j*x j| ≤ _
    calc
      _ ≤ ∑ j : Fin d, |(euclideanColumnMatrix v)⁻¹ i j*x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, B*‖x‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (unit_entry_inverse_bound _ hM i j) (PiLp.norm_apply_le x j) (abs_nonneg _) hB
      _ = _ := by simp [mul_assoc]
  have hh := coordinate_norm_le_card_mul (euclideanDualCoordinates v x) hi
  apply hh.trans_eq
  dsimp [B]
  ring
theorem exists_general_transverse_frame (v : Fin d → Space d) (hv : ∀ i, ‖v i‖ ≤ 1)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgram : Δ ≤ Real.sqrt (Matrix.gram ℝ v).det) :
    ∃ e : Space d ≃L[ℝ] Space d,
      (∀ i, e (EuclideanSpace.basisFun (Fin d) ℝ i) = v i) ∧
      (∀ i j, j ≠ i → (e.symm (v i)) j = 0) ∧
      ‖e.toContinuousLinearMap‖ ≤ (d:ℝ) ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ (d:ℝ)^2*(d.factorial:ℝ)/Δ := by
  rw [euclideanColumnMatrix_gram_sqrt] at hgram
  have hdet : (euclideanColumnMatrix v).det ≠ 0 := by
    intro hz
    rw [hz,abs_zero] at hgram
    linarith
  let e := euclideanColumnEquiv v hdet
  have he (i : Fin d) : e (EuclideanSpace.basisFun (Fin d) ℝ i) = v i := by
    change (∑ j : Fin d, (EuclideanSpace.basisFun (Fin d) ℝ i) j • v j) = v i
    simp
  refine ⟨e,he,?_,?_,?_⟩
  · intro i j hji
    rw [← he i,e.symm_apply_apply]
    simp [EuclideanSpace.basisFun_apply,hji]
  · apply e.toContinuousLinearMap.opNorm_le_bound (Nat.cast_nonneg _)
    exact euclideanColumnLinear_norm v hv
  · apply e.symm.toContinuousLinearMap.opNorm_le_bound (by positivity)
    intro x
    change ‖e.symm x‖ ≤ _
    rw [euclideanColumnEquiv_symm_apply]
    apply (euclideanDualCoordinates_norm v hv x).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact div_le_div_of_nonneg_left (by positivity) hΔ hgram
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.GeneralPhysicalTubeCover
section
namespace OAI
namespace Falconer
open Set Metric
open scoped BigOperators
variable {n : ℕ}
theorem general_physical_tube_cover (hLW : PublishedFiniteLoomisWhitney) (hn : 1 ≤ n)
    (e : Space (n+1) ≃L[ℝ] Space (n+1))
    (he : ‖e.toContinuousLinearMap‖ ≤ ((n+1:ℕ):ℝ)) (v : Fin (n+1) → Space (n+1))
    (hv : ∀ i, ‖v i‖ = 1)
    (haxis : ∀ i j : Fin (n+1), j ≠ i → (e.symm (v i)) j = 0)
    (E : Set (Space (n+1))) (A : Fin (n+1) → Finset (Space (n+1))) (R : ℝ)
    (hE : ∀ x ∈ E, ‖x‖ ≤ R) {δ C : ℝ} (hδ : 0 < δ)
    (L : ℕ) (hL : ‖e.symm.toContinuousLinearMap‖*(C+((n+1:ℕ):ℝ)^2)+1/2 ≤ (L:ℝ))
    (hcover : ∀ i : Fin (n+1), ∀ x ∈ E, ∃ a ∈ A i,
      ‖perpendicularPart (v i) (x-a)‖ ≤ C*δ) :
    ∃ P : Finset (Space (n+1)),
      (∀ x ∈ E, ∃ p ∈ P, dist x p ≤ ((n+1:ℕ):ℝ)^2*δ) ∧
      P.card^n ≤ (∏ i : Fin (n+1), (A i).card)*(2*L+1)^(n*(n+1)) := by
  classical
  let E' := e.symm '' E
  obtain ⟨N,hN⟩ := exists_nat_ge (‖e.symm.toContinuousLinearMap‖*R/δ+1)
  have hE' : ∀ y ∈ E', ‖y‖ ≤ ‖e.symm.toContinuousLinearMap‖*R := by
    rintro y ⟨x,hx,rfl⟩
    exact (e.symm.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left (hE x hx) (norm_nonneg _))
  let S := roundedEuclideanGrid E' δ N
  have hclose (y : Space (n+1)) :
      dist (e y) (e (euclideanIntegerGrid δ (euclideanRound δ y))) ≤ ((n+1:ℕ):ℝ)^2*δ := by
    calc
      _ = ‖e (y-euclideanIntegerGrid δ (euclideanRound δ y))‖ := by rw [dist_eq_norm,map_sub]
      _ ≤ ‖e.toContinuousLinearMap‖*‖y-euclideanIntegerGrid δ (euclideanRound δ y)‖ :=
        e.toContinuousLinearMap.le_opNorm _
      _ ≤ ((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)*δ/2) := by
        apply mul_le_mul he (by simpa only [dist_eq_norm] using euclideanRound_distance hδ y)
          (norm_nonneg _) (Nat.cast_nonneg _)
      _ ≤ _ := by nlinarith [sq_nonneg ((n+1:ℕ):ℝ)]
  have hgrid : ∀ i : Fin (n+1), ∀ z ∈ S, ∃ a ∈ A i,
      ‖perpendicularPart (v i) (e (euclideanIntegerGrid δ z)-a)‖ ≤ (C+((n+1:ℕ):ℝ)^2)*δ := by
    intro i z hz
    obtain ⟨y,hy,hz'⟩ := roundedEuclideanGrid_original hz
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨a,ha,hta⟩ := hcover i x hx
    have hd := hclose (e.symm x)
    rw [e.apply_symm_apply,hz',dist_comm] at hd
    have herr : ‖perpendicularPart (v i) (e (euclideanIntegerGrid δ z)-a)-
        perpendicularPart (v i) (x-a)‖ ≤ ((n+1:ℕ):ℝ)^2*δ := by
      rw [← perpendicularPart_sub,sub_sub_sub_cancel_right]
      exact (norm_perpendicularPart_le (hv i) _).trans (by simpa only [dist_eq_norm] using hd)
    refine ⟨a,ha,?_⟩
    calc
      _ = ‖(perpendicularPart (v i) (e (euclideanIntegerGrid δ z)-a)-
          perpendicularPart (v i) (x-a))+perpendicularPart (v i) (x-a)‖ := by congr 1; abel
      _ ≤ ‖perpendicularPart (v i) (e (euclideanIntegerGrid δ z)-a)-
          perpendicularPart (v i) (x-a)‖+‖perpendicularPart (v i) (x-a)‖ := norm_add_le _ _
      _ ≤ ((n+1:ℕ):ℝ)^2*δ+C*δ := add_le_add herr hta
      _ = _ := by ring
  let P := S.image (fun z => e (euclideanIntegerGrid δ z))
  refine ⟨P,?_,?_⟩
  · intro x hx
    have hy : e.symm x ∈ E' := mem_image_of_mem _ hx
    have hz : euclideanRound δ (e.symm x) ∈ S := roundedEuclideanGrid_mem hδ N hN hE' hy
    refine ⟨e (euclideanIntegerGrid δ (euclideanRound δ (e.symm x))),Finset.mem_image.mpr ⟨_,hz,rfl⟩,?_⟩
    simpa only [e.apply_symm_apply] using hclose (e.symm x)
  · have hcard : P.card ≤ S.card := Finset.card_image_le
    exact (Nat.pow_le_pow_left hcard n).trans (general_transverse_grid_count hLW hn e v A S hδ haxis L hL hgrid)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.GeneralTransverseCount
section
namespace OAI
namespace Falconer
open Set Metric
open scoped BigOperators
variable {n : ℕ}
public noncomputable def generalTubeCountConstant (d : ℕ) (C : ℝ) : ℝ :=
  2*(d:ℝ)^2*(d.factorial:ℝ)*(C+(d:ℝ)^2)+4
theorem general_transverse_tube_cover (hLW : PublishedFiniteLoomisWhitney) (hn : 1 ≤ n)
    (v : Fin (n+1) → Space (n+1)) (hv : ∀ i, ‖v i‖ = 1)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hgram : Δ ≤ Real.sqrt (Matrix.gram ℝ v).det)
    (E : Set (Space (n+1))) (A : Fin (n+1) → Finset (Space (n+1))) (R : ℝ)
    (hE : ∀ x ∈ E, ‖x‖ ≤ R) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hcover : ∀ i : Fin (n+1), ∀ x ∈ E, ∃ a ∈ A i,
      ‖perpendicularPart (v i) (x-a)‖ ≤ C*δ) :
    ∃ P : Finset (Space (n+1)),
      (∀ x ∈ E, ∃ p ∈ P, dist x p ≤ ((n+1:ℕ):ℝ)^2*δ) ∧
      (P.card:ℝ)^n ≤ (∏ i : Fin (n+1), ((A i).card:ℝ))*
        (generalTubeCountConstant (n+1) C/Δ)^(n*(n+1)) := by
  obtain ⟨e,_,haxis,he,hei⟩ := exists_general_transverse_frame v (fun i => (hv i).le) hΔ hgram
  let D : ℝ := ((n+1:ℕ):ℝ)^2*((n+1).factorial:ℝ)
  let L := Nat.ceil (D*(C+((n+1:ℕ):ℝ)^2)/Δ+1/2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hCd : 0 ≤ C+((n+1:ℕ):ℝ)^2 := by positivity
  have hL : ‖e.symm.toContinuousLinearMap‖*(C+((n+1:ℕ):ℝ)^2)+1/2 ≤ (L:ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    have hh := mul_le_mul_of_nonneg_right hei hCd
    calc
      _ ≤ (D/Δ)*(C+((n+1:ℕ):ℝ)^2)+1/2 := add_le_add hh le_rfl
      _ = _ := by ring
  have hsize : 2*(L:ℝ)+1 ≤ generalTubeCountConstant (n+1) C/Δ := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ D*(C+((n+1:ℕ):ℝ)^2)/Δ+1/2 by positivity)
    change (L:ℝ) < D*(C+((n+1:ℕ):ℝ)^2)/Δ+1/2+1 at hc
    have hm := mul_lt_mul_of_pos_right hc hΔ
    have hd : (D*(C+((n+1:ℕ):ℝ)^2)/Δ)*Δ = D*(C+((n+1:ℕ):ℝ)^2) := div_mul_cancel₀ _ hΔ.ne'
    apply (le_div_iff₀ hΔ).mpr
    have hconst : generalTubeCountConstant (n+1) C =
        2*D*(C+((n+1:ℕ):ℝ)^2)+4 := by
      unfold generalTubeCountConstant D
      ring
    rw [hconst]
    nlinarith
  obtain ⟨P,hP,hcard⟩ := general_physical_tube_cover hLW hn e he v hv haxis E A R hE hδ L hL hcover
  have hreal : (P.card:ℝ)^n ≤ (∏ i : Fin (n+1), ((A i).card:ℝ))*(2*(L:ℝ)+1)^(n*(n+1)) := by
    exact_mod_cast hcard
  have hb : 0 ≤ 2*(L:ℝ)+1 := by positivity
  have hp : 0 ≤ ∏ i : Fin (n+1), ((A i).card:ℝ) :=
    Finset.prod_nonneg (fun i _ => Nat.cast_nonneg _)
  exact ⟨P,hP,hreal.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hb hsize _) hp)⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.GeneralTubeMass
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal BigOperators
variable {n : ℕ}
theorem general_tube_mass_power (hLW : PublishedFiniteLoomisWhitney) (hn : 1 ≤ n)
    (μ : Measure (Space (n+1)))
    (v : Fin (n+1) → Space (n+1)) (hv : ∀ i, ‖v i‖ = 1)
    {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hgram : Δ ≤ Real.sqrt (Matrix.gram ℝ v).det)
    (E : Set (Space (n+1))) (A : Fin (n+1) → Finset (Space (n+1))) (R : ℝ)
    (hE : ∀ x ∈ E, ‖x‖ ≤ R) {δ C H : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hball : ∀ p : Space (n+1), μ (ball p ((((n+1:ℕ):ℝ)^2+1)*δ)) ≤ ENNReal.ofReal H)
    (hcover : ∀ i : Fin (n+1), ∀ x ∈ E, ∃ a ∈ A i,
      ‖perpendicularPart (v i) (x-a)‖ ≤ C*δ) :
    (μ E).toReal^n ≤ (∏ i : Fin (n+1), ((A i).card:ℝ))*
      (generalTubeCountConstant (n+1) C/Δ)^(n*(n+1))*H^n := by
  obtain ⟨P,hP,hcard⟩ := general_transverse_tube_cover hLW hn v hv hΔ hΔ1 hgram E A R hE hδ hC hcover
  have hm : μ E ≤ ENNReal.ofReal ((P.card:ℝ)*H) := by
    calc
      _ ≤ μ (⋃ p ∈ P, ball p ((((n+1:ℕ):ℝ)^2+1)*δ)) := by
        apply measure_mono
        intro x hx
        obtain ⟨p,hp,hd⟩ := hP x hx
        exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hp,by change dist x p < _; nlinarith⟩⟩
      _ ≤ ∑ p ∈ P, μ (ball p ((((n+1:ℕ):ℝ)^2+1)*δ)) := measure_biUnion_finset_le P _
      _ ≤ ∑ _p ∈ P, ENNReal.ofReal H := Finset.sum_le_sum (fun p _ => hball p)
      _ = (P.card:ℝ≥0∞)*ENNReal.ofReal H := by simp only [Finset.sum_const,nsmul_eq_mul]
      _ = _ := by rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hH)] at hreal
  calc
    _ ≤ ((P.card:ℝ)*H)^n := pow_le_pow_left₀ ENNReal.toReal_nonneg hreal n
    _ = (P.card:ℝ)^n*H^n := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (pow_nonneg hH n)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.RadialIncidenceBound
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal BigOperators
variable {n : ℕ}
theorem radial_tube_incidence_bound (hLW : PublishedFiniteLoomisWhitney) (hn : 1 ≤ n)
    (μ ν : Measure (Space (n+1))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : Space (n+1)) {r R : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hR : ∀ᵐ x ∂ν, ‖c-x‖ ≤ R) (K : ℝ≥0∞)
    (hslab : ∀ u : Space (n+1), ‖u‖ = 1 →
      ν {x | |inner ℝ u x-inner ℝ u c| ≤ R*r} ≤ K)
    (E : Set (Space (n+1) × Space (n+1))) (hE : MeasurableSet E)
    (A : Space (n+1) → Finset (Space (n+1))) (B : ℝ)
    (hbounded : ∀ x w, (x,w) ∈ E → ‖x‖ ≤ B)
    {δ C H M t : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hH : 0 ≤ H) (ht : 0 ≤ t)
    (hball : ∀ p : Space (n+1), μ (ball p ((((n+1:ℕ):ℝ)^2+1)*δ)) ≤ ENNReal.ofReal H)
    (hcover : ∀ x w, (x,w) ∈ E → ∃ a ∈ A w,
      ‖perpendicularPart (NormedSpace.normalize (c-w)) (x-a)‖ ≤ C*δ)
    (hcard : ∀ w, ((A w).card:ℝ) ≤ M)
    (hbudget : M^(n+1)*(generalTubeCountConstant (n+1) C/r^(n+1))^(n*(n+1))*H^n ≤ t^n) :
    ((μ.prod ν) E)^(n+1) ≤ ENNReal.ofReal t+(n+1:ℝ≥0∞)*K := by
  by_contra! hlarge
  have hbad := radial_bad_tuple_mass ν c hr.le hR K hslab
  simp only [measure_univ,one_pow,mul_one] at hbad
  have hgap : (μ univ)^((n+1)-1)*
      (ENNReal.ofReal t*(ν univ)^(n+1)+μ univ*
        (Measure.pi (fun _ : Fin (n+1) => ν)) (radialTupleBad c r)) < ((μ.prod ν) E)^(n+1) := by
    simpa only [measure_univ,one_pow,one_mul,mul_one] using
      lt_of_le_of_lt (add_le_add le_rfl hbad) hlarge
  obtain ⟨w,hw,hmass⟩ := exists_good_common_tuple μ ν (by omega) E hE
    (radialTupleBad c r) (radialTupleBad_measurable c r) (ENNReal.ofReal t) hgap
  obtain ⟨hunit,hgram⟩ := radial_good_tuple_gram c hr w hw
  let S : Set (Space (n+1)) := {x | (x,w) ∈ commonTupleRelation (n+1) E}
  have hS (x) (hx : x ∈ S) (i : Fin (n+1)) : (x,w i) ∈ E := hx i
  have hbd : ∀ x ∈ S, ‖x‖ ≤ B := fun x hx => hbounded x (w 0) (hS x hx 0)
  have hm := general_tube_mass_power hLW hn μ (radialPinTuple c w) hunit
    (pow_pos hr _) (pow_le_one₀ hr.le hr1) hgram S (fun i => A (w i)) B hbd
    hδ hC hH hball (fun i x hx => hcover x (w i) (hS x hx i))
  have hc : (∏ i : Fin (n+1), ((A (w i)).card:ℝ)) ≤ M^(n+1) := by
    calc
      _ ≤ ∏ _i : Fin (n+1), M := Finset.prod_le_prod
        (fun i _ => Nat.cast_nonneg _) (fun i _ => hcard (w i))
      _ = _ := by simp
  have hup : (μ S).toReal^n ≤ t^n := by
    have hcount : 0 ≤ generalTubeCountConstant (n+1) C := by
      unfold generalTubeCountConstant
      positivity
    have hp : 0 ≤ (generalTubeCountConstant (n+1) C/r^(n+1))^(n*(n+1)) :=
      pow_nonneg (div_nonneg hcount (pow_nonneg hr.le _)) _
    apply (hm.trans ?_).trans hbudget
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc hp) (pow_nonneg hH _)
  have ht' : t < (μ S).toReal := by
    have hh := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ S)).mpr hmass
    rwa [ENNReal.toReal_ofReal ht] at hh
  exact (not_lt_of_ge hup) (pow_lt_pow_left₀ ht' ht (by omega))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.TroublesomeIncidence
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {n : ℕ}
theorem troublesome_pair_incidence_bound (hLW : PublishedFiniteLoomisWhitney) (hn : 1 ≤ n)
    (μ ν : Measure (Space (n+1))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : Space (n+1)) {r D δ C B F a R H t : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hF : 0 < F) (ha : 0 < a) (ha1 : a ≤ 1)
    (hfreeze : 8*D^2/r ≤ δ) (hsource : ∀ᵐ y ∂μ, ‖y-c‖ ≤ D)
    (hR : ∀ᵐ p ∂ν, ‖c-p‖ ≤ R) (K : ℝ≥0∞)
    (hslab : ∀ u : Space (n+1), ‖u‖ = 1 →
      ν {p | |inner ℝ u p-inner ℝ u c| ≤ R*a} ≤ K)
    (L : ℕ) (hL : C+1+((n+1:ℕ):ℝ)+1/2 ≤ (L:ℝ)) (hH : 0 ≤ H) (ht : 0 ≤ t)
    (hball : ∀ p : Space (n+1), μ (ball p ((((n+1:ℕ):ℝ)^2+1)*δ)) ≤ ENNReal.ofReal H)
    (hbudget : (((2*L+1)^(n+1):ℕ)/F)^(n+1)*
      (generalTubeCountConstant (n+1) ((n+1:ℕ):ℝ)/a^(n+1))^(n*(n+1))*H^n ≤ t^n) :
    ((μ.prod ν) (troublesomePair μ c r D B (C*δ) (ENNReal.ofReal F)))^(n+1) ≤
      ENNReal.ofReal t+(n+1:ℝ≥0∞)*K := by
  obtain ⟨A,hcover,hcard⟩ := troublesome_pair_covers μ c hr hδ hF hfreeze hsource L hL
  exact radial_tube_incidence_bound hLW hn μ ν c ha ha1 hR K hslab _
    (troublesomePair_measurable μ c r D B (C*δ) (ENNReal.ofReal F)) A B
    (fun z p hz => hz.2.2.2.1) hδ (Nat.cast_nonneg _) hH ht hball hcover hcard hbudget
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Incidence.RegularClassRadialIncidence
section
namespace OAI
namespace Falconer.Regularization
open Set Metric MeasureTheory
open scoped ENNReal
variable {n : ℕ}
public noncomputable def radialClassBallBound (Q : DyadicCube (n+1))
    (μ : Measure (Space (n+1))) (N B : ℕ) (p : CellPath (n+1))
    (a b : ℕ) (lam : ℝ) : ℝ :=
  ((2*Nat.ceil (2*((n+1:ℕ):ℝ)^2+2+4*Real.sqrt (n+1:ℕ))+1)^(n+1):ℕ)*
    ((2:ℝ)^N)^(sourceProfile Q μ N B p a-sourceProfile Q μ N B p b+
      2*(((n+1:ℕ):ℝ)+1)*lam)
theorem regular_class_radial_incidence (hLW : PublishedFiniteLoomisWhitney) (hn : 1 ≤ n)
    (Q : DyadicCube (n+1)) (hQ : 0 < Q.side)
    (μ ν : Measure (Space (n+1))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {N B : ℕ} (hN : 0 < N) (hB : 0 < B) {lam : ℝ}
    (hwidth : (B:ℝ) ≤ lam*(N:ℝ)) (hlarge : (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam)
    {p₀ : CellPath (n+1)} (hp₀ : p₀ ∈ regularizationLeaves Q μ N)
    {a b : ℕ} (haN : a ≤ N) (hbN : b ≤ N)
    {p : CellPath (n+1)} (hp : p.length = a)
    (hpos : 0 < sourceClass Q μ N B p₀ (Q.descendant p).carrier)
    {r C Bs F α R t : ℝ} (hr : 0 < r) (hF : 0 < F) (hα : 0 < α) (hα1 : α ≤ 1)
    (hfreeze : 8*(Real.sqrt (n+1:ℕ)*(Q.side/(2:ℝ)^a))^2/r ≤ Q.side/(2:ℝ)^b)
    (hR : ∀ᵐ x ∂ν, ‖(Q.descendant p).center-x‖ ≤ R)
    (K : ℝ≥0∞) (hslab : ∀ u : Space (n+1), ‖u‖ = 1 →
      ν {x | |inner ℝ u x-inner ℝ u (Q.descendant p).center| ≤ R*α} ≤ K)
    (L : ℕ) (hL : C+1+((n+1:ℕ):ℝ)+1/2 ≤ (L:ℝ)) (ht : 0 ≤ t)
    (hbudget : (((2*L+1)^(n+1):ℕ)/F)^(n+1)*
      (generalTubeCountConstant (n+1) ((n+1:ℕ):ℝ)/α^(n+1))^(n*(n+1))*
        (radialClassBallBound Q μ N B p₀ a b lam)^n ≤ t^n) :
    (((ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant p).carrier).prod ν)
      (troublesomePair (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant p).carrier)
        (Q.descendant p).center r (Real.sqrt (n+1:ℕ)*(Q.side/(2:ℝ)^a)) Bs
          (C*(Q.side/(2:ℝ)^b)) (ENNReal.ofReal F)))^(n+1) ≤
      ENNReal.ofReal t+(n+1:ℝ≥0∞)*K := by
  let ρ := ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant p).carrier
  have : IsProbabilityMeasure ρ := sourceClass_conditional_probability Q hQ μ N B hp₀ p hpos
  have hδ : 0 < Q.side/(2:ℝ)^b := by positivity
  have hsrc : ∀ᵐ y ∂ρ, ‖y-(Q.descendant p).center‖ ≤
      Real.sqrt (n+1:ℕ)*(Q.side/(2:ℝ)^a) := by
    apply ProbabilityTheory.ae_cond_of_forall_mem (Q.descendant p).measurable
    intro y hy
    have hd := (Q.descendant p).dist_le (Q.descendant_side_pos hQ p).le hy
      ((Q.descendant p).center_mem (Q.descendant_side_pos hQ p))
    simpa only [dist_eq_norm,Q.descendant_side,hp] using hd
  have hH : 0 ≤ radialClassBallBound Q μ N B p₀ a b lam := by
    unfold radialClassBallBound
    positivity
  apply troublesome_pair_incidence_bound hLW hn ρ ν (Q.descendant p).center
    hr hδ hF hα hα1 hfreeze hsrc hR K hslab L hL hH ht _ hbudget
  intro x
  have hb := sourceClass_conditional_ball_upper Q hQ μ hN hB hwidth hlarge hp₀
    haN hbN hp hpos x (C := ((n+1:ℕ):ℝ)^2+1) (by positivity)
  have he : 2*(((n+1:ℕ):ℝ)^2+1)+4*Real.sqrt (n+1:ℕ) =
      2*((n+1:ℕ):ℝ)^2+2+4*Real.sqrt (n+1:ℕ) := by ring
  rw [he] at hb
  change (ρ (ball x ((((n+1:ℕ):ℝ)^2+1)*(Q.side/(2:ℝ)^b)))).toReal ≤
    radialClassBallBound Q μ N B p₀ a b lam at hb
  rw [← ENNReal.ofReal_toReal (measure_ne_top ρ _)]
  exact ENNReal.ofReal_le_ofReal hb
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RegularClassRadialBudget
section
namespace OAI
namespace Falconer.Regularization
open MeasureTheory
variable {n : ℕ}
theorem radialClassBallBound_le (Q : DyadicCube (n+1)) (μ : Measure (Space (n+1)))
    (N B : ℕ) (p : CellPath (n+1)) (a b : ℕ) (lam τ : ℝ)
    (hC : ((2*Nat.ceil (2*((n+1:ℕ):ℝ)^2+2+4*Real.sqrt (n+1:ℕ))+1)^(n+1):ℕ) ≤
      ((2:ℝ)^N)^(τ-2*(((n+1:ℕ):ℝ)+1)*lam)) :
    radialClassBallBound Q μ N B p a b lam ≤
      ((2:ℝ)^N)^τ / ((2:ℝ)^N)^(sourceProfile Q μ N B p b-sourceProfile Q μ N B p a) := by
  have hR : 0 < (2:ℝ)^N := by positivity
  unfold radialClassBallBound
  calc
    _ ≤ ((2:ℝ)^N)^(τ-2*(((n+1:ℕ):ℝ)+1)*lam) *
        ((2:ℝ)^N)^(sourceProfile Q μ N B p a-sourceProfile Q μ N B p b+
          2*(((n+1:ℕ):ℝ)+1)*lam) :=
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hR.le _)
    _ = _ := by
      rw [← Real.rpow_add hR,← Real.rpow_sub hR]
      congr 1
      ring
theorem eventually_radialClassBallBound_le (n : ℕ) {lam τ : ℝ}
    (hτ : 2*(((n+1:ℕ):ℝ)+1)*lam < τ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube (n+1)) (μ : Measure (Space (n+1)))
      (B : ℕ) (p : CellPath (n+1)) (a b : ℕ),
      radialClassBallBound Q μ N B p a b lam ≤
        ((2:ℝ)^N)^τ / ((2:ℝ)^N)^(sourceProfile Q μ N B p b-sourceProfile Q μ N B p a) := by
  obtain ⟨N₀,hN₀⟩ := fixed_constant_absorbed (sub_pos.mpr hτ)
    (((2*Nat.ceil (2*((n+1:ℕ):ℝ)^2+2+4*Real.sqrt (n+1:ℕ))+1)^(n+1):ℕ):ℝ)
  exact ⟨N₀,fun N hN Q μ B p a b => radialClassBallBound_le Q μ N B p a b lam τ (hN₀ N hN)⟩
end Falconer.Regularization
namespace Falconer
theorem weak_radial_reciprocal_count {R D : ℝ} (hR : 0 < R) (hD : 0 < D)
    (n : ℕ) (K G e τ η : ℝ) :
    (K/(R^e/D^((n:ℝ)/(n+1))))^(n+1)*
      (G/(R^(-η))^(n+1))^(n*(n+1))*(R^τ/D)^n =
    (K^(n+1)*G^(n*(n+1)))*R^(-((n+1)*e-n*τ-η*n*(n+1)^2)) := by
  have hh := weak_radial_local_count_power (inv_pos.mpr hR) hD n K G e τ η
  simp only [Real.inv_rpow hR.le,← Real.rpow_neg hR.le,neg_neg] at hh
  exact hh
theorem eventually_weak_radial_reciprocal_budget (n : ℕ) (K G e τ η u : ℝ)
    (hgap : 0 < (n+1)*e-n*τ-η*n*(n+1)^2-n*u) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ D > 0,
      (K/(((2:ℝ)^N)^e/D^((n:ℝ)/(n+1))))^(n+1)*
        (G/(((2:ℝ)^N)^(-η))^(n+1))^(n*(n+1))*(((2:ℝ)^N)^τ/D)^n ≤
          (((2:ℝ)^N)^(-u))^n := by
  let A : ℝ := K^(n+1)*G^(n*(n+1))
  let gap : ℝ := (n+1)*e-n*τ-η*n*(n+1)^2-n*u
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hgap A
  refine ⟨N₀,fun N hN D hD => ?_⟩
  have hR : 0 < (2:ℝ)^N := by positivity
  rw [weak_radial_reciprocal_count hR hD]
  calc
    _ ≤ ((2:ℝ)^N)^gap*((2:ℝ)^N)^(-((n+1)*e-n*τ-η*n*(n+1)^2)) :=
      mul_le_mul_of_nonneg_right (hN₀ N hN) (Real.rpow_nonneg hR.le _)
    _ = _ := by
      rw [← Real.rpow_add hR,← Real.rpow_natCast (((2:ℝ)^N)^(-u)) n,
        ← Real.rpow_mul hR.le]
      congr 1
      dsimp [gap]
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RegularClassSmallTrouble
section
namespace OAI
namespace Falconer.Regularization
open Set Metric MeasureTheory
open scoped ENNReal
variable {n : ℕ}
theorem regular_class_small_troublesome (hLW : PublishedFiniteLoomisWhitney) (hn : 1 ≤ n)
    (L : ℕ) {e τ η lam u v c Cp : ℝ}
    (hη : 0 ≤ η) (hCp : 0 ≤ Cp)
    (hτ : 2*(((n+1:ℕ):ℝ)+1)*lam < τ)
    (hgap : 0 < (n+1)*e-n*τ-η*n*(n+1)^2-n*u)
    (hu : c*((n+1:ℕ):ℝ) < u) (hv : c*((n+1:ℕ):ℝ) < v) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicCube (n+1)), 0 < Q.side →
      ∀ (μ ν : Measure (Space (n+1))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ B : ℕ, 0 < B →
      (B:ℝ) ≤ lam*(N:ℝ) → (2:ℝ)^(N/B+2) ≤ ((2:ℝ)^N)^lam →
      ∀ p₀ ∈ regularizationLeaves Q μ N, ∀ a b : ℕ, a ≤ N → b ≤ N →
      ∀ p : CellPath (n+1), p.length = a →
        0 < sourceClass Q μ N B p₀ (Q.descendant p).carrier →
      ∀ r C Bs R : ℝ, 0 < r → C+1+((n+1:ℕ):ℝ)+1/2 ≤ (L:ℝ) →
        8*(Real.sqrt (n+1:ℕ)*(Q.side/(2:ℝ)^a))^2/r ≤ Q.side/(2:ℝ)^b →
        (∀ᵐ x ∂ν, ‖(Q.descendant p).center-x‖ ≤ R) →
        (∀ w : Space (n+1), ‖w‖ = 1 →
          ν {x | |inner ℝ w x-inner ℝ w (Q.descendant p).center| ≤ R*((2:ℝ)^N)^(-η)} ≤
            ENNReal.ofReal (Cp*((2:ℝ)^N)^(-v))) →
      ((ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant p).carrier).prod ν)
        (troublesomePair (ProbabilityTheory.cond (sourceClass Q μ N B p₀) (Q.descendant p).carrier)
          (Q.descendant p).center r (Real.sqrt (n+1:ℕ)*(Q.side/(2:ℝ)^a)) Bs
            (C*(Q.side/(2:ℝ)^b))
            (ENNReal.ofReal (((2:ℝ)^N)^e /
              (((2:ℝ)^N)^(sourceProfile Q μ N B p₀ b-sourceProfile Q μ N B p₀ a))^((n:ℝ)/(n+1))))) ≤
        ENNReal.ofReal (((2:ℝ)^N)^(-c)) := by
  obtain ⟨N₁,h₁⟩ := eventually_radialClassBallBound_le n hτ
  obtain ⟨N₂,h₂⟩ := eventually_weak_radial_reciprocal_budget n
    (((2*L+1)^(n+1):ℕ):ℝ) (generalTubeCountConstant (n+1) ((n+1:ℕ):ℝ)) e τ η u hgap
  obtain ⟨N₃,h₃⟩ := weak_radial_local_deletion_budget (n+1) (by omega) hCp hu hv
  refine ⟨max 1 (max N₁ (max N₂ N₃)),?_⟩
  intro N hN Q hQ μ ν _ _ B hB hwidth hlarge p₀ hp₀ a b ha hb p hp hpos r C Bs R hr hL hfreeze hR hslab
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : 0 < 1) ((le_max_left _ _).trans hN)
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₂ : N₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN₃ : N₃ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  let R₀ : ℝ := (2:ℝ)^N
  let D : ℝ := R₀^(sourceProfile Q μ N B p₀ b-sourceProfile Q μ N B p₀ a)
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hD : 0 < D := Real.rpow_pos_of_pos hR₀ _
  have hH := h₁ N hN₁ Q μ B p₀ a b
  have hHpos : 0 ≤ radialClassBallBound Q μ N B p₀ a b lam := by
    unfold radialClassBallBound
    positivity
  have hbudget : (((2*L+1)^(n+1):ℕ)/(R₀^e/D^((n:ℝ)/(n+1))))^(n+1)*
      (generalTubeCountConstant (n+1) ((n+1:ℕ):ℝ)/(R₀^(-η))^(n+1))^(n*(n+1))*
        (radialClassBallBound Q μ N B p₀ a b lam)^n ≤ (R₀^(-u))^n := by
    have hG : 0 ≤ generalTubeCountConstant (n+1) ((n+1:ℕ):ℝ) := by
      unfold generalTubeCountConstant
      positivity
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHpos hH n) (by positivity)).trans
    exact h₂ N hN₂ D hD
  have hh := regular_class_radial_incidence hLW hn Q hQ μ ν hNpos hB hwidth hlarge hp₀
    ha hb hp hpos (Bs := Bs) hr (show 0 < R₀^e/D^((n:ℝ)/(n+1)) by positivity)
    (Real.rpow_pos_of_pos hR₀ (-η))
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (neg_nonpos.mpr hη))
    hfreeze hR (ENNReal.ofReal (Cp*R₀^(-v))) hslab L hL
    (Real.rpow_nonneg hR₀.le (-u)) hbudget
  apply h₃ N hN₃
  simpa only [R₀,D,Nat.cast_add,Nat.cast_one] using hh
end Falconer.Regularization
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.DensityCellCharge
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X ι : Type*} [MeasurableSpace X]
theorem density_hit_children_charge (μ : Measure X) (S P T : Set X)
    (hS : MeasurableSet S) (Q : ι → Set X) (I : Finset ι)
    (hQ : ∀ i ∈ I, MeasurableSet (Q i)) (hdisj : (I : Set ι).PairwiseDisjoint Q)
    {θ F : ℝ≥0∞} (hθ : 0 < θ) (hθtop : θ ≠ ∞)
    (hdensity : ∀ i ∈ I, θ*μ (Q i) ≤ μ (Q i ∩ S))
    (hlocal : ∀ i ∈ I, Q i ∩ S ⊆ P ∩ T)
    (htest : μ (P ∩ T) ≤ F*μ P) :
    (∑ i ∈ I, μ (Q i)) ≤ (θ⁻¹*F)*μ P := by
  have hi : (I : Set ι).PairwiseDisjoint (fun i => Q i ∩ S) := by
    intro i hi j hj hij
    exact (hdisj hi hj hij).mono inter_subset_left inter_subset_left
  have hm : θ*(∑ i ∈ I, μ (Q i)) ≤ F*μ P := by
    calc
      _ = ∑ i ∈ I, θ*μ (Q i) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ I, μ (Q i ∩ S) := Finset.sum_le_sum hdensity
      _ = μ (⋃ i ∈ I, Q i ∩ S) := (measure_biUnion_finset hi (fun i hi => (hQ i hi).inter hS)).symm
      _ ≤ μ (P ∩ T) := measure_mono (iUnion₂_subset hlocal)
      _ ≤ _ := htest
  calc
    _ = θ⁻¹*(θ*(∑ i ∈ I, μ (Q i))) := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel hθ.ne' hθtop,one_mul]
    _ ≤ θ⁻¹*(F*μ P) := mul_le_mul' le_rfl hm
    _ = _ := (mul_assoc _ _ _).symm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.RadialCapTube
section
namespace OAI
namespace Falconer
open NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem radial_cap_child_tube (x z q y u : E) {r D B : ℝ}
    (hq : q ≠ x) (hB : ‖z-x‖ ≤ B)
    (hzcap : ‖normalize (z-x)-u‖ ≤ r) (hqcap : ‖normalize (q-x)-u‖ ≤ r)
    (hy : ‖y-z‖ ≤ D) :
    ‖perpendicularPart (normalize (q-x)) (y-x)‖ ≤ D+2*B*r := by
  let v := normalize (z-x)
  let w := normalize (q-x)
  have hw : ‖w‖ = 1 := norm_normalize (sub_ne_zero.mpr hq)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hr : 0 ≤ r := (norm_nonneg _).trans hzcap
  have hclose : ‖v-w‖ ≤ 2*r := by
    have hh := norm_sub_le_norm_sub_add_norm_sub v u w
    rw [norm_sub_rev u w] at hh
    exact hh.trans (by change _ ≤ 2*r; linarith)
  have hww : perpendicularPart w w = 0 := by simp [perpendicularPart,hw]
  have hv : ‖perpendicularPart w v‖ ≤ 2*r := by
    have hh := norm_perpendicularPart_le hw (v-w)
    rw [perpendicularPart_sub,hww,sub_zero] at hh
    exact hh.trans hclose
  have hzline : ‖perpendicularPart w (z-x)‖ ≤ B*(2*r) := by
    have he : z-x = ‖z-x‖ • v := (norm_smul_normalize (z-x)).symm
    rw [he,perpendicularPart_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul hB hv (norm_nonneg _) hB0
  have he : perpendicularPart w (y-x) = perpendicularPart w (y-z)+perpendicularPart w (z-x) := by
    simp only [perpendicularPart,inner_sub_right,sub_smul]
    abel
  change ‖perpendicularPart w (y-x)‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_perpendicularPart_le hw _).trans hy) hzline).trans_eq (by ring))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CapDensityCharge
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ} {ι : Type*}
theorem cap_density_children_charge (μ : Measure (Space d))
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (Q : ℕ → ι → Set (Space d)) (I : ℕ → Finset ι) (J j : ℕ) (hj : j ≤ J)
    (C : Finset ι) (hCI : C ⊆ I j) (P : Set (Space d)) (x u : Space d)
    {r D B : ℝ} {θ F : ℝ≥0∞} (hθ : 0 < θ) (hθtop : θ ≠ ∞)
    (hQ : ∀ i ∈ C, MeasurableSet (Q j i)) (hdisj : (C : Set ι).PairwiseDisjoint (Q j))
    (hparent : ∀ i ∈ C, Q j i ⊆ P)
    (hdiam : ∀ i ∈ C, ∀ y ∈ Q j i, ∀ z ∈ Q j i, ‖y-z‖ ≤ D)
    (hhit : ∀ i ∈ C, ∃ z ∈ Q j i,
      (x,z) ∈ G \ multiscaleFiberBad μ G Q I θ J ∧
      z ≠ x ∧ ‖z-x‖ ≤ B ∧ ‖normalize (z-x)-u‖ ≤ r)
    (htest : ∀ q ∈ P, (x,q) ∈ G \ multiscaleFiberBad μ G Q I θ J →
      q ≠ x → ‖normalize (q-x)-u‖ ≤ r →
      μ (P ∩ {y | ‖perpendicularPart (normalize (q-x)) (y-x)‖ ≤ D+2*B*r}) ≤ F*μ P) :
    (∑ i ∈ C, μ (Q j i)) ≤ (θ⁻¹*F)*μ P := by
  classical
  by_cases hC : C.Nonempty
  · obtain ⟨i,hi⟩ := hC
    obtain ⟨q,hqQ,hq,hqne,_hqB,hqcap⟩ := hhit i hi
    let T : Set (Space d) := {y | ‖perpendicularPart (normalize (q-x)) (y-x)‖ ≤ D+2*B*r}
    apply density_hit_children_charge μ (Prod.mk x ⁻¹' G) P T
      (hG.preimage (by fun_prop)) (Q j) C hQ hdisj hθ hθtop
    · intro i hi
      obtain ⟨z,hzQ,hz,_hzne,_hzB,_hzcap⟩ := hhit i hi
      exact multiscaleFiber_retained μ G Q I θ J hz hj (hCI hi) hzQ
    · intro i hi y hy
      obtain ⟨z,hzQ,_hz,_hzne,hzB,hzcap⟩ := hhit i hi
      exact ⟨hparent i hi hy.1,
        radial_cap_child_tube x z q y u hqne hzB hzcap hqcap (hdiam i hi y hy.1 z hzQ)⟩
    · exact htest q (hparent i hi hqQ) hq hqne hqcap
  · have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    simp only [he,Finset.sum_empty,zero_le]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.FiniteMassMultiplication
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators
variable {ι : Type*} [DecidableEq ι]
theorem finite_parent_mass_step (P C : Finset ι) (parent : ι → ι)
    (wp wc : ι → ℝ≥0∞) (F : ℝ≥0∞) (hparent : ∀ i ∈ C, parent i ∈ P)
    (hcharge : ∀ p ∈ P, (∑ i ∈ C with parent i = p, wc i) ≤ F*wp p) :
    (∑ i ∈ C, wc i) ≤ F*(∑ p ∈ P, wp p) := by
  classical
  calc
    _ = ∑ p ∈ P, ∑ i ∈ C with parent i = p, wc i :=
      (Finset.sum_fiberwise_of_maps_to hparent wc).symm
    _ ≤ ∑ p ∈ P, F*wp p := Finset.sum_le_sum hcharge
    _ = _ := (Finset.mul_sum _ _ _).symm
theorem finite_mass_multiplication (I : ℕ → Finset ι) (parent : ℕ → ι → ι)
    (w : ℕ → ι → ℝ≥0∞) (F : ℕ → ℝ≥0∞) (J : ℕ)
    (hparent : ∀ j < J, ∀ i ∈ I (j+1), parent j i ∈ I j)
    (hcharge : ∀ j < J, ∀ p ∈ I j,
      (∑ i ∈ I (j+1) with parent j i = p, w (j+1) i) ≤ F j*w j p) :
    (∑ i ∈ I J, w J i) ≤ (∏ j ∈ Finset.range J, F j)*(∑ i ∈ I 0, w 0 i) := by
  classical
  induction J with
  | zero => simp
  | succ J ih =>
    have hs : (∑ i ∈ I (J+1), w (J+1) i) ≤ F J*(∑ i ∈ I J, w J i) :=
      finite_parent_mass_step (I J) (I (J+1)) (parent J) (w J) (w (J+1)) (F J)
        (hparent J (Nat.lt_succ_self _)) (by
          intro p hp
          exact hcharge J (Nat.lt_succ_self _) p hp)
    have hprev := ih (fun j hj => hparent j (Nat.lt_succ_of_lt hj))
      (fun j hj => hcharge j (Nat.lt_succ_of_lt hj))
    calc
      _ ≤ F J*(∑ i ∈ I J, w J i) := hs
      _ ≤ F J*((∏ j ∈ Finset.range J, F j)*(∑ i ∈ I 0, w 0 i)) := mul_le_mul' le_rfl hprev
      _ = _ := by rw [Finset.prod_range_succ]; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.MultiscaleCapMass
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal BigOperators
variable {d : ℕ} {ι : Type*} [DecidableEq ι]
public noncomputable def retainedRadialCap (μ : Measure (Space d)) (G : Set (Space d × Space d))
    (Q : ℕ → ι → Set (Space d)) (I : ℕ → Finset ι) (θ : ℝ≥0∞) (J : ℕ)
    (x u : Space d) (r : ℝ) : Set (Space d) :=
  {z | (x,z) ∈ G \ multiscaleFiberBad μ G Q I θ J ∧ ‖normalize (z-x)-u‖ ≤ r}
public noncomputable def radialCapHitCells (μ : Measure (Space d)) (G : Set (Space d × Space d))
    (Q : ℕ → ι → Set (Space d)) (I : ℕ → Finset ι) (θ : ℝ≥0∞) (J : ℕ)
    (x u : Space d) (r : ℝ) (j : ℕ) : Finset ι := by
  classical
  exact (I j).filter (fun i => ∃ z ∈ Q j i, z ∈ retainedRadialCap μ G Q I θ J x u r)
theorem multiscale_physical_cap_mass (μ : Measure (Space d))
    (G : Set (Space d × Space d)) (hG : MeasurableSet G)
    (Q : ℕ → ι → Set (Space d)) (I : ℕ → Finset ι) (parent : ℕ → ι → ι)
    (J : ℕ) (x u : Space d) (r B : ℝ) (D : ℕ → ℝ) (θ : ℝ≥0∞) (F : ℕ → ℝ≥0∞)
    (hθ : 0 < θ) (hθtop : θ ≠ ∞)
    (hQ : ∀ j ≤ J, ∀ i ∈ I j, MeasurableSet (Q j i))
    (hdisj : ∀ j ≤ J, (I j : Set ι).PairwiseDisjoint (Q j))
    (hparent : ∀ j < J, ∀ i ∈ I (j+1),
      parent j i ∈ I j ∧ Q (j+1) i ⊆ Q j (parent j i))
    (hdiam : ∀ j < J, ∀ i ∈ I (j+1), ∀ y ∈ Q (j+1) i, ∀ z ∈ Q (j+1) i, ‖y-z‖ ≤ D j)
    (hbound : ∀ z, (x,z) ∈ G → ‖z-x‖ ≤ B)
    (hne : ∀ z, (x,z) ∈ G → z ≠ x)
    (hlocal : ∀ j < J, ∀ p ∈ I j, ∀ q ∈ Q j p, (x,q) ∈ G → q ≠ x →
      μ (Q j p ∩ {y | ‖perpendicularPart (normalize (q-x)) (y-x)‖ ≤ D j+2*B*r}) ≤ F j*μ (Q j p))
    (hcover : ∀ z ∈ retainedRadialCap μ G Q I θ J x u r, ∃ i ∈ I J, z ∈ Q J i) :
    μ (retainedRadialCap μ G Q I θ J x u r) ≤
      (∏ j ∈ Finset.range J, θ⁻¹*F j)*μ univ := by
  classical
  let H := radialCapHitCells μ G Q I θ J x u r
  have hHI (j : ℕ) : H j ⊆ I j := Finset.filter_subset _ _
  have hmem {j : ℕ} {i : ι} (hi : i ∈ H j) :
      ∃ z ∈ Q j i, z ∈ retainedRadialCap μ G Q I θ J x u r := (Finset.mem_filter.mp hi).2
  have hparents : ∀ j < J, ∀ i ∈ H (j+1), parent j i ∈ H j := by
    intro j hj i hi
    obtain ⟨z,hz,hcap⟩ := hmem hi
    obtain ⟨hp,hsub⟩ := hparent j hj i (hHI _ hi)
    exact Finset.mem_filter.mpr ⟨hp,z,hsub hz,hcap⟩
  have hcharge : ∀ j < J, ∀ p ∈ H j,
      (∑ i ∈ H (j+1) with parent j i = p, μ (Q (j+1) i)) ≤
        (θ⁻¹*F j)*μ (Q j p) := by
    intro j hj p hp
    let C := (H (j+1)).filter (fun i => parent j i = p)
    have hCI : C ⊆ I (j+1) := fun i hi => hHI _ (Finset.mem_filter.mp hi).1
    have hCQ : ∀ i ∈ C, Q (j+1) i ⊆ Q j p := by
      intro i hi
      have hs := (hparent j hj i (hCI hi)).2
      rwa [(Finset.mem_filter.mp hi).2] at hs
    have hCdisj : (C : Set ι).PairwiseDisjoint (Q (j+1)) := by
      intro i hi k hk hne
      exact hdisj (j+1) (by omega) (hCI hi) (hCI hk) hne
    have hh := cap_density_children_charge μ G hG Q I J (j+1) (by omega)
      C hCI (Q j p) x u hθ hθtop
      (fun i hi => hQ (j+1) (by omega) i (hCI hi)) hCdisj hCQ
      (fun i hi => hdiam j hj i (hCI hi))
      (fun i hi => by
        obtain ⟨z,hz,hcap⟩ := hmem (Finset.mem_filter.mp hi).1
        exact ⟨z,hz,hcap.1,hne z hcap.1.1,hbound z hcap.1.1,hcap.2⟩)
      (fun q hqp hq hqn _ => hlocal j hj p (hHI _ hp) q hqp hq.1 hqn)
    exact hh
  have hmul := finite_mass_multiplication H parent (fun j i => μ (Q j i))
    (fun j => θ⁻¹*F j) J hparents hcharge
  have hsub : retainedRadialCap μ G Q I θ J x u r ⊆ ⋃ i ∈ H J, Q J i := by
    intro z hz
    obtain ⟨i,hi,hzi⟩ := hcover z hz
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hi,z,hzi,hz⟩,hzi⟩⟩
  have hzero : (∑ i ∈ H 0, μ (Q 0 i)) ≤ μ univ := by
    rw [← measure_biUnion_finset (fun i hi k hk hik =>
      hdisj 0 (Nat.zero_le _) (hHI _ hi) (hHI _ hk) hik)
      (fun i hi => hQ 0 (Nat.zero_le _) i (hHI _ hi))]
    exact measure_mono (subset_univ _)
  calc
    _ ≤ μ (⋃ i ∈ H J, Q J i) := measure_mono hsub
    _ ≤ ∑ i ∈ H J, μ (Q J i) := measure_biUnion_finset_le _ _
    _ ≤ (∏ j ∈ Finset.range J, θ⁻¹*F j)*(∑ i ∈ H 0, μ (Q 0 i)) := hmul
    _ ≤ _ := mul_le_mul' le_rfl hzero
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.NearPinDeletion
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {X Y ι : Type*} [MeasurableSpace X] [MetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]
public noncomputable def nearPinPairs (I : Finset ι) (Q : ι → Set X) (c : ι → Y) (r : ℝ) :
    Set (X × Y) := ⋃ i ∈ I, Q i ×ˢ ball (c i) r
theorem nearPinPairs_measurable (I : Finset ι) (Q : ι → Set X) (c : ι → Y) (r : ℝ)
    (hQ : ∀ i ∈ I, MeasurableSet (Q i)) : MeasurableSet (nearPinPairs I Q c r) :=
  Finset.measurableSet_biUnion I (fun i hi => (hQ i hi).prod measurableSet_ball)
omit [BorelSpace Y] in
theorem near_pin_pair_mass (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (I : Finset ι) (Q : ι → Set X) (c : ι → Y) (r : ℝ)
    (hQ : ∀ i ∈ I, MeasurableSet (Q i)) (hdisj : (I : Set ι).PairwiseDisjoint Q)
    (K : ℝ≥0∞) (hball : ∀ i ∈ I, ν (ball (c i) r) ≤ K) :
    (μ.prod ν) (nearPinPairs I Q c r) ≤ K*μ univ := by
  calc
    _ ≤ ∑ i ∈ I, (μ.prod ν) (Q i ×ˢ ball (c i) r) := measure_biUnion_finset_le _ _
    _ = ∑ i ∈ I, μ (Q i)*ν (ball (c i) r) := by simp only [Measure.prod_prod]
    _ ≤ ∑ i ∈ I, K*μ (Q i) := Finset.sum_le_sum (fun i hi => by
      rw [mul_comm K]
      exact mul_le_mul' le_rfl (hball i hi))
    _ = K*μ (⋃ i ∈ I, Q i) := by rw [← Finset.mul_sum,measure_biUnion_finset hdisj hQ]
    _ ≤ _ := mul_le_mul' le_rfl (measure_mono (subset_univ _))
omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem distance_of_not_nearPinPairs (I : Finset ι) (Q : ι → Set X) (c : ι → Y) (r : ℝ)
    {x : X} {p : Y} (hp : (x,p) ∉ nearPinPairs I Q c r) {i : ι} (hi : i ∈ I)
    (hx : x ∈ Q i) : r ≤ dist p (c i) := by
  by_contra! hdist
  exact hp (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hx,hdist⟩⟩)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RetainedTubeTest
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ENNReal
variable {d : ℕ}
theorem tube_mass_of_not_troublesome (μ : Measure (Space d)) (c z x : Space d)
    (r D B W : ℝ) (F : ℝ≥0∞)
    (hnot : (z,x) ∉ troublesomePair μ c r D B W F)
    (hsep : r ≤ ‖c-x‖) (hne : z ≠ x) (hD : ‖z-c‖ ≤ D) (hB : ‖z‖ ≤ B) :
    radialTubeMass μ W (z,x) ≤ F := by
  by_contra! hmass
  exact hnot ⟨hsep,hne,hD,hB,hmass⟩
theorem original_tube_test_of_not_troublesome (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (Q : Set (Space d)) (hQ : MeasurableSet Q) (c z x : Space d)
    (r D B W : ℝ) (F : ℝ≥0∞)
    (hnot : (z,x) ∉ troublesomePair (ProbabilityTheory.cond μ Q) c r D B W F)
    (hsep : r ≤ ‖c-x‖) (hne : z ≠ x) (hD : ‖z-c‖ ≤ D) (hB : ‖z‖ ≤ B) :
    μ (Q ∩ {y | ‖perpendicularPart (normalize (z-x)) (y-x)‖ ≤ W}) ≤ F*μ Q := by
  have hm := tube_mass_of_not_troublesome (ProbabilityTheory.cond μ Q) c z x r D B W F
    hnot hsep hne hD hB
  rw [← ProbabilityTheory.cond_mul_eq_inter hQ _ μ]
  exact mul_le_mul' hm le_rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.LocalRadialPruning
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory
open scoped ENNReal
variable {d : ℕ} {ι : Type*}
public noncomputable def levelRadialBad (μ : Measure (Space d)) (I : Finset ι)
    (Q : ι → Set (Space d)) (c : ι → Space d) (r D B W : ℝ) (F : ℝ≥0∞) :
    Set (Space d × Space d) :=
  nearPinPairs I Q c r ∪ ⋃ i ∈ I,
    troublesomePair (ProbabilityTheory.cond μ (Q i)) (c i) r D B W F ∩ (Q i ×ˢ univ)
theorem levelRadialBad_measurable (μ : Measure (Space d)) (I : Finset ι)
    (Q : ι → Set (Space d)) (c : ι → Space d) (r D B W : ℝ) (F : ℝ≥0∞)
    (hQ : ∀ i ∈ I, MeasurableSet (Q i)) :
    MeasurableSet (levelRadialBad μ I Q c r D B W F) := by
  apply (nearPinPairs_measurable I Q c r hQ).union
  apply Finset.measurableSet_biUnion
  intro i hi
  exact (troublesomePair_measurable _ _ _ _ _ _ _).inter ((hQ i hi).prod MeasurableSet.univ)
theorem level_radial_bad_mass (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [SFinite ν]
    (I : Finset ι) (Q : ι → Set (Space d)) (c : ι → Space d)
    (r D B W : ℝ) (F K t : ℝ≥0∞)
    (hQ : ∀ i ∈ I, MeasurableSet (Q i)) (hpos : ∀ i ∈ I, μ (Q i) ≠ 0)
    (hdisj : (I : Set ι).PairwiseDisjoint Q)
    (hball : ∀ i ∈ I, ν (ball (c i) r) ≤ K)
    (htrouble : ∀ i ∈ I, ((ProbabilityTheory.cond μ (Q i)).prod ν)
      (troublesomePair (ProbabilityTheory.cond μ (Q i)) (c i) r D B W F) ≤ t) :
    (μ.prod ν) (levelRadialBad μ I Q c r D B W F) ≤ (K+t)*μ univ := by
  apply (measure_union_le _ _).trans
  have hn := near_pin_pair_mass μ ν I Q c r hQ hdisj K hball
  have ht := conditional_cellwise_pair_deletion μ ν I Q
    (fun i => troublesomePair (ProbabilityTheory.cond μ (Q i)) (c i) r D B W F)
    hQ (fun i _ => troublesomePair_measurable _ _ _ _ _ _ _) hpos hdisj t htrouble
  exact (add_le_add hn ht).trans_eq (add_mul K t (μ univ)).symm
theorem original_tube_test_of_level_retained (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (I : Finset ι) (Q : ι → Set (Space d)) (c : ι → Space d)
    (r D B W : ℝ) (F : ℝ≥0∞) (hDr : D < r)
    (hQ : ∀ i ∈ I, MeasurableSet (Q i)) {z x : Space d}
    (hgood : (z,x) ∉ levelRadialBad μ I Q c r D B W F) {i : ι} (hi : i ∈ I)
    (hzQ : z ∈ Q i) (hzD : ‖z-c i‖ ≤ D) (hzB : ‖z‖ ≤ B) :
    μ (Q i ∩ {y | ‖perpendicularPart (NormedSpace.normalize (z-x)) (y-x)‖ ≤ W}) ≤ F*μ (Q i) := by
  have hn : (z,x) ∉ nearPinPairs I Q c r := fun h => hgood (Or.inl h)
  have hs := distance_of_not_nearPinPairs I Q c r hn hi hzQ
  have hsep : r ≤ ‖c i-x‖ := by simpa only [dist_eq_norm,norm_sub_rev] using hs
  have hne : z ≠ x := by
    intro he
    subst z
    rw [norm_sub_rev] at hzD
    exact (not_le_of_gt hDr) (hsep.trans hzD)
  have ht : (z,x) ∉ troublesomePair (ProbabilityTheory.cond μ (Q i)) (c i) r D B W F := by
    intro h
    exact hgood (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,h,hzQ,mem_univ _⟩⟩))
  exact original_tube_test_of_not_troublesome μ (Q i) (hQ i hi) (c i) z x r D B W F
    ht hsep hne hzD hzB
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.MultilevelRadialPruning
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal BigOperators
variable {d : ℕ} {ι : Type*}
public noncomputable def multilevelRadialBad (μ : Measure (Space d)) (J : ℕ)
    (I : ℕ → Finset ι) (Q : ℕ → ι → Set (Space d)) (c : ℕ → ι → Space d)
    (r D W : ℕ → ℝ) (B : ℝ) (F : ℕ → ℝ≥0∞) : Set (Space d × Space d) :=
  ⋃ j ∈ Finset.range J, levelRadialBad μ (I j) (Q j) (c j) (r j) (D j) B (W j) (F j)
public noncomputable def radialGoodPairs (μ : Measure (Space d)) (J : ℕ)
    (I : ℕ → Finset ι) (Q : ℕ → ι → Set (Space d)) (c : ℕ → ι → Space d)
    (r D W : ℕ → ℝ) (B : ℝ) (F : ℕ → ℝ≥0∞) : Set (Space d × Space d) :=
  (Prod.swap ⁻¹' multilevelRadialBad μ J I Q c r D W B F)ᶜ
theorem multilevelRadialBad_measurable (μ : Measure (Space d)) (J : ℕ)
    (I : ℕ → Finset ι) (Q : ℕ → ι → Set (Space d)) (c : ℕ → ι → Space d)
    (r D W : ℕ → ℝ) (B : ℝ) (F : ℕ → ℝ≥0∞)
    (hQ : ∀ j < J, ∀ i ∈ I j, MeasurableSet (Q j i)) :
    MeasurableSet (multilevelRadialBad μ J I Q c r D W B F) := by
  apply Finset.measurableSet_biUnion
  intro j hj
  exact levelRadialBad_measurable μ (I j) (Q j) (c j) (r j) (D j) B (W j) (F j)
    (hQ j (Finset.mem_range.mp hj))
theorem radialGoodPairs_measurable (μ : Measure (Space d)) (J : ℕ)
    (I : ℕ → Finset ι) (Q : ℕ → ι → Set (Space d)) (c : ℕ → ι → Space d)
    (r D W : ℕ → ℝ) (B : ℝ) (F : ℕ → ℝ≥0∞)
    (hQ : ∀ j < J, ∀ i ∈ I j, MeasurableSet (Q j i)) :
    MeasurableSet (radialGoodPairs μ J I Q c r D W B F) :=
  ((multilevelRadialBad_measurable μ J I Q c r D W B F hQ).preimage measurable_swap).compl
theorem radial_good_pairs_cost (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [SFinite ν]
    (J : ℕ) (I : ℕ → Finset ι) (Q : ℕ → ι → Set (Space d)) (c : ℕ → ι → Space d)
    (r D W : ℕ → ℝ) (B : ℝ) (F K t : ℕ → ℝ≥0∞)
    (hQ : ∀ j < J, ∀ i ∈ I j, MeasurableSet (Q j i))
    (hpos : ∀ j < J, ∀ i ∈ I j, μ (Q j i) ≠ 0)
    (hdisj : ∀ j < J, (I j : Set ι).PairwiseDisjoint (Q j))
    (hball : ∀ j < J, ∀ i ∈ I j, ν (Metric.ball (c j i) (r j)) ≤ K j)
    (htrouble : ∀ j < J, ∀ i ∈ I j,
      ((ProbabilityTheory.cond μ (Q j i)).prod ν)
        (troublesomePair (ProbabilityTheory.cond μ (Q j i)) (c j i) (r j) (D j) B (W j) (F j)) ≤ t j) :
    (ν.prod μ) (radialGoodPairs μ J I Q c r D W B F)ᶜ ≤
      (∑ j ∈ Finset.range J, (K j+t j))*μ univ := by
  have hm := multilevelRadialBad_measurable μ J I Q c r D W B F hQ
  change (ν.prod μ) ((Prod.swap ⁻¹' multilevelRadialBad μ J I Q c r D W B F)ᶜ)ᶜ ≤ _
  rw [compl_compl,← Measure.map_apply measurable_swap hm,Measure.prod_swap]
  calc
    _ ≤ ∑ j ∈ Finset.range J,
        (μ.prod ν) (levelRadialBad μ (I j) (Q j) (c j) (r j) (D j) B (W j) (F j)) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range J, (K j+t j)*μ univ := Finset.sum_le_sum (fun j hj =>
      level_radial_bad_mass μ ν (I j) (Q j) (c j) (r j) (D j) B (W j) (F j) (K j) (t j)
        (hQ j (Finset.mem_range.mp hj)) (hpos j (Finset.mem_range.mp hj))
        (hdisj j (Finset.mem_range.mp hj)) (hball j (Finset.mem_range.mp hj))
        (htrouble j (Finset.mem_range.mp hj)))
    _ = _ := (Finset.sum_mul _ _ _).symm
theorem original_tube_test_of_radial_good (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (J : ℕ) (I : ℕ → Finset ι) (Q : ℕ → ι → Set (Space d)) (c : ℕ → ι → Space d)
    (r D W : ℕ → ℝ) (B : ℝ) (F : ℕ → ℝ≥0∞)
    {x z : Space d} (hgood : (x,z) ∈ radialGoodPairs μ J I Q c r D W B F)
    {j : ℕ} (hj : j < J) (hDr : D j < r j) {i : ι} (hi : i ∈ I j)
    (hQ : ∀ i ∈ I j, MeasurableSet (Q j i))
    (hzQ : z ∈ Q j i) (hzD : ‖z-c j i‖ ≤ D j) (hzB : ‖z‖ ≤ B) :
    μ (Q j i ∩ {y | ‖perpendicularPart (NormedSpace.normalize (z-x)) (y-x)‖ ≤ W j}) ≤
      F j*μ (Q j i) := by
  apply original_tube_test_of_level_retained μ (I j) (Q j) (c j) (r j) (D j) B (W j) (F j)
    hDr hQ (i := i) _ hi hzQ hzD hzB
  intro hb
  exact hgood (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr hj,hb⟩⟩)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.FiniteRadialPruning
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open scoped ENNReal BigOperators
variable {d : ℕ} {ι : Type*} [DecidableEq ι]
theorem finite_radial_pruning (μ ν : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (J : ℕ) (hJ : 0 < J) (I : ℕ → Finset ι) (Q : ℕ → ι → Set (Space d))
    (parent : ℕ → ι → ι) (c : ℕ → ι → Space d)
    (r D W diam : ℕ → ℝ) (Bs Bp capRadius : ℝ) (F K t : ℕ → ℝ≥0∞)
    (P S : Set (Space d)) (hP : MeasurableSet P) (hS : MeasurableSet S)
    (hPfull : ν Pᶜ = 0) (hSfull : μ Sᶜ = 0)
    (hPb : ∀ x ∈ P, ‖x‖ ≤ Bp) (hSb : ∀ z ∈ S, ‖z‖ ≤ Bs)
    (hQ : ∀ j ≤ J, ∀ i ∈ I j, MeasurableSet (Q j i))
    (hpos : ∀ j < J, ∀ i ∈ I j, μ (Q j i) ≠ 0)
    (hdisj : ∀ j ≤ J, (I j : Set ι).PairwiseDisjoint (Q j))
    (hcover : ∀ j ≤ J, ∀ z ∈ S, ∃ i ∈ I j, z ∈ Q j i)
    (hgeom : ∀ j < J, ∀ i ∈ I j, ∀ z ∈ Q j i, ‖z-c j i‖ ≤ D j ∧ ‖z‖ ≤ Bs)
    (hfar : ∀ j < J, D j < r j)
    (hparent : ∀ j < J, ∀ i ∈ I (j+1), parent j i ∈ I j ∧ Q (j+1) i ⊆ Q j (parent j i))
    (hdiam : ∀ j < J, ∀ i ∈ I (j+1), ∀ y ∈ Q (j+1) i, ∀ z ∈ Q (j+1) i, ‖y-z‖ ≤ diam j)
    (hwidth : ∀ j < J, diam j+2*(Bs+Bp)*capRadius ≤ W j)
    (hball : ∀ j < J, ∀ i ∈ I j, ν (ball (c j i) (r j)) ≤ K j)
    (htrouble : ∀ j < J, ∀ i ∈ I j,
      ((ProbabilityTheory.cond μ (Q j i)).prod ν)
        (troublesomePair (ProbabilityTheory.cond μ (Q j i)) (c j i) (r j) (D j) Bs (W j) (F j)) ≤ t j)
    (θ : ℝ≥0∞) (hθ : 0 < θ) (hθtop : θ ≠ ∞) :
    ∃ G : Set (Space d × Space d), MeasurableSet G ∧
      (ν.prod μ) Gᶜ ≤ (∑ j ∈ Finset.range J, (K j+t j))+(J+1:ℝ≥0∞)*θ ∧
      ∀ x u : Space d,
        μ {z | (x,z) ∈ G ∧ ‖normalize (z-x)-u‖ ≤ capRadius} ≤
          ∏ j ∈ Finset.range J, θ⁻¹*F j := by
  let G₀ := radialGoodPairs μ J I Q c r D W Bs F ∩ (P ×ˢ S)
  have hG₀ : MeasurableSet G₀ :=
    (radialGoodPairs_measurable μ J I Q c r D W Bs F (fun j hj => hQ j hj.le)).inter (hP.prod hS)
  let G := G₀ \ multiscaleFiberBad μ G₀ Q I θ J
  have hG : MeasurableSet G := hG₀.diff
    (multiscaleFiberBad_measurable μ G₀ hG₀ Q I θ J hQ)
  refine ⟨G,hG,?_,?_⟩
  · have hb := radial_good_pairs_cost μ ν J I Q c r D W Bs F K t
      (fun j hj => hQ j hj.le) hpos (fun j hj => hdisj j hj.le) hball htrouble
    have hc := pair_core_restriction_cost ν μ (radialGoodPairs μ J I Q c r D W Bs F)
      P S hPfull hSfull
    have hd := density_pruned_pair_cost ν μ G₀ hG₀ Q I J θ hQ hdisj
    simp only [measure_univ,mul_one] at hb hd
    exact hd.trans (add_le_add (hc.trans hb) le_rfl)
  · intro x u
    have hbound : ∀ z, (x,z) ∈ G₀ → ‖z-x‖ ≤ Bs+Bp := by
      intro z hz
      exact (norm_sub_le z x).trans (add_le_add (hSb z hz.2.2) (hPb x hz.2.1))
    have hne : ∀ z, (x,z) ∈ G₀ → z ≠ x := by
      intro z hz he
      obtain ⟨i,hi,hzi⟩ := hcover 0 (Nat.zero_le _) z hz.2.2
      have hbad : (z,x) ∉ levelRadialBad μ (I 0) (Q 0) (c 0) (r 0) (D 0) Bs (W 0) (F 0) := by
        intro hh
        exact hz.1 (mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨Finset.mem_range.mpr hJ,hh⟩⟩)
      have hn : (z,x) ∉ nearPinPairs (I 0) (Q 0) (c 0) (r 0) := fun h => hbad (Or.inl h)
      have hs := distance_of_not_nearPinPairs (I 0) (Q 0) (c 0) (r 0) hn hi hzi
      have hh := (hgeom 0 hJ i hi z hzi).1
      rw [he] at hh
      have hs' : r 0 ≤ ‖x-c 0 i‖ := by simpa only [dist_eq_norm] using hs
      exact (not_le_of_gt (hfar 0 hJ)) (hs'.trans hh)
    have hlocal : ∀ j < J, ∀ p ∈ I j, ∀ q ∈ Q j p, (x,q) ∈ G₀ → q ≠ x →
        μ (Q j p ∩ {y | ‖perpendicularPart (normalize (q-x)) (y-x)‖ ≤
          diam j+2*(Bs+Bp)*capRadius}) ≤ F j*μ (Q j p) := by
      intro j hj p hp q hqp hq _
      have ht := original_tube_test_of_radial_good μ J I Q c r D W Bs F hq.1 hj (hfar j hj) hp
        (hQ j hj.le) hqp (hgeom j hj p hp q hqp).1 (hgeom j hj p hp q hqp).2
      apply (measure_mono ?_).trans ht
      intro y hy
      exact ⟨hy.1,hy.2.trans (hwidth j hj)⟩
    have hm := multiscale_physical_cap_mass μ G₀ hG₀ Q I parent J x u capRadius (Bs+Bp) diam θ F
      hθ hθtop hQ hdisj hparent hdiam hbound hne hlocal
      (fun z hz => hcover J le_rfl z hz.1.1.2.2)
    simpa only [retainedRadialCap, G, measure_univ,mul_one] using hm
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.DyadicRadialPruning
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory NormedSpace
open scoped ENNReal BigOperators
variable {d : ℕ}
open scoped Classical
theorem dyadic_radial_pruning (μ ν : Measure (Space d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Q : DyadicCube d) (hQ : 0 < Q.side) (hroot : μ Q.carrierᶜ = 0)
    (N J : ℕ) (hJ : 0 < J) (depth : ℕ → ℕ)
    (hdepth : ∀ j ≤ J, depth j ≤ N) (hmono : ∀ j < J, depth j ≤ depth (j+1))
    (r W : ℕ → ℝ) (Bs Bp capRadius : ℝ) (F K t : ℕ → ℝ≥0∞)
    (P : Set (Space d)) (hP : MeasurableSet P) (hPfull : ν Pᶜ = 0)
    (hPb : ∀ x ∈ P, ‖x‖ ≤ Bp) (hQb : ∀ z ∈ Q.carrier, ‖z‖ ≤ Bs)
    (hfar : ∀ j < J, Real.sqrt d*(Q.side/(2:ℝ)^depth j) < r j)
    (hwidth : ∀ j < J,
      Real.sqrt d*(Q.side/(2:ℝ)^depth (j+1))+2*(Bs+Bp)*capRadius ≤ W j)
    (hball : ∀ j < J, ∀ p ∈ Q.occupiedPaths μ (depth j),
      ν (ball (Q.descendant p).center (r j)) ≤ K j)
    (htrouble : ∀ j < J, ∀ p ∈ Q.occupiedPaths μ (depth j),
      ((ProbabilityTheory.cond μ (Q.descendant p).carrier).prod ν)
        (troublesomePair (ProbabilityTheory.cond μ (Q.descendant p).carrier)
          (Q.descendant p).center (r j) (Real.sqrt d*(Q.side/(2:ℝ)^depth j))
          Bs (W j) (F j)) ≤ t j)
    (θ : ℝ≥0∞) (hθ : 0 < θ) (hθtop : θ ≠ ∞) :
    ∃ G : Set (Space d × Space d), MeasurableSet G ∧
      (ν.prod μ) Gᶜ ≤ (∑ j ∈ Finset.range J, (K j+t j))+(J+1:ℝ≥0∞)*θ ∧
      ∀ x u : Space d,
        μ {z | (x,z) ∈ G ∧ ‖normalize (z-x)-u‖ ≤ capRadius} ≤
          ∏ j ∈ Finset.range J, θ⁻¹*F j := by
  apply finite_radial_pruning μ ν J hJ
    (fun j => Q.occupiedPaths μ (depth j)) (fun _ p => (Q.descendant p).carrier)
    (fun j p => p.take (depth j)) (fun _ p => (Q.descendant p).center)
    r (fun j => Real.sqrt d*(Q.side/(2:ℝ)^depth j)) W
    (fun j => Real.sqrt d*(Q.side/(2:ℝ)^depth (j+1))) Bs Bp capRadius F K t
    P (Q.occupiedTreeCore μ N) hP (Q.occupiedTreeCore_measurable μ N)
    hPfull (Q.occupiedTreeCore_full μ N hroot) hPb
    (fun z hz => hQb z hz.1)
    (fun _ _ p _ => (Q.descendant p).measurable)
    (fun _ _ _ hp => (Finset.mem_filter.mp hp).2.ne')
    (fun j _ p hp q hq hpq => Q.descendants_disjoint
      (((mem_cubePaths d (depth j) p).mp (Finset.mem_filter.mp hp).1).trans
        ((mem_cubePaths d (depth j) q).mp (Finset.mem_filter.mp hq).1).symm) hpq)
    (fun j hj z hz => Q.occupiedTreeCore_cover μ (hdepth j hj) hz)
    (fun j _ p hp z hz => ⟨Q.occupied_center_bound hQ μ hp hz,
      hQb z (Q.descendant_subset p hz)⟩)
    hfar
    (fun j hj _ hp => Q.occupied_parent hQ μ (hmono j hj) hp)
    (fun _ _ _ hp _ hy _ hz => Q.occupied_diameter_bound hQ μ hp hy hz)
    hwidth hball htrouble θ hθ hθtop
end Falconer
end OAI
end


namespace OAI.Falconer
public def _falcMilestone_8 : Prop := ∀ (k : ℕ), 8 ≤ k + 8
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.Falconer._falcMilestone_8

def H2 : Prop := OAI.Falconer._falcMilestone_8 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
