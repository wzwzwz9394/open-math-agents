import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


-- OAI.MeasureTheory.Falconer.Estimates.Eligibility
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def capIncidence {d : ℕ} (ρ : Measure (Space d))
    (η : Sphere d → ℝ) (b : Space d → Sphere d → ℂ) : ℝ :=
  ∫ w, η w * (∫ x, ‖b x w‖^2 ∂ρ) ∂sphereMeasure d
theorem capIncidence_witness {d : ℕ} (ρ : Measure (Space d))
    (η : Sphere d → ℝ) (b : Space d → Sphere d → ℂ)
    (hη : ∀ w, 0 ≤ η w) (P : Space d → Prop)
    (hP : ∀ᵐ x ∂ρ, P x) (hinc : 0 < capIncidence ρ η b) :
    ∃ x w, P x ∧ 0 < η w ∧ b x w ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_ne_zero_of_integral_ne_zero hinc.ne'
  have hηne : η w ≠ 0 := left_ne_zero_of_mul hw
  have hxne : (∫ x, ‖b x w‖^2 ∂ρ) ≠ 0 := right_ne_zero_of_mul hw
  obtain ⟨x, hx, hPx⟩ :=
    ((frequently_ae_ne_zero_of_integral_ne_zero hxne).and_eventually hP).exists
  refine ⟨x,w,hPx,lt_of_le_of_ne (hη w) (Ne.symm hηne),?_⟩
  intro hb
  exact hx (by simp [hb])
theorem endpoint_square_integrable {d : ℕ} (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (b : Space d → Sphere d → ℂ) (hb : Measurable (Function.uncurry b))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x w, ‖b x w‖ ≤ C) (w : Sphere d) :
    Integrable (fun x => ‖b x w‖^2) ρ := by
  apply Integrable.of_bound
    ((hb.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2).aestronglyMeasurable (C^2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) hC).mpr (hbound x w)
theorem endpoint_square_le {d : ℕ} (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (b : Space d → Sphere d → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x w, ‖b x w‖ ≤ C) (w : Sphere d) :
    (∫ x, ‖b x w‖^2 ∂ρ) ≤ C^2 * ρ.real univ := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) hC).mpr (hbound x w)
theorem capIncidence_zero_transform {d : ℕ} (ρ : Measure (Space d)) [IsFiniteMeasure ρ]
    (η : Sphere d → ℝ) (hηm : Measurable η) (hη : ∀ w, 0 ≤ η w)
    (b : Space d → Sphere d → ℂ) (hb : Measurable (Function.uncurry b))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hηB : ∀ w, η w ≤ B) (hbound : ∀ x w, ‖b x w‖ ≤ C)
    (hzero : capIncidence ρ η b = 0) (M : ℝ) :
    ∀ᵐ w ∂sphereMeasure d, 0 < η w → ∀ r, endpointTransform ρ M b r w = 0 := by
  have hinner (w : Sphere d) : 0 ≤ ∫ x, ‖b x w‖^2 ∂ρ :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hnonneg (w : Sphere d) : 0 ≤ η w * (∫ x, ‖b x w‖^2 ∂ρ) :=
    mul_nonneg (hη w) (hinner w)
  have hm : Measurable (fun w => η w * (∫ x, ‖b x w‖^2 ∂ρ)) :=
    hηm.mul ((hb.norm.pow_const 2).stronglyMeasurable.integral_prod_left.measurable)
  have hi : Integrable (fun w => η w * (∫ x, ‖b x w‖^2 ∂ρ)) (sphereMeasure d) := by
    apply Integrable.of_bound hm.aestronglyMeasurable (B * (C^2 * ρ.real univ))
    filter_upwards with w
    change ‖η w * (∫ x, ‖b x w‖^2 ∂ρ)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg w)]
    exact mul_le_mul (hηB w) (endpoint_square_le ρ b hC hbound w) (hinner w) hB
  have hnull := (integral_eq_zero_iff_of_nonneg hnonneg hi).mp hzero
  filter_upwards [hnull] with w hw
  intro hwpos
  have hsq : (∫ x, ‖b x w‖^2 ∂ρ) = 0 := (mul_eq_zero.mp hw).resolve_left hwpos.ne'
  have hbx := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖b x w‖)
    (endpoint_square_integrable ρ b hb hC hbound w)).mp hsq
  intro r
  unfold endpointTransform
  suffices hh : (∫ x, Complex.exp (Complex.I * (r : ℂ) *
      (inner ℝ (w : Space d) x : ℂ)) * b x w ∂ρ) = 0 by rw [hh, smul_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [hbx] with x hx
  change ‖b x w‖^2 = 0 at hx
  have hz : b x w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (b x w)])
  simp [hz]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.DyadicGraph
section
namespace OAI
namespace Falconer
open scoped Classical
public def retainedDyadicEdge {d : ℕ} (Q₁ Q₂ : DyadicCube d) (w₁ w₂ : Space d) (τ : ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) : Prop :=
  ‖perpendicularPart w₁ ((Q₁.descendant col.1).center - (Q₁.descendant row.1).center)‖ ≤ τ ∧
  ‖perpendicularPart w₂ ((Q₂.descendant col.2).center - (Q₂.descendant row.2).center)‖ ≤ τ ∧
  |inner ℝ w₁ ((Q₁.descendant col.1).center - (Q₁.descendant row.1).center) +
    inner ℝ w₂ ((Q₂.descendant col.2).center - (Q₂.descendant row.2).center)| ≤ τ
theorem retainedDyadicEdge_symm {d : ℕ} (Q₁ Q₂ : DyadicCube d) (w₁ w₂ : Space d) (τ : ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) :
    retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ row col ↔ retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ col row := by
  have hn (x y : Space d) : x-y = -(y-x) := by abel
  simp only [retainedDyadicEdge, hn (Q₁.descendant row.1).center,
    hn (Q₂.descendant row.2).center, perpendicularPart_neg, norm_neg,
    inner_neg_right, ← neg_add, abs_neg]
theorem retainedDyadicEdge_iff_grid {d n : ℕ} (Q₁ Q₂ : DyadicCube d)
    (hside : Q₂.side = Q₁.side) (w₁ w₂ : Space d) (τ : ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool))
    (hr₁ : row.1.length = n) (hr₂ : row.2.length = n)
    (hc₁ : col.1.length = n) (hc₂ : col.2.length = n) :
    retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ row col ↔
      retainedGridEdge ((2 : ℝ)^n/Q₁.side) w₁ w₂ τ
        (dyadicCode row.1, dyadicCode row.2) (dyadicCode col.1, dyadicCode col.2) := by
  unfold retainedDyadicEdge retainedGridEdge
  rw [Q₁.center_sub_eq_grid_sub col.1 row.1 hc₁ hr₁,
    Q₂.center_sub_eq_grid_sub col.2 row.2 hc₂ hr₂, hside]
private theorem dyadic_candidate_grid_bound {d n C : ℕ} (Q : DyadicCube d)
    (A : Finset (List (Fin d → Bool))) (hA : ∀ p ∈ A, p.length = n)
    (w : Space d) (τ : ℝ) (a : List (Fin d → Bool)) (ha : a.length = n)
    (hb : (A.filter (fun p => ‖perpendicularPart w
      ((Q.descendant p).center - (Q.descendant a).center)‖ ≤ τ)).card ≤ C) :
    ((A.image dyadicCode).filter (fun z => ‖perpendicularPart w
      (scaledGridPoint ((2 : ℝ)^n/Q.side) z -
        scaledGridPoint ((2 : ℝ)^n/Q.side) (dyadicCode a))‖ ≤ τ)).card ≤ C := by
  classical
  rw [Finset.filter_image]
  apply Finset.card_image_le.trans
  have heq : A.filter (fun p => ‖perpendicularPart w
      (scaledGridPoint ((2 : ℝ)^n/Q.side) (dyadicCode p) -
        scaledGridPoint ((2 : ℝ)^n/Q.side) (dyadicCode a))‖ ≤ τ) =
      A.filter (fun p => ‖perpendicularPart w
        ((Q.descendant p).center - (Q.descendant a).center)‖ ≤ τ) := by
    apply Finset.filter_congr
    intro p hp
    rw [Q.center_sub_eq_grid_sub p a (hA p hp) ha]
  rwa [heq]
theorem retainedDyadic_degree {d n L C₁ C₂ : ℕ} (Q₁ Q₂ : DyadicCube d)
    (hQ : 0 < Q₁.side) (hside : Q₂.side = Q₁.side)
    (A B : Finset (List (Fin d → Bool)))
    (hA : ∀ p ∈ A, p.length = n) (hB : ∀ p ∈ B, p.length = n)
    (w₁ w₂ : Space d) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) (τ : ℝ)
    (hL : 4*τ*((2 : ℝ)^n/Q₁.side) ≤ L)
    (row : List (Fin d → Bool) × List (Fin d → Bool)) (hr : row ∈ A ×ˢ B)
    (h₁ : (A.filter (fun p => ‖perpendicularPart w₁
      ((Q₁.descendant p).center - (Q₁.descendant row.1).center)‖ ≤ τ)).card ≤ C₁)
    (h₂ : (B.filter (fun p => ‖perpendicularPart w₂
      ((Q₂.descendant p).center - (Q₂.descendant row.2).center)‖ ≤ τ)).card ≤ C₂) :
    ((A ×ˢ B).filter (retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ row)).card ≤
      (2*L+1)^d * min C₁ C₂ := by
  classical
  let s := (2 : ℝ)^n/Q₁.side
  let code := fun a : List (Fin d → Bool) × List (Fin d → Bool) =>
    (dyadicCode a.1, dyadicCode a.2)
  have hrA := (Finset.mem_product.mp hr).1
  have hrB := (Finset.mem_product.mp hr).2
  have hc₁ := dyadic_candidate_grid_bound Q₁ A hA w₁ τ row.1 (hA _ hrA) h₁
  have hc₂ := dyadic_candidate_grid_bound Q₂ B hB w₂ τ row.2 (hB _ hrB) h₂
  rw [hside] at hc₂
  have hgrid := retainedGrid_degree_min (show 0 < s by dsimp [s]; positivity) hL
    (A.image dyadicCode) (B.image dyadicCode) w₁ w₂ hw₁ hw₂ (code row) hc₁ hc₂
  apply le_trans _ hgrid
  apply Finset.card_le_card_of_injOn code
  · intro col hcol
    obtain ⟨hcol, hedge⟩ := Finset.mem_filter.mp hcol
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hcol
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨col.1,ha,rfl⟩,
      Finset.mem_image.mpr ⟨col.2,hb,rfl⟩⟩, ?_⟩
    exact (retainedDyadicEdge_iff_grid Q₁ Q₂ hside w₁ w₂ τ row col
      (hA _ hrA) (hB _ hrB) (hA _ ha) (hB _ hb)).mp hedge
  · intro col hcol col' hcol' heq
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hcol).1
    obtain ⟨ha',hb'⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hcol').1
    exact Prod.ext
      (dyadicCode_injective_at_depth (hA _ ha) (hA _ ha') (congrArg Prod.fst heq))
      (dyadicCode_injective_at_depth (hB _ hb) (hB _ hb') (congrArg Prod.snd heq))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.WitnessGraph
section
namespace OAI
namespace Falconer
open scoped Classical
public def DyadicParallelTest {d : ℕ} (Q : DyadicCube d)
    (A : Finset (List (Fin d → Bool))) (g : ℕ) (a : List (Fin d → Bool))
    (w : Space d) (W : ℝ) (C : ℕ) : Prop :=
  (A.filter (fun z => z.take g = a.take g ∧
    ‖(Q.descendant z).center - (Q.descendant a).center‖ ≤
      Real.sqrt d * (Q.side/(2 : ℝ)^g) ∧
    ‖perpendicularPart w ((Q.descendant z).center - (Q.descendant a).center)‖ ≤ W)).card ≤ C
public def DyadicCapWitnesses {d : ℕ} (Q : DyadicCube d)
    (A : Finset (List (Fin d → Bool))) (g : ℕ)
    (w₀ : Space d) (δ W : ℝ) (C : ℕ) : Prop :=
  ∀ a ∈ A, ∃ w : Space d, ‖w‖ = 1 ∧ ‖w-w₀‖ ≤ δ ∧ DyadicParallelTest Q A g a w W C
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.EligibleDyadicGraph
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped Classical
public noncomputable def DyadicCube.eligiblePaths {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) (n : ℕ) (η : Sphere d → ℝ)
    (b : Space d → Sphere d → ℂ) : Finset (List (Fin d → Bool)) :=
  (Q.occupiedPaths μ n).filter fun p =>
    0 < capIncidence (μ.restrict (Q.descendant p).carrier) η b
theorem DyadicCube.eligiblePaths_subset {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) (n : ℕ) (η : Sphere d → ℝ)
    (b : Space d → Sphere d → ℂ) :
    Q.eligiblePaths μ n η b ⊆ Q.occupiedPaths μ n := Finset.filter_subset _ _
theorem DyadicParallelTest.mono {d g C : ℕ} (Q : DyadicCube d)
    {A B : Finset (List (Fin d → Bool))} (hAB : A ⊆ B)
    (p : List (Fin d → Bool)) (w : Space d) (W : ℝ)
    (h : DyadicParallelTest Q B g p w W C) : DyadicParallelTest Q A g p w W C :=
  (Finset.card_le_card (Finset.filter_subset_filter _ hAB)).trans h
theorem DyadicCube.eligiblePaths_witnesses {d n g C : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) (η : Sphere d → ℝ)
    (b : Space d → Sphere d → ℂ) (w₀ : Space d) (δ W : ℝ)
    (hη : ∀ w, 0 ≤ η w)
    (hcap : ∀ w, 0 < η w → ‖(w : Space d)-w₀‖ ≤ δ)
    (hsupport : ∀ p ∈ Q.occupiedPaths μ n,
      ∀ᵐ x ∂μ.restrict (Q.descendant p).carrier,
        ∀ w : Sphere d, b x w ≠ 0 →
          DyadicParallelTest Q (Q.occupiedPaths μ n) g p (w : Space d) W C) :
    DyadicCapWitnesses Q (Q.eligiblePaths μ n η b) g w₀ δ W C := by
  intro p hp
  obtain ⟨hpocc,hpinc⟩ := Finset.mem_filter.mp hp
  obtain ⟨x,w,hx,hw,hbw⟩ := capIncidence_witness
    (μ.restrict (Q.descendant p).carrier) η b hη _ (hsupport p hpocc) hpinc
  exact ⟨w, sphere_norm w, hcap w hw,
    DyadicParallelTest.mono Q (Q.eligiblePaths_subset μ n η b) p w W (hx w hbw)⟩
public def eligibleDyadicEdge {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (A B : Finset (List (Fin d → Bool))) (w₁ w₂ : Space d) (τ : ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) : Prop :=
  row ∈ A ×ˢ B ∧ col ∈ A ×ˢ B ∧ retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ row col
theorem eligibleDyadicEdge_symm {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (A B : Finset (List (Fin d → Bool))) (w₁ w₂ : Space d) (τ : ℝ)
    (row col : List (Fin d → Bool) × List (Fin d → Bool)) :
    eligibleDyadicEdge Q₁ Q₂ A B w₁ w₂ τ row col ↔
      eligibleDyadicEdge Q₁ Q₂ A B w₁ w₂ τ col row := by
  simp only [eligibleDyadicEdge, retainedDyadicEdge_symm Q₁ Q₂ w₁ w₂ τ row col]
  tauto
theorem eligibleDyadic_degree {d n g₁ g₂ L C₁ C₂ : ℕ}
    (Q₁ Q₂ : DyadicCube d) (hQ : 0 < Q₁.side) (hside : Q₂.side = Q₁.side)
    (A B : Finset (List (Fin d → Bool)))
    (hA : ∀ p ∈ A, p.length = n) (hB : ∀ p ∈ B, p.length = n)
    (hg₁ : g₁ ≤ n) (hg₂ : g₂ ≤ n)
    (w₁ w₂ : Space d) (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    {τ δ W₁ W₂ : ℝ} (hδ : 0 ≤ δ)
    (hL : 4*τ*((2 : ℝ)^n/Q₁.side) ≤ L)
    (hwidth₁ : 2*τ+2*δ*(Real.sqrt d*(Q₁.side/(2 : ℝ)^g₁)) ≤ W₁)
    (hwidth₂ : 2*τ+2*δ*(Real.sqrt d*(Q₂.side/(2 : ℝ)^g₂)) ≤ W₂)
    (htest₁ : DyadicCapWitnesses Q₁ A g₁ w₁ δ W₁ C₁)
    (htest₂ : DyadicCapWitnesses Q₂ B g₂ w₂ δ W₂ C₂)
    (S : Finset (List (Fin d → Bool) × List (Fin d → Bool)))
    (row : List (Fin d → Bool) × List (Fin d → Bool)) :
    (S.filter (eligibleDyadicEdge Q₁ Q₂ A B w₁ w₂ τ row)).card ≤
      (2*L+1)^d * min (C₁*2^(d*g₁)) (C₂*2^(d*g₂)) := by
  by_cases hr : row ∈ A ×ˢ B
  · have hsub : S.filter (eligibleDyadicEdge Q₁ Q₂ A B w₁ w₂ τ row) ⊆
        (A ×ˢ B).filter (retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ row) := by
      intro col hcol
      obtain ⟨_,hcol,hedge⟩ := (Finset.mem_filter.mp hcol).2
      exact Finset.mem_filter.mpr ⟨hcol,hedge⟩
    apply (Finset.card_le_card hsub).trans
    apply retainedDyadic_degree Q₁ Q₂ hQ hside A B hA hB w₁ w₂ hw₁ hw₂ τ hL row hr
    · exact Q₁.parallel_count hQ A hA hg₁ w₁ (Q₁.descendant row.1).center
        hw₁ hδ hwidth₁ htest₁
    · exact Q₂.parallel_count (hside.symm ▸ hQ) B hB hg₂ w₂ (Q₂.descendant row.2).center
        hw₂ hδ hwidth₂ htest₂
  · have hz : S.filter (eligibleDyadicEdge Q₁ Q₂ A B w₁ w₂ τ row) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro col _ h
      exact hr h.1
    rw [hz, Finset.card_empty]
    exact Nat.zero_le _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RetainedEnergy
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped Classical
theorem retained_dyadic_energy_bound {d n g₁ g₂ L C₁ C₂ : ℕ} {κ : Type*}
    (Q₁ Q₂ : DyadicCube d) (hQ : 0 < Q₁.side) (hside : Q₂.side = Q₁.side)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (M₁ M₂ : ℝ) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcC : ∀ x w, ‖c x w‖ ≤ C)
    (K : Finset κ) (η : κ → Sphere d → ℝ) (center : κ → Sphere d)
    (hη : ∀ k ∈ K, ∀ w, 0 ≤ η k w)
    (hpartition : ∀ w, ∑ k ∈ K, η k w = 1)
    {δ τ W₁ W₂ : ℝ} (hδ : 0 ≤ δ)
    (hcap : ∀ k ∈ K, ∀ w, 0 < η k w → ‖(w : Space d)-center k‖ ≤ δ)
    (hg₁ : g₁ ≤ n) (hg₂ : g₂ ≤ n)
    (hL : 4*τ*((2 : ℝ)^n/Q₁.side) ≤ L)
    (hwidth₁ : 2*τ+2*δ*(Real.sqrt d*(Q₁.side/(2 : ℝ)^g₁)) ≤ W₁)
    (hwidth₂ : 2*τ+2*δ*(Real.sqrt d*(Q₂.side/(2 : ℝ)^g₂)) ≤ W₂)
    (hsupport₁ : ∀ p ∈ Q₁.occupiedPaths μ n,
      ∀ᵐ x ∂μ.restrict (Q₁.descendant p).carrier,
        ∀ w : Sphere d, b x w ≠ 0 →
          DyadicParallelTest Q₁ (Q₁.occupiedPaths μ n) g₁ p (w : Space d) W₁ C₁)
    (hsupport₂ : ∀ p ∈ Q₂.occupiedPaths ν n,
      ∀ᵐ x ∂ν.restrict (Q₂.descendant p).carrier,
        ∀ w : Sphere d, c x w ≠ 0 →
          DyadicParallelTest Q₂ (Q₂.occupiedPaths ν n) g₂ p (w : Space d) W₂ C₂)
    (a p v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    (2 : ℝ)^((d : ℝ)*(v-a)) *
      ‖∫ z, ∑ k ∈ K ×ˢ K, (η k.1 z.2.1 * η k.2 z.2.2) •
        (∑ row ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
          ∑ col ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
          if eligibleDyadicEdge Q₁ Q₂
              (Q₁.eligiblePaths μ n (η k.1) b) (Q₂.eligiblePaths ν n (η k.2) c)
              (center k.1) (center k.2) τ row col then
            dyadicPairTransform Q₁ Q₂ μ ν M₁ M₂ b c row z *
              star (dyadicPairTransform Q₁ Q₂ μ ν M₁ M₂ b c col z) else 0)
        ∂angularProductMeasure d v Ψ‖ ≤
    (2 : ℝ)^((d : ℝ)*(p-a)) *
      ((2*L+1)^d * min (C₁*2^(d*g₁)) (C₂*2^(d*g₂)) : ℕ) *
      ∑ row ∈ Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n,
        independentAngularEnergy p v Ψ
          (fun z => endpointTransform (μ.restrict (Q₁.descendant row.1).carrier) M₁ b z.1 z.2)
          (fun z => endpointTransform (ν.restrict (Q₂.descendant row.2).carrier) M₂ c z.1 z.2) := by
  let S := Q₁.occupiedPaths μ n ×ˢ Q₂.occupiedPaths ν n
  let G := fun k : κ × κ => eligibleDyadicEdge Q₁ Q₂
    (Q₁.eligiblePaths μ n (η k.1) b) (Q₂.eligiblePaths ν n (η k.2) c)
    (center k.1) (center k.2) τ
  let D : ℕ := (2*L+1)^d * min (C₁*2^(d*g₁)) (C₂*2^(d*g₂))
  have hlen₁ : ∀ q ∈ Q₁.occupiedPaths μ n, q.length = n := by
    intro q hq
    exact (mem_cubePaths d n q).mp (Finset.mem_filter.mp hq).1
  have hlen₂ : ∀ q ∈ Q₂.occupiedPaths ν n, q.length = n := by
    intro q hq
    exact (mem_cubePaths d n q).mp (Finset.mem_filter.mp hq).1
  have hdegree (k : κ × κ) (hk : k ∈ K ×ˢ K)
      (row : List (Fin d → Bool) × List (Fin d → Bool)) :
      (S.filter (G k row)).card ≤ D := by
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_product.mp hk
    apply eligibleDyadic_degree Q₁ Q₂ hQ hside _ _
      (fun q hq => hlen₁ q (Q₁.eligiblePaths_subset μ n (η k.1) b hq))
      (fun q hq => hlen₂ q (Q₂.eligiblePaths_subset ν n (η k.2) c hq))
      hg₁ hg₂ _ _ (sphere_norm _) (sphere_norm _) hδ hL hwidth₁ hwidth₂
    · exact Q₁.eligiblePaths_witnesses μ (η k.1) b (center k.1) δ W₁
        (hη k.1 hk₁) (hcap k.1 hk₁) hsupport₁
    · exact Q₂.eligiblePaths_witnesses ν (η k.2) c (center k.2) δ W₂
        (hη k.2 hk₂) (hcap k.2 hk₂) hsupport₂
  have hcolumn (k : κ × κ) (hk : k ∈ K ×ˢ K)
      (col : List (Fin d → Bool) × List (Fin d → Bool)) :
      (S.filter (fun row => G k row col)).card ≤ D := by
    have he : S.filter (fun row => G k row col) = S.filter (G k col) := by
      apply Finset.filter_congr
      intro row _
      exact eligibleDyadicEdge_symm Q₁ Q₂ _ _ _ _ τ row col
    rw [he]
    exact hdegree k hk col
  let U := fun row : List (Fin d → Bool) × List (Fin d → Bool) =>
    fun z : ℝ × Sphere d =>
      endpointTransform (μ.restrict (Q₁.descendant row.1).carrier) M₁ b z.1 z.2
  let V := fun row : List (Fin d → Bool) × List (Fin d → Bool) =>
    fun z : ℝ × Sphere d =>
      endpointTransform (ν.restrict (Q₂.descendant row.2).carrier) M₂ c z.1 z.2
  let bound₁ := fun row : List (Fin d → Bool) × List (Fin d → Bool) =>
    B * (μ.restrict (Q₁.descendant row.1).carrier).real Set.univ / M₁
  let bound₂ := fun row : List (Fin d → Bool) × List (Fin d → Bool) =>
    C * (ν.restrict (Q₂.descendant row.2).carrier).real Set.univ / M₂
  have hs := independentAngularEnergy_graph_schur p v Ψ S (K ×ˢ K) G U V
    (fun _ _ => measurable_endpointTransform _ _ _ hb)
    (fun _ _ => measurable_endpointTransform _ _ _ hc)
    bound₁ bound₂ (fun _ _ => by dsimp [bound₁]; positivity)
    (fun _ _ => by dsimp [bound₂]; positivity)
    (fun _ _ z => endpointTransform_norm_le _ hM₁ b hbB z.1 z.2)
    (fun _ _ z => endpointTransform_norm_le _ hM₂ c hcC z.1 z.2)
    (fun k z => η k.1 z.2.1 * η k.2 z.2.2) D
    (fun z k hk => mul_nonneg (hη k.1 (Finset.mem_product.mp hk).1 z.2.1)
      (hη k.2 (Finset.mem_product.mp hk).2 z.2.2))
    (fun z => by
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, hpartition, hpartition, one_mul])
    (fun k hk row _ => by exact_mod_cast hdegree k hk row)
    (fun k hk col _ => by exact_mod_cast hcolumn k hk col)
  have hexp : (2 : ℝ)^((d : ℝ)*(v-a)) =
      (2 : ℝ)^((d : ℝ)*(p-a)) * (2 : ℝ)^((d : ℝ)*(v-p)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [hexp]
  simpa only [mul_assoc, S, G, U, V, D, dyadicPairTransform, angularProductMeasure] using
    mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by norm_num) _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicEnergyStep
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Classical
theorem independentAngularEnergy_of_localization
    {d j g₁ g₂ L C₁ C₂ : ℕ} {κ : Type*}
    (Q₁ Q₂ : DyadicCube d) (hQ : 0 < Q₁.side) (hside : Q₂.side = Q₁.side)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Ma₁ Ma₂ Mp₁ Mp₂ : ℝ) (hMa₁ : 0 < Ma₁) (hMa₂ : 0 < Ma₂)
    (hMp₁ : 0 < Mp₁) (hMp₂ : 0 < Mp₂)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcB : ∀ x w, ‖c x w‖ ≤ B)
    (K : Finset κ) (η : κ → Sphere d → ℝ) (center : κ → Sphere d)
    (hη : ∀ k ∈ K, ∀ w, 0 ≤ η k w)
    (hpartition : ∀ w, ∑ k ∈ K, η k w = 1)
    {δ τ W₁ W₂ : ℝ} (hδ : 0 ≤ δ)
    (hcap : ∀ k ∈ K, ∀ w, 0 < η k w → ‖(w : Space d)-center k‖ ≤ δ)
    (hg₁ : g₁ ≤ j) (hg₂ : g₂ ≤ j)
    (hL : 4*τ*((2 : ℝ)^j/Q₁.side) ≤ L)
    (hwidth₁ : 2*τ+2*δ*(Real.sqrt d*(Q₁.side/(2 : ℝ)^g₁)) ≤ W₁)
    (hwidth₂ : 2*τ+2*δ*(Real.sqrt d*(Q₂.side/(2 : ℝ)^g₂)) ≤ W₂)
    (hsupport₁ : ∀ q ∈ Q₁.occupiedPaths μ j,
      ∀ᵐ x ∂μ.restrict (Q₁.descendant q).carrier,
        ∀ w : Sphere d, b x w ≠ 0 →
          DyadicParallelTest Q₁ (Q₁.occupiedPaths μ j) g₁ q (w : Space d) W₁ C₁)
    (hsupport₂ : ∀ q ∈ Q₂.occupiedPaths ν j,
      ∀ᵐ x ∂ν.restrict (Q₂.descendant q).carrier,
        ∀ w : Sphere d, c x w ≠ 0 →
          DyadicParallelTest Q₂ (Q₂.occupiedPaths ν j) g₂ q (w : Space d) W₂ C₂)
    (a p v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    {ε : ℝ}
    (herror :
      let S := Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j
      let G := fun k : κ × κ => eligibleDyadicEdge Q₁ Q₂
        (Q₁.eligiblePaths μ j (η k.1) b) (Q₂.eligiblePaths ν j (η k.2) c)
        (center k.1) (center k.2) τ
      let F := fun k : κ × κ => dyadicCapIntegrand Q₁ Q₂ μ ν Mp₁ Mp₂ b c (η k.1) (η k.2)
      ‖(∫ z, ∑ k ∈ K ×ˢ K, ∑ row ∈ S, ∑ col ∈ S, F k row col z ∂angularProductMeasure d v Ψ) -
        (∫ z, ∑ k ∈ K ×ˢ K, ∑ row ∈ S, ∑ col ∈ S,
          if G k row col then F k row col z else 0 ∂angularProductMeasure d v Ψ)‖ ≤ ε) :
    independentAngularEnergy a v Ψ
      (fun z => endpointTransform (μ.restrict Q₁.carrier) Ma₁ b z.1 z.2)
      (fun z => endpointTransform (ν.restrict Q₂.carrier) Ma₂ c z.1 z.2) ≤
    ((Mp₁/Ma₁)*(Mp₂/Ma₂))^2 *
      ((2 : ℝ)^((d : ℝ)*(p-a)) *
        ((2*L+1)^d * min (C₁*2^(d*g₁)) (C₂*2^(d*g₂)) : ℕ) *
        ∑ row ∈ Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j,
          independentAngularEnergy p v Ψ
            (fun z => endpointTransform (μ.restrict (Q₁.descendant row.1).carrier) Mp₁ b z.1 z.2)
            (fun z => endpointTransform (ν.restrict (Q₂.descendant row.2).carrier) Mp₂ c z.1 z.2)) +
      (2 : ℝ)^((d : ℝ)*(v-a))*((Mp₁/Ma₁)*(Mp₂/Ma₂))^2*ε := by
  let S := Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j
  let G := fun k : κ × κ => eligibleDyadicEdge Q₁ Q₂
    (Q₁.eligiblePaths μ j (η k.1) b) (Q₂.eligiblePaths ν j (η k.2) c)
    (center k.1) (center k.2) τ
  let F := fun k : κ × κ => dyadicCapIntegrand Q₁ Q₂ μ ν Mp₁ Mp₂ b c (η k.1) (η k.2)
  let full := ∫ z, ∑ k ∈ K ×ˢ K, ∑ row ∈ S, ∑ col ∈ S, F k row col z
    ∂angularProductMeasure d v Ψ
  let kept := ∫ z, ∑ k ∈ K ×ˢ K, ∑ row ∈ S, ∑ col ∈ S,
    if G k row col then F k row col z else 0 ∂angularProductMeasure d v Ψ
  have hfull : independentAngularEnergy a v Ψ
      (fun z => endpointTransform (μ.restrict Q₁.carrier) Ma₁ b z.1 z.2)
      (fun z => endpointTransform (ν.restrict Q₂.carrier) Ma₂ c z.1 z.2) =
      (2 : ℝ)^((d : ℝ)*(v-a))*((Mp₁/Ma₁)*(Mp₂/Ma₂))^2*‖full‖ := by
    rw [independentAngularEnergy_dyadic_expansion Q₁ Q₂ μ ν j a v Ψ
      Ma₁ Ma₂ Mp₁ Mp₂ hMa₁ hMa₂ hMp₁.ne' hMp₂.ne' b c hb hc hB hB hbB hcB]
    rw [integrated_cap_cross_expansion S K η hpartition]
    rfl
  have hkept : kept = ∫ z, ∑ k ∈ K ×ˢ K, (η k.1 z.2.1*η k.2 z.2.2) •
      (∑ row ∈ S, ∑ col ∈ S, if G k row col then
        dyadicPairTransform Q₁ Q₂ μ ν Mp₁ Mp₂ b c row z *
        star (dyadicPairTransform Q₁ Q₂ μ ν Mp₁ Mp₂ b c col z) else 0)
      ∂angularProductMeasure d v Ψ := by
    apply integral_congr_ae
    filter_upwards with z
    simp only [F,dyadicCapIntegrand,Finset.smul_sum,smul_ite,smul_zero]
  have hret := retained_dyadic_energy_bound Q₁ Q₂ hQ hside μ ν Mp₁ Mp₂ hMp₁ hMp₂
    b c hb hc hB hB hbB hcB K η center hη hpartition hδ hcap hg₁ hg₂ hL
    hwidth₁ hwidth₂ hsupport₁ hsupport₂ a p v Ψ
  change (2 : ℝ)^((d : ℝ)*(v-a))*‖_‖ ≤ _ at hret
  rw [← hkept] at hret
  have he : ‖full-kept‖ ≤ ε := herror
  have hnorm : ‖full‖ ≤ ‖kept‖+ε := by
    calc
      _ = ‖kept+(full-kept)‖ := by congr 1; abel
      _ ≤ ‖kept‖+‖full-kept‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl he
  rw [hfull]
  calc
    _ ≤ (2 : ℝ)^((d : ℝ)*(v-a))*((Mp₁/Ma₁)*(Mp₂/Ma₂))^2*(‖kept‖+ε) := by gcongr
    _ = ((Mp₁/Ma₁)*(Mp₂/Ma₂))^2*((2 : ℝ)^((d : ℝ)*(v-a))*‖kept‖) +
        (2 : ℝ)^((d : ℝ)*(v-a))*((Mp₁/Ma₁)*(Mp₂/Ma₂))^2*ε := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hret (sq_nonneg _)) le_rfl
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.EligibilityExcision
section
namespace OAI
namespace Falconer
open Set MeasureTheory MeasureTheory.Measure
open scoped Classical
theorem capIncidence_nonneg {d : ℕ} (ρ : Measure (Space d))
    (η : Sphere d → ℝ) (b : Space d → Sphere d → ℂ) (hη : ∀ w, 0 ≤ η w) :
    0 ≤ capIncidence ρ η b :=
  integral_nonneg (fun w => mul_nonneg (hη w) (integral_nonneg (fun _ => sq_nonneg _)))
theorem DyadicCube.cap_sum_eq_eligible {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (n : ℕ) (M : ℝ)
    (η : Sphere d → ℝ) (hηm : Measurable η) (hη : ∀ w, 0 ≤ η w)
    (b : Space d → Sphere d → ℂ) (hb : Measurable (Function.uncurry b))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hηB : ∀ w, η w ≤ B) (hbC : ∀ x w, ‖b x w‖ ≤ C) :
    ∀ᵐ w ∂sphereMeasure d, ∀ r, η w ≠ 0 →
      (∑ p ∈ Q.occupiedPaths μ n,
        endpointTransform (μ.restrict (Q.descendant p).carrier) M b r w) =
      ∑ p ∈ Q.eligiblePaths μ n η b,
        endpointTransform (μ.restrict (Q.descendant p).carrier) M b r w := by
  have hp (p : List (Fin d → Bool)) (hp : p ∈ Q.occupiedPaths μ n) :
      ∀ᵐ w ∂sphereMeasure d, ∀ r, η w ≠ 0 → p ∉ Q.eligiblePaths μ n η b →
        endpointTransform (μ.restrict (Q.descendant p).carrier) M b r w = 0 := by
    by_cases he : p ∈ Q.eligiblePaths μ n η b
    · exact Filter.Eventually.of_forall (fun _ _ _ h => (h he).elim)
    have hz : capIncidence (μ.restrict (Q.descendant p).carrier) η b = 0 := by
      apply le_antisymm _ (capIncidence_nonneg _ η b hη)
      apply le_of_not_gt
      intro hpos
      exact he (Finset.mem_filter.mpr ⟨hp,hpos⟩)
    have hzero := capIncidence_zero_transform (μ.restrict (Q.descendant p).carrier)
      η hηm hη b hb hB hC hηB hbC hz M
    filter_upwards [hzero] with w hw
    intro r hne _
    exact hw (lt_of_le_of_ne (hη w) (Ne.symm hne)) r
  have hall := (Q.occupiedPaths μ n).eventually_all.mpr hp
  filter_upwards [hall] with w hw
  intro r hηne
  symm
  apply Finset.sum_subset (Q.eligiblePaths_subset μ n η b)
  intro p hp hpe
  exact hw p hp r hηne hpe
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.IneligibleCapTerms
section
namespace OAI
namespace Falconer
open Set MeasureTheory MeasureTheory.Measure
theorem DyadicCube.ineligible_transform_ae_zero {d : ℕ} (Q : DyadicCube d)
    (μ : Measure (Space d)) [IsFiniteMeasure μ] (j : ℕ) (M : ℝ)
    (η : Sphere d → ℝ) (hηm : Measurable η) (hη : ∀ w, 0 ≤ η w)
    (b : Space d → Sphere d → ℂ) (hb : Measurable (Function.uncurry b))
    {B : ℝ} (hB : 0 ≤ B) (hηB : ∀ w, η w ≤ 1) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (p : List (Fin d → Bool)) (hp : p ∈ Q.occupiedPaths μ j)
    (he : p ∉ Q.eligiblePaths μ j η b) :
    ∀ᵐ w ∂sphereMeasure d, ∀ r, η w ≠ 0 →
      endpointTransform (μ.restrict (Q.descendant p).carrier) M b r w = 0 := by
  have hz : capIncidence (μ.restrict (Q.descendant p).carrier) η b = 0 := by
    apply le_antisymm _ (capIncidence_nonneg _ η b hη)
    apply le_of_not_gt
    intro hpos
    exact he (Finset.mem_filter.mpr ⟨hp,hpos⟩)
  have hzero := capIncidence_zero_transform (μ.restrict (Q.descendant p).carrier)
    η hηm hη b hb zero_le_one hB hηB hbB hz M
  filter_upwards [hzero] with w hw
  intro r hne
  exact hw (lt_of_le_of_ne (hη w) (Ne.symm hne)) r
theorem angularProduct_ae_first {d : ℕ} {v : ℝ} {Ψ : ℝ → ℝ}
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    {p : Sphere d → Prop} (hp : ∀ᵐ w ∂sphereMeasure d, p w) :
    ∀ᵐ z ∂angularProductMeasure d v Ψ, p z.2.1 :=
  quasiMeasurePreserving_snd.ae (quasiMeasurePreserving_fst.ae hp)
theorem angularProduct_ae_second {d : ℕ} {v : ℝ} {Ψ : ℝ → ℝ}
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    {p : Sphere d → Prop} (hp : ∀ᵐ w ∂sphereMeasure d, p w) :
    ∀ᵐ z ∂angularProductMeasure d v Ψ, p z.2.2 :=
  quasiMeasurePreserving_snd.ae (quasiMeasurePreserving_snd.ae hp)
theorem dyadicCapIntegrand_star {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) (M₁ M₂ : ℝ) (b c : Space d → Sphere d → ℂ)
    (η θ : Sphere d → ℝ) (row col : List (Fin d → Bool) × List (Fin d → Bool))
    (z : ℝ × (Sphere d × Sphere d)) :
    star (dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c η θ row col z) =
      dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c η θ col row z := by
  simp only [dyadicCapIntegrand,star_smul,star_mul,star_star]
  congr 1
  exact mul_comm _ _
theorem dyadicCapIntegrand_row_ineligible {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (j : ℕ) (M₁ M₂ v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    (η θ : Sphere d → ℝ) (hηm : Measurable η) (hθm : Measurable θ)
    (hη : ∀ w, 0 ≤ η w) (hθ : ∀ w, 0 ≤ θ w)
    (hηB : ∀ w, η w ≤ 1) (hθB : ∀ w, θ w ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcB : ∀ x w, ‖c x w‖ ≤ B)
    (row col : List (Fin d → Bool) × List (Fin d → Bool))
    (hrow : row ∈ Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j)
    (he : row ∉ Q₁.eligiblePaths μ j η b ×ˢ Q₂.eligiblePaths ν j θ c) :
    dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c η θ row col =ᵐ[angularProductMeasure d v Ψ] 0 := by
  classical
  rw [Finset.mem_product,not_and_or] at he
  rcases he with hfirst | hsecond
  · have hz := angularProduct_ae_first (v := v) (Ψ := Ψ)
      (Q₁.ineligible_transform_ae_zero μ j M₁ η hηm hη b hb hB hηB hbB row.1
        (Finset.mem_product.mp hrow).1 hfirst)
    filter_upwards [hz] with z hz
    by_cases hzero : η z.2.1 = 0
    · simp [dyadicCapIntegrand,hzero]
    · simp [dyadicCapIntegrand,dyadicPairTransform,hz z.1 hzero]
  · have hz := angularProduct_ae_second (v := v) (Ψ := Ψ)
      (Q₂.ineligible_transform_ae_zero ν j M₂ θ hθm hθ c hc hB hθB hcB row.2
        (Finset.mem_product.mp hrow).2 hsecond)
    filter_upwards [hz] with z hz
    by_cases hzero : θ z.2.2 = 0
    · simp [dyadicCapIntegrand,hzero]
    · simp [dyadicCapIntegrand,dyadicPairTransform,hz z.1 hzero]
theorem dyadicCapIntegrand_col_ineligible {d : ℕ} (Q₁ Q₂ : DyadicCube d)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (j : ℕ) (M₁ M₂ v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    (η θ : Sphere d → ℝ) (hηm : Measurable η) (hθm : Measurable θ)
    (hη : ∀ w, 0 ≤ η w) (hθ : ∀ w, 0 ≤ θ w)
    (hηB : ∀ w, η w ≤ 1) (hθB : ∀ w, θ w ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B) (hcB : ∀ x w, ‖c x w‖ ≤ B)
    (row col : List (Fin d → Bool) × List (Fin d → Bool))
    (hcol : col ∈ Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j)
    (he : col ∉ Q₁.eligiblePaths μ j η b ×ˢ Q₂.eligiblePaths ν j θ c) :
    dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c η θ row col =ᵐ[angularProductMeasure d v Ψ] 0 := by
  have hz := dyadicCapIntegrand_row_ineligible Q₁ Q₂ μ ν j M₁ M₂ v Ψ b c hb hc
    η θ hηm hθm hη hθ hηB hθB hB hbB hcB col row hcol he
  filter_upwards [hz] with z hz
  rw [← dyadicCapIntegrand_star,hz]
  exact star_zero _
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CapPairSymmetry
section
namespace OAI
namespace Falconer
open MeasureTheory
theorem endpointCapCrossTerm_swap {d : ℕ}
    (μ μ' ν ν' : Measure (Space d)) (M M' P P' v : ℝ) (Ψ : ℝ → ℝ)
    (b b' c c' : Space d → Sphere d → ℂ) (η θ : Sphere d → ℝ) :
    endpointCapCrossTerm μ μ' ν ν' M M' P P' v Ψ b b' c c' η θ =
      endpointCapCrossTerm ν ν' μ μ' P P' M M' v Ψ c c' b b' θ η := by
  unfold endpointCapCrossTerm
  apply integral_congr_ae
  filter_upwards with r
  rw [← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [Prod.swap]
  simp only [star_mul]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.LongitudinalCapTerm
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem longitudinal_discarded_cap_term_bound {d : ℕ} {X : Type*} [MeasurableSpace X]
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W) (hz : ∀ t, 4 < t → Ψ t = 0)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (μ : Measure X) [IsFiniteMeasure μ], ∀ R : ℝ, 1 ≤ R → ∀ v τ δ : ℝ,
      0 ≤ δ → 4*Real.pi*R^α ≤ (2 : ℝ)^v*τ →
      ∀ (w₁ w₂ d₁ d₂ : Space d),
      τ < |inner ℝ w₁ d₁+inner ℝ w₂ d₂| →
      ∀ (v₁ v₂ : X → Space d), Measurable v₁ → Measurable v₂ →
      ∀ (b₁ b₂ : X → Sphere d → ℂ),
      Measurable (Function.uncurry b₁) → Measurable (Function.uncurry b₂) →
      (∀ x z, b₁ x z ≠ 0 → ‖(z : Space d)-w₁‖ ≤ δ) →
      (∀ x z, b₂ x z ≠ 0 → ‖(z : Space d)-w₂‖ ≤ δ) →
      (∀ x, (∃ z, b₁ x z ≠ 0) → (∃ z, b₂ x z ≠ 0) →
        (‖v₁ x-d₁‖+δ*‖d₁‖)+(‖v₂ x-d₂‖+δ*‖d₂‖) ≤ τ/2) →
      ∀ B₁ B₂ : ℝ, 0 ≤ B₁ → 0 ≤ B₂ →
      (∀ x z, ‖b₁ x z‖ ≤ B₁) → (∀ x z, ‖b₂ x z‖ ≤ B₂) →
      ‖expandedCapTerm μ v Ψ v₁ v₂ b₁ b₂‖ ≤
        B₁*B₂*A*((sphereMeasure d).real univ)^2*μ.real univ*R^(-T) := by
  obtain ⟨A,hA,hdecay⟩ := radial_discarded_term_bound_uniform
    (X := (Sphere d × Sphere d) × X) φ Ψ hφ hΨ hpos hzero hα T
  refine ⟨A,hA,?_⟩
  intro μ hμ R hR v τ δ _hδ hfreq w₁ w₂ d₁ d₂ hbad v₁ v₂ hv₁ hv₂
    b₁ b₂ hb₁ hb₂ hcap₁ hcap₂ herr B₁ B₂ hB₁ hB₂ hbound₁ hbound₂
  rw [expandedCapTerm_radial_swap μ v Ψ hW hΨW hz v₁ v₂ hv₁ hv₂ b₁ b₂ hb₁ hb₂
    hB₁ hbound₁ hbound₂]
  let σ := ((sphereMeasure d).prod (sphereMeasure d)).prod μ
  have hh := hdecay σ R hR v
    (fun p : (Sphere d × Sphere d) × X => b₁ p.2 p.1.1*b₂ p.2 p.1.2)
    (fun p => inner ℝ (p.1.1 : Space d) (v₁ p.2)+inner ℝ (p.1.2 : Space d) (v₂ p.2))
    (B₁*B₂) (mul_nonneg hB₁ hB₂) (fun p => by
      rw [norm_mul]
      exact mul_le_mul (hbound₁ _ _) (hbound₂ _ _) (norm_nonneg _) hB₁) (by
      intro p hp
      obtain ⟨hp₁,hp₂⟩ := mul_ne_zero_iff.mp hp
      have he₁ := hcap₁ p.2 p.1.1 hp₁
      have he₂ := hcap₂ p.2 p.1.2 hp₂
      have he : (‖v₁ p.2-d₁‖+‖(p.1.1 : Space d)-w₁‖*‖d₁‖)+
          (‖v₂ p.2-d₂‖+‖(p.1.2 : Space d)-w₂‖*‖d₂‖) ≤ τ/2 := by
        apply le_trans _ (herr p.2 ⟨p.1.1,hp₁⟩ ⟨p.1.2,hp₂⟩)
        gcongr
      have hl := longitudinal_failure_nonstationary
        (sphere_norm p.1.1) (sphere_norm p.1.2) (v₁ p.2) (v₂ p.2) d₁ d₂ hbad he
      have ht : (2 : ℝ)^v*τ/2 ≤ (2 : ℝ)^v*
          |inner ℝ (p.1.1 : Space d) (v₁ p.2)+inner ℝ (p.1.2 : Space d) (v₂ p.2)| := by
        nlinarith [mul_le_mul_of_nonneg_left hl
          (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) v))]
      linarith)
  apply hh.trans_eq
  dsimp only [σ]
  rw [show (univ : Set ((Sphere d × Sphere d) × X)) = univ ×ˢ univ by simp,
    measureReal_prod_prod]
  rw [show (univ : Set (Sphere d × Sphere d)) = univ ×ˢ univ by simp,
    measureReal_prod_prod]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.LongitudinalCrossTerm
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem longitudinal_endpoint_cross_term {d : ℕ}
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W) (hz : ∀ t, 4 < t → Ψ t = 0)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (μ μ' ν ν' : Measure (Space d))
        [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] [IsFiniteMeasure ν'],
      ∀ R : ℝ, 1 ≤ R → ∀ v τ δ : ℝ, 0 ≤ δ → 4*Real.pi*R^α ≤ (2 : ℝ)^v*τ →
      ∀ (w₁ w₂ d₁ d₂ : Space d), τ < |inner ℝ w₁ d₁+inner ℝ w₂ d₂| →
      ∀ (η θ : Sphere d → ℝ), Measurable η → Measurable θ →
      (∀ z, |η z| ≤ 1) → (∀ z, |θ z| ≤ 1) →
      (∀ z, η z ≠ 0 → ‖(z : Space d)-w₁‖ ≤ δ) →
      (∀ z, θ z ≠ 0 → ‖(z : Space d)-w₂‖ ≤ δ) →
      ∀ (b b' c c' : Space d → Sphere d → ℂ),
      Measurable (Function.uncurry b) → Measurable (Function.uncurry b') →
      Measurable (Function.uncurry c) → Measurable (Function.uncurry c') →
      ∀ B : ℝ, 0 ≤ B →
      (∀ x z, ‖b x z‖ ≤ B) → (∀ x z, ‖b' x z‖ ≤ B) →
      (∀ x z, ‖c x z‖ ≤ B) → (∀ x z, ‖c' x z‖ ≤ B) →
      (∀ x : (Space d × Space d) × (Space d × Space d),
        (∃ z, capPairAmplitude η b b' x.1 z ≠ 0) →
        (∃ z, capPairAmplitude θ c c' x.2 z ≠ 0) →
        (‖(x.1.1-x.1.2)-d₁‖+δ*‖d₁‖)+(‖(x.2.1-x.2.2)-d₂‖+δ*‖d₂‖) ≤ τ/2) →
      ∀ M M' P P' : ℝ,
      ‖endpointCapCrossTerm μ μ' ν ν' M M' P P' v Ψ b b' c c' η θ‖ ≤
        |(M⁻¹*M'⁻¹)*(P⁻¹*P'⁻¹)| *
          ((B*B)*(B*B)*A*((sphereMeasure d).real univ)^2*
            ((μ.prod μ').prod (ν.prod ν')).real univ*R^(-T)) := by
  let X := (Space d × Space d) × (Space d × Space d)
  obtain ⟨A,hA,hmain⟩ := longitudinal_discarded_cap_term_bound (X := X)
    φ Ψ hφ hΨ hpos hzero hW hΨW hz hα T
  refine ⟨A,hA,?_⟩
  intro μ μ' ν ν' _ _ _ _ R hR v τ δ hδ hfreq w₁ w₂ d₁ d₂ hbad
    η θ hη hθ hηnorm hθnorm hcap₁ hcap₂ b b' c c' hb hb' hc hc'
    B hB hbB hb'B hcB hc'B herr M M' P P'
  let μ₄ := (μ.prod μ').prod (ν.prod ν')
  let a₁ : X → Sphere d → ℂ := fun x z => capPairAmplitude η b b' x.1 z
  let a₂ : X → Sphere d → ℂ := fun x z => capPairAmplitude θ c c' x.2 z
  have ha₁ : Measurable (Function.uncurry a₁) :=
    (capPairAmplitude_measurable η hη b b' hb hb').comp
      (measurable_fst.fst.prodMk measurable_snd)
  have ha₂ : Measurable (Function.uncurry a₂) :=
    (capPairAmplitude_measurable θ hθ c c' hc hc').comp
      (measurable_fst.snd.prodMk measurable_snd)
  have hb₁ (x : X) (z : Sphere d) : ‖a₁ x z‖ ≤ B*B := by
    simpa only [one_mul] using capPairAmplitude_norm_le η b b' zero_le_one hB hηnorm hbB hb'B x.1 z
  have hb₂ (x : X) (z : Sphere d) : ‖a₂ x z‖ ≤ B*B := by
    simpa only [one_mul] using capPairAmplitude_norm_le θ c c' zero_le_one hB hθnorm hcB hc'B x.2 z
  have hh := hmain μ₄ R hR v τ δ hδ hfreq w₁ w₂ d₁ d₂ hbad
    (fun x => x.1.1-x.1.2) (fun x => x.2.1-x.2.2) (by fun_prop) (by fun_prop)
    a₁ a₂ ha₁ ha₂
    (fun x z hz => capPairAmplitude_cap_support η b b' w₁ δ hcap₁ x.1 z hz)
    (fun x z hz => capPairAmplitude_cap_support θ c c' w₂ δ hcap₂ x.2 z hz)
    herr (B*B) (B*B) (mul_nonneg hB hB) (mul_nonneg hB hB) hb₁ hb₂
  rw [endpointCapCrossTerm_four_point,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.DyadicLongitudinal
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem dyadic_longitudinal_cross_term {d : ℕ}
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W) (hz : ∀ t, 4 < t → Ψ t = 0)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q₁ Q₂ : DyadicCube d), 0 < Q₁.side → 0 < Q₂.side →
      ∀ (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ (j : ℕ) (row col : List (Fin d → Bool) × List (Fin d → Bool)),
      row.1.length = j → col.1.length = j → row.2.length = j → col.2.length = j →
      ∀ R : ℝ, 1 ≤ R → ∀ v τ δ : ℝ, 0 ≤ δ → 4*Real.pi*R^α ≤ (2 : ℝ)^v*τ →
      (2*Real.sqrt d*(Q₁.side/(2 : ℝ)^j)+8*δ*(Real.sqrt d*Q₁.side))+
        (2*Real.sqrt d*(Q₂.side/(2 : ℝ)^j)+8*δ*(Real.sqrt d*Q₂.side)) ≤ τ/2 →
      ∀ (w₁ w₂ : Sphere d),
      τ < |inner ℝ (w₁ : Space d) ((Q₁.descendant row.1).center-(Q₁.descendant col.1).center)+
        inner ℝ (w₂ : Space d) ((Q₂.descendant row.2).center-(Q₂.descendant col.2).center)| →
      ∀ (η θ : Sphere d → ℝ), Measurable η → Measurable θ →
      (∀ z, |η z| ≤ 1) → (∀ z, |θ z| ≤ 1) →
      (∀ z, η z ≠ 0 → ‖(z : Space d)-(w₁ : Space d)‖ ≤ δ) →
      (∀ z, θ z ≠ 0 → ‖(z : Space d)-(w₂ : Space d)‖ ≤ δ) →
      ∀ (b c : Space d → Sphere d → ℂ),
      Measurable (Function.uncurry b) → Measurable (Function.uncurry c) →
      ∀ B : ℝ, 0 ≤ B → (∀ x z, ‖b x z‖ ≤ B) → (∀ x z, ‖c x z‖ ≤ B) →
      ∀ M₁ M₂ : ℝ,
      ‖endpointCapCrossTerm (μ.restrict (Q₁.descendant row.1).carrier)
        (μ.restrict (Q₁.descendant col.1).carrier) (ν.restrict (Q₂.descendant row.2).carrier)
        (ν.restrict (Q₂.descendant col.2).carrier) M₁ M₁ M₂ M₂ v Ψ b b c c η θ‖ ≤
      |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
        ((B*B)*(B*B)*A*((sphereMeasure d).real univ)^2*
          (((μ.restrict (Q₁.descendant row.1).carrier).prod
            (μ.restrict (Q₁.descendant col.1).carrier)).prod
            ((ν.restrict (Q₂.descendant row.2).carrier).prod
              (ν.restrict (Q₂.descendant col.2).carrier))).real univ*R^(-T)) := by
  obtain ⟨A,hA,hmain⟩ := longitudinal_endpoint_cross_term φ Ψ hφ hΨ hpos hzero hW hΨW hz hα T
  refine ⟨A,hA,?_⟩
  intro Q₁ Q₂ hQ₁ hQ₂ μ ν _ _ j row col hr₁ hc₁ hr₂ hc₂ R hR v τ δ hδ hfreq
    herr w₁ w₂ hbad η θ hη hθ hηbound hθbound hηcap hθcap b c hb hc B hB hbB hcB M₁ M₂
  rw [endpointCapCrossTerm_cellSymbols]
  apply hmain _ _ _ _ R hR v τ δ hδ hfreq w₁ w₂
    ((Q₁.descendant row.1).center-(Q₁.descendant col.1).center)
    ((Q₂.descendant row.2).center-(Q₂.descendant col.2).center) hbad
    η θ hη hθ hηbound hθbound hηcap hθcap
    _ _ _ _ (cellSymbol_measurable _ b hb) (cellSymbol_measurable _ b hb)
    (cellSymbol_measurable _ c hc) (cellSymbol_measurable _ c hc) B hB
    (cellSymbol_bound _ b hB hbB) (cellSymbol_bound _ b hB hbB)
    (cellSymbol_bound _ c hB hcB) (cellSymbol_bound _ c hB hcB)
  intro x hx₁ hx₂
  have he₁ := (cellCapPair_displacement_bounds Q₁ hQ₁ row.1 col.1 hr₁ hc₁ η b b x.1 hδ hx₁).2
  have he₂ := (cellCapPair_displacement_bounds Q₂ hQ₂ row.2 col.2 hr₂ hc₂ θ c c x.2 hδ hx₂).2
  have hδ₁ : 0 ≤ δ*‖(Q₁.descendant row.1).center-(Q₁.descendant col.1).center‖ := by positivity
  have hδ₂ : 0 ≤ δ*‖(Q₂.descendant row.2).center-(Q₂.descendant col.2).center‖ := by positivity
  nlinarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.CapSymbolBounds
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
theorem capPairAmplitude_supported_derivatives {n : ℕ}
    (e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (η : Sphere (n+2) → ℝ)
    (b b' : Space (n+2) → Sphere (n+2) → ℂ)
    (x : Space (n+2) × Space (n+2)) (m : ℕ)
    {δ H B B' D : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1/2)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hB' : 0 ≤ B') (hD : 0 ≤ D) (hscale : δ⁻¹ ≤ D)
    (hcap : ∀ z, η z ≠ 0 → ‖(z : Space (n+2))-e (chartPole n)‖ ≤ δ)
    (hη : ∀ y : Space n, ContDiff ℝ ∞ (rotatedChartAmplitude e (fun w => (η w : ℂ)) y))
    (hb : ∀ y : Space n, ContDiff ℝ ∞ (rotatedChartAmplitude e (b x.1) y))
    (hb' : ∀ y : Space n, ContDiff ℝ ∞ (rotatedChartAmplitude e (b' x.2) y))
    (hηb : ∀ k ≤ m, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
      ‖iteratedDeriv k (rotatedChartAmplitude e (fun w => (η w : ℂ)) y) u‖ ≤ H*(δ⁻¹)^k)
    (hbb : ∀ k ≤ m, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
      ‖iteratedDeriv k (rotatedChartAmplitude e (b x.1) y) u‖ ≤ B*D^k)
    (hb'b : ∀ k ≤ m, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
      ‖iteratedDeriv k (rotatedChartAmplitude e (b' x.2) y) u‖ ≤ B'*D^k) :
    ∀ k ≤ m, ∀ y : Space n, ‖y‖ ≤ 1 →
      ∀ u ∈ tsupport (rotatedChartAmplitude e (capPairAmplitude η b b' x) y),
      ‖iteratedDeriv k (rotatedChartAmplitude e (capPairAmplitude η b b' x) y) u‖ ≤
        (4^m*H*B*B')*D^k := by
  have hpcap := capPairAmplitude_cap_support η b b' (e (chartPole n)) δ hcap x
  have hs := (cap_amplitude_chart_support e (capPairAmplitude η b b' x) hδ.le hsmall hpcap).2.2
  intro k hk y hy u hu
  have hui := hs y hu
  apply capPairAmplitude_chart_derivatives e η b b' x y m (hη y) (hb y) (hb' y)
    hH hB hB' hD u (fun j hj => ?_) (fun j hj => hbb j hj y hy u hui)
    (fun j hj => hb'b j hj y hy u hui) k hk
  exact (hηb j hj y hy u hui).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hscale j) hH)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ShellNonstationary
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem shell_ae_radius_lower (v : ℝ) (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4) :
    ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ, (2 : ℝ)^v/4 < r := by
  filter_upwards [PlanarFalconer.sourceAngularShellMeasure_ae_nonzero v Ψ hΨ] with r hr
  have hh := (hs _ hr).1
  have hp : 0 < (2 : ℝ)^v := Real.rpow_pos_of_pos (by norm_num) _
  have h := (lt_div_iff₀ hp).mp hh
  linarith
theorem shell_nonstationary_integral_bound (v : ℝ) (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W)
    (F : ℝ → ℂ) (m : ℕ) {C D τ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hτ : 0 < τ)
    (hF : ∀ r, (2 : ℝ)^v/4 < r → ‖F r‖ ≤ C*(D/(r*τ))^m) :
    ‖∫ r, F r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ‖ ≤
      (C*(4*D/((2 : ℝ)^v*τ))^m)*(4*W) := by
  have hu : ∀ t, 4 < t → Ψ t = 0 := by
    intro t ht
    by_contra hn
    exact (not_lt_of_ge (hs t hn).2.le) ht
  let := PlanarFalconer.sourceAngularShellMeasure_finite v Ψ hW hw hu
  have hp : 0 < (2 : ℝ)^v := Real.rpow_pos_of_pos (by norm_num) _
  have hbound : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ‖F r‖ ≤ C*(4*D/((2 : ℝ)^v*τ))^m := by
    filter_upwards [shell_ae_radius_lower v Ψ hΨ hs] with r hr
    have hr0 : 0 < r := lt_trans (by positivity) hr
    apply (hF r hr).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply pow_le_pow_left₀ (by positivity)
    apply (div_le_div_of_nonneg_left hD
      (mul_pos (div_pos hp (by norm_num)) hτ)
      (mul_le_mul_of_nonneg_right hr.le hτ.le)).trans_eq
    field_simp
  apply (norm_integral_le_of_norm_le_const hbound).trans
  apply mul_le_mul_of_nonneg_left
    (PlanarFalconer.sourceAngularShellMeasure_real_mass_le v Ψ hW hw hu)
    (by positivity)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.DiscardedCapTerm
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem discarded_cap_term_bound {X : Type*} [MeasurableSpace X]
    (hpublished : PublishedGnomonicSurface) (n m : ℕ) (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (w d : Space (n+2)) (τ δ : ℝ),
      ‖w‖ = 1 → 0 < τ → 0 ≤ δ → δ ≤ 1/2 → τ < ‖perpendicularPart w d‖ →
      ∃ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), e (chartPole n) = w ∧
        ∀ (μ : Measure X) [IsFiniteMeasure μ] (v₁ v₂ : X → Space (n+2)),
          Measurable v₁ → Measurable v₂ →
          ∀ (b₁ b₂ : X → Sphere (n+2) → ℂ),
          Measurable (Function.uncurry b₁) → Measurable (Function.uncurry b₂) →
          (∀ x z, b₁ x z ≠ 0 → ‖(z : Space (n+2))-w‖ ≤ δ) →
          (∀ x y, ‖y‖ ≤ 1 → ContDiff ℝ ∞ (rotatedChartAmplitude e (b₁ x) y)) →
          ∀ (B₁ B₂ C D v : ℝ) (Ψ : ℝ → ℝ),
          0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ C → 1 ≤ D →
          (∀ x z, ‖b₁ x z‖ ≤ B₁) → (∀ x z, ‖b₂ x z‖ ≤ B₂) →
          (∀ x, (∃ z, b₁ x z ≠ 0) → ‖v₁ x‖ ≤ (τ/4)*D) →
          (∀ x, (∃ z, b₁ x z ≠ 0) → ‖v₁ x-d‖+8*δ*‖d‖ ≤ τ/2) →
          (∀ k ≤ m, ∀ x y, ‖y‖ ≤ 1 → ∀ u ∈ tsupport (rotatedChartAmplitude e (b₁ x) y),
            ‖iteratedDeriv k (rotatedChartAmplitude e (b₁ x) y) u‖ ≤ C*D^k) →
          Measurable Ψ → (∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4) →
          ∀ W : ℝ, 0 ≤ W → (∀ t, Ψ t ≤ W) →
          ‖∫ r, ∫ z : Sphere (n+2) × Sphere (n+2), ∫ x,
            Complex.exp (Complex.I*(r : ℂ)*
              ((inner ℝ (z.1 : Space (n+2)) (v₁ x) : ℂ)+
               (inner ℝ (z.2 : Space (n+2)) (v₂ x) : ℂ))) * b₁ x z.1 * b₂ x z.2
            ∂μ ∂(sphereMeasure (n+2)).prod (sphereMeasure (n+2))
            ∂PlanarFalconer.sourceAngularShellMeasure v Ψ‖ ≤
          (A*C*B₂*(sphereMeasure (n+2)).real univ*μ.real univ) *
            (16*D/((2 : ℝ)^v*τ))^m*(4*W) := by
  obtain ⟨A,hA,he⟩ := failed_cap_sphere_nonstationary hpublished n m hn
  refine ⟨A,hA,?_⟩
  intro w d τ δ hw hτ hδ hsmall hbad
  obtain ⟨e,hew,hest⟩ := he w d τ δ hw hτ hδ hsmall hbad
  refine ⟨e,hew,?_⟩
  intro μ hμ v₁ v₂ hv₁ hv₂ b₁ b₂ hb₁ hb₂ hcap hsmooth B₁ B₂ C D v Ψ
    hB₁ hB₂ hC hD hbound₁ hbound₂ hv herr hder hΨ hs W hW hΨW
  let F : ℝ → ℂ := fun r => ∫ z : Sphere (n+2) × Sphere (n+2), ∫ x,
    Complex.exp (Complex.I*(r : ℂ)*
      ((inner ℝ (z.1 : Space (n+2)) (v₁ x) : ℂ)+
       (inner ℝ (z.2 : Space (n+2)) (v₂ x) : ℂ))) * b₁ x z.1 * b₂ x z.2
    ∂μ ∂(sphereMeasure (n+2)).prod (sphereMeasure (n+2))
  have hfirst (r : ℝ) (hr : 0 < r) (x : X) :
      ‖∫ z, sphereOscillator r (v₁ x) z*b₁ x z ∂sphereMeasure (n+2)‖ ≤
        A*C*(D/(r*(τ/4)))^m := by
    by_cases hactive : ∃ z, b₁ x z ≠ 0
    · exact hest (v₁ x) (b₁ x) (hb₁.comp (measurable_const.prodMk measurable_id))
        (hcap x) (hsmooth x) B₁ C D r hC hD hr (hbound₁ x) (hv x hactive) (herr x hactive)
        (fun k hk y hy u hu => hder k hk x y hy u hu)
    · have hz : ∀ z, b₁ x z = 0 := by simpa only [not_exists,not_not] using hactive
      simp only [hz,mul_zero,integral_zero,norm_zero]
      positivity
  have hF (r : ℝ) (hr : (2 : ℝ)^v/4 < r) : ‖F r‖ ≤
      (A*C*B₂*(sphereMeasure (n+2)).real univ*μ.real univ)*(D/(r*(τ/4)))^m := by
    have hr0 : 0 < r := lt_trans (by positivity) hr
    have hswap := angular_pair_spatial_swap μ r v₁ v₂ hv₁ hv₂ b₁ b₂ hb₁ hb₂
      hB₁ hB₂ hbound₁ hbound₂
    have heq : F r = ∫ x, ∫ z : Sphere (n+2) × Sphere (n+2),
        Complex.exp (Complex.I*(r : ℂ)*
          ((inner ℝ (z.1 : Space (n+2)) (v₁ x) : ℂ)+
           (inner ℝ (z.2 : Space (n+2)) (v₂ x) : ℂ))) * b₁ x z.1 * b₂ x z.2
        ∂(sphereMeasure (n+2)).prod (sphereMeasure (n+2)) ∂μ := by
      rw [show F r = _ from hswap]
      apply integral_congr_ae
      filter_upwards with x
      exact (angular_pair_factorization r (v₁ x) (v₂ x) (b₁ x) (b₂ x)).symm
    rw [heq]
    apply (angular_pair_outer_bound μ r v₁ v₂ b₁ b₂ (by positivity)
      (hfirst r hr0) hbound₂).trans_eq
    ring
  have hh := shell_nonstationary_integral_bound v Ψ hΨ hs hW hΨW F m
    (show 0 ≤ A*C*B₂*(sphereMeasure (n+2)).real univ*μ.real univ by positivity)
    (zero_le_one.trans hD) (show 0 < τ/4 by positivity) hF
  convert hh using 1
  congr 2
  congr 1
  field_simp
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.PerpendicularCrossTerm
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem perpendicular_endpoint_cross_term
    (hpublished : PublishedGnomonicSurface) (n m : ℕ) (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (w d₀ : Space (n+2)) (τ δ : ℝ),
      ‖w‖ = 1 → 0 < τ → 0 < δ → δ ≤ 1/2 → τ < ‖perpendicularPart w d₀‖ →
      ∀ (μ μ' ν ν' : Measure (Space (n+2)))
        [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] [IsFiniteMeasure ν'],
      ∀ (η θ : Sphere (n+2) → ℝ), Measurable η → Measurable θ →
      (∀ z, |η z| ≤ 1) → (∀ z, |θ z| ≤ 1) →
      (∀ z, η z ≠ 0 → ‖(z : Space (n+2))-w‖ ≤ δ) →
      ∀ (b b' c c' : Space (n+2) → Sphere (n+2) → ℂ),
      Measurable (Function.uncurry b) → Measurable (Function.uncurry b') →
      Measurable (Function.uncurry c) → Measurable (Function.uncurry c') →
      (∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ y : Space n,
        ContDiff ℝ ∞ (rotatedChartAmplitude e (fun z => (η z : ℂ)) y)) →
      (∀ x, ∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ y : Space n,
        ContDiff ℝ ∞ (rotatedChartAmplitude e (b x) y)) →
      (∀ x, ∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ y : Space n,
        ContDiff ℝ ∞ (rotatedChartAmplitude e (b' x) y)) →
      ∀ (H B D : ℝ), 0 ≤ H → 0 ≤ B → 1 ≤ D → δ⁻¹ ≤ D →
      (∀ x z, ‖b x z‖ ≤ B) → (∀ x z, ‖b' x z‖ ≤ B) →
      (∀ x z, ‖c x z‖ ≤ B) → (∀ x z, ‖c' x z‖ ≤ B) →
      (∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ k ≤ m,
        ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
        ‖iteratedDeriv k (rotatedChartAmplitude e (fun z => (η z : ℂ)) y) u‖ ≤ H*(δ⁻¹)^k) →
      (∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ k ≤ m,
        ∀ x, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
        ‖iteratedDeriv k (rotatedChartAmplitude e (b x) y) u‖ ≤ B*D^k) →
      (∀ e : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2), ∀ k ≤ m,
        ∀ x, ∀ y : Space n, ‖y‖ ≤ 1 → ∀ u ∈ Icc (-1 : ℝ) 1,
        ‖iteratedDeriv k (rotatedChartAmplitude e (b' x) y) u‖ ≤ B*D^k) →
      (∀ x : Space (n+2) × Space (n+2), (∃ z, capPairAmplitude η b b' x z ≠ 0) →
        ‖x.1-x.2‖ ≤ (τ/4)*D) →
      (∀ x : Space (n+2) × Space (n+2), (∃ z, capPairAmplitude η b b' x z ≠ 0) →
        ‖(x.1-x.2)-d₀‖+8*δ*‖d₀‖ ≤ τ/2) →
      ∀ (M M' P P' v : ℝ) (Ψ : ℝ → ℝ), Measurable Ψ →
      (∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4) → ∀ W : ℝ, 0 ≤ W → (∀ t, Ψ t ≤ W) →
      ‖endpointCapCrossTerm μ μ' ν ν' M M' P P' v Ψ b b' c c' η θ‖ ≤
        |(M⁻¹*M'⁻¹)*(P⁻¹*P'⁻¹)| *
          (A*(4^m*H*B*B)*(B*B)*(sphereMeasure (n+2)).real univ*
            ((μ.prod μ').prod (ν.prod ν')).real univ) *
          (16*D/((2 : ℝ)^v*τ))^m*(4*W) := by
  let X := (Space (n+2) × Space (n+2)) × (Space (n+2) × Space (n+2))
  obtain ⟨A,hA,hmain⟩ := discarded_cap_term_bound (X := X) hpublished n m hn
  refine ⟨A,hA,?_⟩
  intro w d₀ τ δ hw hτ hδ hsmall hbad
  obtain ⟨e,hew,he⟩ := hmain w d₀ τ δ hw hτ hδ.le hsmall hbad
  intro μ μ' ν ν' _ _ _ _ η θ hη hθ hηnorm hθnorm hcap
    b b' c c' hb hb' hc hc' hηsmooth hbsmooth hb'smooth
    H B D hH hB hD hscale hbB hb'B hcB hc'B hηder hbder hb'der hv herr
    M M' P P' v Ψ hΨ hs W hW hΨW
  let μ₄ := (μ.prod μ').prod (ν.prod ν')
  let a₁ : X → Sphere (n+2) → ℂ := fun x z => capPairAmplitude η b b' x.1 z
  let a₂ : X → Sphere (n+2) → ℂ := fun x z => capPairAmplitude θ c c' x.2 z
  have ha₁ : Measurable (Function.uncurry a₁) :=
    (capPairAmplitude_measurable η hη b b' hb hb').comp
      (measurable_fst.fst.prodMk measurable_snd)
  have ha₂ : Measurable (Function.uncurry a₂) :=
    (capPairAmplitude_measurable θ hθ c c' hc hc').comp
      (measurable_fst.snd.prodMk measurable_snd)
  have hcap₁ (x : X) (z : Sphere (n+2)) (hz : a₁ x z ≠ 0) :
      ‖(z : Space (n+2))-w‖ ≤ δ := capPairAmplitude_cap_support η b b' w δ hcap x.1 z hz
  have hb₁ (x : X) (z : Sphere (n+2)) : ‖a₁ x z‖ ≤ B*B := by
    simpa only [one_mul] using capPairAmplitude_norm_le η b b' zero_le_one hB hηnorm hbB hb'B x.1 z
  have hb₂ (x : X) (z : Sphere (n+2)) : ‖a₂ x z‖ ≤ B*B := by
    simpa only [one_mul] using capPairAmplitude_norm_le θ c c' zero_le_one hB hθnorm hcB hc'B x.2 z
  have hpairSmooth (x : X) (y : Space n) (_hy : ‖y‖ ≤ 1) :
      ContDiff ℝ ∞ (rotatedChartAmplitude e (a₁ x) y) :=
    capPairAmplitude_chart_smooth e η b b' x.1 y (hηsmooth e y)
      (hbsmooth x.1.1 e y) (hb'smooth x.1.2 e y)
  have hpairDer (k : ℕ) (hk : k ≤ m) (x : X) (y : Space n) (hy : ‖y‖ ≤ 1)
      (u : ℝ) (hu : u ∈ tsupport (rotatedChartAmplitude e (a₁ x) y)) :
      ‖iteratedDeriv k (rotatedChartAmplitude e (a₁ x) y) u‖ ≤ (4^m*H*B*B)*D^k := by
    apply capPairAmplitude_supported_derivatives e η b b' x.1 m hδ hsmall
      hH hB hB (zero_le_one.trans hD) hscale
      (fun z hz => by simpa only [hew] using hcap z hz)
      (hηsmooth e) (hbsmooth x.1.1 e) (hb'smooth x.1.2 e)
      (hηder e) (fun j hj => hbder e j hj x.1.1)
      (fun j hj => hb'der e j hj x.1.2) k hk y hy u hu
  have hh := he μ₄ (fun x => x.1.1-x.1.2) (fun x => x.2.1-x.2.2)
    (by fun_prop) (by fun_prop) a₁ a₂ ha₁ ha₂ hcap₁ hpairSmooth
    (B*B) (B*B) (4^m*H*B*B) D v Ψ (by positivity) (by positivity) (by positivity) hD
    hb₁ hb₂ (fun x hx => hv x.1 hx) (fun x hx => herr x.1 hx) hpairDer hΨ hs W hW hΨW
  rw [endpointCapCrossTerm_four_point,norm_smul,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.DyadicPerpendicular
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem dyadic_perpendicular_cross_term
    (hpublished : PublishedGnomonicSurface) (n m : ℕ) (hn : 1 ≤ n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (Q₁ Q₂ : DyadicCube (n+2)), 0 < Q₁.side →
      ∀ (μ ν : Measure (Space (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ (j : ℕ) (row col : List (Fin (n+2) → Bool) × List (Fin (n+2) → Bool)),
      row.1.length = j → col.1.length = j →
      ∀ (w : Sphere (n+2)) (τ δ H B D : ℝ), 0 < τ → 0 < δ → δ ≤ 1/2 →
      0 ≤ H → 0 ≤ B → 1 ≤ D → δ⁻¹ ≤ D →
      Real.sqrt (n+2 : ℕ)*Q₁.side ≤ (τ/4)*D →
      2*Real.sqrt (n+2 : ℕ)*(Q₁.side/(2 : ℝ)^j)+8*δ*(Real.sqrt (n+2 : ℕ)*Q₁.side) ≤ τ/2 →
      τ < ‖perpendicularPart (w : Space (n+2))
        ((Q₁.descendant row.1).center-(Q₁.descendant col.1).center)‖ →
      ∀ (η θ : Sphere (n+2) → ℝ), ChartCapControl m η (w : Space (n+2)) δ H →
      Measurable θ → (∀ z, |θ z| ≤ 1) →
      ∀ (b c : Space (n+2) → Sphere (n+2) → ℂ),
      ChartSymbolControl m b B D → Measurable (Function.uncurry c) → (∀ x z, ‖c x z‖ ≤ B) →
      ∀ (M₁ M₂ v : ℝ) (Ψ : ℝ → ℝ), 0 < M₁ → 0 < M₂ →
      Measurable Ψ → (∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4) →
      ∀ W : ℝ, 0 ≤ W → (∀ t, Ψ t ≤ W) →
      ‖endpointCapCrossTerm (μ.restrict (Q₁.descendant row.1).carrier)
        (μ.restrict (Q₁.descendant col.1).carrier) (ν.restrict (Q₂.descendant row.2).carrier)
        (ν.restrict (Q₂.descendant col.2).carrier) M₁ M₁ M₂ M₂ v Ψ b b c c η θ‖ ≤
      |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
        (A*(4^m*H*B*B)*(B*B)*(sphereMeasure (n+2)).real univ*
          (((μ.restrict (Q₁.descendant row.1).carrier).prod
            (μ.restrict (Q₁.descendant col.1).carrier)).prod
            ((ν.restrict (Q₂.descendant row.2).carrier).prod
              (ν.restrict (Q₂.descendant col.2).carrier))).real univ) *
        (16*D/((2 : ℝ)^v*τ))^m*(4*W) := by
  obtain ⟨A,hA,hmain⟩ := perpendicular_endpoint_cross_term hpublished n m hn
  refine ⟨A,hA,?_⟩
  intro Q₁ Q₂ hQ μ ν _ _ j row col hrow hcol w τ δ H B D hτ hδ hδsmall
    hH hB hD hδD hnorm herr hbad η θ hη hθ hθbound b c hb hc hcB
    M₁ M₂ v Ψ _hM₁ _hM₂ hΨ hΨsupp W hW hΨW
  have hbrow := hb.cell hB (zero_le_one.trans hD) (Q₁.descendant row.1)
  have hbcol := hb.cell hB (zero_le_one.trans hD) (Q₁.descendant col.1)
  have hcRow := cellSymbol_measurable (Q₂.descendant row.2) c hc
  have hcCol := cellSymbol_measurable (Q₂.descendant col.2) c hc
  rw [endpointCapCrossTerm_cellSymbols]
  apply hmain w ((Q₁.descendant row.1).center-(Q₁.descendant col.1).center)
    τ δ (sphere_norm w) hτ hδ hδsmall hbad
    _ _ _ _ η θ hη.measurable hθ hη.bound hθbound hη.support
    _ _ _ _ hbrow.measurable hbcol.measurable hcRow hcCol
    hη.smooth hbrow.smooth hbcol.smooth H B D hH hB hD hδD
    hbrow.bound hbcol.bound
    (cellSymbol_bound _ c hB hcB) (cellSymbol_bound _ c hB hcB)
    hη.derivative hbrow.derivative hbcol.derivative
  · intro x hx
    exact ((cellCapPair_displacement_bounds Q₁ hQ row.1 col.1 hrow hcol η b b
      x hδ.le hx).1).trans hnorm
  · intro x hx
    exact ((cellCapPair_displacement_bounds Q₁ hQ row.1 col.1 hrow hcol η b b
      x hδ.le hx).2).trans herr
  · exact hΨ
  · exact hΨsupp
  · exact hW
  · exact hΨW
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicFailedTests
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem four_restrictions_mass_le_one {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s₁ s₂ : Set X) (t₁ t₂ : Set Y) :
    (((μ.restrict s₁).prod (μ.restrict s₂)).prod
      ((ν.restrict t₁).prod (ν.restrict t₂))).real univ ≤ 1 := by
  have hle : ((μ.restrict s₁).prod (μ.restrict s₂)).prod
      ((ν.restrict t₁).prod (ν.restrict t₂)) ≤ (μ.prod μ).prod (ν.prod ν) :=
    Measure.prod_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have ht : (((μ.restrict s₁).prod (μ.restrict s₂)).prod
      ((ν.restrict t₁).prod (ν.restrict t₂))) univ ≤ 1 := by
    simpa using hle univ
  exact (ENNReal.toReal_mono (by simp) ht).trans_eq (by simp)
theorem dyadic_failed_tests_bound
    (hpublished : PublishedGnomonicSurface) (n m : ℕ) (hn : 1 ≤ n)
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧
      ∀ (Q₁ Q₂ : DyadicCube (n+2)), 0 < Q₁.side → Q₂.side = Q₁.side →
      ∀ (μ ν : Measure (Space (n+2))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ (j : ℕ) (row col : List (Fin (n+2) → Bool) × List (Fin (n+2) → Bool)),
      row.1.length = j → col.1.length = j → row.2.length = j → col.2.length = j →
      ∀ R : ℝ, 1 ≤ R → ∀ (v τ δ H B D : ℝ), 0 < τ → 0 < δ → δ ≤ 1/2 →
      0 ≤ H → 0 ≤ B → 1 ≤ D → δ⁻¹ ≤ D →
      Real.sqrt (n+2 : ℕ)*Q₁.side ≤ (τ/4)*D →
      2*Real.sqrt (n+2 : ℕ)*(Q₁.side/(2 : ℝ)^j)+8*δ*(Real.sqrt (n+2 : ℕ)*Q₁.side) ≤ τ/4 →
      4*Real.pi*R^α ≤ (2 : ℝ)^v*τ →
      ∀ (M₁ M₂ : ℝ), 0 < M₁ → 0 < M₂ →
      ∀ (w₁ w₂ : Sphere (n+2)) (η θ : Sphere (n+2) → ℝ),
      ChartCapControl m η (w₁ : Space (n+2)) δ H →
      ChartCapControl m θ (w₂ : Space (n+2)) δ H →
      ∀ (b c : Space (n+2) → Sphere (n+2) → ℂ),
      ChartSymbolControl m b B D → ChartSymbolControl m c B D →
      ¬retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ row col →
      ‖endpointCapCrossTerm (μ.restrict (Q₁.descendant row.1).carrier)
        (μ.restrict (Q₁.descendant col.1).carrier) (ν.restrict (Q₂.descendant row.2).carrier)
        (ν.restrict (Q₂.descendant col.2).carrier) M₁ M₁ M₂ M₂ v Ψ b b c c η θ‖ ≤
      |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
        (A*(4^m*H*B*B)*(B*B)*(sphereMeasure (n+2)).real univ) *
          (16*D/((2 : ℝ)^v*τ))^m*(4*W) +
      |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
        ((B*B)*(B*B)*C*((sphereMeasure (n+2)).real univ)^2*R^(-T)) := by
  obtain ⟨A,hA,hperp⟩ := dyadic_perpendicular_cross_term hpublished n m hn
  have hz : ∀ t, 4 < t → Ψ t = 0 := by
    intro t ht
    by_contra hne
    exact (not_lt_of_ge (hsupp t hne).2.le) ht
  obtain ⟨C,hC,hlong⟩ := dyadic_longitudinal_cross_term φ Ψ hφ hΨ hpos hzero hW hΨW hz hα T
  refine ⟨A,C,hA,hC,?_⟩
  intro Q₁ Q₂ hQ hside μ ν _ _ j row col hr₁ hc₁ hr₂ hc₂ R hR v τ δ H B D
    hτ hδ hδsmall hH hB hD hδD hnorm herr hfreq M₁ M₂ hM₁ hM₂ w₁ w₂ η θ hη hθ b c hb hc hbad
  let EP := |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
    (A*(4^m*H*B*B)*(B*B)*(sphereMeasure (n+2)).real univ) *
      (16*D/((2 : ℝ)^v*τ))^m*(4*W)
  let EL := |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
    ((B*B)*(B*B)*C*((sphereMeasure (n+2)).real univ)^2*R^(-T))
  have hEP : 0 ≤ EP := by dsimp [EP]; positivity
  have hEL : 0 ≤ EL := by dsimp [EL]; positivity
  have herr' : 2*Real.sqrt (n+2 : ℕ)*(Q₁.side/(2 : ℝ)^j)+
      8*δ*(Real.sqrt (n+2 : ℕ)*Q₁.side) ≤ τ/2 := by linarith
  have hbad' : ¬retainedDyadicEdge Q₁ Q₂ w₁ w₂ τ col row :=
    fun he => hbad ((retainedDyadicEdge_symm Q₁ Q₂ w₁ w₂ τ row col).mpr he)
  by_cases hfirst : ‖perpendicularPart (w₁ : Space (n+2))
      ((Q₁.descendant row.1).center-(Q₁.descendant col.1).center)‖ ≤ τ
  · by_cases hsecond : ‖perpendicularPart (w₂ : Space (n+2))
        ((Q₂.descendant row.2).center-(Q₂.descendant col.2).center)‖ ≤ τ
    · have hthird : τ < |inner ℝ (w₁ : Space (n+2))
          ((Q₁.descendant row.1).center-(Q₁.descendant col.1).center)+
          inner ℝ (w₂ : Space (n+2))
          ((Q₂.descendant row.2).center-(Q₂.descendant col.2).center)| := by
        apply lt_of_not_ge
        intro hle
        exact hbad' ⟨hfirst,hsecond,hle⟩
      have he := hlong Q₁ Q₂ hQ (hside.symm ▸ hQ) μ ν j row col hr₁ hc₁ hr₂ hc₂
        R hR v τ δ hδ.le hfreq (by rw [hside]; linarith) w₁ w₂ hthird
        η θ hη.measurable hθ.measurable hη.bound hθ.bound hη.support hθ.support
        b c hb.measurable hc.measurable B hB hb.bound hc.bound M₁ M₂
      have hmass := four_restrictions_mass_le_one μ ν
        (Q₁.descendant row.1).carrier (Q₁.descendant col.1).carrier
        (Q₂.descendant row.2).carrier (Q₂.descendant col.2).carrier
      apply he.trans
      calc
        _ = EL * (((μ.restrict (Q₁.descendant row.1).carrier).prod
          (μ.restrict (Q₁.descendant col.1).carrier)).prod
          ((ν.restrict (Q₂.descendant row.2).carrier).prod
          (ν.restrict (Q₂.descendant col.2).carrier))).real univ := by dsimp [EL]; ring
        _ ≤ EL := mul_le_of_le_one_right hEL hmass
        _ ≤ EP+EL := le_add_of_nonneg_left hEP
    · have he := hperp Q₂ Q₁ (hside.symm ▸ hQ) ν μ j (row.2,row.1) (col.2,col.1)
        hr₂ hc₂ w₂ τ δ H B D hτ hδ hδsmall hH hB hD hδD
        (by simpa only [hside] using hnorm) (by simpa only [hside] using herr')
        (lt_of_not_ge hsecond) θ η hθ hη.measurable hη.bound c b hc hb.measurable hb.bound
        M₂ M₁ v Ψ hM₂ hM₁ hΨ hsupp W hW hΨW
      have hmass := four_restrictions_mass_le_one ν μ
        (Q₂.descendant row.2).carrier (Q₂.descendant col.2).carrier
        (Q₁.descendant row.1).carrier (Q₁.descendant col.1).carrier
      rw [endpointCapCrossTerm_swap]
      apply he.trans
      calc
        _ = EP * (((ν.restrict (Q₂.descendant row.2).carrier).prod
          (ν.restrict (Q₂.descendant col.2).carrier)).prod
          ((μ.restrict (Q₁.descendant row.1).carrier).prod
          (μ.restrict (Q₁.descendant col.1).carrier))).real univ := by
            dsimp [EP]
            rw [mul_comm (M₂⁻¹*M₂⁻¹) (M₁⁻¹*M₁⁻¹)]
            ring
        _ ≤ EP := mul_le_of_le_one_right hEP hmass
        _ ≤ EP+EL := le_add_of_nonneg_right hEL
  · have he := hperp Q₁ Q₂ hQ μ ν j row col hr₁ hc₁ w₁ τ δ H B D
      hτ hδ hδsmall hH hB hD hδD hnorm herr' (lt_of_not_ge hfirst) η θ
      hη hθ.measurable hθ.bound b c hb hc.measurable hc.bound M₁ M₂ v Ψ hM₁ hM₂ hΨ hsupp W hW hΨW
    have hmass := four_restrictions_mass_le_one μ ν
      (Q₁.descendant row.1).carrier (Q₁.descendant col.1).carrier
      (Q₂.descendant row.2).carrier (Q₂.descendant col.2).carrier
    apply he.trans
    calc
      _ = EP * (((μ.restrict (Q₁.descendant row.1).carrier).prod
        (μ.restrict (Q₁.descendant col.1).carrier)).prod
        ((ν.restrict (Q₂.descendant row.2).carrier).prod
        (ν.restrict (Q₂.descendant col.2).carrier))).real univ := by dsimp [EP]; ring
      _ ≤ EP := mul_le_of_le_one_right hEP hmass
      _ ≤ EP+EL := le_add_of_nonneg_right hEL
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.LocalizationSum
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped Classical
theorem integrated_discarded_sum_bound {X ι κ : Type*} [MeasurableSpace X]
    (μ : Measure X) (S : Finset ι) (K : Finset κ) (G : κ → ι → ι → Prop)
    (T : κ → ι → ι → X → ℂ)
    (hT : ∀ k ∈ K, ∀ i ∈ S, ∀ j ∈ S, Integrable (T k i j) μ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ k ∈ K, ∀ i ∈ S, ∀ j ∈ S, ¬G k i j → ‖∫ x, T k i j x ∂μ‖ ≤ ε) :
    ‖(∫ x, ∑ k ∈ K, ∑ i ∈ S, ∑ j ∈ S, T k i j x ∂μ) -
      (∫ x, ∑ k ∈ K, ∑ i ∈ S, ∑ j ∈ S,
        if G k i j then T k i j x else 0 ∂μ)‖ ≤ (K.card : ℝ)*S.card*S.card*ε := by
  classical
  have hfull : (∫ x, ∑ k ∈ K, ∑ i ∈ S, ∑ j ∈ S, T k i j x ∂μ) =
      ∑ k ∈ K, ∑ i ∈ S, ∑ j ∈ S, ∫ x, T k i j x ∂μ := by
    rw [integral_finsetSum _ (fun k hk =>
      integrable_finsetSum _ (fun i hi => integrable_finsetSum _ (hT k hk i hi)))]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (hT k hk i hi))]
    apply Finset.sum_congr rfl
    intro i hi
    exact integral_finsetSum _ (hT k hk i hi)
  have hpart (k : κ) (hk : k ∈ K) (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      Integrable (fun x => if G k i j then T k i j x else 0) μ := by
    by_cases h : G k i j
    · simpa only [if_pos h] using hT k hk i hi j hj
    · simp only [if_neg h]
      exact integrable_zero _ _ _
  have hkept : (∫ x, ∑ k ∈ K, ∑ i ∈ S, ∑ j ∈ S,
        if G k i j then T k i j x else 0 ∂μ) =
      ∑ k ∈ K, ∑ i ∈ S, ∑ j ∈ S, if G k i j then (∫ x, T k i j x ∂μ) else 0 := by
    rw [integral_finsetSum _ (fun k hk =>
      integrable_finsetSum _ (fun i hi => integrable_finsetSum _ (hpart k hk i hi)))]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (hpart k hk i hi))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum _ (hpart k hk i hi)]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  rw [hfull,hkept,← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ k ∈ K, ∑ i ∈ S, ∑ j ∈ S, ε := by
      apply Finset.sum_le_sum
      intro k hk
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      by_cases h : G k i j
      · simpa only [if_pos h,sub_self,norm_zero] using hε
      · simpa only [if_neg h,sub_zero] using herr k hk i hi j hj h
    _ = _ := by simp [mul_assoc]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DyadicLocalization
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
open scoped Classical
theorem dyadic_localization_error
    (hpublished : PublishedGnomonicSurface) (n m : ℕ) (hn : 1 ≤ n)
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧
      ∀ (Q₁ Q₂ : DyadicCube (n+2)), 0 < Q₁.side → Q₂.side = Q₁.side →
      ∀ (μ ν : Measure (Space (n+2))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ (j : ℕ) (R : ℝ), 1 ≤ R → ∀ (v τ δ H B D : ℝ), 0 < τ → 0 < δ → δ ≤ 1/2 →
      0 ≤ H → 0 ≤ B → 1 ≤ D → δ⁻¹ ≤ D →
      Real.sqrt (n+2 : ℕ)*Q₁.side ≤ (τ/4)*D →
      2*Real.sqrt (n+2 : ℕ)*(Q₁.side/(2 : ℝ)^j)+8*δ*(Real.sqrt (n+2 : ℕ)*Q₁.side) ≤ τ/4 →
      4*Real.pi*R^α ≤ (2 : ℝ)^v*τ →
      ∀ (M₁ M₂ : ℝ), 0 < M₁ → 0 < M₂ →
      ∀ {κ : Type*} (K : Finset κ) (w : κ → Sphere (n+2)) (η : κ → Sphere (n+2) → ℝ),
      (∀ k ∈ K, ChartCapControl m (η k) (w k : Space (n+2)) δ H) →
      (∀ k ∈ K, ∀ z, 0 ≤ η k z) →
      ∀ (b c : Space (n+2) → Sphere (n+2) → ℂ),
      ChartSymbolControl m b B D → ChartSymbolControl m c B D →
      ∀ [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)],
      let S := Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j
      let G := fun k : κ × κ => eligibleDyadicEdge Q₁ Q₂
        (Q₁.eligiblePaths μ j (η k.1) b) (Q₂.eligiblePaths ν j (η k.2) c)
        (w k.1) (w k.2) τ
      let F := fun k : κ × κ => dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c (η k.1) (η k.2)
      ‖(∫ z, ∑ k ∈ K ×ˢ K, ∑ row ∈ S, ∑ col ∈ S, F k row col z ∂angularProductMeasure (n+2) v Ψ) -
        (∫ z, ∑ k ∈ K ×ˢ K, ∑ row ∈ S, ∑ col ∈ S,
          if G k row col then F k row col z else 0 ∂angularProductMeasure (n+2) v Ψ)‖ ≤
        (K.card : ℝ)^2*(S.card : ℝ)^2 *
        (|(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
          (A*(4^m*H*B*B)*(B*B)*(sphereMeasure (n+2)).real univ) *
            (16*D/((2 : ℝ)^v*τ))^m*(4*W) +
        |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
          ((B*B)*(B*B)*C*((sphereMeasure (n+2)).real univ)^2*R^(-T))) := by
  obtain ⟨A,C,hA,hC,hfailed⟩ := dyadic_failed_tests_bound hpublished n m hn φ Ψ
    hφ hΨ hpos hzero hW hΨW hsupp hα T
  refine ⟨A,C,hA,hC,?_⟩
  intro Q₁ Q₂ hQ hside μ ν _ _ j R hR v τ δ H B D hτ hδ hδsmall
    hH hB hD hδD hnorm herr hfreq M₁ M₂ hM₁ hM₂ κ K w η hcap hη b c hb hc _
  dsimp only
  let S := Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j
  let G := fun k : κ × κ => eligibleDyadicEdge Q₁ Q₂
    (Q₁.eligiblePaths μ j (η k.1) b) (Q₂.eligiblePaths ν j (η k.2) c)
    (w k.1) (w k.2) τ
  let F := fun k : κ × κ => dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ b c (η k.1) (η k.2)
  let ε := |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
    (A*(4^m*H*B*B)*(B*B)*(sphereMeasure (n+2)).real univ) *
      (16*D/((2 : ℝ)^v*τ))^m*(4*W) +
    |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
      ((B*B)*(B*B)*C*((sphereMeasure (n+2)).real univ)^2*R^(-T))
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hi (k : κ × κ) (hk : k ∈ K ×ˢ K) (row : _) (_hr : row ∈ S)
      (col : _) (_hc : col ∈ S) : Integrable (F k row col) (angularProductMeasure (n+2) v Ψ) := by
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_product.mp hk
    exact dyadicCapIntegrand_integrable Q₁ Q₂ μ ν M₁ M₂ v Ψ hM₁ hM₂ b c
      hb.measurable hc.measurable (η k.1) (η k.2) (hcap k.1 hk₁).measurable
      (hcap k.2 hk₂).measurable (hcap k.1 hk₁).bound (hcap k.2 hk₂).bound
      hB hb.bound hc.bound row col
  have he (k : κ × κ) (hk : k ∈ K ×ˢ K) (row : _) (hr : row ∈ S)
      (col : _) (hcol : col ∈ S) (hbad : ¬G k row col) :
      ‖∫ z, F k row col z ∂angularProductMeasure (n+2) v Ψ‖ ≤ ε := by
    obtain ⟨hk₁,hk₂⟩ := Finset.mem_product.mp hk
    have hη₁ := hcap k.1 hk₁
    have hη₂ := hcap k.2 hk₂
    have hηB₁ : ∀ z, η k.1 z ≤ 1 := fun z => (le_abs_self _).trans (hη₁.bound z)
    have hηB₂ : ∀ z, η k.2 z ≤ 1 := fun z => (le_abs_self _).trans (hη₂.bound z)
    by_cases hrow : row ∈ Q₁.eligiblePaths μ j (η k.1) b ×ˢ Q₂.eligiblePaths ν j (η k.2) c
    · by_cases hcol' : col ∈ Q₁.eligiblePaths μ j (η k.1) b ×ˢ Q₂.eligiblePaths ν j (η k.2) c
      · have hg : ¬retainedDyadicEdge Q₁ Q₂ (w k.1) (w k.2) τ row col :=
          fun h => hbad ⟨hrow,hcol',h⟩
        have hlen₁ (p : _) (hp : p ∈ Q₁.occupiedPaths μ j) : p.length = j :=
          (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp).1
        have hlen₂ (p : _) (hp : p ∈ Q₂.occupiedPaths ν j) : p.length = j :=
          (mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hp).1
        dsimp only [F]
        rw [integral_dyadicCapIntegrand Q₁ Q₂ μ ν M₁ M₂ v Ψ hM₁ hM₂ b c
          hb.measurable hc.measurable (η k.1) (η k.2) hη₁.measurable hη₂.measurable
          hη₁.bound hη₂.bound hB hb.bound hc.bound]
        exact hfailed Q₁ Q₂ hQ hside μ ν j row col
          (hlen₁ _ (Finset.mem_product.mp hr).1) (hlen₁ _ (Finset.mem_product.mp hcol).1)
          (hlen₂ _ (Finset.mem_product.mp hr).2) (hlen₂ _ (Finset.mem_product.mp hcol).2)
          R hR v τ δ H B D hτ hδ hδsmall hH hB hD hδD hnorm herr hfreq
          M₁ M₂ hM₁ hM₂ (w k.1) (w k.2) (η k.1) (η k.2) hη₁ hη₂ b c hb hc hg
      · have hz := dyadicCapIntegrand_col_ineligible Q₁ Q₂ μ ν j M₁ M₂ v Ψ b c
          hb.measurable hc.measurable (η k.1) (η k.2) hη₁.measurable hη₂.measurable
          (hη k.1 hk₁) (hη k.2 hk₂) hηB₁ hηB₂ hB hb.bound hc.bound row col hcol hcol'
        rw [integral_congr_ae hz]
        simpa only [Pi.zero_apply,integral_zero,norm_zero] using hε
    · have hz := dyadicCapIntegrand_row_ineligible Q₁ Q₂ μ ν j M₁ M₂ v Ψ b c
        hb.measurable hc.measurable (η k.1) (η k.2) hη₁.measurable hη₂.measurable
        (hη k.1 hk₁) (hη k.2 hk₂) hηB₁ hηB₂ hB hb.bound hc.bound row col hr hrow
      rw [integral_congr_ae hz]
      simpa only [Pi.zero_apply,integral_zero,norm_zero] using hε
  have hmain := integrated_discarded_sum_bound (angularProductMeasure (n+2) v Ψ)
    S (K ×ˢ K) G F hi hε he
  dsimp only [S,ε] at hmain
  convert hmain using 1
  simp only [Finset.card_product,Nat.cast_mul]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphEnergyEstimate
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
public noncomputable def capGraphError (d m : ℕ) (A C W R T M₁ M₂ H B D v τ : ℝ) (K S : ℕ) : ℝ :=
  (K : ℝ)^2*(S : ℝ)^2 *
    (|(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
      (A*(4^m*H*B*B)*(B*B)*(sphereMeasure d).real univ) *
        (16*D/((2 : ℝ)^v*τ))^m*(4*W) +
    |(M₁⁻¹*M₁⁻¹)*(M₂⁻¹*M₂⁻¹)| *
      ((B*B)*(B*B)*C*((sphereMeasure d).real univ)^2*R^(-T)))
theorem dyadic_graph_energy_step
    (hpublished : PublishedGnomonicSurface) (n m : ℕ) (hn : 1 ≤ n)
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧
      ∀ (Q₁ Q₂ : DyadicCube (n+2)), 0 < Q₁.side → Q₂.side = Q₁.side →
      ∀ (μ ν : Measure (Space (n+2))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ (j : ℕ) (R : ℝ), 1 ≤ R → ∀ (v τ δ H B D : ℝ), 0 < τ → 0 < δ → δ ≤ 1/2 →
      0 ≤ H → 0 ≤ B → 1 ≤ D → δ⁻¹ ≤ D →
      Real.sqrt (n+2 : ℕ)*Q₁.side ≤ (τ/4)*D →
      2*Real.sqrt (n+2 : ℕ)*(Q₁.side/(2 : ℝ)^j)+8*δ*(Real.sqrt (n+2 : ℕ)*Q₁.side) ≤ τ/4 →
      4*Real.pi*R^α ≤ (2 : ℝ)^v*τ →
      ∀ (Ma₁ Ma₂ Mp₁ Mp₂ a p : ℝ), 0 < Ma₁ → 0 < Ma₂ → 0 < Mp₁ → 0 < Mp₂ →
      ∀ {κ : Type*} (K : Finset κ) (w : κ → Sphere (n+2)) (η : κ → Sphere (n+2) → ℝ),
      (∀ k ∈ K, ChartCapControl m (η k) (w k : Space (n+2)) δ H) →
      (∀ k ∈ K, ∀ z, 0 ≤ η k z) → (∀ z, ∑ k ∈ K, η k z = 1) →
      ∀ (b c : Space (n+2) → Sphere (n+2) → ℂ),
      ChartSymbolControl m b B D → ChartSymbolControl m c B D →
      ∀ (g₁ g₂ L C₁ C₂ : ℕ), g₁ ≤ j → g₂ ≤ j →
      4*τ*((2 : ℝ)^j/Q₁.side) ≤ L →
      ∀ W₁ W₂ : ℝ,
      2*τ+2*δ*(Real.sqrt (n+2 : ℕ)*(Q₁.side/(2 : ℝ)^g₁)) ≤ W₁ →
      2*τ+2*δ*(Real.sqrt (n+2 : ℕ)*(Q₂.side/(2 : ℝ)^g₂)) ≤ W₂ →
      (∀ q ∈ Q₁.occupiedPaths μ j, ∀ᵐ x ∂μ.restrict (Q₁.descendant q).carrier,
        ∀ z : Sphere (n+2), b x z ≠ 0 →
          DyadicParallelTest Q₁ (Q₁.occupiedPaths μ j) g₁ q (z : Space (n+2)) W₁ C₁) →
      (∀ q ∈ Q₂.occupiedPaths ν j, ∀ᵐ x ∂ν.restrict (Q₂.descendant q).carrier,
        ∀ z : Sphere (n+2), c x z ≠ 0 →
          DyadicParallelTest Q₂ (Q₂.occupiedPaths ν j) g₂ q (z : Space (n+2)) W₂ C₂) →
      ∀ [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)],
      independentAngularEnergy a v Ψ
        (fun z => endpointTransform (μ.restrict Q₁.carrier) Ma₁ b z.1 z.2)
        (fun z => endpointTransform (ν.restrict Q₂.carrier) Ma₂ c z.1 z.2) ≤
      ((Mp₁/Ma₁)*(Mp₂/Ma₂))^2 *
        ((2 : ℝ)^(((n+2 : ℕ) : ℝ)*(p-a)) *
          ((2*L+1)^(n+2) * min (C₁*2^((n+2)*g₁)) (C₂*2^((n+2)*g₂)) : ℕ) *
          ∑ row ∈ Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j,
            independentAngularEnergy p v Ψ
              (fun z => endpointTransform (μ.restrict (Q₁.descendant row.1).carrier) Mp₁ b z.1 z.2)
              (fun z => endpointTransform (ν.restrict (Q₂.descendant row.2).carrier) Mp₂ c z.1 z.2)) +
        (2 : ℝ)^(((n+2 : ℕ) : ℝ)*(v-a))*((Mp₁/Ma₁)*(Mp₂/Ma₂))^2 *
          capGraphError (n+2) m A C W R T Mp₁ Mp₂ H B D v τ K.card
            (Q₁.occupiedPaths μ j ×ˢ Q₂.occupiedPaths ν j).card := by
  obtain ⟨A,C,hA,hC,hloc⟩ := dyadic_localization_error hpublished n m hn φ Ψ
    hφ hΨ hpos hzero hW hΨW hsupp hα T
  refine ⟨A,C,hA,hC,?_⟩
  intro Q₁ Q₂ hQ hside μ ν _ _ j R hR v τ δ H B D hτ hδ hδsmall
    hH hB hD hδD hnorm herr hfreq Ma₁ Ma₂ Mp₁ Mp₂ a p hMa₁ hMa₂ hMp₁ hMp₂
    κ K w η hcap hη hpart b c hb hc g₁ g₂ L C₁ C₂ hg₁ hg₂ hL W₁ W₂ hw₁ hw₂ hs₁ hs₂ _
  apply independentAngularEnergy_of_localization Q₁ Q₂ hQ hside μ ν Ma₁ Ma₂ Mp₁ Mp₂
    hMa₁ hMa₂ hMp₁ hMp₂ b c hb.measurable hc.measurable hB hb.bound hc.bound K η w
    hη hpart hδ.le (fun k hk z hz => (hcap k hk).support z (ne_of_gt hz))
    hg₁ hg₂ hL hw₁ hw₂ hs₁ hs₂ a p v Ψ
  exact hloc Q₁ Q₂ hQ hside μ ν j R hR v τ δ H B D hτ hδ hδsmall
    hH hB hD hδD hnorm herr hfreq Mp₁ Mp₂ hMp₁ hMp₂ K w η hcap hη b c hb hc
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.DescriptorGraph
section
namespace OAI
namespace Falconer
open Set MeasureTheory Metric
open scoped ENNReal
open scoped Classical
variable {d : ℕ}
theorem parallelGoodSet_local_test (Q : DyadicCube d) (hQ : Q.side = 1)
    (ρ : Measure (Space d)) {a g p : ℕ} (hag : a ≤ g) (hgp : g ≤ p)
    (X P : List (Fin d → Bool)) (hX : X.length = a)
    (w : Sphere d) (W T : ℝ) (hT : 0 ≤ T)
    (hw : w ∈ Regularization.parallelGoodSet Q ρ g p (X++P) W T) :
    DyadicParallelTest (Q.descendant X) ((Q.descendant X).occupiedPaths ρ (p-a))
      (g-a) P w W ⌈T⌉₊ := by
  have hscale : (Q.descendant X).side/(2:ℝ)^(g-a) = 1/(2:ℝ)^g := by
    rw [Q.descendant_side,hX,hQ,div_div,← pow_add,Nat.add_sub_of_le hag]
  let S := ((Q.descendant X).occupiedPaths ρ (p-a)).filter fun z =>
    z.take (g-a) = P.take (g-a) ∧
    ‖((Q.descendant X).descendant z).center-((Q.descendant X).descendant P).center‖ ≤
      Real.sqrt d*((Q.descendant X).side/(2:ℝ)^(g-a)) ∧
    ‖perpendicularPart (w:Space d)
      (((Q.descendant X).descendant z).center-((Q.descendant X).descendant P).center)‖ ≤ W
  have hinj : Function.Injective (fun z : List (Fin d → Bool) => X++z) := by
    intro u v huv
    exact List.append_cancel_left huv
  have hsub : S.image (fun z => X++z) ⊆
      (Regularization.parallelTestCells Q ρ g p (X++P)).filter (fun z =>
        ‖perpendicularPart (w:Space d) ((Q.descendant z).center-(Q.descendant (X++P)).center)‖ ≤ W) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hu,_,hdist,hperp⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu,hocc⟩ := Finset.mem_filter.mp hu
    have hulen := (mem_cubePaths _ _ _).mp hu
    apply Finset.mem_filter.mpr
    constructor
    · simp only [Regularization.parallelTestCells,Regularization.occupiedCenterCells,
        Finset.mem_filter]
      refine ⟨?_,?_,?_⟩
      · apply (mem_cubePaths _ _ _).mpr
        simp only [List.length_append,hX,hulen]
        omega
      · simpa only [Q.descendant_append] using hocc
      · rw [mem_ball,dist_eq_norm,Q.descendant_append,Q.descendant_append]
        apply hdist.trans_lt
        rw [hscale]
        have hs := sqrt_dimension_le d
        have hr : Real.sqrt d < 10*((d:ℝ)+1) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
        simpa only [div_eq_mul_inv,one_mul] using
          mul_lt_mul_of_pos_right hr (by positivity : 0 < 1/(2:ℝ)^g)
    · simpa only [Q.descendant_append] using hperp
  have hcard : S.card ≤ Regularization.parallelTestCount Q ρ g p (X++P) W w := by
    calc
      S.card = (S.image (fun z => X++z)).card :=
        (Finset.card_image_of_injective S hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hcount : (Regularization.parallelTestCount Q ρ g p (X++P) W w : ℝ) ≤ T := by
    unfold Regularization.parallelGoodSet at hw
    split_ifs at hw with hocc
    · simpa only [ENNReal.toReal_natCast,ENNReal.toReal_ofReal hT] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
    · exact False.elim hw
  exact hcard.trans ((Nat.cast_le (α := ℝ)).mp (hcount.trans (Nat.le_ceil T)))
theorem descriptorEndpointGood_graph_test (Q : DyadicCube d) (hQ : Q.side = 1)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    {a g p : ℕ} (hag : a ≤ g) (hgp : g ≤ p)
    (X P : List (Fin d → Bool)) (hX : X.length = a) (hP : P.length = p-a)
    {x : Space d} (hx : x ∈ ((Q.descendant X).descendant P).carrier)
    (w : Sphere d)
    (hw : (x,w) ∈ descriptorEndpointGood Q ρ m N σ J i (.parallel g p)) :
    DyadicParallelTest (Q.descendant X) ((Q.descendant X).occupiedPaths ρ (p-a))
      (g-a) P w (angularTestWidth N σ J i p)
      ⌈((2:ℝ)^N)^(PlanarFalconer.height
        (fun n : ℕ => m n-((d:ℝ)/2)*(n:ℝ)/N) g p+1000*((d:ℝ)+1)*σ)⌉₊ := by
  apply parallelGoodSet_local_test Q hQ ρ hag hgp X P hX w _ _ (by positivity)
  apply (descriptorEndpointGood_on_cell Q ρ m N σ J i (.parallel g p) (X++P) ?_
    (by simpa only [Q.descendant_append] using hx) w).mp hw
  simp only [PlanarFalconer.descriptorAnchor,List.length_append,hX,hP]
  omega
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.GraphTestScales
section
namespace OAI
namespace Falconer
theorem uniform_graph_parallel_width (d : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a g p i : ℕ, a ≤ g → i ≤ J →
      ∀ δ : ℝ, 0 ≤ δ →
      δ ≤ ((2:ℝ)^a/(2:ℝ)^p)*((2:ℝ)^N)^(10*σ) →
      2*((1/(2:ℝ)^p)*((2:ℝ)^N)^(30*σ)) +
        2*δ*(Real.sqrt d*(1/(2:ℝ)^g)) ≤ angularTestWidth N σ J i p := by
  obtain ⟨N₀,h₀⟩ := Regularization.fixed_constant_absorbed
    (by positivity : 0 < 470*σ) (2+2*Real.sqrt d)
  refine ⟨N₀,?_⟩
  intro N hN a g p i hag hi δ _hδ hδbound
  let R := (2:ℝ)^N
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hscale : δ*(1/(2:ℝ)^g) ≤ (1/(2:ℝ)^p)*R^(10*σ) := by
    calc
      _ ≤ (((2:ℝ)^a/(2:ℝ)^p)*R^(10*σ))*(1/(2:ℝ)^g) :=
        mul_le_mul_of_nonneg_right hδbound (by positivity)
      _ ≤ (((2:ℝ)^a/(2:ℝ)^p)*R^(10*σ))*(1/(2:ℝ)^a) :=
        mul_le_mul_of_nonneg_left (dyadic_side_mono hag) (by positivity)
      _ = _ := by field_simp
  have hpowers : R^(10*σ) ≤ R^(30*σ) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hcoefficient : (2+2*Real.sqrt d)*R^(30*σ) ≤ R^(500*σ) := by
    calc
      _ ≤ R^(470*σ)*R^(30*σ) :=
        mul_le_mul_of_nonneg_right (h₀ N hN) (by positivity)
      _ = _ := by rw [← Real.rpow_add hRpos]; congr 1; ring
  calc
    _ = 2*((1/(2:ℝ)^p)*R^(30*σ)) +
        (2*Real.sqrt d)*(δ*(1/(2:ℝ)^g)) := by ring
    _ ≤ 2*((1/(2:ℝ)^p)*R^(30*σ)) +
        (2*Real.sqrt d)*((1/(2:ℝ)^p)*R^(10*σ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hscale
        (by positivity : 0 ≤ 2*Real.sqrt d))
    _ ≤ 2*((1/(2:ℝ)^p)*R^(30*σ)) +
        (2*Real.sqrt d)*((1/(2:ℝ)^p)*R^(30*σ)) := by gcongr
    _ = ((2+2*Real.sqrt d)*R^(30*σ))/(2:ℝ)^p := by ring
    _ ≤ R^(500*σ)/(2:ℝ)^p :=
      div_le_div_of_nonneg_right hcoefficient (by positivity)
    _ ≤ _ := angularTestWidth_lower N σ hJ hi p
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ProfileGraphDegree
section
namespace OAI
namespace Falconer
theorem height_mono_start (A : ℕ → ℝ) {a g p : ℕ} (hag : a ≤ g) (hgp : g ≤ p) :
    PlanarFalconer.height A g p ≤ PlanarFalconer.height A a p := by
  obtain ⟨j,hgj,hjp,hj⟩ := PlanarFalconer.intervalMin_attained A hgp
  have hmin := PlanarFalconer.intervalMin_le A (hag.trans hgj) hjp
  unfold PlanarFalconer.height
  rw [hj]
  linarith
theorem profile_graph_degree (d : ℕ) (A : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {σ : ℝ} (hσ : 0 ≤ σ) {a g p : ℕ} (hag : a ≤ g) (hgp : g ≤ p)
    (hgap : (g:ℝ)-(a:ℝ) ≤ 2*σ*N) :
    (((2*⌈4*((2:ℝ)^N)^(30*σ)⌉₊+1)^d *
      (⌈((2:ℝ)^N)^(PlanarFalconer.height A g p+1000*((d:ℝ)+1)*σ)⌉₊ *
        2^(d*(g-a))) : ℕ) : ℝ) ≤
      2*11^d*((2:ℝ)^N)^(PlanarFalconer.height A a p+
        (1000*((d:ℝ)+1)+32*d)*σ) := by
  let R := (2:ℝ)^N
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hX : 1 ≤ R^(30*σ) := Real.one_le_rpow hR (by positivity)
  have hL : ((2*⌈4*R^(30*σ)⌉₊+1:ℕ):ℝ) ≤ 11*R^(30*σ) := by
    have hh := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*R^(30*σ))).le
    push_cast
    linarith
  have hH := height_mono_start A hag hgp
  have hT : 1 ≤ R^(PlanarFalconer.height A g p+1000*((d:ℝ)+1)*σ) :=
    Real.one_le_rpow hR (add_nonneg (PlanarFalconer.height_nonneg A hgp) (by positivity))
  have hC : (⌈R^(PlanarFalconer.height A g p+1000*((d:ℝ)+1)*σ)⌉₊:ℝ) ≤
      2*R^(PlanarFalconer.height A a p+1000*((d:ℝ)+1)*σ) := by
    calc
      _ ≤ 2*R^(PlanarFalconer.height A g p+1000*((d:ℝ)+1)*σ) := by
        have hh := (Nat.ceil_lt_add_one
          (by positivity : 0 ≤ R^(PlanarFalconer.height A g p+1000*((d:ℝ)+1)*σ))).le
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (by norm_num)
  have hg : ((2^(d*(g-a)):ℕ):ℝ) ≤ R^(2*(d:ℝ)*σ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    have he : ((d*(g-a):ℕ):ℝ) = (d:ℝ)*((g:ℝ)-a) := by
      rw [Nat.cast_mul,Nat.cast_sub hag]
    rw [← Real.rpow_natCast,he,← dyadic_rpow_change_base hN]
    apply Real.rpow_le_rpow_of_exponent_le hR
    apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α := ℝ) d)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_mul]
  apply (mul_le_mul
    (pow_le_pow_left₀ (by positivity) hL d)
    (mul_le_mul hC hg (Nat.cast_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans_eq
  rw [mul_pow]
  have hp : (R^(30*σ))^d = R^(30*(d:ℝ)*σ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hRpos.le]
    congr 1
    ring
  rw [hp]
  calc
    _ = 2*11^d*(R^(30*(d:ℝ)*σ)*
        R^(PlanarFalconer.height A a p+1000*((d:ℝ)+1)*σ)*R^(2*(d:ℝ)*σ)) := by ring
    _ = _ := by rw [← Real.rpow_add hRpos,← Real.rpow_add hRpos]; congr 2; ring
theorem profile_graph_degree_two (d : ℕ) (A₁ A₂ : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    {σ : ℝ} (hσ : 0 ≤ σ) {a g₁ g₂ p : ℕ}
    (hag₁ : a ≤ g₁) (hgp₁ : g₁ ≤ p) (hgap₁ : (g₁:ℝ)-(a:ℝ) ≤ 2*σ*N)
    (hag₂ : a ≤ g₂) (hgp₂ : g₂ ≤ p) (hgap₂ : (g₂:ℝ)-(a:ℝ) ≤ 2*σ*N) :
    (((2*⌈4*((2:ℝ)^N)^(30*σ)⌉₊+1)^d * min
      (⌈((2:ℝ)^N)^(PlanarFalconer.height A₁ g₁ p+1000*((d:ℝ)+1)*σ)⌉₊ *
        2^(d*(g₁-a)))
      (⌈((2:ℝ)^N)^(PlanarFalconer.height A₂ g₂ p+1000*((d:ℝ)+1)*σ)⌉₊ *
        2^(d*(g₂-a))) : ℕ) : ℝ) ≤
      2*11^d*((2:ℝ)^N)^(min (PlanarFalconer.height A₁ a p)
        (PlanarFalconer.height A₂ a p)+(1000*((d:ℝ)+1)+32*d)*σ) := by
  by_cases h : PlanarFalconer.height A₁ a p ≤ PlanarFalconer.height A₂ a p
  · rw [min_eq_left h]
    exact (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (min_le_left _ _))).trans
      (profile_graph_degree d A₁ hN hσ hag₁ hgp₁ hgap₁)
  · rw [min_eq_right (le_of_not_ge h)]
    exact (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (min_le_right _ _))).trans
      (profile_graph_degree d A₂ hN hσ hag₂ hgp₂ hgap₂)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ProfileGraph
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
theorem two_profile_graph_prefactor {N : ℕ} (hN : 0 < N)
    (d : ℕ) (m₁ m₂ : ℝ → ℝ) (a p : ℕ) (lam : ℝ) :
    ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
        (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
      (2:ℝ)^((d:ℝ)*((p:ℝ)-a)) *
      ((2:ℝ)^N)^((m₁ ((p:ℝ)/N)-m₁ ((a:ℝ)/N))+
        (m₂ ((p:ℝ)/N)-m₂ ((a:ℝ)/N))+4*((d:ℝ)+1)*lam) =
    ((2:ℝ)^N)^(-((m₁ ((p:ℝ)/N)-((d:ℝ)/2)*(p:ℝ)/N)-
      (m₁ ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))-
      ((m₂ ((p:ℝ)/N)-((d:ℝ)/2)*(p:ℝ)/N)-
      (m₂ ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+4*((d:ℝ)+1)*lam) := by
  have hR : 0 < (2:ℝ)^N := by positivity
  have hr (m : ℝ → ℝ) : profileModelMass m N p/profileModelMass m N a =
      ((2:ℝ)^N)^(-(m ((p:ℝ)/N)-m ((a:ℝ)/N))) := by
    unfold profileModelMass
    rw [← Real.rpow_sub hR]
    congr 1
    ring
  rw [hr m₁,hr m₂,← Real.rpow_add hR,← Real.rpow_natCast,← Real.rpow_mul hR.le,
    ← dyadic_rpow_change_base hN ((d:ℝ)*((p:ℝ)-a)),
    ← Real.rpow_add hR,← Real.rpow_add hR]
  congr 1
  ring
public noncomputable def twoProfileGraphContribution (Q₁ Q₂ : DyadicCube d)
    (ρ₁ ρ₂ : Measure (Space d)) (m₁ m₂ : ℝ → ℝ) (N a p : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    (b c : Space d → Sphere d → ℂ) (degree : ℕ) : ℝ :=
  ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
        (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
    ((2:ℝ)^((d:ℝ)*((p:ℝ)-a)) * degree *
      ∑ row ∈ Q₁.occupiedPaths ρ₁ (p-a) ×ˢ Q₂.occupiedPaths ρ₂ (p-a),
        independentAngularEnergy p v Ψ
          (fun z => endpointTransform (ρ₁.restrict (Q₁.descendant row.1).carrier)
            (profileModelMass m₁ N p) b z.1 z.2)
          (fun z => endpointTransform (ρ₂.restrict (Q₂.descendant row.2).carrier)
            (profileModelMass m₂ N p) c z.1 z.2))
theorem two_profile_graph_contribution_bound (Q₁ Q₂ : DyadicCube d)
    (ρ₁ ρ₂ : Measure (Space d)) {m₁ m₂ : ℝ → ℝ} {N : ℕ} {s₁ s₂ lam : ℝ}
    (hreg₁ : Regularization.RegularizedProfileData Q₁ ρ₁ N s₁ lam m₁)
    (hreg₂ : Regularization.RegularizedProfileData Q₂ ρ₂ N s₂ lam m₂) (hN : 0 < N)
    {a p : ℕ} (hap : a ≤ p) (hp : p ≤ N)
    (X Y : List (Fin d → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (v : ℝ) (Ψ : ℝ → ℝ) (b c : Space d → Sphere d → ℂ)
    (degree : ℕ) {K H E : ℝ} (_hK : 0 ≤ K) (hE : 0 ≤ E)
    (hdegree : (degree:ℝ) ≤ K*((2:ℝ)^N)^H)
    (hchild : ∀ row ∈ (Q₁.descendant X).occupiedPaths ρ₁ (p-a) ×ˢ
        (Q₂.descendant Y).occupiedPaths ρ₂ (p-a),
      independentAngularEnergy p v Ψ
        (fun z => endpointTransform
          (ρ₁.restrict ((Q₁.descendant X).descendant row.1).carrier)
          (profileModelMass m₁ N p) b z.1 z.2)
        (fun z => endpointTransform
          (ρ₂.restrict ((Q₂.descendant Y).descendant row.2).carrier)
          (profileModelMass m₂ N p) c z.1 z.2) ≤ E) :
    twoProfileGraphContribution (Q₁.descendant X) (Q₂.descendant Y)
      ρ₁ ρ₂ m₁ m₂ N a p v Ψ b c degree ≤
      K*((2:ℝ)^N)^(-((m₁ ((p:ℝ)/N)-((d:ℝ)/2)*(p:ℝ)/N)-
        (m₁ ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))-
        ((m₂ ((p:ℝ)/N)-((d:ℝ)/2)*(p:ℝ)/N)-
        (m₂ ((a:ℝ)/N)-((d:ℝ)/2)*(a:ℝ)/N))+H+4*((d:ℝ)+1)*lam)*E := by
  have hs := Finset.sum_le_sum hchild
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hrows := hreg₁.pair_count_two hreg₂ hap hp X Y hX hY
  have hsum := hs.trans (mul_le_mul_of_nonneg_right hrows hE)
  have hboth : (degree:ℝ) *
      (∑ row ∈ (Q₁.descendant X).occupiedPaths ρ₁ (p-a) ×ˢ
        (Q₂.descendant Y).occupiedPaths ρ₂ (p-a),
        independentAngularEnergy p v Ψ
          (fun z => endpointTransform
            (ρ₁.restrict ((Q₁.descendant X).descendant row.1).carrier)
            (profileModelMass m₁ N p) b z.1 z.2)
          (fun z => endpointTransform
            (ρ₂.restrict ((Q₂.descendant Y).descendant row.2).carrier)
            (profileModelMass m₂ N p) c z.1 z.2)) ≤
      (K*((2:ℝ)^N)^H) *
        (((2:ℝ)^N)^((m₁ ((p:ℝ)/N)-m₁ ((a:ℝ)/N))+(m₂ ((p:ℝ)/N)-m₂ ((a:ℝ)/N))+4*((d:ℝ)+1)*lam)*E) :=
    (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg degree)).trans
      (mul_le_mul_of_nonneg_right hdegree (by positivity))
  unfold twoProfileGraphContribution
  calc
    _ = (((profileModelMass m₁ N p/profileModelMass m₁ N a)*
        (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        (2:ℝ)^((d:ℝ)*((p:ℝ)-a))) * _ := by ring
    _ ≤ (((profileModelMass m₁ N p/profileModelMass m₁ N a)*
        (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        (2:ℝ)^((d:ℝ)*((p:ℝ)-a))) *
        ((K*((2:ℝ)^N)^H) *
          (((2:ℝ)^N)^((m₁ ((p:ℝ)/N)-m₁ ((a:ℝ)/N))+(m₂ ((p:ℝ)/N)-m₂ ((a:ℝ)/N))+4*((d:ℝ)+1)*lam)*E)) :=
      mul_le_mul_of_nonneg_left hboth (by positivity)
    _ = K * (((profileModelMass m₁ N p/profileModelMass m₁ N a)*
        (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        (2:ℝ)^((d:ℝ)*((p:ℝ)-a)) *
        ((2:ℝ)^N)^((m₁ ((p:ℝ)/N)-m₁ ((a:ℝ)/N))+(m₂ ((p:ℝ)/N)-m₂ ((a:ℝ)/N))+4*((d:ℝ)+1)*lam)) *
        ((2:ℝ)^N)^H * E := by ring
    _ = _ := by
      rw [two_profile_graph_prefactor hN,mul_assoc K,← Real.rpow_add (by positivity)]
      congr 2
      ring_nf
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ProfileGraphEstimate
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
theorem dyadic_profile_graph_energy_step
    (hpublished : PublishedGnomonicSurface) (n k : ℕ) (hn : 1 ≤ n)
    (φ : 𝓢(ℝ, ℂ)) (Ψ : ℝ → ℝ)
    (hφ : ∀ u, φ u = (Ψ u : ℂ)) (hΨ : Measurable Ψ)
    (hpos : ∀ u, 0 ≤ Ψ u) (hzero : ∀ u ≤ 0, Ψ u = 0)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    (hsupp : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4 : ℝ) 4)
    {α : ℝ} (hα : 0 < α) (T : ℝ) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 < C ∧
      ∀ (Q₁ Q₂ : DyadicCube (n+2)), Q₁.side = 1 → Q₂.side = 1 →
      ∀ (ρ₁ ρ₂ : Measure (Space (n+2))) (N : ℕ) (s₁ s₂ lam : ℝ)
        (m₁ m₂ : ℝ → ℝ),
      Regularization.RegularizedProfileData Q₁ ρ₁ N s₁ lam m₁ →
      Regularization.RegularizedProfileData Q₂ ρ₂ N s₂ lam m₂ → 0 < N →
      ∀ (a p g₁ g₂ : ℕ) (σ : ℝ), a ≤ p → p ≤ N → 0 ≤ σ →
      a ≤ g₁ → g₁ ≤ p → (g₁:ℝ)-a ≤ 2*σ*N →
      a ≤ g₂ → g₂ ≤ p → (g₂:ℝ)-a ≤ 2*σ*N →
      ∀ (X Y : List (Fin (n+2) → Bool)), X.length = a → Y.length = a →
      ∀ (v τ δ H B D : ℝ), 0 < τ → 0 < δ → δ ≤ 1/2 →
      0 ≤ H → 0 ≤ B → 1 ≤ D → δ⁻¹ ≤ D →
      Real.sqrt (n+2 : ℕ)*(Q₁.descendant X).side ≤ (τ/4)*D →
      2*Real.sqrt (n+2 : ℕ)*((Q₁.descendant X).side/(2:ℝ)^(p-a))+
        8*δ*(Real.sqrt (n+2 : ℕ)*(Q₁.descendant X).side) ≤ τ/4 →
      4*Real.pi*((2:ℝ)^N)^α ≤ (2:ℝ)^v*τ →
      4*τ*((2:ℝ)^(p-a)/(Q₁.descendant X).side) ≤
        (⌈4*((2:ℝ)^N)^(30*σ)⌉₊:ℝ) →
      ∀ {ι : Type*} (K : Finset ι) (w : ι → Sphere (n+2))
        (η : ι → Sphere (n+2) → ℝ),
      (∀ j ∈ K, ChartCapControl k (η j) (w j : Space (n+2)) δ H) →
      (∀ j ∈ K, ∀ z, 0 ≤ η j z) → (∀ z, ∑ j ∈ K, η j z = 1) →
      ∀ (b c : Space (n+2) → Sphere (n+2) → ℂ),
      ChartSymbolControl k b B D → ChartSymbolControl k c B D →
      ∀ (W₁ W₂ : ℝ),
      2*τ+2*δ*(Real.sqrt (n+2 : ℕ)*((Q₁.descendant X).side/(2:ℝ)^(g₁-a))) ≤ W₁ →
      2*τ+2*δ*(Real.sqrt (n+2 : ℕ)*((Q₂.descendant Y).side/(2:ℝ)^(g₂-a))) ≤ W₂ →
      (∀ q ∈ (Q₁.descendant X).occupiedPaths ρ₁ (p-a),
        ∀ᵐ x ∂ρ₁.restrict ((Q₁.descendant X).descendant q).carrier,
        ∀ z : Sphere (n+2), b x z ≠ 0 →
          DyadicParallelTest (Q₁.descendant X) ((Q₁.descendant X).occupiedPaths ρ₁ (p-a))
            (g₁-a) q z W₁
            ⌈((2:ℝ)^N)^(PlanarFalconer.height
              (fun j => m₁ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) g₁ p+
                1000*(((n+2:ℕ):ℝ)+1)*σ)⌉₊) →
      (∀ q ∈ (Q₂.descendant Y).occupiedPaths ρ₂ (p-a),
        ∀ᵐ x ∂ρ₂.restrict ((Q₂.descendant Y).descendant q).carrier,
        ∀ z : Sphere (n+2), c x z ≠ 0 →
          DyadicParallelTest (Q₂.descendant Y) ((Q₂.descendant Y).occupiedPaths ρ₂ (p-a))
            (g₂-a) q z W₂
            ⌈((2:ℝ)^N)^(PlanarFalconer.height
              (fun j => m₂ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) g₂ p+
                1000*(((n+2:ℕ):ℝ)+1)*σ)⌉₊) →
      ∀ [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)],
      ∀ E : ℝ, 0 ≤ E →
      (∀ row ∈ (Q₁.descendant X).occupiedPaths ρ₁ (p-a) ×ˢ
          (Q₂.descendant Y).occupiedPaths ρ₂ (p-a),
        independentAngularEnergy p v Ψ
          (fun z => endpointTransform
            (ρ₁.restrict ((Q₁.descendant X).descendant row.1).carrier)
            (profileModelMass m₁ N p) b z.1 z.2)
          (fun z => endpointTransform
            (ρ₂.restrict ((Q₂.descendant Y).descendant row.2).carrier)
            (profileModelMass m₂ N p) c z.1 z.2) ≤ E) →
      independentAngularEnergy a v Ψ
        (fun z => endpointTransform (ρ₁.restrict (Q₁.descendant X).carrier)
          (profileModelMass m₁ N a) b z.1 z.2)
        (fun z => endpointTransform (ρ₂.restrict (Q₂.descendant Y).carrier)
          (profileModelMass m₂ N a) c z.1 z.2) ≤
      2*11^(n+2)*((2:ℝ)^N)^(
        -((m₁ ((p:ℝ)/N)-((n+2:ℕ):ℝ)/2*p/N)-
          (m₁ ((a:ℝ)/N)-((n+2:ℕ):ℝ)/2*a/N))-
        ((m₂ ((p:ℝ)/N)-((n+2:ℕ):ℝ)/2*p/N)-
          (m₂ ((a:ℝ)/N)-((n+2:ℕ):ℝ)/2*a/N))+
        (min (PlanarFalconer.height (fun j => m₁ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) a p)
          (PlanarFalconer.height (fun j => m₂ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N) a p)+
        (1000*(((n+2:ℕ):ℝ)+1)+32*(n+2:ℕ))*σ)+4*(((n+2:ℕ):ℝ)+1)*lam)*E +
      (2:ℝ)^(((n+2:ℕ):ℝ)*(v-a)) *
        ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
          (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
        capGraphError (n+2) k A C W ((2:ℝ)^N) T
          (profileModelMass m₁ N p) (profileModelMass m₂ N p) H B D v τ K.card
          ((Q₁.descendant X).occupiedPaths ρ₁ (p-a) ×ˢ
            (Q₂.descendant Y).occupiedPaths ρ₂ (p-a)).card := by
  obtain ⟨A,C,hA,hC,hloc⟩ := dyadic_graph_energy_step hpublished n k hn φ Ψ
    hφ hΨ hpos hzero hW hΨW hsupp hα T
  refine ⟨A,C,hA,hC,?_⟩
  intro Q₁ Q₂ hQ₁ hQ₂ ρ₁ ρ₂ N s₁ s₂ lam m₁ m₂ hreg₁ hreg₂ hN
    a p g₁ g₂ σ hap hp hσ hag₁ hgp₁ hgap₁ hag₂ hgp₂ hgap₂ X Y hX hY
    v τ δ H B D hτ hδ hδsmall hH hB hD hδD hnorm herr hfreq hL
    ι K w η hcap hη hpart b c hb hc W₁ W₂ hw₁ hw₂ hs₁ hs₂ _ E hE hchild
  let := hreg₁.probability
  let := hreg₂.probability
  have hside : (Q₂.descendant Y).side = (Q₁.descendant X).side := by
    rw [Q₁.descendant_side,Q₂.descendant_side,hX,hY,hQ₁,hQ₂]
  have hQ : 0 < (Q₁.descendant X).side :=
    Q₁.descendant_side_pos (by rw [hQ₁]; norm_num) X
  have hmass (m : ℝ → ℝ) (j : ℕ) : 0 < profileModelMass m N j := by
    unfold profileModelMass
    positivity
  let F₁ : ℕ → ℝ := fun j => m₁ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N
  let F₂ : ℕ → ℝ := fun j => m₂ ((j:ℝ)/N)-((n+2:ℕ):ℝ)/2*j/N
  let C₁ := ⌈((2:ℝ)^N)^(PlanarFalconer.height F₁ g₁ p+1000*(((n+2:ℕ):ℝ)+1)*σ)⌉₊
  let C₂ := ⌈((2:ℝ)^N)^(PlanarFalconer.height F₂ g₂ p+1000*(((n+2:ℕ):ℝ)+1)*σ)⌉₊
  let L := ⌈4*((2:ℝ)^N)^(30*σ)⌉₊
  let degree := (2*L+1)^(n+2) * min (C₁*2^((n+2)*(g₁-a))) (C₂*2^((n+2)*(g₂-a)))
  have hd := profile_graph_degree_two (n+2) F₁ F₂ hN hσ
    hag₁ hgp₁ hgap₁ hag₂ hgp₂ hgap₂
  have hbound := two_profile_graph_contribution_bound Q₁ Q₂ ρ₁ ρ₂ hreg₁ hreg₂ hN
    hap hp X Y hX hY v Ψ b c degree (by positivity) hE hd hchild
  have hraw := hloc (Q₁.descendant X) (Q₂.descendant Y) hQ hside ρ₁ ρ₂
    (p-a) ((2:ℝ)^N) (one_le_pow₀ (by norm_num)) v τ δ H B D
    hτ hδ hδsmall hH hB hD hδD hnorm herr hfreq
    (profileModelMass m₁ N a) (profileModelMass m₂ N a)
    (profileModelMass m₁ N p) (profileModelMass m₂ N p) a p
    (hmass m₁ a) (hmass m₂ a) (hmass m₁ p) (hmass m₂ p)
    K w η hcap hη hpart b c hb hc (g₁-a) (g₂-a) L C₁ C₂
    (Nat.sub_le_sub_right hgp₁ a) (Nat.sub_le_sub_right hgp₂ a)
    hL W₁ W₂ hw₁ hw₂ hs₁ hs₂
  have hadd := add_le_add hbound (le_refl
    ((2:ℝ)^(((n+2:ℕ):ℝ)*(v-a)) *
      ((profileModelMass m₁ N p/profileModelMass m₁ N a)*
        (profileModelMass m₂ N p/profileModelMass m₂ N a))^2 *
      capGraphError (n+2) k A C W ((2:ℝ)^N) T
        (profileModelMass m₁ N p) (profileModelMass m₂ N p) H B D v τ K.card
        ((Q₁.descendant X).occupiedPaths ρ₁ (p-a) ×ˢ
          (Q₂.descendant Y).occupiedPaths ρ₂ (p-a)).card))
  exact hraw.trans (by simpa only [twoProfileGraphContribution,mul_assoc] using hadd)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularEnvelopeGraph
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped SchwartzMap
public noncomputable def finiteEnvelopeMaximum {ι : Type*} (S : Finset ι) (F : ι → ℝ) : ℝ :=
  sSup (insert 0 (F '' (S : Set ι)))
theorem finiteEnvelopeMaximum_nonneg {ι : Type*} (S : Finset ι) (F : ι → ℝ) :
    0 ≤ finiteEnvelopeMaximum S F :=
  le_csSup ((S.finite_toSet.image F).insert 0).bddAbove (Or.inl rfl)
theorem finiteEnvelopeMaximum_le {ι : Type*} (S : Finset ι) (F : ι → ℝ)
    {H : ℝ} (hH : 0 ≤ H) (h : ∀ i ∈ S, F i ≤ H) :
    finiteEnvelopeMaximum S F ≤ H := by
  change sSup (insert (0:ℝ) (F '' (S : Set ι))) ≤ H
  apply csSup_le (show (insert (0:ℝ) (F '' (S : Set ι))).Nonempty from ⟨0,Or.inl rfl⟩)
  intro x hx
  rcases hx with rfl | ⟨i,hi,rfl⟩
  · exact hH
  · exact h i hi
theorem AngularAdmissible.cell {n k : ℕ} {D : ℝ}
    {Good Good' : Set (Space (n+2) × Sphere (n+2))}
    {b : Space (n+2) → Sphere (n+2) → ℂ}
    (h : AngularAdmissible k D Good b) (hD : 0 ≤ D) (Q : DyadicCube (n+2))
    (hGood : ∀ x ∈ Q.carrier, ∀ w, (x,w) ∈ Good → (x,w) ∈ Good') :
    AngularAdmissible k D Good' (cellSymbol Q b) := by
  refine ⟨h.1.cell (by norm_num) hD Q,?_⟩
  intro x w hw
  have hx := cellSymbol_active Q b hw
  have hb : b x w ≠ 0 := by simpa only [cellSymbol,if_pos hx] using hw
  exact hGood x hx w (h.2 x w hb)
public noncomputable def childAngularEnvelopeMaximum {n : ℕ}
    (Q₁ Q₂ : DyadicCube (n+2)) (ρ₁ ρ₂ : Measure (Space (n+2))) (j : ℕ)
    (M P : ℝ) (k : ℕ) (D a v : ℝ) (Ψ : ℝ → ℝ)
    (GoodLeft GoodRight : List (Fin (n+2) → Bool) →
      Set (Space (n+2) × Sphere (n+2))) : ℝ :=
  finiteEnvelopeMaximum (Q₁.occupiedPaths ρ₁ j ×ˢ Q₂.occupiedPaths ρ₂ j)
    (fun row => angularEnvelope
      (ρ₁.restrict (Q₁.descendant row.1).carrier)
      (ρ₂.restrict (Q₂.descendant row.2).carrier)
      M P k D a v Ψ (GoodLeft row.1) (GoodRight row.2))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateChildren
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Classical
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
public noncomputable def childJetStateMaximum (n K L : ℕ) (D : ℝ) (F : Finset PolicyDescriptor)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (X Y : List (Fin (n+2) → Bool)) (j : ℕ) (M a v : ℝ) (Ψ : ℝ → ℝ) : ℝ :=
  finiteEnvelopeMaximum
    ((Q.descendant X).occupiedPaths ρ j ×ˢ (Q.descendant Y).occupiedPaths ρ j)
    (fun row => jetStateEnvelope n K L D F F Q ρ m N σ J i S A
      (ρ.restrict ((Q.descendant X).descendant row.1).carrier)
      (ρ.restrict ((Q.descendant Y).descendant row.2).carrier) M M a v Ψ)
 theorem childJetStateMaximum_nonneg (n K L : ℕ) (D : ℝ) (F : Finset PolicyDescriptor)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (X Y : List (Fin (n+2) → Bool)) (j : ℕ) (M a v : ℝ) (Ψ : ℝ → ℝ) :
    0 ≤ childJetStateMaximum n K L D F Q ρ m N σ J i S A X Y j M a v Ψ :=
  finiteEnvelopeMaximum_nonneg _ _
 theorem childJetStateEnvelope_le {n K L : ℕ} (D : ℝ) (F : Finset PolicyDescriptor)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (X Y : List (Fin (n+2) → Bool)) (j : ℕ) (M a v : ℝ) (Ψ : ℝ → ℝ)
    (row : List (Fin (n+2) → Bool) × List (Fin (n+2) → Bool))
    (hrow : row ∈ (Q.descendant X).occupiedPaths ρ j ×ˢ (Q.descendant Y).occupiedPaths ρ j) :
    jetStateEnvelope n K L D F F Q ρ m N σ J i S A
      (ρ.restrict ((Q.descendant X).descendant row.1).carrier)
      (ρ.restrict ((Q.descendant Y).descendant row.2).carrier) M M a v Ψ ≤
    childJetStateMaximum n K L D F Q ρ m N σ J i S A X Y j M a v Ψ := by
  let V : (List (Fin (n+2) → Bool) × List (Fin (n+2) → Bool)) → ℝ := fun c =>
    jetStateEnvelope n K L D F F Q ρ m N σ J i S A
      (ρ.restrict ((Q.descendant X).descendant c.1).carrier)
      (ρ.restrict ((Q.descendant Y).descendant c.2).carrier) M M a v Ψ
  let T := (Q.descendant X).occupiedPaths ρ j ×ˢ (Q.descendant Y).occupiedPaths ρ j
  change V row ≤ sSup (insert 0 (V '' (T : Set _)))
  apply le_csSup ((T.finite_toSet.image V).insert 0).bddAbove
  exact Or.inr ⟨row,hrow,rfl⟩
 theorem childJetStateEnergy_le {n K L : ℕ} {D : ℝ} {F : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (hQ : 0 < Q.side)
    (ρ : Measure (Space (n+2))) [IsFiniteMeasure ρ] (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) {a p : ℕ} (hap : a ≤ p)
    (X Y : List (Fin (n+2) → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (row : List (Fin (n+2) → Bool) × List (Fin (n+2) → Bool))
    (hrow : row ∈ (Q.descendant X).occupiedPaths ρ (p-a) ×ˢ
      (Q.descendant Y).occupiedPaths ρ (p-a))
    {M : ℝ} (hM : 0 < M) (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (f g : DescriptorJetSymbol n K L F D) :
    jetStateEnergy Q ρ m N σ J i S A
      (ρ.restrict ((Q.descendant X).descendant row.1).carrier)
      (ρ.restrict ((Q.descendant Y).descendant row.2).carrier) M M p v Ψ f g ≤
    ((descriptorJetBound (n+2) K)^K)^2 * ((descriptorJetBound (n+2) K)^K)^2 *
      childJetStateMaximum n K L D (F.filter (fun b => p < descriptorAnchor b))
        Q ρ m N σ J i S A X Y (p-a) M p v Ψ := by
  have hx := Finset.mem_product.mp hrow
  have hxlen : (X++row.1).length = p := by
    rw [List.length_append,hX,(mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hx.1).1]
    omega
  have hylen : (Y++row.2).length = p := by
    rw [List.length_append,hY,(mem_cubePaths _ _ _).mp (Finset.mem_filter.mp hx.2).1]
    omega
  have hstart := jetStateEnergy_le_envelope Q ρ m N σ J i S hF hF hA
    (ρ.restrict ((Q.descendant X).descendant row.1).carrier)
    (ρ.restrict ((Q.descendant Y).descendant row.2).carrier) hM hM p v Ψ f g
  have hremove := jetStateEnvelope_remove_reached (K := K) (L := L) (D := D) F Q hQ ρ m N σ J i S hF hA
    (X++row.1) (Y++row.2) ρ ρ hM hM p v Ψ
  simp only [Q.descendant_append,hxlen,hylen] at hremove
  apply (hstart.trans hremove).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact childJetStateEnvelope_le D (F.filter (fun b => p < descriptorAnchor b))
    Q ρ m N σ J i S A X Y (p-a) M p v Ψ row hrow
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfileExcess
section
namespace OAI
namespace Falconer
open Set
variable {d : ℕ}
public noncomputable def profileExcess (m : ℝ → ℝ) (N : ℕ) (j : ℕ) : ℝ :=
  m ((j:ℝ)/N)-((d:ℝ)/2)*(j:ℝ)/N
theorem profileExcess_zero (Q : DyadicCube d) (ρ : MeasureTheory.Measure (Space d))
    {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m) :
    profileExcess (d := d) m N 0 = 0 := by
  simp only [profileExcess,Nat.cast_zero,zero_div,mul_zero,sub_zero,hreg.zero]
theorem profileExcess_envelope (Q : DyadicCube d) (ρ : MeasureTheory.Measure (Space d))
    {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m) (hN : 0 < N)
    {j : ℕ} (hj : j ≤ N) :
    (s-(d:ℝ)/2)*(j:ℝ)/N-((d:ℝ)+4)*lam ≤ profileExcess (d := d) m N j := by
  have hNR : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hu : (j:ℝ)/N ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hNR).mpr (Nat.cast_le.mpr hj)⟩
  have he := hreg.envelope _ hu
  calc
    _ = (s*((j:ℝ)/N)-((d:ℝ)+4)*lam)-((d:ℝ)/2)*(j:ℝ)/N := by ring
    _ ≤ _ := sub_le_sub_right he _
theorem profileExcess_lipschitz (Q : DyadicCube d) (ρ : MeasureTheory.Measure (Space d))
    {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m) (hN : 0 < N)
    (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) :
    |profileExcess (d := d) m N i-profileExcess (d := d) m N j| ≤
      (d:ℝ)*|(i:ℝ)-j|/N := by
  have hNR : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hunit (k : ℕ) (hk : k ≤ N) : (k:ℝ)/N ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hNR).mpr (Nat.cast_le.mpr hk)⟩
  have hsorted (i j : ℕ) (hi : i ≤ N) (hj : j ≤ N) (hij : i ≤ j) :
      |profileExcess (d := d) m N i-profileExcess (d := d) m N j| ≤
        (d:ℝ)*((j:ℝ)-i)/N := by
    have huij : (i:ℝ)/N ≤ (j:ℝ)/N :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hNR.le
    have hmij := hreg.monotone (hunit i hi) (hunit j hj) huij
    have hdist := hreg.lipschitz.dist_le_mul ((j:ℝ)/N) (hunit j hj) ((i:ℝ)/N) (hunit i hi)
    simp only [Real.dist_eq,NNReal.coe_natCast,abs_of_nonneg (sub_nonneg.mpr hmij),
      abs_of_nonneg (sub_nonneg.mpr huij)] at hdist
    have hscale : 0 ≤ (d:ℝ)*((j:ℝ)/N-(i:ℝ)/N) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr huij)
    have he : (d:ℝ)*((j:ℝ)-i)/N = (d:ℝ)*((j:ℝ)/N-(i:ℝ)/N) := by ring
    rw [he]
    simp only [profileExcess,mul_div_assoc]
    apply abs_le.mpr
    constructor <;> nlinarith
  rcases le_total i j with hij | hji
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hij))]
    convert hsorted i j hi hj hij using 1; ring
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji))]
    exact hsorted j i hj hi hji
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateNear
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped Classical
open PlanarFalconer (PolicyDescriptor descriptorAnchor)
 theorem profile_near_jetState {n K L : ℕ} {D : ℝ} {F : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (hQ : Q.side = 1) (ρ : Measure (Space (n+2)))
    {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m) (hN : 0 < N)
    (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) {a p : ℕ} (hap : a ≤ p) (hp : p ≤ N)
    (X Y : List (Fin (n+2) → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (v : ℝ) (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (f g : DescriptorJetSymbol n K L F D) :
    profileNearEnergy (Q.descendant X) (Q.descendant Y) ρ m N a p v Ψ
      (f.value Q ρ (fun t => m (t/N)) N σ J i S A)
      (g.value Q ρ (fun t => m (t/N)) N σ J i S A) ≤
    ((2*(10*((n+2)+1))+1)^(2*(n+2)):ℕ) *
      ((2:ℝ)^N)^(-2*(profileExcess (d := n+2) m N p-profileExcess (d := n+2) m N a)+
        4*(((n+2:ℕ):ℝ)+1)*lam)*
      (((descriptorJetBound (n+2) K)^K)^2 * ((descriptorJetBound (n+2) K)^K)^2 *
        childJetStateMaximum n K L D (F.filter (fun b => p < descriptorAnchor b))
          Q ρ (fun t => m (t/N)) N σ J i S A X Y (p-a) (profileModelMass m N p) p v Ψ) := by
  let := hreg.probability
  have hbase : 0 ≤ descriptorJetBound (n+2) K := zero_le_one.trans (descriptorJetBound_one_le _ _)
  have hbound : 0 ≤ (descriptorJetBound (n+2) K)^K*A⁻¹ := by positivity
  have hMp : 0 < profileModelMass m N p := by unfold profileModelMass; positivity
  have hchild0 : 0 ≤ ((descriptorJetBound (n+2) K)^K)^2 *
      ((descriptorJetBound (n+2) K)^K)^2 *
        childJetStateMaximum n K L D (F.filter (fun b => p < descriptorAnchor b))
          Q ρ (fun t => m (t/N)) N σ J i S A X Y (p-a) (profileModelMass m N p) p v Ψ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (childJetStateMaximum_nonneg n K L D _ Q ρ _ N σ J i S A X Y (p-a) _ p v Ψ)
  apply profile_near_reduction Q hQ ρ hreg hN hap hp X Y hX hY v Ψ
    (f.value Q ρ (fun t => m (t/N)) N σ J i S A)
    (g.value Q ρ (fun t => m (t/N)) N σ J i S A)
    (f.value_measurable _ _ _ _ _ _ _ _ _) (g.value_measurable _ _ _ _ _ _ _ _ _)
    hbound hbound
    hchild0
    (f.value_norm_le _ _ _ _ _ _ _ _ hF hA) (g.value_norm_le _ _ _ _ _ _ _ _ hF hA)
  intro row hrow
  exact childJetStateEnergy_le Q (by rw [hQ]; norm_num) ρ (fun t => m (t/N))
    N σ J i S hF hA hap X Y hX hY row hrow hMp v Ψ f g
 theorem profile_jetState_terminal {n K L : ℕ} {D : ℝ} (F : Finset PolicyDescriptor)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2)))
    {m : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam m) (hN : 0 < N)
    (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) {a q : ℕ} (ha : a ≤ N)
    (X Y : List (Fin (n+2) → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (v : ℝ) (hv : v ≤ (a:ℝ)+100*q) (Ψ : ℝ → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hΨ : ∀ t, Ψ t ≤ W) (hsupp : ∀ t, 4 < t → Ψ t = 0) :
    jetStateEnvelope n K L D F F Q ρ (fun t => m (t/N)) N σ J i S A
      (ρ.restrict (Q.descendant X).carrier) (ρ.restrict (Q.descendant Y).carrier)
      (profileModelMass m N a) (profileModelMass m N a) a v Ψ ≤
    (4*W*((descriptorJetBound (n+2) K)^K*A⁻¹)^4*(sphereMeasure (n+2)).real univ^2)*
      ((2:ℝ)^N)^(100*((n+2:ℕ):ℝ)*q/N+4*(((n+2:ℕ):ℝ)+1)*lam) := by
  have hbase : 0 ≤ descriptorJetBound (n+2) K := zero_le_one.trans (descriptorJetBound_one_le _ _)
  have hbound : 0 ≤ (descriptorJetBound (n+2) K)^K*A⁻¹ := by positivity
  apply csSup_le (show (jetStateValues n K L D F F Q ρ (fun t => m (t/N)) N σ J i S A
    (ρ.restrict (Q.descendant X).carrier) (ρ.restrict (Q.descendant Y).carrier)
    (profileModelMass m N a) (profileModelMass m N a) a v Ψ).Nonempty from ⟨0,Or.inl rfl⟩)
  intro h hh
  rcases hh with rfl | ⟨f,g,rfl⟩
  · positivity
  · exact profile_angular_terminal Q ρ hreg hN ha X Y hX hY v hv Ψ hW hΨ hsupp hbound
      (f.value Q ρ (fun t => m (t/N)) N σ J i S A)
      (g.value Q ρ (fun t => m (t/N)) N σ J i S A)
      (f.value_norm_le _ _ _ _ _ _ _ _ hF hA) (g.value_norm_le _ _ _ _ _ _ _ _ hF hA)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateNearFar
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
open scoped Classical
 theorem jetState_energy_near_far {m K L : ℕ} {Dq : ℝ}
    {F G : Finset PolicyDescriptor}
    (f : DescriptorJetSymbol (m+1) K L F Dq) (g : DescriptorJetSymbol (m+1) K L G Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    [IsFiniteMeasure ρ] (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (P₁ P₂ : DyadicCube (m+3))
    (a h : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    jetStateEnergy Q ρ (fun s => profile (s/N)) N σ J i S A
      (ρ.restrict P₁.carrier) (ρ.restrict P₂.carrier)
      (profileModelMass profile N a) (profileModelMass profile N a) a v Ψ f g ≤
    profileNearEnergy P₁ P₂ ρ profile N a h v Ψ
      (f.value Q ρ (fun s => profile (s/N)) N σ J i S A)
      (g.value Q ρ (fun s => profile (s/N)) N σ J i S A) +
    ((2:ℝ)^(((m+3:ℕ):ℝ)*(v-a))*(profileModelMass profile N a)⁻¹^4)*
      ∑ row ∈ P₁.occupiedPaths ρ (h-a) ×ˢ P₂.occupiedPaths ρ (h-a),
        ∑ col ∈ P₁.occupiedPaths ρ (h-a) ×ˢ P₂.occupiedPaths ρ (h-a),
          if nearDyadicEdge P₁ P₂ (10*(((m+3:ℕ):ℝ)+1)/(2:ℝ)^h) row col then 0 else
            ‖∫ z, jetStateOriginalKernel f g w₀ Q ρ (fun s => profile (s/N)) N σ J i S A A v Ψ z
              ∂fourPointChildMeasure P₁ P₂ ρ ρ (row.1,col.1) (row.2,col.2)‖ := by
  let Ma := profileModelMass profile N a
  let Mh := profileModelMass profile N h
  let V := P₁.occupiedPaths ρ (h-a) ×ˢ P₂.occupiedPaths ρ (h-a)
  let b := f.value Q ρ (fun s => profile (s/N)) N σ J i S A
  let c := g.value Q ρ (fun s => profile (s/N)) N σ J i S A
  have hB : 0 ≤ (descriptorJetBound (m+3) K)^K*A⁻¹ := mul_nonneg
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _) (inv_nonneg.mpr hA.le)
  have hMa : 0 < Ma := by dsimp [Ma,profileModelMass]; positivity
  have hMh : 0 < Mh := by dsimp [Mh,profileModelMass]; positivity
  have hs := profile_energy_near_far P₁ P₂ ρ profile N a h v Ψ b c
    (f.value_measurable _ _ _ _ _ _ _ _ _) (g.value_measurable _ _ _ _ _ _ _ _ _) hB
    (f.value_norm_le _ _ _ _ _ _ _ _ hF hA) (g.value_norm_le _ _ _ _ _ _ _ _ hG hA)
  have hweight : 0 ≤ (Mh⁻¹*Mh⁻¹)*(Mh⁻¹*Mh⁻¹) := by positivity
  have hterm (row col : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool)) :
      ‖∫ z, dyadicPairTransform P₁ P₂ ρ ρ Mh Mh b c row z *
        star (dyadicPairTransform P₁ P₂ ρ ρ Mh Mh b c col z)
        ∂angularProductMeasure (m+3) v Ψ‖ =
      ((Mh⁻¹*Mh⁻¹)*(Mh⁻¹*Mh⁻¹))*
        ‖∫ z, jetStateOriginalKernel f g w₀ Q ρ (fun s => profile (s/N)) N σ J i S A A v Ψ z
          ∂fourPointChildMeasure P₁ P₂ ρ ρ (row.1,col.1) (row.2,col.2)‖ := by
    rw [dyadic_jetState_original_kernel f g w₀ Q ρ (fun s => profile (s/N)) N σ J i S
      hF hG hA P₁ P₂ hMh v Ψ row col,norm_smul,Real.norm_eq_abs,abs_of_nonneg hweight]
  have hsum :
      (∑ row ∈ V, ∑ col ∈ V,
        if nearDyadicEdge P₁ P₂ (10*(((m+3:ℕ):ℝ)+1)/(2:ℝ)^h) row col then 0 else
          ‖∫ z, dyadicPairTransform P₁ P₂ ρ ρ Mh Mh b c row z *
            star (dyadicPairTransform P₁ P₂ ρ ρ Mh Mh b c col z)
            ∂angularProductMeasure (m+3) v Ψ‖) =
      ((Mh⁻¹*Mh⁻¹)*(Mh⁻¹*Mh⁻¹))*
      ∑ row ∈ V, ∑ col ∈ V,
        if nearDyadicEdge P₁ P₂ (10*(((m+3:ℕ):ℝ)+1)/(2:ℝ)^h) row col then 0 else
          ‖∫ z, jetStateOriginalKernel f g w₀ Q ρ (fun s => profile (s/N)) N σ J i S A A v Ψ z
            ∂fourPointChildMeasure P₁ P₂ ρ ρ (row.1,col.1) (row.2,col.2)‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro row _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro col _
    by_cases hn : nearDyadicEdge P₁ P₂ (10*(((m+3:ℕ):ℝ)+1)/(2:ℝ)^h) row col
    · simp only [if_pos hn,mul_zero]
    · simpa only [if_neg hn] using hterm row col
  have hcancel : ((Mh/Ma)^4*(2:ℝ)^(((m+3:ℕ):ℝ)*(v-a)))*
      ((Mh⁻¹*Mh⁻¹)*(Mh⁻¹*Mh⁻¹)) =
      (2:ℝ)^(((m+3:ℕ):ℝ)*(v-a))*Ma⁻¹^4 := by
    field_simp
  change _ ≤ _ + ((Mh/Ma)^4*(2:ℝ)^(((m+3:ℕ):ℝ)*(v-a)))*_ at hs
  rw [hsum,← mul_assoc,hcancel] at hs
  exact hs
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateFarOriginal
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
open scoped Classical
 theorem jetState_energy_near_original_far {m K L a h : ℕ} {Dq : ℝ}
    {F G : Finset PolicyDescriptor}
    (f : DescriptorJetSymbol (m+1) K L F Dq) (g : DescriptorJetSymbol (m+1) K L G Dq)
    (w₀ : Sphere (m+3)) (Q : DyadicCube (m+3)) (hQ : Q.side = 1)
    (ρ : Measure (Space (m+3))) [IsFiniteMeasure ρ]
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (hah : a ≤ h)
    (X Y : List (Fin (m+3) → Bool)) (hX : X.length = a) (hY : Y.length = a)
    (v : ℝ) (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    ENNReal.ofReal (jetStateEnergy Q ρ (fun s => profile (s/N)) N σ J i S A
      (ρ.restrict (Q.descendant X).carrier) (ρ.restrict (Q.descendant Y).carrier)
      (profileModelMass profile N a) (profileModelMass profile N a) a v Ψ f g) ≤
    ENNReal.ofReal (profileNearEnergy (Q.descendant X) (Q.descendant Y) ρ profile N a h v Ψ
      (f.value Q ρ (fun s => profile (s/N)) N σ J i S A)
      (g.value Q ρ (fun s => profile (s/N)) N σ J i S A)) +
    ENNReal.ofReal ((2:ℝ)^(((m+3:ℕ):ℝ)*(v-a))*(profileModelMass profile N a)⁻¹^4)*
      ∫⁻ z in farDisplacementRegion (m+3) a h,
        ENNReal.ofReal ‖jetStateOriginalKernel f g w₀ Q ρ (fun s => profile (s/N))
          N σ J i S A A v Ψ z‖
        ∂originalFourPointMeasure (Q.descendant X) (Q.descendant Y) ρ ρ := by
  let V := (Q.descendant X).occupiedPaths ρ (h-a) ×ˢ (Q.descendant Y).occupiedPaths ρ (h-a)
  let kernel := jetStateOriginalKernel f g w₀ Q ρ (fun s => profile (s/N)) N σ J i S A A v Ψ
  let near := nearDyadicEdge (Q.descendant X) (Q.descendant Y)
    (10*(((m+3:ℕ):ℝ)+1)/(2:ℝ)^h)
  have hterm (row col : List (Fin (m+3) → Bool) × List (Fin (m+3) → Bool)) :
      0 ≤ if near row col then 0 else ‖∫ z, kernel z
        ∂fourPointChildMeasure (Q.descendant X) (Q.descendant Y) ρ ρ
          (row.1,col.1) (row.2,col.2)‖ := by split_ifs <;> positivity
  have hsum : ENNReal.ofReal (∑ row ∈ V, ∑ col ∈ V,
      if near row col then 0 else ‖∫ z, kernel z
        ∂fourPointChildMeasure (Q.descendant X) (Q.descendant Y) ρ ρ
          (row.1,col.1) (row.2,col.2)‖) ≤
    ∑ row ∈ V, ∑ col ∈ V, if near row col then 0 else
      ∫⁻ z, ENNReal.ofReal ‖kernel z‖
        ∂fourPointChildMeasure (Q.descendant X) (Q.descendant Y) ρ ρ
          (row.1,col.1) (row.2,col.2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun row _ => Finset.sum_nonneg (fun col _ => hterm row col))]
    apply Finset.sum_le_sum
    intro row _
    rw [ENNReal.ofReal_sum_of_nonneg (fun col _ => hterm row col)]
    apply Finset.sum_le_sum
    intro col _
    by_cases hn : near row col
    · simp only [if_pos hn,ENNReal.ofReal_zero,le_refl]
    · simp only [if_neg hn]
      simpa only [← ofReal_norm] using
        (enorm_integral_le_lintegral_enorm (μ := fourPointChildMeasure
          (Q.descendant X) (Q.descendant Y) ρ ρ (row.1,col.1) (row.2,col.2)) kernel)
  have hfar := originalFourPoint_far_rows_le Q hQ ρ hah X Y hX hY
    (fun z => ENNReal.ofReal ‖kernel z‖)
  have hc : 0 ≤ (2:ℝ)^(((m+3:ℕ):ℝ)*(v-a))*(profileModelMass profile N a)⁻¹^4 := by positivity
  have hn : 0 ≤ profileNearEnergy (Q.descendant X) (Q.descendant Y) ρ profile N a h v Ψ
      (f.value Q ρ (fun s => profile (s/N)) N σ J i S A)
      (g.value Q ρ (fun s => profile (s/N)) N σ J i S A) := by
    unfold profileNearEnergy
    positivity
  have hb := ENNReal.ofReal_le_ofReal (jetState_energy_near_far f g w₀ Q ρ profile N σ J i S
    hF hG hA (Q.descendant X) (Q.descendant Y) a h v Ψ)
  have hsum0 := Finset.sum_nonneg (fun row (_ : row ∈ V) =>
    Finset.sum_nonneg (fun col (_ : col ∈ V) => hterm row col))
  rw [ENNReal.ofReal_add hn (mul_nonneg hc hsum0),ENNReal.ofReal_mul hc] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul' le_rfl (hsum.trans hfar)))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FarData
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
open PlanarFalconer (PolicyDescriptor)
public noncomputable def farMinimumLength (d h : ℕ) : ℝ :=
  4*((d:ℝ)+1)*(2:ℝ)^(-(h:ℝ))
public structure JetStateFarData (m : ℕ) (B : ℝ) where
  Q : DyadicCube (m+3)
  unit : Q.side = 1
  ρ : Measure (Space (m+3))
  profile : ℝ → ℝ
  N : ℕ
  s : ℝ
  lam : ℝ
  regular : Regularization.RegularizedProfileData Q ρ N s lam profile
  N_pos : 0 < N
  a : ℕ
  h : ℕ
  t : ℕ
  ah : a ≤ h
  ht : h+6 ≤ t
  tN : t ≤ N
  σ : ℝ
  J : ℕ
  i : ℕ
  q : ℕ
  policy : ℕ → ℝ
  X : List (Fin (m+3) → Bool)
  Y : List (Fin (m+3) → Bool)
  X_length : X.length = a
  Y_length : Y.length = a
  F : Finset PolicyDescriptor
  masks : PolicyDescriptor → Finset (Sphere (m+3))
  separated : ∀ b ∈ F, ∀ w ∈ masks b, ∀ z ∈ masks b, w ≠ z →
    descriptorMaskRadius N σ b/2 ≤ dist w z
  child_list : ∀ b ∈ Finset.Icc (a+9) (h+6),
    PlanarFalconer.policyDescriptorList policy N q b t ⊆ F
  Dq : ℝ
  Dmask : ℝ
  E : ℝ
  Z : ℝ
  Dq_nonneg : 0 ≤ Dq
  Dmask_one : 1 ≤ Dmask
  Z_pos : 0 < Z
  scale_one : 1 ≤ 2*(E+Dq)
  mask_scale : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ Dmask
  list_scale : (F.card:ℝ)*B*Dmask ≤ E
  κ : ℝ
  loss : ℝ
  loss_nonneg : 0 ≤ loss
  scale_upper : 2*(E+Dq) ≤ ((2:ℝ)^N)^2
  band_scale : (2*(E+Dq))^2 ≤ (2:ℝ)^((t:ℝ)-(h+6:ℕ))
  large_scale : (2*(E+Dq))^2 ≤ (2:ℝ)^t*farMinimumLength (m+3) h
  large_frequency : ((2:ℝ)^N)^κ ≤ (2:ℝ)^t*farMinimumLength (m+3) h
  shell_one : 1 ≤ ((2:ℝ)^t/4)*farMinimumLength (m+3) h
  shell_scale : (2*(E+Dq))^2/(((2:ℝ)^t/4)*farMinimumLength (m+3) h) ≤ ((2:ℝ)^N)^(-κ)
namespace JetStateFarData
variable {m : ℕ} {B : ℝ}
public noncomputable def originalMeasure (D : JetStateFarData m B) :=
  originalFourPointMeasure (D.Q.descendant D.X) (D.Q.descendant D.Y) D.ρ D.ρ
public noncomputable def prefactor (D : JetStateFarData m B) : ℝ :=
  (2:ℝ)^(((m+3:ℕ):ℝ)*((D.t:ℝ)-D.a))*(profileModelMass D.profile D.N D.a)⁻¹^4
public noncomputable def kernel (D : JetStateFarData m B) {K L : ℕ}
    (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq) (w₀ : Sphere (m+3)) (Ψ : ℝ → ℝ) :=
  jetStateOriginalKernel f g w₀ D.Q D.ρ (fun t => D.profile (t/D.N))
    D.N D.σ D.J D.i D.masks D.Z D.Z D.t Ψ
public noncomputable def stationaryKernel (D : JetStateFarData m B) {K L : ℕ}
    (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq) (w₀ : Sphere (m+3))
    (J : ℕ) (Ψ : ℝ → ℝ) :=
  jetStateStationaryKernel f g w₀ D.Q D.ρ (fun t => D.profile (t/D.N))
    D.N D.σ D.J D.i D.masks D.Z J ((2:ℝ)^D.t) Ψ
public noncomputable def collisionTerm (D : JetStateFarData m B) (w₀ : Sphere (m+3))
    (C : ℝ) (b : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (C*((2*(1100*((m+3)+1))+1)^(2*(m+3)):ℕ)*
    ((2:ℝ)^D.N)^(-2*((D.profile ((b:ℝ)/D.N)-((m+3:ℕ):ℝ)/2*(b:ℝ)/D.N)-
      (D.profile ((D.a:ℝ)/D.N)-((m+3:ℕ):ℝ)/2*(D.a:ℝ)/D.N))+4*(((m+3:ℕ):ℝ)+1)*D.lam)) *
    (PlanarFalconer.binKernelConstant * farCollisionMaximum w₀ D.Q D.ρ
      (fun t => D.profile (t/D.N)) D.policy D.N D.σ D.J (D.i+1) D.q b D.t D.X D.Y (b-D.a))
theorem minimumLength_pos (D : JetStateFarData m B) : 0 < farMinimumLength (m+3) D.h := by
  unfold farMinimumLength
  positivity
theorem base_one (D : JetStateFarData m B) : 1 ≤ (2:ℝ)^D.N := one_le_pow₀ (by norm_num)
theorem list_scale_mono (D : JetStateFarData m B) {C : ℝ} (hCB : C ≤ B) :
    (D.F.card:ℝ)*C*D.Dmask ≤ D.E :=
  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCB (Nat.cast_nonneg _))
    (zero_le_one.trans D.Dmask_one)).trans D.list_scale
theorem collisionTerm_mono (D : JetStateFarData m B) (w₀ : Sphere (m+3))
    {C C' : ℝ} (hC : C ≤ C') (b : ℕ) :
    D.collisionTerm w₀ C b ≤ D.collisionTerm w₀ C' b := by
  unfold collisionTerm
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)) (by positivity)
end JetStateFarData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FarPolicyScales
section
namespace OAI
namespace Falconer
open PlanarFalconer (PolicyDescriptor)
public noncomputable def descriptorListScale (B : ℝ) (N : ℕ) (σ : ℝ) (L : ℕ)
    (F : Finset PolicyDescriptor) : ℝ :=
  (F.card:ℝ)*B*(8*max 1 ((2:ℝ)^L*((2:ℝ)^N)^(-50*σ)))
theorem eventual_descriptor_list_scale (P : ℕ) {B σ : ℝ}
    (hB : 1 ≤ B) (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L : ℕ, ∀ F : Finset PolicyDescriptor,
      F.card ≤ (N+1)^P →
      4 ≤ descriptorDerivativeScale N σ L ∧
      2*(descriptorListScale B N σ L F+1) ≤ descriptorDerivativeScale N σ L := by
  obtain ⟨N₁,hcount⟩ := descriptor_count_subpower P (half_pos hσ)
  obtain ⟨N₂,hconstant⟩ := Regularization.fixed_constant_absorbed (half_pos hσ) (32*B)
  obtain ⟨N₃,hfour⟩ := Regularization.fixed_constant_absorbed hσ 4
  refine ⟨max (max N₁ N₂) N₃,?_⟩
  intro N hN L F hcard
  have h₁ := hcount N ((le_max_left _ _).trans ((le_max_left _ _).trans hN)) F hcard
  have h₂ := hconstant N ((le_max_right _ _).trans ((le_max_left _ _).trans hN))
  have h₃ := hfour N ((le_max_right _ _).trans hN)
  let W := max 1 ((2:ℝ)^L*((2:ℝ)^N)^(-50*σ))
  have hW : 1 ≤ W := le_max_left _ _
  have hprod : (F.card:ℝ)*(32*B) ≤ ((2:ℝ)^N)^σ := by
    calc
      _ ≤ ((2:ℝ)^N)^(σ/2)*((2:ℝ)^N)^(σ/2) :=
        mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hscale : 4 ≤ descriptorDerivativeScale N σ L := by
    exact h₃.trans (le_mul_of_one_le_right (by positivity) hW)
  have hlist : descriptorListScale B N σ L F ≤ descriptorDerivativeScale N σ L/4 := by
    have hh := mul_le_mul_of_nonneg_right hprod (show 0 ≤ W from zero_le_one.trans hW)
    change (F.card:ℝ)*B*(8*W) ≤ ((2:ℝ)^N)^σ*W/4
    nlinarith
  exact ⟨hscale,by linarith⟩
theorem eventual_far_split_scales (d : ℕ) {σ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L h t : ℕ, L ≤ N → h ≤ t →
      20*σ*(N:ℝ) ≤ (t:ℝ)-h → 2*(L:ℝ) ≤ (t:ℝ)-h →
      ∀ D : ℝ, 1 ≤ D → D ≤ descriptorDerivativeScale N σ L →
      h+6 ≤ t ∧ D ≤ ((2:ℝ)^N)^2 ∧
      D^2 ≤ (2:ℝ)^((t:ℝ)-(h+6:ℕ)) ∧
      D^2 ≤ (2:ℝ)^t*farMinimumLength d h ∧
      ((2:ℝ)^N)^(16*σ) ≤ (2:ℝ)^t*farMinimumLength d h ∧
      1 ≤ ((2:ℝ)^t/4)*farMinimumLength d h ∧
      D^2/(((2:ℝ)^t/4)*farMinimumLength d h) ≤ ((2:ℝ)^N)^(-16*σ) := by
  obtain ⟨N₀,hlarge⟩ := Regularization.fixed_constant_absorbed (by positivity : 0 < 18*σ) 64
  refine ⟨N₀,?_⟩
  intro N hN L h t hLN hht hgap hlength D hD hDs
  let R := (2:ℝ)^N
  let gap : ℝ := (t:ℝ)-h
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hRp : 0 < R := by dsimp [R]; positivity
  have hσN : 0 ≤ σ*(N:ℝ) := mul_nonneg hσ.le (Nat.cast_nonneg _)
  have hrat := descriptorDerivativeScale_inverse_ratio N L hσ.le hgap
    (show (L:ℝ) ≤ gap/2+σ*(N:ℝ) by dsimp [gap]; linarith)
  have hratD : D^2/(2:ℝ)^gap ≤ R^(-18*σ) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hD) hDs 2)
      (by positivity)).trans hrat
  have h64 : (64:ℝ) ≤ R^(18*σ) := hlarge N hN
  have h18 : R^(18*σ) ≤ (2:ℝ)^gap := by
    rw [show R^(18*σ) = (2:ℝ)^((N:ℝ)*(18*σ)) from
      (Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) N (18*σ)).symm]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    dsimp [gap]
    nlinarith
  have hgap6 : (6:ℝ) ≤ gap := by
    apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp
    exact (le_of_eq (by norm_num)).trans (h64.trans h18)
  have hht6 : h+6 ≤ t := by
    have hh : (h:ℝ)+6 ≤ t := by dsimp [gap] at hgap6; linarith
    exact_mod_cast hh
  have hsmall : R^(-18*σ) ≤ (64:ℝ)⁻¹ := by
    rw [show -18*σ = -(18*σ) by ring,Real.rpow_neg hRp.le]
    exact (inv_le_inv₀ (by positivity : 0 < R^(18*σ)) (by norm_num : (0:ℝ) < 64)).mpr h64
  have hband : D^2 ≤ (2:ℝ)^((t:ℝ)-(h+6:ℕ)) := by
    have hh := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^gap)).mp (hratD.trans hsmall)
    have he : (2:ℝ)^((t:ℝ)-(h+6:ℕ)) = (2:ℝ)^gap/64 := by
      rw [Nat.cast_add,Nat.cast_ofNat,show (t:ℝ)-((h:ℝ)+6) = gap-6 by dsimp [gap]; ring,
        Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
      norm_num
    rw [he]
    nlinarith
  have hden : ((2:ℝ)^t/4)*farMinimumLength d h = ((d:ℝ)+1)*(2:ℝ)^gap := by
    unfold farMinimumLength
    rw [← Real.rpow_natCast (2:ℝ) t]
    calc
      _ = ((d:ℝ)+1)*((2:ℝ)^(t:ℝ)*(2:ℝ)^(-(h:ℝ))) := by ring
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]; rfl
  have hdenle : (2:ℝ)^gap ≤ ((2:ℝ)^t/4)*farMinimumLength d h := by
    rw [hden]
    exact le_mul_of_one_le_left (by positivity)
      (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  have hratioOne : R^(-18*σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
  have hDsquare : D^2 ≤ (2:ℝ)^gap :=
    (div_le_one (by positivity : 0 < (2:ℝ)^gap)).mp (hratD.trans hratioOne)
  have hlargeD : D^2 ≤ (2:ℝ)^t*farMinimumLength d h := by
    have hp : 0 ≤ (2:ℝ)^t*farMinimumLength d h := by unfold farMinimumLength; positivity
    exact (hDsquare.trans hdenle).trans (by linarith)
  have hfreq : R^(16*σ) ≤ (2:ℝ)^gap := by
    apply (Real.rpow_le_rpow_of_exponent_le hR (by linarith : 16*σ ≤ 18*σ)).trans h18
  have hfreqLarge : R^(16*σ) ≤ (2:ℝ)^t*farMinimumLength d h := by
    have hp : 0 ≤ (2:ℝ)^t*farMinimumLength d h := by unfold farMinimumLength; positivity
    exact (hfreq.trans hdenle).trans (by linarith)
  have hone : 1 ≤ ((2:ℝ)^t/4)*farMinimumLength d h :=
    (one_le_pow₀ hD).trans (hDsquare.trans hdenle)
  refine ⟨hht6,hDs.trans (descriptorDerivativeScale_le_square N L hσ.le hσ1 hLN),
    hband,hlargeD,hfreqLarge,hone,?_⟩
  exact ((div_le_div_of_nonneg_left (sq_nonneg D) (by positivity) hdenle).trans hratD).trans
    (Real.rpow_le_rpow_of_exponent_le hR (by linarith : -18*σ ≤ -16*σ))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.PolicyJetData
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor remainingPolicyDescriptors descriptorLength)
public structure PolicyJetData (m : ℕ) where
  Q : DyadicCube (m+3)
  unit : Q.side = 1
  ρ : Measure (Space (m+3))
  profile : ℝ → ℝ
  N : ℕ
  s : ℝ
  lam : ℝ
  regular : Regularization.RegularizedProfileData Q ρ N s lam profile
  N_pos : 0 < N
  σ : ℝ
  J : ℕ
  i : ℕ
  q : ℕ
  q_pos : 0 < q
  policy : ℕ → ℝ
  a₀ : ℕ
  t₀ : ℕ
  a : ℕ
  t : ℕ
  base_left : a₀ ≤ a
  base_right : t ≤ t₀
  base_N : t₀ ≤ N
  X : List (Fin (m+3) → Bool)
  Y : List (Fin (m+3) → Bool)
  X_length : X.length = a
  Y_length : Y.length = a
  masks : PolicyDescriptor → Finset (Sphere (m+3))
  separated : ∀ b ∈ remainingPolicyDescriptors policy N q a₀ t₀ a,
    ∀ w ∈ masks b, ∀ z ∈ masks b, w ≠ z →
      descriptorMaskRadius N σ b/2 ≤ dist w z
  Z : ℝ
  Z_pos : 0 < Z
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def list (P : PolicyJetData m) :=
  remainingPolicyDescriptors P.policy P.N P.q P.a₀ P.t₀ P.a
public noncomputable def longest (P : PolicyJetData m) := P.list.sup descriptorLength
public noncomputable def splitDepth (P : PolicyJetData m) :=
  P.t-2*PlanarFalconer.sourceFarBuffer P.N P.longest P.σ
theorem list_card (P : PolicyJetData m) : P.list.card ≤ (P.N+1)^3 :=
  PlanarFalconer.remainingPolicyDescriptors_card P.policy P.q_pos
theorem longest_le_N (P : PolicyJetData m) : P.longest ≤ P.N := by
  apply Finset.sup_le
  intro b hb
  have hbase := (Finset.mem_filter.mp hb).1
  have hh := PlanarFalconer.policyDescriptor_twice_length P.policy P.q_pos hbase
  have := P.base_N
  omega
theorem split_gap (P : PolicyJetData m) (hfar : P.a < P.splitDepth) :
    20*P.σ*(P.N:ℝ) ≤ (P.t:ℝ)-P.splitDepth ∧
      2*(P.longest:ℝ) ≤ (P.t:ℝ)-P.splitDepth := by
  have ht : 2*PlanarFalconer.sourceFarBuffer P.N P.longest P.σ ≤ P.t := by
    change P.a < P.t-2*PlanarFalconer.sourceFarBuffer P.N P.longest P.σ at hfar
    omega
  have he : (P.t:ℝ)-P.splitDepth =
      2*(PlanarFalconer.sourceFarBuffer P.N P.longest P.σ:ℝ) := by
    rw [splitDepth,Nat.cast_sub ht,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [he]
  have hs := PlanarFalconer.sourceFarBuffer_ge_slack P.N P.longest P.σ
  have hl : (P.longest:ℝ) ≤ (PlanarFalconer.sourceFarBuffer P.N P.longest P.σ:ℝ) :=
    Nat.cast_le.mpr (PlanarFalconer.sourceFarBuffer_ge_length P.N P.longest P.σ)
  constructor <;> linarith
public noncomputable def farThreshold (B σ : ℝ) (hB : 1 ≤ B) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (m : ℕ) : ℕ :=
  max (Classical.choose (eventual_descriptor_list_scale 3 hB hσ))
    (Classical.choose (eventual_far_split_scales (m+3) hσ hσ1))
public noncomputable def farData (P : PolicyJetData m) (B : ℝ)
    (hB : 1 ≤ B) (hσ : 0 < P.σ) (hσ1 : P.σ ≤ 1)
    (hN : farThreshold B P.σ hB hσ hσ1 m ≤ P.N)
    (hfar : P.a < P.splitDepth) (loss : ℝ) (hloss : 0 ≤ loss) : JetStateFarData m B := by
  let Dmask := 8*max 1 ((2:ℝ)^P.longest*((2:ℝ)^P.N)^(-50*P.σ))
  let E := descriptorListScale B P.N P.σ P.longest P.list
  have hlist := (Classical.choose_spec (eventual_descriptor_list_scale 3 hB hσ)) P.N
    ((le_max_left _ _).trans hN) P.longest P.list P.list_card
  have hE : 0 ≤ E := by dsimp [E,descriptorListScale]; positivity
  have hD : 1 ≤ 2*(E+1) := by linarith
  have hs := (Classical.choose_spec (eventual_far_split_scales (m+3) hσ hσ1)) P.N
    ((le_max_right _ _).trans hN) P.longest P.splitDepth P.t P.longest_le_N
    (Nat.sub_le _ _) (P.split_gap hfar).1 (P.split_gap hfar).2 (2*(E+1)) hD hlist.2
  refine {
    Q := P.Q, unit := P.unit, ρ := P.ρ, profile := P.profile, N := P.N,
    s := P.s, lam := P.lam, regular := P.regular, N_pos := P.N_pos,
    a := P.a, h := P.splitDepth, t := P.t, ah := hfar.le, ht := hs.1,
    tN := P.base_right.trans P.base_N, σ := P.σ, J := P.J, i := P.i,
    q := P.q, policy := P.policy, X := P.X, Y := P.Y,
    X_length := P.X_length, Y_length := P.Y_length,
    F := P.list, masks := P.masks, separated := P.separated,
    child_list := ?_, Dq := 1, Dmask := Dmask, E := E, Z := P.Z,
    Dq_nonneg := by norm_num, Dmask_one := ?_, Z_pos := P.Z_pos,
    scale_one := hD, mask_scale := ?_, list_scale := le_rfl,
    κ := 16*P.σ, loss := loss, loss_nonneg := hloss,
    scale_upper := hs.2.1, band_scale := hs.2.2.1,
    large_scale := hs.2.2.2.1, large_frequency := hs.2.2.2.2.1,
    shell_one := hs.2.2.2.2.2.1,
    shell_scale := by simpa only [neg_mul] using hs.2.2.2.2.2.2 }
  · intro b hb
    have hab : P.a ≤ b := by have := (Finset.mem_Icc.mp hb).1; omega
    exact PlanarFalconer.minimal_policy_list_survives P.policy P.q_pos
      (P.base_left.trans hab) P.base_right hab
  · have hh : 1 ≤ max 1 ((2:ℝ)^P.longest*((2:ℝ)^P.N)^(-50*P.σ)) := le_max_left _ _
    dsimp [Dmask]
    linarith
  · intro b hb
    exact descriptorMaskRadius_inv_le P.N P.σ b (Finset.le_sup hb)
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.PolicyPositiveBand
section
namespace OAI
namespace Falconer
open Set MeasureTheory
namespace PolicyJetData
variable {m : ℕ}
public def atFrequency (P : PolicyJetData m) (v : ℕ) (hv : v ≤ P.t₀) : PolicyJetData m :=
  { P with t := v, base_right := hv }
public def positiveSuccessor (P : PolicyJetData m) (v : ℕ) (hv : v ≤ P.t₀) (i : ℕ) : PolicyJetData m :=
  { P with
    a₀ := P.a
    t₀ := v
    t := v
    i := i
    base_left := le_rfl
    base_right := le_rfl
    base_N := hv.trans P.base_N
    separated := by
      intro b hb
      apply P.separated b
      obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr
        ⟨PlanarFalconer.policyDescriptorList_mono P.policy P.base_left hv hb,ha⟩ }
theorem root_list (P : PolicyJetData m) (hleft : P.a₀ = P.a) (hright : P.t₀ = P.t) :
    P.list = PlanarFalconer.policyDescriptorList P.policy P.N P.q P.a P.t := by
  unfold list PlanarFalconer.remainingPolicyDescriptors
  rw [hleft,hright]
  apply Finset.filter_eq_self.mpr
  intro b hb
  exact PlanarFalconer.policyDescriptor_anchor_gt_left P.policy P.q_pos hb
public noncomputable def positiveCount (P : PolicyJetData m) (w₀ : Sphere (m+3)) : ℝ :=
  (positiveCollisionCount w₀ P.Q P.ρ (fun u => P.profile (u/P.N)) P.policy
    P.N P.σ P.J P.i P.q P.a P.t P.X P.Y).toReal
public noncomputable def maskedLaw (P : PolicyJetData m) (w₀ : Sphere (m+3)) : Measure ℝ :=
  maskedCellDistance w₀ P.Q P.ρ P.profile P.N P.σ P.J P.i P.a P.list
    P.masks (P.Q.descendant P.X) (P.Q.descendant P.Y)
end PolicyJetData
theorem exists_policy_positive_band_bound (m : ℕ) {σ : ℝ} (hσ : 0 < σ)
    {J : ℕ} (hJ : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ P : PolicyJetData m, P.σ = σ → P.J = J → N₀ ≤ P.N →
      P.a₀ = P.a → P.t₀ = P.t → P.a ≤ P.t →
      (∀ b ∈ P.list, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
      ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ ≤
        2000*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side →
      ∀ (w₀ : Sphere (m+3)) (D H : ℝ), 0 ≤ D → 0 ≤ H →
      (∀ v ∈ Finset.Ioc P.a P.t, σ*P.N ≤ (P.t:ℝ)-v →
        (positiveCollisionCount w₀ P.Q P.ρ (fun u => P.profile (u/P.N)) P.policy
          P.N P.σ P.J (P.i+1) P.q P.a v P.X P.Y).toReal ≤ D) →
      (∀ v ∈ Finset.Ioc P.a P.t, (P.t:ℝ)-v < σ*P.N →
        (2:ℝ)^(-(P.a:ℝ))*(∫ r in Icc ((2:ℝ)^((v:ℝ)-1)) ((2:ℝ)^((v:ℝ)+1)),
          ‖charFun (P.maskedLaw w₀) r‖^2) ≤ H) →
      P.positiveCount w₀ ≤ C*(1+2*(P.N:ℝ))*
        (((2:ℝ)^P.N)^(4*(((m+3:ℕ):ℝ)+1)*P.lam)+D+H) := by
  obtain ⟨C₀,hC₀,N₀,hfourier⟩ := uniform_policy_prefix_lowpass (m+3) (by omega) hσ hJ
  let c : ℝ := 32*PlanarFalconer.binKernelConstant.toReal
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨C₀*(1+c),by positivity,N₀,?_⟩
  intro P hσP hJP hN hleft hright hat hcover hlo hhi w₀ D H hD hH hlow hhigh
  let := P.regular.probability
  have htN : P.t ≤ P.N := by rw [← hright]; exact P.base_N
  have hlist := P.root_list hleft hright
  have hcover' : ∀ b ∈ PlanarFalconer.policyDescriptorList P.policy P.N P.q P.a P.t,
      ∀ w : Sphere (m+3), ∃ c ∈ P.masks b, dist w c ≤ descriptorMaskRadius P.N P.σ b/2 := by
    simpa only [← hlist] using hcover
  have hsep : ∀ᵐ z ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
      (P.ρ.restrict (P.Q.descendant P.Y).carrier), 1 ≤ dist z.1 z.2*(2:ℝ)^P.a := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (P.Q.descendant P.X).measurable),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (P.Q.descendant P.Y).measurable)] with z hx hy
    have hb := separated_cell_distance_bounds P.Q P.unit P.a P.X P.Y
      P.X_length P.Y_length hlo hhi hx hy
    exact (by have := Nat.cast_nonneg (α := ℝ) (m+3); nlinarith :
      (1:ℝ) ≤ 100*(((m+3:ℕ):ℝ)+1)).trans hb.1
  let := maskedCellDistance_finite w₀ P.Q P.ρ P.profile P.N P.σ P.J P.i P.a
    P.list P.masks hcover (by omega) (by norm_num : (0:ℝ) < 1)
    (P.Q.descendant P.X) (P.Q.descendant P.Y) hsep
  have hlaw : P.maskedLaw w₀ = policyMaskedDistance w₀ P.Q P.ρ P.profile P.policy
      P.N P.σ P.J P.i P.q P.a P.t P.masks (P.Q.descendant P.X) (P.Q.descendant P.Y) := by
    unfold PolicyJetData.maskedLaw policyMaskedDistance
    rw [hlist]
  let : IsFiniteMeasure (P.maskedLaw w₀) := by unfold PolicyJetData.maskedLaw; infer_instance
  let : IsFiniteMeasure (policyMaskedDistance w₀ P.Q P.ρ P.profile P.policy
      P.N P.σ P.J P.i P.q P.a P.t P.masks (P.Q.descendant P.X) (P.Q.descendant P.Y)) := by
    rw [← hlaw]; infer_instance
  let F : ℝ := ((2:ℝ)^P.N)^(4*(((m+3:ℕ):ℝ)+1)*P.lam)
  let B : ℝ := F+D+H
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hFB : F ≤ B := by dsimp [B]; linarith
  have hDB : D ≤ B := by dsimp [B]; linarith
  have hHB : H ≤ B := by dsimp [B]; linarith
  have hbase := policy_masked_distance_low_frequency w₀ P.Q P.ρ P.regular P.policy
    P.σ P.J P.i P.q P.a P.t (hat.trans htN) hat P.masks hcover' (by omega)
    P.X P.Y P.X_length P.Y_length hsep
  have hbase' : (2:ℝ)^(-(P.a:ℝ))*(∫ r in Icc (-((2:ℝ)^P.a)) ((2:ℝ)^P.a),
      ‖charFun (P.maskedLaw w₀) r‖^2) ≤ (1+c)*B := by
    rw [hlaw]
    have hp : (2:ℝ)^(-(P.a:ℝ)) = 1/(2:ℝ)^P.a := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
    rw [hp]
    exact hbase.trans (by change c*F ≤ _; nlinarith [mul_nonneg hc (sub_nonneg.mpr hFB)])
  have hshell : ∀ v ∈ Finset.Ioc P.a P.t,
      (2:ℝ)^(-(P.a:ℝ))*(∫ r in Icc ((2:ℝ)^((v:ℝ)-1)) ((2:ℝ)^v),
        ‖charFun (P.maskedLaw w₀) r‖^2) ≤ (1+c)*B := by
    intro v hv
    by_cases hgap : σ*P.N ≤ (P.t:ℝ)-v
    · have hb := policy_masked_distance_low_band w₀ P.Q P.ρ P.profile P.policy P.N P.σ
        P.J P.i P.q P.a P.t v (Finset.mem_Ioc.mp hv).1.le (Finset.mem_Ioc.mp hv).2
        P.masks hcover' (by omega) P.X P.Y hsep
      have hsmall := mul_le_mul_of_nonneg_left (PlanarFalconer.fourier_shell_le_band (P.maskedLaw w₀) v)
        (show 0 ≤ (2:ℝ)^(-(P.a:ℝ)) by positivity)
      have hp : (2:ℝ)^(-(P.a:ℝ)) = 1/(2:ℝ)^P.a := by
        rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
      rw [hlaw,hp] at hsmall
      have hb' : _ ≤ (1+c)*B := (hsmall.trans hb).trans (by
        have hh := hlow v hv hgap
        change c*_ ≤ (1+c)*B
        nlinarith [mul_nonneg hc (sub_nonneg.mpr (hh.trans hDB))])
      simpa only [hlaw,hp] using hb'
    · exact (mul_le_mul_of_nonneg_left (PlanarFalconer.fourier_shell_le_expanded (P.maskedLaw w₀) v)
        (show 0 ≤ (2:ℝ)^(-(P.a:ℝ)) by positivity)).trans
        ((hhigh v hv (lt_of_not_ge hgap)).trans (by nlinarith [mul_nonneg hc hB]))
  have hband := PlanarFalconer.finite_fourier_band_bound (P.maskedLaw w₀) hat htN
    (mul_nonneg (by positivity) hB) hbase' hshell
  have hf := hfourier P.N hN w₀ P.Q P.unit P.ρ P.profile P.policy P.q P.i P.a P.t
    P.q_pos htN hat P.masks (by simpa only [hσP] using hcover') P.X P.Y
    P.X_length P.Y_length hlo hhi
  rw [← hσP,← hJP,← hlaw] at hf
  have hp : C₀/(2:ℝ)^P.a = C₀*(2:ℝ)^(-(P.a:ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,div_eq_mul_inv]
  rw [hp,mul_assoc] at hf
  apply hf.trans
  convert mul_le_mul_of_nonneg_left hband hC₀.le using 1
  dsimp [B,F]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FarKernelDataEstimates
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open PlanarFalconer (PolicyDescriptor)
 theorem exists_far_data_stationary_band (m K L M : ℕ) (hML : 2*M ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ ∀ B' : ℝ, B ≤ B' →
      ∀ (D : JetStateFarData m B') (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq)
        (w₀ : Sphere (m+3)) (b : ℕ), b ∈ Finset.Icc (D.a+9) (D.h+6) →
      ENNReal.ofReal D.prefactor *
        (∫⁻ z in comparableFarRegion (m+3) D.a D.h ∩ comparableLengthBand (m+3) b,
          ENNReal.ofReal ‖D.stationaryKernel f g w₀ M Ψ z‖ ∂D.originalMeasure) ≤
        D.collisionTerm w₀ (C*(B^K*D.Z⁻¹)^4) b := by
  obtain ⟨B,C,hB,hC,hbound⟩ := exists_jetState_far_band m K L M hML hΨ hs
  refine ⟨B,C,hB,hC,?_⟩
  intro B' hBB D f g w₀ b hb
  have hbr := Finset.mem_Icc.mp hb
  have hfreq := far_band_frequency_mono hbr.2 D.band_scale
  have hh := hbound D.F w₀ D.Q D.unit D.ρ D.profile D.N D.s D.lam D.regular D.N_pos
    D.policy D.σ D.J D.i D.q D.a b D.t (by omega) (by have := D.ht; have := D.tN; omega)
    (by have := D.ht; omega) D.masks (D.child_list b hb) D.separated
    D.Dq D.Dmask D.E D.Z D.Dq_nonneg D.Dmask_one D.Z_pos D.scale_one D.mask_scale
    (D.list_scale_mono hBB) hfreq f g D.X D.Y D.X_length D.Y_length
    (comparableFarRegion (m+3) D.a D.h ∩ comparableLengthBand (m+3) b)
    ((comparableFarRegion_measurable _ _ _).inter (comparableLengthBand_measurable _ _))
    inter_subset_right
  exact hh
 theorem exists_far_data_replacement
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L M : ℕ) (hM : 1 ≤ M) (hML : 2*M+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : Measurable Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ ∀ B' : ℝ, B ≤ B' →
      ∀ (D : JetStateFarData m B'), -D.κ*(M:ℝ)+2*(m+3) ≤ -D.loss →
      ∀ (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq) (w₀ : Sphere (m+3))
        (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3))),
      z ∈ comparableFarRegion (m+3) D.a D.h →
      ‖D.kernel f g w₀ Ψ z-D.stationaryKernel f g w₀ M Ψ z‖ ≤
        C*(B^K*D.Z⁻¹)^4*((2:ℝ)^D.N)^(-D.loss) := by
  obtain ⟨B,C,hB,hC,hbound⟩ := exists_jetState_original_stationary_power hgnomonic hquadratic
    m K L M hM hML hΨ hpos hs hW hΨW
  refine ⟨B,C,hB,hC,?_⟩
  intro B' hBB D horder f g w₀ z hz
  obtain ⟨hd₁,hd₂⟩ := comparableFarRegion_lower hz
  have hregime (d : ℝ) (hd : farMinimumLength (m+3) D.h ≤ d) :=
    shell_regime_of_lower_distance hs (D.t:ℝ) (2*(D.E+D.Dq)) ((2:ℝ)^D.N) D.κ
      (farMinimumLength (m+3) D.h) d D.minimumLength_pos hd
      (by simpa only [Real.rpow_natCast] using D.shell_one)
      (by simpa only [Real.rpow_natCast] using D.shell_scale)
  simpa only [JetStateFarData.kernel,JetStateFarData.stationaryKernel,Real.rpow_natCast] using
    hbound D.F D.Q D.ρ (fun t => D.profile (t/D.N)) D.N D.σ D.J D.i D.masks D.separated
    D.Dq D.Dmask D.E D.Z D.Dq_nonneg D.Dmask_one D.Z_pos D.scale_one D.mask_scale
    (D.list_scale_mono hBB) f g w₀ D.t ((2:ℝ)^D.N) D.κ D.loss D.base_one D.loss_nonneg horder
    D.scale_upper z (fun r hr => ⟨hregime _ hd₁ r hr,hregime _ hd₂ r hr⟩)
 theorem exists_far_data_noncomparable
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L M q : ℕ) (hM : 1 ≤ M) (hML : 2*M+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B H S : ℝ, 1 ≤ B ∧ 0 ≤ H ∧ 0 ≤ S ∧ ∀ B' : ℝ, B ≤ B' →
      ∀ (D : JetStateFarData m B'), D.loss ≤ D.κ*(((m+2:ℕ):ℝ)/2+(q:ℝ)) →
      -D.κ*(M:ℝ)+2*(m+3) ≤ -D.loss →
      ∀ (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq) (w₀ : Sphere (m+3))
        (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3))),
      z ∈ leftNoncomparableFar (m+3) D.a D.h ∪ rightNoncomparableFar (m+3) D.a D.h →
      let C₁ := (B^K*D.Z⁻¹)^2
      let C₂ := ((descriptorJetBound (m+3) K)^K*D.Z⁻¹)^2
      let V := (sphereMeasure (m+3)).real univ
      ‖D.kernel f g w₀ Ψ z‖ ≤
        (H*C₁*C₂*V*(2:ℝ)^q+4*W*S*C₁*(2*(max C₁ C₂*V)+S*C₁))*((2:ℝ)^D.N)^(-D.loss) := by
  obtain ⟨B,H,S,hB,hH,hS,hbound⟩ := exists_jetState_noncomparable_original_pointwise
    hgnomonic hquadratic m K L M q hM hML hΨ hpos hs hW hΨW
  refine ⟨B,H,S,hB,hH,hS,?_⟩
  intro B' hBB D hloss horder f g w₀ z hz
  have apply_bound (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq)
      (z : (Space (m+3) × Space (m+3)) × (Space (m+3) × Space (m+3)))
      (hd : farMinimumLength (m+3) D.h ≤ dist z.1.1 z.1.2)
      (hsep : 2*dist z.2.1 z.2.2 ≤ dist z.1.1 z.1.2) :=
    hbound D.F D.F D.Q D.ρ (fun t => D.profile (t/D.N)) D.N D.σ D.J D.i D.masks
      D.separated D.separated D.Dq D.Dmask D.E D.Z D.Z D.Dq_nonneg D.Dmask_one
      D.Z_pos D.Z_pos D.scale_one D.mask_scale (D.list_scale_mono hBB) f g w₀
      D.t ((2:ℝ)^D.N) D.κ D.loss D.base_one D.loss_nonneg hloss horder D.scale_upper z
      (D.minimumLength_pos.trans_le hd) hsep
      (by simpa only [Real.rpow_natCast] using (D.large_scale.trans
        (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2:ℝ)^D.t))))
      (by simpa only [Real.rpow_natCast] using (D.large_frequency.trans
        (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2:ℝ)^D.t))))
      (shell_regime_of_lower_distance hs D.t (2*(D.E+D.Dq)) ((2:ℝ)^D.N) D.κ
        (farMinimumLength (m+3) D.h) _ D.minimumLength_pos hd
        (by simpa only [Real.rpow_natCast] using D.shell_one)
        (by simpa only [Real.rpow_natCast] using D.shell_scale))
  rcases hz with hz | hz
  · exact apply_bound f g z (leftNoncomparableFar_lower hz) hz.2.le
  · have hh := apply_bound g f (z.2,z.1) (rightNoncomparableFar_lower hz) hz.2.le
    simpa only [JetStateFarData.kernel,jetStateOriginalKernel_swap] using hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.FarIntegralAssembly
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
 theorem far_integral_assembly (d a h : ℕ)
    (μ : Measure ((Space d × Space d) × (Space d × Space d)))
    (f g : ((Space d × Space d) × (Space d × Space d)) → ℂ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hnc : ∀ z ∈ leftNoncomparableFar d a h ∪ rightNoncomparableFar d a h, ‖f z‖ ≤ ε)
    (herr : ∀ z ∈ comparableFarRegion d a h, ‖f z-g z‖ ≤ ε) :
    (∫⁻ z in farDisplacementRegion d a h, ENNReal.ofReal ‖f z‖ ∂μ) ≤
      (∑ b ∈ Finset.Icc (a+9) (h+6),
        ∫⁻ z in comparableFarRegion d a h ∩ comparableLengthBand d b,
          ENNReal.ofReal ‖g z‖ ∂μ) +
      (2+((Finset.Icc (a+9) (h+6)).card:ℝ≥0∞))*ENNReal.ofReal ε*μ univ := by
  have hl : (∫⁻ z in leftNoncomparableFar d a h, ENNReal.ofReal ‖f z‖ ∂μ) ≤
      ENNReal.ofReal ε*μ univ :=
    (lintegral_norm_restrict_le_of_bound μ (leftNoncomparableFar_measurable d a h)
      f (fun z hz => hnc z (Or.inl hz))).trans
      (mul_le_mul' le_rfl (measure_mono (subset_univ _)))
  have hr : (∫⁻ z in rightNoncomparableFar d a h, ENNReal.ofReal ‖f z‖ ∂μ) ≤
      ENNReal.ofReal ε*μ univ :=
    (lintegral_norm_restrict_le_of_bound μ (rightNoncomparableFar_measurable d a h)
      f (fun z hz => hnc z (Or.inr hz))).trans
      (mul_le_mul' le_rfl (measure_mono (subset_univ _)))
  have hb (b : ℕ) :
      (∫⁻ z in comparableFarRegion d a h ∩ comparableLengthBand d b,
        ENNReal.ofReal ‖f z‖ ∂μ) ≤
      (∫⁻ z in comparableFarRegion d a h ∩ comparableLengthBand d b,
        ENNReal.ofReal ‖g z‖ ∂μ) + ENNReal.ofReal ε*μ univ :=
    (lintegral_norm_replacement μ
      ((comparableFarRegion_measurable d a h).inter (comparableLengthBand_measurable d b))
      f g hε (fun z hz => herr z hz.1)).trans
      (add_le_add le_rfl (mul_le_mul' le_rfl (measure_mono (subset_univ _))))
  apply (lintegral_far_split_bands d a h μ (fun z => ENNReal.ofReal ‖f z‖)).trans
  calc
    _ ≤ ENNReal.ofReal ε*μ univ+ENNReal.ofReal ε*μ univ+
        ∑ b ∈ Finset.Icc (a+9) (h+6),
          ((∫⁻ z in comparableFarRegion d a h ∩ comparableLengthBand d b,
            ENNReal.ofReal ‖g z‖ ∂μ)+ENNReal.ofReal ε*μ univ) :=
      add_le_add (add_le_add hl hr) (Finset.sum_le_sum (fun b _ => hb b))
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const,nsmul_eq_mul]
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FarDataBound
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
 theorem exists_far_data_bound
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L M q : ℕ) (hM : 1 ≤ M) (hML : 2*M+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B C Cerr : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ 0 ≤ Cerr ∧
      ∀ (D : JetStateFarData m B), D.loss ≤ D.κ*(((m+2:ℕ):ℝ)/2+(q:ℝ)) →
      -D.κ*(M:ℝ)+2*(m+3) ≤ -D.loss →
      ∀ (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq) (w₀ : Sphere (m+3)),
      ENNReal.ofReal D.prefactor *
        (∫⁻ z in farDisplacementRegion (m+3) D.a D.h,
          ENNReal.ofReal ‖D.kernel f g w₀ Ψ z‖ ∂D.originalMeasure) ≤
        (∑ b ∈ Finset.Icc (D.a+9) (D.h+6), D.collisionTerm w₀ (C*(B^K*D.Z⁻¹)^4) b) +
        ENNReal.ofReal D.prefactor *
          (2+((Finset.Icc (D.a+9) (D.h+6)).card:ℝ≥0∞)) *
          ENNReal.ofReal (Cerr*(B^K*D.Z⁻¹)^4*((2:ℝ)^D.N)^(-D.loss))*D.originalMeasure univ := by
  obtain ⟨B₁,C₁,hB₁,hC₁,hstationary⟩ := exists_far_data_stationary_band m K L M (by omega) hΨ hs
  obtain ⟨B₂,C₂,hB₂,hC₂,hreplace⟩ := exists_far_data_replacement hgnomonic hquadratic
    m K L M hM hML hΨ.continuous.measurable hpos hs hW hΨW
  obtain ⟨B₃,H,S,hB₃,hH,hS,hnoncomp⟩ := exists_far_data_noncomparable hgnomonic hquadratic
    m K L M q hM hML hΨ hpos hs hW hΨW
  let B := max (max B₁ B₂) (max B₃ (descriptorJetBound (m+3) K))
  let V := (sphereMeasure (m+3)).real univ
  let Cnc := H*V*(2:ℝ)^q+4*W*S*(2*V+S)
  let Cerr := max Cnc C₂
  have hB₁B : B₁ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB₂B : B₂ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hB₃B : B₃ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBB : descriptorJetBound (m+3) K ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hCnc : 0 ≤ Cnc := by dsimp [Cnc,V]; positivity
  have hCerr : 0 ≤ Cerr := hCnc.trans (le_max_left _ _)
  refine ⟨B,C₁,Cerr,hB₁.trans hB₁B,hC₁,hCerr,?_⟩
  intro D hloss horder f g w₀
  let ε := Cerr*(B^K*D.Z⁻¹)^4*((2:ℝ)^D.N)^(-D.loss)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hnc : ∀ z ∈ leftNoncomparableFar (m+3) D.a D.h ∪
      rightNoncomparableFar (m+3) D.a D.h, ‖D.kernel f g w₀ Ψ z‖ ≤ ε := by
    intro z hz
    have ht := hnoncomp B hB₃B D hloss horder f g w₀ z hz
    have hc := noncomparable_coefficient_common hH hW hS
      (show 0 ≤ V from measureReal_nonneg)
      (sq_nonneg (B₃^K*D.Z⁻¹)) (sq_nonneg ((descriptorJetBound (m+3) K)^K*D.Z⁻¹))
      (sq_nonneg (B^K*D.Z⁻¹)) (show 0 ≤ (2:ℝ)^q by positivity)
      (normalized_jet_bound_mono (zero_le_one.trans hB₃) hB₃B D.Z_pos K 2)
      (normalized_jet_bound_mono (zero_le_one.trans (descriptorJetBound_one_le _ _)) hBB D.Z_pos K 2)
    have hc' := hc.trans_eq (show
        (H*V*(2:ℝ)^q+4*W*S*(2*V+S))*((B^K*D.Z⁻¹)^2)^2 =
          Cnc*(B^K*D.Z⁻¹)^4 by dsimp [Cnc]; ring)
    exact ht.trans ((mul_le_mul_of_nonneg_right hc' (by positivity)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left Cnc C₂) (by positivity)) (by positivity)))
  have herr : ∀ z ∈ comparableFarRegion (m+3) D.a D.h,
      ‖D.kernel f g w₀ Ψ z-D.stationaryKernel f g w₀ M Ψ z‖ ≤ ε := by
    intro z hz
    apply (hreplace B hB₂B D horder f g w₀ z hz).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul (le_max_right Cnc C₂)
      (normalized_jet_bound_mono (zero_le_one.trans hB₂) hB₂B D.Z_pos K 4)
      (by positivity) hCerr
  have hsband (b : ℕ) (hb : b ∈ Finset.Icc (D.a+9) (D.h+6)) :
      ENNReal.ofReal D.prefactor *
        (∫⁻ z in comparableFarRegion (m+3) D.a D.h ∩ comparableLengthBand (m+3) b,
          ENNReal.ofReal ‖D.stationaryKernel f g w₀ M Ψ z‖ ∂D.originalMeasure) ≤
        D.collisionTerm w₀ (C₁*(B^K*D.Z⁻¹)^4) b :=
    (hstationary B hB₁B D f g w₀ b hb).trans
      (D.collisionTerm_mono w₀
        (mul_le_mul_of_nonneg_left (normalized_jet_bound_mono (zero_le_one.trans hB₁)
          hB₁B D.Z_pos K 4) hC₁) b)
  have hf := far_integral_assembly (m+3) D.a D.h D.originalMeasure
    (D.kernel f g w₀ Ψ) (D.stationaryKernel f g w₀ M Ψ) hε hnc herr
  apply (mul_le_mul' (le_refl (ENNReal.ofReal D.prefactor)) hf).trans
  rw [mul_add,Finset.mul_sum]
  apply add_le_add
  · exact Finset.sum_le_sum hsband
  · exact le_of_eq (by dsimp [ε]; ring)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.FarAngularStep
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace JetStateFarData
variable {m : ℕ} {B : ℝ}
public noncomputable def energy (D : JetStateFarData m B) {K L : ℕ}
    (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq) (Ψ : ℝ → ℝ) : ℝ :=
  jetStateEnergy D.Q D.ρ (fun t => D.profile (t/D.N)) D.N D.σ D.J D.i D.masks D.Z
    (D.ρ.restrict (D.Q.descendant D.X).carrier) (D.ρ.restrict (D.Q.descendant D.Y).carrier)
    (profileModelMass D.profile D.N D.a) (profileModelMass D.profile D.N D.a) D.a D.t Ψ f g
public noncomputable def nearBound (D : JetStateFarData m B) (K L : ℕ) (Ψ : ℝ → ℝ) : ℝ :=
  ((2*(10*((m+3)+1))+1)^(2*(m+3)):ℕ) *
    ((2:ℝ)^D.N)^(-2*(profileExcess (d := m+3) D.profile D.N D.h-
      profileExcess (d := m+3) D.profile D.N D.a)+4*(((m+3:ℕ):ℝ)+1)*D.lam)*
    (((descriptorJetBound (m+3) K)^K)^2*((descriptorJetBound (m+3) K)^K)^2*
      childJetStateMaximum (m+1) K L D.Dq (D.F.filter (fun b => D.h < PlanarFalconer.descriptorAnchor b))
        D.Q D.ρ (fun t => D.profile (t/D.N)) D.N D.σ D.J D.i D.masks D.Z D.X D.Y (D.h-D.a)
        (profileModelMass D.profile D.N D.h) D.h D.t Ψ)
end JetStateFarData
 theorem exists_far_angular_step
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L M q : ℕ) (hM : 1 ≤ M) (hML : 2*M+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B C Cerr : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ 0 ≤ Cerr ∧
      ∀ (D : JetStateFarData m B), D.loss ≤ D.κ*(((m+2:ℕ):ℝ)/2+(q:ℝ)) →
      -D.κ*(M:ℝ)+2*(m+3) ≤ -D.loss →
      ∀ (f g : DescriptorJetSymbol (m+1) K L D.F D.Dq) (w₀ : Sphere (m+3)),
      ENNReal.ofReal (D.energy f g Ψ) ≤ ENNReal.ofReal (D.nearBound K L Ψ) +
        (∑ b ∈ Finset.Icc (D.a+9) (D.h+6), D.collisionTerm w₀ (C*(B^K*D.Z⁻¹)^4) b) +
        ENNReal.ofReal D.prefactor *
          (2+((Finset.Icc (D.a+9) (D.h+6)).card:ℝ≥0∞)) *
          ENNReal.ofReal (Cerr*(B^K*D.Z⁻¹)^4*((2:ℝ)^D.N)^(-D.loss))*D.originalMeasure univ := by
  obtain ⟨B,C,Cerr,hB,hC,hCerr,hfar⟩ := exists_far_data_bound hgnomonic hquadratic
    m K L M q hM hML hΨ hpos hs hW hΨW
  refine ⟨B,C,Cerr,hB,hC,hCerr,?_⟩
  intro D hloss horder f g w₀
  let := D.regular.probability
  have htail (s : ℝ) (hs4 : 4 < s) : Ψ s = 0 := by
    by_contra hn
    have hh := (hs s hn).2
    linarith
  let := PlanarFalconer.sourceAngularShellMeasure_finite (D.t:ℝ) Ψ hW hΨW htail
  have hnear := profile_near_jetState D.Q D.unit D.ρ D.regular D.N_pos D.σ D.J D.i
    D.masks D.separated D.Z_pos D.ah (show D.h ≤ D.N by have := D.ht; have := D.tN; omega)
    D.X D.Y D.X_length D.Y_length D.t Ψ f g
  have hfull := jetState_energy_near_original_far f g w₀ D.Q D.unit D.ρ D.profile D.N D.σ
    D.J D.i D.masks D.separated D.separated D.Z_pos D.ah D.X D.Y D.X_length D.Y_length D.t Ψ
  have he := hfull.trans (add_le_add (ENNReal.ofReal_le_ofReal hnear)
    (hfar D hloss horder f g w₀))
  simpa only [JetStateFarData.energy,JetStateFarData.nearBound,JetStateFarData.prefactor,
    JetStateFarData.originalMeasure,JetStateFarData.kernel,add_assoc,Nat.reduceAdd] using he
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FarEnvelope
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace JetStateFarData
variable {m : ℕ} {B : ℝ}
public noncomputable def envelope (D : JetStateFarData m B) (K L : ℕ) (Ψ : ℝ → ℝ) : ℝ :=
  jetStateEnvelope (m+1) K L D.Dq D.F D.F D.Q D.ρ (fun t => D.profile (t/D.N))
    D.N D.σ D.J D.i D.masks D.Z
    (D.ρ.restrict (D.Q.descendant D.X).carrier) (D.ρ.restrict (D.Q.descendant D.Y).carrier)
    (profileModelMass D.profile D.N D.a) (profileModelMass D.profile D.N D.a) D.a D.t Ψ
theorem envelope_le_of_energy_le (D : JetStateFarData m B) (K L : ℕ) (Ψ : ℝ → ℝ)
    {H : ℝ≥0∞} (h : ∀ f g : DescriptorJetSymbol (m+1) K L D.F D.Dq,
      ENNReal.ofReal (D.energy f g Ψ) ≤ H) : ENNReal.ofReal (D.envelope K L Ψ) ≤ H := by
  by_cases htop : H = ⊤
  · simp only [htop,le_top]
  apply ENNReal.ofReal_le_of_le_toReal
  apply csSup_le (show (jetStateValues (m+1) K L D.Dq D.F D.F D.Q D.ρ
      (fun t => D.profile (t/D.N)) D.N D.σ D.J D.i D.masks D.Z
      (D.ρ.restrict (D.Q.descendant D.X).carrier) (D.ρ.restrict (D.Q.descendant D.Y).carrier)
      (profileModelMass D.profile D.N D.a) (profileModelMass D.profile D.N D.a)
      D.a D.t Ψ).Nonempty from ⟨0,Or.inl rfl⟩)
  intro r hr
  rcases hr with rfl | ⟨f,g,rfl⟩
  · exact ENNReal.toReal_nonneg
  · exact (ENNReal.ofReal_le_iff_le_toReal htop).mp (h f g)
public noncomputable def farError (D : JetStateFarData m B) (K : ℕ) (Cerr : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal D.prefactor *
    (2+((Finset.Icc (D.a+9) (D.h+6)).card:ℝ≥0∞)) *
    ENNReal.ofReal (Cerr*(B^K*D.Z⁻¹)^4*((2:ℝ)^D.N)^(-D.loss))*D.originalMeasure univ
end JetStateFarData
theorem exists_far_envelope_step
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m K L M q : ℕ) (hM : 1 ≤ M) (hML : 2*M+(m+2)+1 ≤ L)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ s, 0 ≤ Ψ s)
    (hs : ∀ s, Ψ s ≠ 0 → s ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ s, Ψ s ≤ W) :
    ∃ B C Cerr : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ 0 ≤ Cerr ∧
      ∀ (D : JetStateFarData m B), D.loss ≤ D.κ*(((m+2:ℕ):ℝ)/2+(q:ℝ)) →
      -D.κ*(M:ℝ)+2*(m+3) ≤ -D.loss → ∀ w₀ : Sphere (m+3),
      ENNReal.ofReal (D.envelope K L Ψ) ≤ ENNReal.ofReal (D.nearBound K L Ψ) +
        (∑ b ∈ Finset.Icc (D.a+9) (D.h+6), D.collisionTerm w₀ (C*(B^K*D.Z⁻¹)^4) b) +
        D.farError K Cerr := by
  obtain ⟨B,C,Cerr,hB,hC,hCerr,hstep⟩ := exists_far_angular_step hgnomonic hquadratic
    m K L M q hM hML hΨ hpos hs hW hΨW
  refine ⟨B,C,Cerr,hB,hC,hCerr,?_⟩
  intro D hloss horder w₀
  apply D.envelope_le_of_energy_le
  intro f g
  exact hstep D hloss horder f g w₀
namespace PolicyJetData
variable {m : ℕ}
public noncomputable def envelope (P : PolicyJetData m) (K L : ℕ) (Ψ : ℝ → ℝ) : ℝ :=
  jetStateEnvelope (m+1) K L 1 P.list P.list P.Q P.ρ (fun t => P.profile (t/P.N))
    P.N P.σ P.J P.i P.masks P.Z
    (P.ρ.restrict (P.Q.descendant P.X).carrier) (P.ρ.restrict (P.Q.descendant P.Y).carrier)
    (profileModelMass P.profile P.N P.a) (profileModelMass P.profile P.N P.a) P.a P.t Ψ
 theorem farData_envelope (P : PolicyJetData m) (B : ℝ) (hB : 1 ≤ B)
    (hσ : 0 < P.σ) (hσ1 : P.σ ≤ 1)
    (hN : farThreshold B P.σ hB hσ hσ1 m ≤ P.N)
    (hfar : P.a < P.splitDepth) (loss : ℝ) (hloss : 0 ≤ loss)
    (K L : ℕ) (Ψ : ℝ → ℝ) :
    (P.farData B hB hσ hσ1 hN hfar loss hloss).envelope K L Ψ = P.envelope K L Ψ := rfl
end PolicyJetData
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.InverseScale
section
namespace OAI
namespace Falconer
open NormedSpace
open scoped ContDiff
theorem exists_displacement_inverse_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {κ T : ℝ} (hκ : 0 < κ) :
    ∃ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ R D : ℝ, 1 ≤ R → 1 ≤ D → D ≤ R^2 →
      ∀ (z : Space (m+3)), z ≠ 0 →
      ‖normalize z-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 →
      ∀ B : Space (m+3) → ℂ, ContDiff ℝ ∞ B →
      ∀ C : ℝ, 0 ≤ C →
      (∀ j ≤ 2*(J+1)+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ r : ℝ, 1 ≤ r*‖z‖ → D^2/(r*‖z‖) ≤ R^(-κ) →
      ‖(((r*‖z‖)^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*inverseDisplacementSum m J r z B -
        Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z)‖ ≤ A*C*R^(-T) := by
  obtain ⟨L,hL,hscale⟩ := exists_stationary_remainder_order (m+1) (κ := κ) (T := T) hκ
  let J := L-1
  have hJL : J+1 = L := by dsimp [J]; omega
  obtain ⟨A,hA,hAb⟩ := displacement_inverse_expansion hgnomonic hquadratic m J
  refine ⟨J,A,hA,?_⟩
  intro R D hR hD hDu z hz he B hB C hC hb r hr hratio
  have hh := hAb z hz he B hB C D hC hD hb r hr
  have ht := hscale R D (r*‖z‖) hR (zero_le_one.trans hD)
    (zero_lt_one.trans_le hr) hDu hratio
  have hs : (r*‖z‖)^(-((J+1 : ℕ) : ℝ))*D^(2*(J+1)+(m+2)+1) ≤ R^(-T) := by
    simpa only [hJL,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,inv_pow,
      Nat.add_assoc] using ht
  apply hh.trans
  calc
    _ = A*C*((r*‖z‖)^(-((J+1 : ℕ) : ℝ))*D^(2*(J+1)+(m+2)+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg hA hC)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.StationaryWeightCancellation
section
namespace OAI
namespace Falconer
theorem stationary_weighted_inverse_power (n j : ℕ) {r q : ℝ}
    (hr : 0 < r) (hq : 0 < q) :
    q^(-((n : ℝ)/2))*(r*q)^((n : ℝ)/2)*(r*q)^(-(j : ℝ)) =
      r^((n : ℝ)/2)*(r^j)⁻¹*(q^j)⁻¹ := by
  rw [Real.mul_rpow hr.le hq.le,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,
    mul_pow,mul_inv_rev]
  have hbase : q^(-((n : ℝ)/2))*q^((n : ℝ)/2) = 1 := by
    rw [← Real.rpow_add hq,neg_add_cancel,Real.rpow_zero]
  calc
    _ = (q^(-((n : ℝ)/2))*q^((n : ℝ)/2))*r^((n : ℝ)/2)*(r^j)⁻¹*(q^j)⁻¹ := by ring
    _ = _ := by rw [hbase,one_mul]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.WeightedInverse
section
namespace OAI
namespace Falconer
open NormedSpace
open scoped ContDiff
public noncomputable def weightedInverseDisplacementSum (m J : ℕ) (r : ℝ)
    (z : Space (m+3)) (B : Space (m+3) → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (J+1),
    ((r^(((m+2 : ℕ) : ℝ)/2)*(r^j)⁻¹*(‖z‖^j)⁻¹ : ℝ) : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*(r : ℂ)*(inner ℝ (w : Space (m+3)) z : ℂ))*
          localInverseAmplitude m B j w ∂sphereMeasure (m+3)
theorem weightedInverseDisplacementSum_eq (m J : ℕ) {r : ℝ}
    (hr : 0 < r) (z : Space (m+3)) (hz : z ≠ 0) (B : Space (m+3) → ℂ) :
    weightedInverseDisplacementSum m J r z B =
      ((‖z‖^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ) *
        (((r*‖z‖)^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ) *
          inverseDisplacementSum m J r z B := by
  unfold weightedInverseDisplacementSum inverseDisplacementSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,
    stationary_weighted_inverse_power (m+2) j hr (norm_pos_iff.mpr hz)]
theorem exists_weighted_displacement_inverse_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {κ T : ℝ} (hκ : 0 < κ) :
    ∃ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ R D : ℝ, 1 ≤ R → 1 ≤ D → D ≤ R^2 →
      ∀ (z : Space (m+3)), z ≠ 0 →
      ‖normalize z-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 →
      ∀ B : Space (m+3) → ℂ, ContDiff ℝ ∞ B →
      ∀ C : ℝ, 0 ≤ C →
      (∀ j ≤ 2*(J+1)+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ r : ℝ, 1 ≤ r*‖z‖ → D^2/(r*‖z‖) ≤ R^(-κ) →
      ‖weightedInverseDisplacementSum m J r z B -
          ((‖z‖^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
            Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z)‖ ≤
        ‖z‖^(-(((m+2 : ℕ) : ℝ)/2))*A*C*R^(-T) := by
  obtain ⟨J,A,hA,hb⟩ := exists_displacement_inverse_order hgnomonic hquadratic m hκ
  refine ⟨J,A,hA,?_⟩
  intro R D hR hD hDR z hz he B hB C hC hBD r hr hratio
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hrp : 0 < r := (mul_pos_iff_of_pos_right hzp).mp (zero_lt_one.trans_le hr)
  rw [weightedInverseDisplacementSum_eq m J hrp z hz B]
  have heq :
      ((‖z‖^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
          (((r*‖z‖)^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*inverseDisplacementSum m J r z B -
        ((‖z‖^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
          Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z) =
      ((‖z‖^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
        ((((r*‖z‖)^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*inverseDisplacementSum m J r z B -
          Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z)) := by ring
  rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hzp _)]
  exact (mul_le_mul_of_nonneg_left
    (hb R D hR hD hDR z hz he B hB C hC hBD r hr hratio)
    (Real.rpow_pos_of_pos hzp _).le).trans_eq (by ring)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScaledWeightedInverse
section
namespace OAI
namespace Falconer
open NormedSpace
open scoped ContDiff
public noncomputable def scaledWeightedInverseSum (m J : ℕ) (s r : ℝ)
    (z : Space (m+3)) (B : Space (m+3) → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (J+1),
    (((r*s)^(((m+2 : ℕ) : ℝ)/2)*((r*s)^j)⁻¹*((‖z‖/s)^j)⁻¹ : ℝ) : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*(r : ℂ)*(inner ℝ (w : Space (m+3)) z : ℂ))*
          localInverseAmplitude m B j w ∂sphereMeasure (m+3)
theorem scaled_weighted_inverse_coefficient (h : ℝ) (j : ℕ)
    {s r t : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (r*s)^h*((r*s)^j)⁻¹*((t/s)^j)⁻¹ =
      s^h*(r^h*(r^j)⁻¹*(t^j)⁻¹) := by
  rw [Real.mul_rpow hr.le hs.le,mul_pow,div_pow,mul_inv_rev,inv_div]
  have hsj : s^j ≠ 0 := pow_ne_zero _ hs.ne'
  calc
    _ = (s^j)⁻¹*s^j*(s^h*(r^h*(r^j)⁻¹*(t^j)⁻¹)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hsj,one_mul]
theorem scaledWeightedInverseSum_eq (m J : ℕ) {s r : ℝ}
    (hs : 0 < s) (hr : 0 < r) (z : Space (m+3)) (B : Space (m+3) → ℂ) :
    scaledWeightedInverseSum m J s r z B =
      ((s^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*weightedInverseDisplacementSum m J r z B := by
  unfold scaledWeightedInverseSum weightedInverseDisplacementSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [scaled_weighted_inverse_coefficient _ j hs hr,Complex.ofReal_mul]
  ring
theorem scaled_weighted_inverse_distance {h s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    s^h*t^(-h) = (t/s)^(-h) := by
  rw [Real.div_rpow ht.le hs.le,Real.rpow_neg hs.le,div_inv_eq_mul]
  ring
theorem exists_scaled_weighted_inverse_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {κ T : ℝ} (hκ : 0 < κ) :
    ∃ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ R D : ℝ, 1 ≤ R → 1 ≤ D → D ≤ R^2 →
      ∀ (z : Space (m+3)), z ≠ 0 →
      ‖normalize z-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 →
      ∀ B : Space (m+3) → ℂ, ContDiff ℝ ∞ B →
      ∀ C : ℝ, 0 ≤ C →
      (∀ j ≤ 2*(J+1)+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ s r : ℝ, 0 < s → 1 ≤ r*‖z‖ → D^2/(r*‖z‖) ≤ R^(-κ) →
      ‖scaledWeightedInverseSum m J s r z B -
          (((‖z‖/s)^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
            Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z)‖ ≤
        (‖z‖/s)^(-(((m+2 : ℕ) : ℝ)/2))*A*C*R^(-T) := by
  obtain ⟨J,A,hA,hbound⟩ := exists_weighted_displacement_inverse_order
    hgnomonic hquadratic m hκ
  refine ⟨J,A,hA,?_⟩
  intro R D hR hD hDR z hz hnear B hB C hC hBD s r hs hfreq hratio
  have hzpos := norm_pos_iff.mpr hz
  have hr : 0 < r := (mul_pos_iff_of_pos_right hzpos).mp (zero_lt_one.trans_le hfreq)
  have he := hbound R D hR hD hDR z hz hnear B hB C hC hBD r hfreq hratio
  have hp : 0 ≤ s^(((m+2 : ℕ) : ℝ)/2) := Real.rpow_nonneg hs.le _
  have heq : scaledWeightedInverseSum m J s r z B -
      (((‖z‖/s)^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
        Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z) =
      ((s^(((m+2 : ℕ) : ℝ)/2) : ℝ) : ℂ)*
        (weightedInverseDisplacementSum m J r z B -
          ((‖z‖^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
            Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z)) := by
    rw [scaledWeightedInverseSum_eq m J hs hr,
      ← scaled_weighted_inverse_distance hs hzpos,Complex.ofReal_mul]
    ring
  rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left he hp).trans_eq (by
    rw [← mul_assoc,← mul_assoc,← mul_assoc,scaled_weighted_inverse_distance hs hzpos])
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScaledInverseRemainder
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ContDiff
public noncomputable def scaledDistanceKernel (m : ℕ) (s r : ℝ)
    (B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ)
    (z : Space (m+3) × Space (m+3)) : ℂ :=
  (((dist z.1 z.2/s)^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
    Complex.exp (Complex.I*((r*dist z.1 z.2 : ℝ) : ℂ))*B z.1 z.2 (NormedSpace.normalize (z.1-z.2))
theorem scaledDistanceKernel_measurable (m : ℕ) (s r : ℝ)
    (B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ)
    (hB : Measurable (fun p : (Space (m+3) × Space (m+3)) × Space (m+3) =>
      B p.1.1 p.1.2 p.2)) : Measurable (scaledDistanceKernel m s r B) := by
  have hn : Measurable (fun z : Space (m+3) × Space (m+3) => NormedSpace.normalize (z.1-z.2)) := by
    unfold NormedSpace.normalize
    fun_prop
  unfold scaledDistanceKernel
  apply Measurable.mul
  · fun_prop
  · exact hB.comp (measurable_id.prodMk hn)
theorem scaledDistanceKernel_integrable (m : ℕ) (s r δ : ℝ) (hδ : 0 < δ)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s)
    (B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ)
    (hB : Measurable (fun p : (Space (m+3) × Space (m+3)) × Space (m+3) =>
      B p.1.1 p.1.2 p.2))
    {C : ℝ} (hbound : ∀ x y w, ‖B x y w‖ ≤ C) :
    Integrable (scaledDistanceKernel m s r B) (μ.prod ν) := by
  apply Integrable.of_bound (scaledDistanceKernel_measurable m s r B hB).aestronglyMeasurable
    (δ^(-(((m+2 : ℕ) : ℝ)/2))*C)
  filter_upwards [hsep] with z hz
  have hp : 0 ≤ (dist z.1 z.2/s)^(-(((m+2 : ℕ) : ℝ)/2)) :=
    Real.rpow_nonneg (hδ.trans_le hz).le _
  have he : ‖Complex.exp (Complex.I*((r*dist z.1 z.2 : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  simp only [scaledDistanceKernel,norm_mul,he,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hp]
  exact mul_le_mul
    (Real.rpow_le_rpow_of_nonpos hδ hz (neg_nonpos.mpr (by positivity)))
    (hbound _ _ _) (norm_nonneg _) (Real.rpow_nonneg hδ.le _)
theorem exists_integrated_scaled_inverse_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {κ T : ℝ} (hκ : 0 < κ) :
    ∃ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ R D s r δ : ℝ, 1 ≤ R → 1 ≤ D → D ≤ R^2 → 0 < s → 0 < δ →
      ∀ (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) →
      (∀ᵐ z : Space (m+3) × Space (m+3) ∂μ.prod ν,
        ‖NormedSpace.normalize (z.1-z.2)-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) →
      (∀ᵐ z ∂μ.prod ν, 1 ≤ r*dist z.1 z.2 ∧ D^2/(r*dist z.1 z.2) ≤ R^(-κ)) →
      ∀ B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ,
      Measurable (fun p : (Space (m+3) × Space (m+3)) × Space (m+3) => B p.1.1 p.1.2 p.2) →
      (∀ x y, ContDiff ℝ ∞ (B x y)) →
      ∀ C : ℝ, 0 ≤ C → (∀ x y w, ‖B x y w‖ ≤ C) →
      (∀ x y k, k ≤ 2*(J+1)+(m+2)+1 → ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ k (B x y) w‖ ≤ C*D^k) →
      Integrable (fun z : Space (m+3) × Space (m+3) =>
        scaledWeightedInverseSum m J s r (z.1-z.2) (B z.1 z.2)) (μ.prod ν) →
      ∀ M P : ℝ,
      ‖(M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
          scaledWeightedInverseSum m J s r (z.1-z.2) (B z.1 z.2) ∂μ.prod ν) -
        (M⁻¹*P⁻¹) • (∫ z, scaledDistanceKernel m s r B z ∂μ.prod ν)‖ ≤
      |M⁻¹*P⁻¹| *((δ^(-(((m+2 : ℕ) : ℝ)/2))*A*C*R^(-T))*(μ.prod ν).real univ) := by
  obtain ⟨J,A,hA,hi⟩ := exists_scaled_weighted_inverse_order hgnomonic hquadratic m (T := T) hκ
  refine ⟨J,A,hA,?_⟩
  intro R D s r δ hR hD hDR hs hδ μ ν _ _ hsep hnear hfreq B hBm hBs C hC hbound hderiv hInt M P
  have ht := scaledDistanceKernel_integrable m s r δ hδ μ ν hsep B hBm hbound
  have he : ∀ᵐ z ∂μ.prod ν,
      ‖scaledWeightedInverseSum m J s r (z.1-z.2) (B z.1 z.2) -
        scaledDistanceKernel m s r B z‖ ≤ δ^(-(((m+2 : ℕ) : ℝ)/2))*A*C*R^(-T) := by
    filter_upwards [hsep,hnear,hfreq] with z hz hn hf
    have hdist : 0 < dist z.1 z.2 := (div_pos_iff_of_pos_right hs).mp (hδ.trans_le hz)
    have hzne : z.1-z.2 ≠ 0 := by
      intro h
      exact (ne_of_gt hdist) (by rw [sub_eq_zero.mp h,dist_self])
    have hnorm : ‖z.1-z.2‖ = dist z.1 z.2 := rfl
    have hh := hi R D hR hD hDR (z.1-z.2) hzne hn (B z.1 z.2) (hBs _ _)
      C hC (hderiv _ _) s r hs (by simpa only [hnorm] using hf.1)
      (by simpa only [hnorm] using hf.2)
    simp only [hnorm] at hh
    change ‖scaledWeightedInverseSum m J s r (z.1-z.2) (B z.1 z.2) -
      scaledDistanceKernel m s r B z‖ ≤ _ at hh
    apply hh.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hδ hz (neg_nonpos.mpr (by positivity))) hA) hC)
      (Real.rpow_nonneg (zero_le_one.trans hR) _)
  rw [← smul_sub,← integral_sub hInt ht,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const he) (abs_nonneg _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.MaskedFourier
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d : ℕ}
theorem descriptorPairWeight_nonneg (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (z : Space d × Space d) :
    0 ≤ descriptorPairWeight w₀ Q ρ m N σ J i a B S z := by
  exact mul_nonneg (mul_nonneg
    (Real.rpow_nonneg (mul_nonneg dist_nonneg (by positivity)) _)
    (descriptorProduct_bounds Q ρ (fun u => m (u/N)) N σ J i B S hcover _ _).1)
    (descriptorProduct_bounds Q ρ (fun u => m (u/N)) N σ J i B S hcover _ _).1
theorem integral_maskedCellDistance (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (X Y : DyadicCube d) (F : ℝ → ℂ)
    (hF : AEStronglyMeasurable F (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y)) :
    (∫ s, F s ∂maskedCellDistance w₀ Q ρ m N σ J i a B S X Y) =
      ∫ z, ((profileModelMass m N a)⁻¹^2 *
        descriptorPairWeight w₀ Q ρ m N σ J i a B S z) • F (dist z.1 z.2)
        ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier) := by
  rw [maskedCellDistance,integral_map (by fun_prop) hF]
  have hw : Measurable (fun z : Space d × Space d => ENNReal.ofReal
      ((profileModelMass m N a)⁻¹^2 * descriptorPairWeight w₀ Q ρ m N σ J i a B S z)) :=
    (measurable_const.mul (descriptorPairWeight_measurable w₀ Q ρ m N σ J i a B S)).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hw
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _)
    (descriptorPairWeight_nonneg w₀ Q ρ m N σ J i a B S hcover z))]
theorem maskedCellDistance_fourier (w₀ : Sphere d) (Q : DyadicCube d)
    (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (hcover : ∀ b ∈ B, ∀ w : Sphere d,
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (X Y : DyadicCube d) (r : ℝ) :
    charFun (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y) r =
      ∫ z, (((profileModelMass m N a)⁻¹^2 *
        descriptorPairWeight w₀ Q ρ m N σ J i a B S z : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((r * dist z.1 z.2 : ℝ) : ℂ))
        ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier) := by
  rw [charFun_apply_real,integral_maskedCellDistance w₀ Q ρ m N σ J i a B S hcover]
  · apply integral_congr_ae
    filter_upwards with z
    simp only [Complex.real_smul,Complex.ofReal_mul]
    ring_nf
  · fun_prop
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DescriptorScaledKernel
section
namespace OAI
namespace Falconer
open Set MeasureTheory
public noncomputable def descriptorPairAmplitude {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (f : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (x y w : Space d) : ℂ :=
  (descriptorAmbientProduct Q ρ f N σ J i B S x w : ℂ)*
    (descriptorAmbientProduct Q ρ f N σ J i B S y w : ℂ)
theorem descriptorPairAmplitude_measurable {d : ℕ} (Q : DyadicCube d)
    (ρ : Measure (Space d)) (f : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) :
    Measurable (fun p : (Space d × Space d) × Space d =>
      descriptorPairAmplitude Q ρ f N σ J i B S p.1.1 p.1.2 p.2) := by
  have hm := descriptorAmbientProduct_measurable Q ρ f N σ J i B S
  exact (Complex.measurable_ofReal.comp (hm.comp (measurable_fst.fst.prodMk measurable_snd))).mul
    (Complex.measurable_ofReal.comp (hm.comp (measurable_fst.snd.prodMk measurable_snd)))
theorem maskedCellDistance_fourier_scaled_kernel (n : ℕ) (w₀ : Sphere (n+3))
    (Q : DyadicCube (n+3)) (ρ : Measure (Space (n+3))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i a : ℕ) (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere (n+3)))
    (hcover : ∀ b ∈ B, ∀ w : Sphere (n+3),
      ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2)
    (X Y : DyadicCube (n+3))
    (hne : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier), z.1-z.2 ≠ 0)
    (r : ℝ) :
    charFun (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y) r =
      ((profileModelMass m N a)⁻¹*(profileModelMass m N a)⁻¹) •
        ∫ z, scaledDistanceKernel n ((2:ℝ)^a)⁻¹ r
          (descriptorPairAmplitude Q ρ (fun u => m (u/N)) N σ J i B S) z
          ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier) := by
  rw [maskedCellDistance_fourier w₀ Q ρ m N σ J i a B S hcover X Y r,← integral_smul]
  apply integral_congr_ae
  filter_upwards [hne] with z hz
  have hw : NormedSpace.normalize (z.1-z.2) =
      (normalizeToSphere w₀ (z.1-z.2) : Space (n+3)) :=
    (normalizeToSphere_coe_of_ne w₀ hz).symm
  have hexp : -((((n+3:ℕ):ℝ)-1)/2) = -(((n+2:ℕ):ℝ)/2) := by
    push_cast
    ring
  simp only [scaledDistanceKernel,descriptorPairAmplitude,descriptorPairWeight,hw,
    descriptorAmbientProduct_sphere,div_inv_eq_mul,hexp,Complex.real_smul,
    Complex.ofReal_mul]
  push_cast
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DescriptorPairBudget
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
variable {d : ℕ}
theorem descriptorAmbientProduct_global_bounds (Q : DyadicCube d)
    (ρ : Measure (Space d)) (f : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) (x w : Space d) :
    0 ≤ descriptorAmbientProduct Q ρ f N σ J i B S x w ∧
      descriptorAmbientProduct Q ρ f N σ J i B S x w ≤ 1 := by
  constructor
  · exact Finset.prod_nonneg (fun b _ => (descriptorAmbientMask_global_bounds Q ρ f N σ J i b (S b) x w).1)
  · exact Finset.prod_le_one
      (fun b _ => (descriptorAmbientMask_global_bounds Q ρ f N σ J i b (S b) x w).1)
      (fun b _ => (descriptorAmbientMask_global_bounds Q ρ f N σ J i b (S b) x w).2)
theorem descriptorPairAmplitude_norm_le (Q : DyadicCube d)
    (ρ : Measure (Space d)) (f : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) (x y w : Space d) :
    ‖descriptorPairAmplitude Q ρ f N σ J i B S x y w‖ ≤ 1 := by
  have hx := descriptorAmbientProduct_global_bounds Q ρ f N σ J i B S x w
  have hy := descriptorAmbientProduct_global_bounds Q ρ f N σ J i B S y w
  simp only [descriptorPairAmplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hx.1,abs_of_nonneg hy.1]
  exact (mul_le_mul hx.2 hy.2 hy.1 (by norm_num)).trans_eq (one_mul 1)
theorem descriptorPairAmplitude_contDiff (Q : DyadicCube d)
    (ρ : Measure (Space d)) (f : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) (x y : Space d) :
    ContDiff ℝ ∞ (descriptorPairAmplitude Q ρ f N σ J i B S x y) :=
  (Complex.ofRealCLM.contDiff.comp (descriptorAmbientProduct_contDiff Q ρ f N σ J i B S x)).mul
    (Complex.ofRealCLM.contDiff.comp (descriptorAmbientProduct_contDiff Q ρ f N σ J i B S y))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.BaseJetAmplitude
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
theorem base_ambient {n : ℕ} (F : Finset PolicyDescriptor) (K L : ℕ)
    (D : ℝ) (hD : 0 ≤ D) (c : Space (n+2) → ℂ)
    (hc : Measurable c) (hcb : ∀ x, ‖c x‖ ≤ 1)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x z : Space (n+2)) :
    (base F K L D hD c hc hcb).ambient Q ρ profile N σ J i S A x z =
      (descriptorAmbientProduct Q ρ profile N σ J i F S x z : ℂ)*(c x*(A⁻¹ : ℝ)) := by
  have hzero (b : PolicyDescriptor) :
      normalizedAmbientDescriptorJet Q ρ profile N σ J i b (S b)
        (MaskJetIndex.zero (n+2)).order (MaskJetIndex.zero (n+2)).vectors x z =
      descriptorAmbientMask Q ρ profile N σ J i b (S b) x z := by
    simp only [normalizedAmbientDescriptorJet,MaskJetIndex.zero,pow_zero,one_mul]
    rfl
  simp only [ambient,base,hzero,mul_one,descriptorAmbientProduct]
  ring
end DescriptorJetSymbol
public noncomputable def descriptorRootSymbol (n : ℕ) (F : Finset PolicyDescriptor) (L : ℕ) :
    DescriptorJetSymbol n 0 L F 1 :=
  DescriptorJetSymbol.base F 0 L 1 (by norm_num) (fun _ => 1) measurable_const (by simp)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.InverseMaskJets
section
namespace OAI
namespace Falconer
open scoped ContDiff
public structure MaskJetExpansion (ι : Type) (d : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  index : Type
  finite : Fintype index
  term : index → MaskJetTerm ι d E
public instance {ι : Type} {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M : MaskJetExpansion ι d E) : Fintype M.index := M.finite
namespace MaskJetExpansion
variable {ι : Type} {X E H : Type*} {d : ℕ}
  [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public noncomputable def value (S : MaskJetExpansion ι d E)
    (B : ι → X → Space d → ℂ) (x : X) (z : E) : ℂ :=
  ∑ a : S.index, (S.term a).value B x z
public def HasOrder (S : MaskJetExpansion ι d E) (K : ℕ) : Prop :=
  ∀ a, (S.term a).order ≤ K
theorem value_contDiff (S : MaskJetExpansion ι d E) (B : ι → X → Space d → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) :
    ContDiff ℝ ∞ (S.value B x) :=
  ContDiff.sum (fun a _ => (S.term a).value_contDiff B hB x)
public noncomputable def product : MaskJetExpansion ι d (Space d) where
  index := Unit
  finite := inferInstance
  term := fun _ => ⟨fun _ => 1,id,fun _ => MaskJetIndex.zero d,contDiff_const,contDiff_id⟩
@[simp] theorem product_value (B : ι → X → Space d → ℂ) (x : X) (z : Space d) :
    (product : MaskJetExpansion ι d (Space d)).value B x z = ∏ i, B i x z := by
  change (∑ _a : Unit, (1:ℂ)*∏ i, (MaskJetIndex.zero d).value (B i x) z) = _
  simp
theorem product_hasOrder : (product : MaskJetExpansion ι d (Space d)).HasOrder 0 := by
  intro a
  simp [product,MaskJetTerm.order,MaskJetIndex.zero]
public noncomputable def mulFixed (S : MaskJetExpansion ι d E) (c : E → ℂ)
    (hc : ContDiff ℝ ∞ c) : MaskJetExpansion ι d E :=
  ⟨S.index,S.finite,fun a => (S.term a).mulFixed c hc⟩
@[simp] theorem mulFixed_value (S : MaskJetExpansion ι d E) (c : E → ℂ)
    (hc : ContDiff ℝ ∞ c) (B : ι → X → Space d → ℂ) (x : X) (z : E) :
    (S.mulFixed c hc).value B x z = c z*S.value B x z := by
  change (∑ a : S.index, ((S.term a).mulFixed c hc).value B x z) = _
  simp only [MaskJetTerm.mulFixed_value,← Finset.mul_sum]
  rfl
public noncomputable def pullback (S : MaskJetExpansion ι d E) (g : H → E)
    (hg : ContDiff ℝ ∞ g) : MaskJetExpansion ι d H :=
  ⟨S.index,S.finite,fun a => (S.term a).pullback g hg⟩
@[simp] theorem pullback_value (S : MaskJetExpansion ι d E) (g : H → E)
    (hg : ContDiff ℝ ∞ g) (B : ι → X → Space d → ℂ) (x : X) (z : H) :
    (S.pullback g hg).value B x z = S.value B x (g z) := rfl
public noncomputable def sum {J : Type} [Fintype J] (S : J → MaskJetExpansion ι d E) :
    MaskJetExpansion ι d E :=
  ⟨(j : J) × (S j).index,inferInstance,fun a => (S a.1).term a.2⟩
@[simp] theorem sum_value {J : Type} [Fintype J] (S : J → MaskJetExpansion ι d E)
    (B : ι → X → Space d → ℂ) (x : X) (z : E) :
    (sum S).value B x z = ∑ j, (S j).value B x z :=
  Fintype.sum_sigma _
public noncomputable def derivative [DecidableEq ι] (S : MaskJetExpansion ι d E)
    (v : E) : MaskJetExpansion ι d E :=
  ⟨S.index × (Unit ⊕ (ι × Fin d)),inferInstance,
    fun a => (S.term a.1).derivativeTerm v a.2⟩
theorem derivative_value [DecidableEq ι] (S : MaskJetExpansion ι d E)
    (B : ι → X → Space d → ℂ) (hB : ∀ i x, ContDiff ℝ ∞ (B i x))
    (v : E) (x : X) (z : E) :
    (S.derivative v).value B x z = fderiv ℝ (S.value B x) z v := by
  change (∑ a : S.index × (Unit ⊕ (ι × Fin d)),
    ((S.term a.1).derivativeTerm v a.2).value B x z) = _
  rw [Fintype.sum_prod_type]
  simp_rw [MaskJetTerm.derivative_value _ _ hB]
  change _ = fderiv ℝ (fun z => ∑ a : S.index, (S.term a).value B x z) z v
  rw [fderiv_fun_sum (fun a _ =>
    ((S.term a).value_contDiff B hB x).differentiable (by simp) |>.differentiableAt)]
  simp only [sum_apply]
theorem HasOrder.mulFixed {S : MaskJetExpansion ι d E} {K : ℕ}
    (h : S.HasOrder K) (c : E → ℂ) (hc : ContDiff ℝ ∞ c) :
    (S.mulFixed c hc).HasOrder K := h
theorem HasOrder.pullback {S : MaskJetExpansion ι d E} {K : ℕ}
    (h : S.HasOrder K) (g : H → E) (hg : ContDiff ℝ ∞ g) :
    (S.pullback g hg).HasOrder K := h
theorem sum_hasOrder {J : Type} [Fintype J] (S : J → MaskJetExpansion ι d E)
    {K : ℕ} (h : ∀ j, (S j).HasOrder K) : (sum S).HasOrder K :=
  fun a => h a.1 a.2
theorem HasOrder.derivative [DecidableEq ι] {S : MaskJetExpansion ι d E} {K : ℕ}
    (h : S.HasOrder K) (v : E) : (S.derivative v).HasOrder (K+1) :=
  fun a => ((S.term a.1).derivativeTerm_order v a.2).trans (Nat.add_le_add_right (h a.1) 1)
public noncomputable def laplacian [DecidableEq ι] {n : ℕ} (S : MaskJetExpansion ι d E)
    (v : Fin n → E) : MaskJetExpansion ι d E :=
  sum (fun j => (S.derivative (v j)).derivative (v j))
theorem laplacian_value [DecidableEq ι] {n : ℕ} (S : MaskJetExpansion ι d E)
    (v : Fin n → E) (B : ι → X → Space d → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (z : E) :
    (S.laplacian v).value B x z = directionalLaplacian v (S.value B x) z := by
  rw [laplacian,sum_value,directionalLaplacian,directionalLaplacianTrace_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [derivative_value _ _ hB]
  have he : (S.derivative (v j)).value B x = fun z => fderiv ℝ (S.value B x) z (v j) :=
    funext (derivative_value S B hB (v j) x)
  rw [he]
  have hdf : Differentiable ℝ (fderiv ℝ (S.value B x)) :=
    ((S.value_contDiff B hB x).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hc := ((ContinuousLinearMap.apply ℝ ℂ (v j)).hasFDerivAt.comp z
    hdf.differentiableAt.hasFDerivAt).fderiv
  have hv := congrArg (fun T : E →L[ℝ] ℂ => T (v j)) hc
  simpa only [Function.comp_def,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply] using hv
theorem HasOrder.laplacian [DecidableEq ι] {n : ℕ} {S : MaskJetExpansion ι d E}
    {K : ℕ} (h : S.HasOrder K) (v : Fin n → E) : (S.laplacian v).HasOrder (K+2) :=
  sum_hasOrder _ (fun j => (h.derivative (v j)).derivative (v j))
public noncomputable def iteratedLaplacian [DecidableEq ι] {n : ℕ} (S : MaskJetExpansion ι d E)
    (v : Fin n → E) (j : ℕ) : MaskJetExpansion ι d E :=
  (fun T : MaskJetExpansion ι d E => T.laplacian v)^[j] S
theorem iteratedLaplacian_value [DecidableEq ι] {n : ℕ} (S : MaskJetExpansion ι d E)
    (v : Fin n → E) (j : ℕ) (B : ι → X → Space d → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) :
    (S.iteratedLaplacian v j).value B x = (directionalLaplacian v)^[j] (S.value B x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [MaskJetExpansion.iteratedLaplacian,Function.iterate_succ_apply']
    funext z
    rw [laplacian_value _ _ _ hB]
    change directionalLaplacian v ((S.iteratedLaplacian v j).value B x) z = _
    rw [ih]
theorem HasOrder.iteratedLaplacian [DecidableEq ι] {n : ℕ} {S : MaskJetExpansion ι d E}
    {K : ℕ} (h : S.HasOrder K) (v : Fin n → E) (j : ℕ) :
    (S.iteratedLaplacian v j).HasOrder (K+2*j) := by
  induction j with
  | zero => simpa only [MaskJetExpansion.iteratedLaplacian,Function.iterate_zero_apply,mul_zero,Nat.add_zero] using h
  | succ j ih =>
    have hh := ih.laplacian v
    rw [show K+2*j+2 = K+2*(j+1) by omega] at hh
    simpa only [MaskJetExpansion.iteratedLaplacian,Function.iterate_succ_apply'] using hh
public noncomputable def stationaryJet [DecidableEq ι] (m j : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) : MaskJetExpansion ι d (Space (m+3)) :=
  let T := (S.pullback (safeStationaryChart m) (safeStationaryChart_contDiff m)).mulFixed
    (SmoothSeparation.stationaryJointDensity m) (SmoothSeparation.stationaryJointDensity_contDiff m)
  let U := (T.iteratedLaplacian (verticalDirections (m+2)) j).pullback
    (fun e => (e,(0 : Space (m+2)))) (contDiff_id.prodMk contDiff_const)
  U.mulFixed (SmoothSeparation.stationaryJetMultiplier m j)
    (SmoothSeparation.stationaryJetMultiplier_contDiff m j)
theorem stationaryJet_value [DecidableEq ι] (m j : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) (B : ι → X → Space d → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (e : Space (m+3)) :
    (S.stationaryJet m j).value B x e = maskedStationaryCoefficient m j (S.value B x) e := by
  rw [maskedStationaryCoefficient_safe]
  rw [stationaryJet,mulFixed_value,pullback_value,iteratedLaplacian_value _ _ _ _ hB]
  rw [iteratedDirectionalLaplacian_vertical]
  · simp only [mulFixed_value,pullback_value,quadraticJetCoefficient,
      SmoothSeparation.stationaryJetMultiplier,SmoothSeparation.stationaryJointDensity]
    ring
  · exact value_contDiff _ B hB x
theorem HasOrder.stationaryJet [DecidableEq ι] {m j K : ℕ}
    {S : MaskJetExpansion ι d (Space (m+3))} (h : S.HasOrder K) :
    (S.stationaryJet m j).HasOrder (K+2*j) := by
  unfold MaskJetExpansion.stationaryJet
  exact (((h.pullback _ (safeStationaryChart_contDiff m)).mulFixed _
    (SmoothSeparation.stationaryJointDensity_contDiff m)).iteratedLaplacian _ j).pullback _
      (contDiff_id.prodMk contDiff_const) |>.mulFixed _
        (SmoothSeparation.stationaryJetMultiplier_contDiff m j)
public noncomputable def inverse [DecidableEq ι] (m : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) : ℕ → MaskJetExpansion ι d (Space (m+3))
  | 0 => S.mulFixed (fun e => (sphereStationaryConstant (m+2))⁻¹*(stationaryPatchMask m e : ℂ))
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (stationaryPatchMask_contDiff m)))
  | j+1 => (sum (fun h : Fin (j+1) => (inverse m S (j-h)).stationaryJet m (h+1))).mulFixed
      (fun _ => -(sphereStationaryConstant (m+2))⁻¹) contDiff_const
termination_by j => j
decreasing_by omega
theorem inverse_value [DecidableEq ι] (m j : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) (B : ι → X → Space d → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (e : Space (m+3)) :
    (S.inverse m j).value B x e = localInverseAmplitude m (S.value B x) j e := by
  induction j using Nat.strong_induction_on generalizing e with
  | h j ih =>
    cases j with
    | zero => rw [inverse,mulFixed_value,localInverseAmplitude]
    | succ j =>
      rw [inverse,mulFixed_value,sum_value,localInverseAmplitude]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro h _
      rw [stationaryJet_value _ _ _ _ hB]
      have he : (S.inverse m (j-h)).value B x = localInverseAmplitude m (S.value B x) (j-h) := by
        funext z
        exact ih (j-h) (by have hh := h.isLt; omega) z
      rw [he]
theorem HasOrder.inverse [DecidableEq ι] {m K : ℕ}
    {S : MaskJetExpansion ι d (Space (m+3))} (h : S.HasOrder K) (j : ℕ) :
    (S.inverse m j).HasOrder (K+2*j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [MaskJetExpansion.inverse]
      exact h.mulFixed _ _
    | succ j =>
      rw [MaskJetExpansion.inverse]
      apply HasOrder.mulFixed
      apply sum_hasOrder
      intro k
      have hk := (ih (j-k) (by have hi := k.isLt; omega)).stationaryJet (j := (k:ℕ)+1)
      rwa [show K+2*(j-k)+2*((k:ℕ)+1) = K+2*(j+1) by have hi := k.isLt; omega] at hk
public def HasPointAt (S : MaskJetExpansion ι d E) (z : E) (p : Space d) : Prop :=
  ∀ a, (S.term a).point z = p
omit [Fintype ι] in
theorem product_hasPointAt (z : Space d) :
    (product : MaskJetExpansion ι d (Space d)).HasPointAt z z := fun _ => rfl
omit [Fintype ι] in
theorem HasPointAt.mulFixed {S : MaskJetExpansion ι d E} {z : E} {p : Space d}
    (h : S.HasPointAt z p) (c : E → ℂ) (hc : ContDiff ℝ ∞ c) :
    (S.mulFixed c hc).HasPointAt z p := h
omit [Fintype ι] in
theorem HasPointAt.pullback {S : MaskJetExpansion ι d E} {g : H → E}
    {z : H} {p : Space d} (h : S.HasPointAt (g z) p) (hg : ContDiff ℝ ∞ g) :
    (S.pullback g hg).HasPointAt z p := h
omit [Fintype ι] in
theorem sum_hasPointAt {J : Type} [Fintype J] (S : J → MaskJetExpansion ι d E)
    {z : E} {p : Space d} (h : ∀ j, (S j).HasPointAt z p) :
    (sum S).HasPointAt z p := fun a => h a.1 a.2
theorem HasPointAt.derivative [DecidableEq ι] {S : MaskJetExpansion ι d E}
    {z : E} {p : Space d} (h : S.HasPointAt z p) (v : E) :
    (S.derivative v).HasPointAt z p := by
  intro a
  rcases a with ⟨a,b⟩
  rcases b with b | ⟨i,j⟩ <;> exact h a
theorem HasPointAt.laplacian [DecidableEq ι] {n : ℕ}
    {S : MaskJetExpansion ι d E} {z : E} {p : Space d}
    (h : S.HasPointAt z p) (v : Fin n → E) : (S.laplacian v).HasPointAt z p :=
  sum_hasPointAt _ (fun j => (h.derivative (v j)).derivative (v j))
theorem HasPointAt.iteratedLaplacian [DecidableEq ι] {n : ℕ}
    {S : MaskJetExpansion ι d E} {z : E} {p : Space d}
    (h : S.HasPointAt z p) (v : Fin n → E) (j : ℕ) :
    (S.iteratedLaplacian v j).HasPointAt z p := by
  induction j with
  | zero => exact h
  | succ j ih =>
    simpa only [MaskJetExpansion.iteratedLaplacian,Function.iterate_succ_apply'] using
      ih.laplacian v
theorem HasPointAt.stationaryJet [DecidableEq ι] {m j : ℕ}
    {S : MaskJetExpansion ι d (Space (m+3))} {p : Space d}
    {e : Sphere (m+3)} (h : S.HasPointAt e p)
    (he : ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/2) :
    (S.stationaryJet m j).HasPointAt e p := by
  have hchart : S.HasPointAt (safeStationaryChart m (e,0)) p := by
    simpa only [safeStationaryChart_zero m e he] using h
  unfold MaskJetExpansion.stationaryJet
  have hT := (hchart.pullback (g := safeStationaryChart m) (z := (e,0))
    (safeStationaryChart_contDiff m)).mulFixed
      (SmoothSeparation.stationaryJointDensity m)
      (SmoothSeparation.stationaryJointDensity_contDiff m)
  have hU := (hT.iteratedLaplacian (verticalDirections (m+2)) j).pullback
    (g := fun z : Space (m+3) => (z,(0 : Space (m+2)))) (z := (e : Space (m+3)))
    (contDiff_id.prodMk contDiff_const)
  exact hU.mulFixed (SmoothSeparation.stationaryJetMultiplier m j)
    (SmoothSeparation.stationaryJetMultiplier_contDiff m j)
theorem HasPointAt.inverse [DecidableEq ι] {m : ℕ}
    {S : MaskJetExpansion ι d (Space (m+3))} {p : Space d} {e : Sphere (m+3)}
    (h : S.HasPointAt e p)
    (he : ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/2)
    (j : ℕ) : (S.inverse m j).HasPointAt e p := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [MaskJetExpansion.inverse]
      exact h.mulFixed _ _
    | succ j =>
      rw [MaskJetExpansion.inverse]
      apply HasPointAt.mulFixed
      apply sum_hasPointAt
      intro k
      exact (ih (j-k) (by have hk := k.isLt; omega)).stationaryJet he
end MaskJetExpansion
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.DescriptorInverseJets
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
namespace MaskJetIndex
variable {d : ℕ}
public noncomputable def normalizedValue (j : MaskJetIndex d) (r : ℝ)
    (f : Space d → ℝ) (z : Space d) : ℂ :=
  (r^j.order * (iteratedFDeriv ℝ j.order f z) j.vectors : ℝ)
theorem value_ofReal (j : MaskJetIndex d) (f : Space d → ℝ)
    (hf : ContDiff ℝ ∞ f) (z : Space d) :
    j.value (fun w => (f w : ℂ)) z =
      ((iteratedFDeriv ℝ j.order f z) j.vectors : ℝ) := by
  change (iteratedFDeriv ℝ j.order (Complex.ofRealCLM ∘ f) z) j.vectors = _
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left hf.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
  rfl
theorem value_eq_inv_radius_normalized (j : MaskJetIndex d) (r : ℝ) (hr : r ≠ 0)
    (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f) (z : Space d) :
    j.value (fun w => (f w : ℂ)) z =
      (((r⁻¹)^j.order : ℝ) : ℂ) * j.normalizedValue r f z := by
  rw [value_ofReal j f hf z,normalizedValue,Complex.ofReal_mul,← mul_assoc,
    ← Complex.ofReal_mul,← mul_pow,inv_mul_cancel₀ hr,one_pow,Complex.ofReal_one,one_mul]
end MaskJetIndex
namespace MaskJetTerm
variable {ι X E : Type*} {d : ℕ} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
public noncomputable def radiusCoefficient (T : MaskJetTerm ι d E) (r : ι → ℝ) (z : E) : ℂ :=
  T.coefficient z * ((∏ i, (r i)⁻¹^(T.jet i).order : ℝ) : ℂ)
theorem value_radius_normalized (T : MaskJetTerm ι d E)
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (B : ι → X → Space d → ℝ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (z : E) (p : Space d)
    (hp : T.point z = p) :
    T.value (fun i x w => (B i x w : ℂ)) x z =
      T.radiusCoefficient r z * ∏ i, (T.jet i).normalizedValue (r i) (B i x) p := by
  unfold value
  rw [hp]
  have hi (i : ι) := (T.jet i).value_eq_inv_radius_normalized
    (r i) (hr i) (B i x) (hB i x) p
  simp_rw [hi]
  rw [Finset.prod_mul_distrib,← Complex.ofReal_prod]
  exact (mul_assoc _ _ _).symm
end MaskJetTerm
namespace MaskJetExpansion
variable {ι : Type} {X E : Type*} {d : ℕ} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem value_radius_normalized (S : MaskJetExpansion ι d E)
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (B : ι → X → Space d → ℝ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (z : E) (p : Space d)
    (hp : S.HasPointAt z p) :
    S.value (fun i x w => (B i x w : ℂ)) x z =
      ∑ a : S.index, (S.term a).radiusCoefficient r z *
        ∏ i, ((S.term a).jet i).normalizedValue (r i) (B i x) p := by
  apply Finset.sum_congr rfl
  intro a _
  exact (S.term a).value_radius_normalized r hr B hB x z p (hp a)
end MaskJetExpansion
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.ComplexMaskJets
section
namespace OAI
namespace Falconer.MaskJetIndex
open Set
open scoped ContDiff
variable {d : ℕ}
theorem value_const_mul (j : MaskJetIndex d) (c : ℂ) (f : Space d → ℂ)
    (hf : ContDiff ℝ ∞ f) (z : Space d) :
    j.value (fun w => c*f w) z = c*j.value f z := by
  change (iteratedFDeriv ℝ j.order (fun w => c • f w) z) j.vectors = _
  rw [iteratedFDeriv_const_smul_apply' (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
  rfl
theorem value_real_smul (j : MaskJetIndex d) (c : ℝ) (f : Space d → ℂ)
    (hf : ContDiff ℝ ∞ f) (z : Space d) :
    j.value (fun w => c • f w) z = c • j.value f z := by
  simp only [Complex.real_smul]
  exact j.value_const_mul c f hf z
public noncomputable def scaledValue (j : MaskJetIndex d) (r : ℝ)
    (f : Space d → ℂ) (z : Space d) : ℂ :=
  r^j.order • j.value f z
theorem scaledValue_contDiff (j : MaskJetIndex d) (r : ℝ)
    (f : Space d → ℂ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (j.scaledValue r f) :=
  (show ContDiff ℝ ∞ (fun z => r^j.order • j.value f z) from
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Space d => r^j.order)).smul
      (j.value_contDiff hf))
theorem scaledValue_ofReal (j : MaskJetIndex d) (r : ℝ)
    (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f) (z : Space d) :
    j.scaledValue r (fun w => (f w : ℂ)) z = j.normalizedValue r f z := by
  rw [scaledValue,value_ofReal j f hf z]
  simp only [normalizedValue,Complex.real_smul,Complex.ofReal_mul]
theorem value_eq_inv_radius_scaled (j : MaskJetIndex d) (r : ℝ) (hr : r ≠ 0)
    (f : Space d → ℂ) (z : Space d) :
    j.value f z = (((r⁻¹)^j.order : ℝ) : ℂ) * j.scaledValue r f z := by
  simp only [scaledValue,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,← mul_pow,
    inv_mul_cancel₀ hr,one_pow,Complex.ofReal_one,one_mul]
private theorem norm_iteratedFDeriv_nested_1638 (f : Space d → ℂ)
    (k t : ℕ) (z : Space d) :
    ‖iteratedFDeriv ℝ t (iteratedFDeriv ℝ k f) z‖ =
      ‖iteratedFDeriv ℝ (k+t) f z‖ := by
  induction t generalizing k with
  | zero => simp
  | succ t ih =>
    rw [← norm_iteratedFDeriv_fderiv,fderiv_iteratedFDeriv,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,ih]
    rw [show k+1+t = k+(t+1) by omega]
private noncomputable def jetEvaluation_1638 (j : MaskJetIndex d) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin j.order => Space d) ℂ) →L[ℝ] ℂ where
  toFun L := L j.vectors
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const j.vectors
private theorem jetEvaluation_norm_le_1638 (j : MaskJetIndex d) : ‖jetEvaluation_1638 j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro L
  change ‖L j.vectors‖ ≤ 1*‖L‖
  have hp : (∏ i, ‖j.vectors i‖) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => j.norm_vectors i)
  simpa only [one_mul] using (L.le_opNorm j.vectors).trans
    (mul_le_of_le_one_right (norm_nonneg L) hp)
theorem norm_iteratedFDeriv_value_le (j : MaskJetIndex d) (f : Space d → ℂ)
    (hf : ContDiff ℝ ∞ f) (t : ℕ) (z : Space d) :
    ‖iteratedFDeriv ℝ t (j.value f) z‖ ≤ ‖iteratedFDeriv ℝ (j.order+t) f z‖ := by
  have hfd : ContDiff ℝ ∞ (iteratedFDeriv ℝ j.order f) :=
    hf.iteratedFDeriv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + _ ≤ ⊤))
  change ‖iteratedFDeriv ℝ t (jetEvaluation_1638 j ∘ iteratedFDeriv ℝ j.order f) z‖ ≤ _
  rw [(jetEvaluation_1638 j).iteratedFDeriv_comp_left hfd.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
  calc
    _ ≤ ‖jetEvaluation_1638 j‖ * ‖iteratedFDeriv ℝ t (iteratedFDeriv ℝ j.order f) z‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ t (iteratedFDeriv ℝ j.order f) z‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (jetEvaluation_norm_le_1638 j)
    _ = _ := norm_iteratedFDeriv_nested_1638 f j.order t z
theorem norm_iteratedFDeriv_scaledValue_le (j : MaskJetIndex d) {r : ℝ} (hr : 0 ≤ r)
    (f : Space d → ℂ) (hf : ContDiff ℝ ∞ f) (t : ℕ) (z : Space d) :
    ‖iteratedFDeriv ℝ t (j.scaledValue r f) z‖ ≤
      r^j.order * ‖iteratedFDeriv ℝ (j.order+t) f z‖ := by
  change ‖iteratedFDeriv ℝ t (fun z => r^j.order • j.value f z) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' ((j.value_contDiff hf).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr _)]
  exact mul_le_mul_of_nonneg_left (j.norm_iteratedFDeriv_value_le f hf t z) (pow_nonneg hr _)
theorem angular_budget_shift (j : MaskJetIndex d) (f : Space d → ℂ)
    (hf : ContDiff ℝ ∞ f) {D : ℝ} (hD : 1 ≤ D) {L : ℕ} (hj : j.order ≤ L)
    (hbudget : ∀ k ≤ L, ∀ w : Sphere d, ‖iteratedFDeriv ℝ k f w‖ ≤ D^k) :
    ∀ t ≤ L-j.order, ∀ w : Sphere d,
      ‖iteratedFDeriv ℝ t (j.scaledValue D⁻¹ f) w‖ ≤ D^t := by
  intro t ht w
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  calc
    _ ≤ (D⁻¹)^j.order * ‖iteratedFDeriv ℝ (j.order+t) f w‖ :=
      j.norm_iteratedFDeriv_scaledValue_le (inv_nonneg.mpr hD0.le) f hf t w
    _ ≤ (D⁻¹)^j.order * D^(j.order+t) :=
      mul_le_mul_of_nonneg_left (hbudget _ (by omega) w) (pow_nonneg (inv_nonneg.mpr hD0.le) _)
    _ = D^t := by
      rw [pow_add,← mul_assoc,← mul_pow,inv_mul_cancel₀ hD0.ne',one_pow,one_mul]
end Falconer.MaskJetIndex
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularJetSymbol
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def normalizedAngular (A : ℝ) {d : ℕ} (B : Space d → ℂ) : Space d → ℂ :=
  fun z => A⁻¹ • B z
theorem normalizedAngular_restore {d : ℕ} {A : ℝ} (hA : 0 < A)
    (B : Space d → ℂ) (z : Space d) :
    (A : ℂ)*normalizedAngular A B z = B z := by
  simp only [normalizedAngular,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,
    mul_inv_cancel₀ hA.ne',Complex.ofReal_one,one_mul]
theorem ambient_angular_normalization (n K : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ B : Space (n+2) → ℂ, ContDiff ℝ ∞ B →
      ∀ C D : ℝ, 0 < C → 1 ≤ D →
      (∀ t ≤ K, ∀ w : Sphere (n+2), ‖iteratedFDeriv ℝ t B w‖ ≤ C*D^t) →
      ContDiff ℝ ∞ (normalizedAngular (H*C) B) ∧
      (∀ t ≤ K, ∀ w : Sphere (n+2),
        ‖iteratedFDeriv ℝ t (normalizedAngular (H*C) B) w‖ ≤ D^t) ∧
      ChartSymbolControl K
        (fun (_ : Space (n+2)) (w : Sphere (n+2)) => normalizedAngular (H*C) B w) 1 D := by
  obtain ⟨H₀,hH₀,hchart⟩ := ambient_symbol_rotated_chart_budget n K
  let H := H₀+1
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hH₀H : H₀ ≤ H := by dsimp [H]; linarith
  refine ⟨H,hH,?_⟩
  intro B hB C D hC hD hb
  have hHC : 0 < H*C := mul_pos (zero_lt_one.trans_le hH) hC
  have hCHC : C ≤ H*C := le_mul_of_one_le_left hC.le hH
  have hfactor : (H*C)⁻¹*C ≤ 1 := by
    calc
      _ ≤ (H*C)⁻¹*(H*C) :=
        mul_le_mul_of_nonneg_left hCHC (inv_nonneg.mpr hHC.le)
      _ = 1 := inv_mul_cancel₀ hHC.ne'
  have hnormalized : ContDiff ℝ ∞ (normalizedAngular (H*C) B) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Space (n+2) => (H*C)⁻¹)).smul hB
  refine ⟨hnormalized,?_,?_⟩
  · intro t ht w
    change ‖iteratedFDeriv ℝ t (fun z => (H*C)⁻¹ • B z) w‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hB.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hHC.le)]
    calc
      _ ≤ (H*C)⁻¹*(C*D^t) :=
        mul_le_mul_of_nonneg_left (hb t ht w) (inv_nonneg.mpr hHC.le)
      _ = ((H*C)⁻¹*C)*D^t := by ring
      _ ≤ 1*D^t := mul_le_mul_of_nonneg_right hfactor
        (pow_nonneg (zero_le_one.trans hD) t)
      _ = _ := one_mul _
  · have hraw : ChartSymbolControl K
        (fun (_ : Space (n+2)) (w : Sphere (n+2)) => B w) (H*C) D := by
      refine ⟨hB.continuous.measurable.comp (continuous_subtype_val.comp continuous_snd).measurable,
        ?_,?_,?_⟩
      · intro x w
        have h := hb 0 (Nat.zero_le K) w
        simp only [norm_iteratedFDeriv_zero,pow_zero,mul_one] at h
        exact h.trans hCHC
      · intro x e y
        exact hB.comp (rotatedChartCurve_contDiff e y)
      · intro e t ht x y hy u hu
        exact (hchart B hB C D hC.le hD hb e y hy u hu t ht).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH₀H hC.le)
            (pow_nonneg (zero_le_one.trans hD) t))
    have hn := hraw.normalized hHC le_rfl (zero_le_one.trans hD)
    have he : (fun (_ : Space (n+2)) (w : Sphere (n+2)) =>
        normalizedAngular (H*C) B w) =
        normalizedEndpoint (H*C) (fun (_ : Space (n+2)) (w : Sphere (n+2)) => B w) := by
      funext x w
      simp only [normalizedEndpoint,normalizedAngular,Complex.real_smul]
    rw [he]
    exact hn
theorem angular_jet_symbol (n K : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (L : ℕ) (j : MaskJetIndex (n+2))
      (f : Space (n+2) → ℂ), ContDiff ℝ ∞ f → ∀ D : ℝ, 1 ≤ D →
      j.order+K ≤ L →
      (∀ t ≤ L, ∀ w : Sphere (n+2), ‖iteratedFDeriv ℝ t f w‖ ≤ D^t) →
      ContDiff ℝ ∞ (normalizedAngular H (j.scaledValue D⁻¹ f)) ∧
      (∀ t ≤ K, ∀ w : Sphere (n+2),
        ‖iteratedFDeriv ℝ t (normalizedAngular H (j.scaledValue D⁻¹ f)) w‖ ≤ D^t) ∧
      ChartSymbolControl K
        (fun (_ : Space (n+2)) (w : Sphere (n+2)) =>
          normalizedAngular H (j.scaledValue D⁻¹ f) w) 1 D := by
  obtain ⟨H,hH,hbound⟩ := ambient_angular_normalization n K
  refine ⟨H,hH,?_⟩
  intro L j f hf D hD hLK hb
  have hjet : ∀ t ≤ K, ∀ w : Sphere (n+2),
      ‖iteratedFDeriv ℝ t (j.scaledValue D⁻¹ f) w‖ ≤ 1*D^t := by
    intro t ht w
    simpa only [one_mul] using j.angular_budget_shift f hf hD (by omega) hb
      t (by omega) w
  simpa only [mul_one] using hbound (j.scaledValue D⁻¹ f)
    (j.scaledValue_contDiff D⁻¹ f hf) 1 D zero_lt_one hD hjet
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.InverseJetSupport
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
namespace MaskJetExpansion
variable {ι : Type} {X : Type*} {d : ℕ} [Fintype ι] [DecidableEq ι]
theorem stationaryJet_coefficient_eq_zero (m j : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) (a : (S.stationaryJet m j).index)
    (e : Space (m+3)) (he : stationaryPatchMask m e = 0) :
    ((S.stationaryJet m j).term a).coefficient e = 0 := by
  change SmoothSeparation.stationaryJetMultiplier m j e * _ = 0
  rw [show SmoothSeparation.stationaryJetMultiplier m j e = 0 by
    simp only [SmoothSeparation.stationaryJetMultiplier,he,Complex.ofReal_zero,zero_mul],zero_mul]
theorem inverse_coefficient_eq_zero (m j : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) (a : (S.inverse m j).index)
    (e : Space (m+3)) (he : stationaryPatchMask m e = 0) :
    ((S.inverse m j).term a).coefficient e = 0 := by
  revert a
  cases j with
  | zero =>
    rw [MaskJetExpansion.inverse]
    intro a
    change ((sphereStationaryConstant (m+2))⁻¹*(stationaryPatchMask m e : ℂ))*_ = 0
    simp only [he,Complex.ofReal_zero,mul_zero,zero_mul]
  | succ j =>
    rw [MaskJetExpansion.inverse]
    intro a
    change -(sphereStationaryConstant (m+2))⁻¹ *
      (((S.inverse m (j-a.1)).stationaryJet m ((a.1:ℕ)+1)).term a.2).coefficient e = 0
    rw [stationaryJet_coefficient_eq_zero _ _ _ _ e he,mul_zero]
theorem inverse_product_term_radius_normalized (m j : ℕ)
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (B : ι → X → Space (m+3) → ℝ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (e : Sphere (m+3)) :
    let T := (product : MaskJetExpansion ι (m+3) (Space (m+3))).inverse m j
    ∀ a : T.index,
      (T.term a).value (fun i x z => (B i x z : ℂ)) x e =
        (T.term a).radiusCoefficient r e *
          ∏ i, ((T.term a).jet i).normalizedValue (r i) (B i x) e := by
  intro T a
  by_cases he : stationaryPatchMask m e = 0
  · have hc : (T.term a).coefficient e = 0 := inverse_coefficient_eq_zero m j product a e he
    simp only [MaskJetTerm.value,MaskJetTerm.radiusCoefficient,hc,zero_mul]
  · have hnear : ‖(e : Space (m+3))-
        (gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/2 :=
      (poleCutoff_support _ _ he).le.trans (by norm_num)
    exact (T.term a).value_radius_normalized r hr B hB x e e
      ((product_hasPointAt (ι := ι) (e : Space (m+3))).inverse hnear j a)
theorem localInverseAmplitude_product_radius_jets_global (m j : ℕ)
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (B : ι → X → Space (m+3) → ℝ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (e : Sphere (m+3)) :
    let T := (product : MaskJetExpansion ι (m+3) (Space (m+3))).inverse m j
    localInverseAmplitude m (fun z => ∏ i, (B i x z : ℂ)) j e =
      ∑ a : T.index, (T.term a).radiusCoefficient r e *
        ∏ i, ((T.term a).jet i).normalizedValue (r i) (B i x) e := by
  intro T
  have hcomplex (i : ι) (x : X) : ContDiff ℝ ∞ (fun z => (B i x z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hB i x)
  have hvalue := inverse_value m j product (fun i x z => (B i x z : ℂ)) hcomplex x e
  have hproduct : (product : MaskJetExpansion ι (m+3) (Space (m+3))).value
      (fun i x z => (B i x z : ℂ)) x = fun z => ∏ i, (B i x z : ℂ) :=
    funext (product_value _ x)
  rw [hproduct] at hvalue
  rw [← hvalue]
  apply Finset.sum_congr rfl
  intro a _
  exact inverse_product_term_radius_normalized m j r hr B hB x e a
end MaskJetExpansion
public noncomputable def normalizedDescriptorJetFactor {d : ℕ} {ι : Type*} [Fintype ι]
    (Q : DyadicCube d) (ρ : Measure (Space d)) (m : ℝ → ℝ) (N : ℕ) (σ : ℝ)
    (J i : ℕ) (b : ι → PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d))
    (k : ι → MaskJetIndex d) (q : Sphere d → ℂ) (x : Space d) (w : Sphere d) : ℂ :=
  q w * ∏ a, (k a).normalizedValue (descriptorMaskRadius N σ (b a))
    (descriptorAmbientMask Q ρ m N σ J i (b a) (S (b a)) x) w
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.MaskJetCount
section
namespace OAI
namespace Falconer.MaskJetExpansion
open scoped ContDiff
variable {ι : Type} {d : ℕ} {E H : Type*}
  [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
omit [Fintype ι] in
@[simp] theorem card_mulFixed (S : MaskJetExpansion ι d E) (c : E → ℂ)
    (hc : ContDiff ℝ ∞ c) :
    Fintype.card (S.mulFixed c hc).index = Fintype.card S.index := rfl
omit [Fintype ι] in
@[simp] theorem card_pullback (S : MaskJetExpansion ι d E) (g : H → E)
    (hg : ContDiff ℝ ∞ g) :
    Fintype.card (S.pullback g hg).index = Fintype.card S.index := rfl
omit [Fintype ι] in
theorem card_sum {J : Type} [Fintype J] (S : J → MaskJetExpansion ι d E) :
    Fintype.card (sum S).index = ∑ j, Fintype.card (S j).index :=
  Fintype.card_sigma
theorem card_derivative [DecidableEq ι] (S : MaskJetExpansion ι d E) (v : E) :
    Fintype.card (S.derivative v).index =
      Fintype.card S.index * (1+Fintype.card ι*d) := by
  change Fintype.card (S.index × (Unit ⊕ (ι × Fin d))) = _
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_unique (α := Unit),Fintype.card_prod,
    Fintype.card_fin]
theorem card_laplacian [DecidableEq ι] {n : ℕ}
    (S : MaskJetExpansion ι d E) (v : Fin n → E) :
    Fintype.card (S.laplacian v).index =
      Fintype.card S.index * n * (1+Fintype.card ι*d)^2 := by
  rw [laplacian,card_sum]
  simp_rw [card_derivative]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring
theorem card_iteratedLaplacian [DecidableEq ι] {n : ℕ}
    (S : MaskJetExpansion ι d E) (v : Fin n → E) (j : ℕ) :
    Fintype.card (S.iteratedLaplacian v j).index =
      Fintype.card S.index * n^j * (1+Fintype.card ι*d)^(2*j) := by
  induction j with
  | zero =>
    change Fintype.card S.index = _
    simp only [Nat.mul_zero,pow_zero,Nat.mul_one]
  | succ j ih =>
    change Fintype.card (((fun T : MaskJetExpansion ι d E => T.laplacian v)^[j+1]) S).index = _
    rw [Function.iterate_succ_apply',card_laplacian]
    change Fintype.card (S.iteratedLaplacian v j).index * _ * _ = _
    rw [ih,show 2*(j+1)=2*j+2 by omega,pow_add,pow_succ]
    ring
theorem card_stationaryJet [DecidableEq ι] (m j : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) :
    Fintype.card (S.stationaryJet m j).index =
      Fintype.card S.index * (m+2)^j * (1+Fintype.card ι*d)^(2*j) := by
  change Fintype.card
    ((((S.pullback (safeStationaryChart m) (safeStationaryChart_contDiff m)).mulFixed
      (SmoothSeparation.stationaryJointDensity m)
      (SmoothSeparation.stationaryJointDensity_contDiff m)).iteratedLaplacian
        (verticalDirections (m+2)) j)).index = _
  rw [card_iteratedLaplacian]
  rfl
public def inverseMultiplicity (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => ∑ h : Fin (j+1), inverseMultiplicity n (j-h) * n^((h:ℕ)+1)
termination_by j => j
decreasing_by omega
theorem card_inverse [DecidableEq ι] (m j : ℕ)
    (S : MaskJetExpansion ι d (Space (m+3))) :
    Fintype.card (S.inverse m j).index =
      Fintype.card S.index * inverseMultiplicity (m+2) j *
        (1+Fintype.card ι*d)^(2*j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [MaskJetExpansion.inverse,inverseMultiplicity]
    | succ j =>
      rw [MaskJetExpansion.inverse,card_mulFixed,card_sum,inverseMultiplicity]
      simp_rw [card_stationaryJet]
      have hterm (h : Fin (j+1)) :
          Fintype.card (S.inverse m (j-h)).index * (m+2)^((h:ℕ)+1) *
            (1+Fintype.card ι*d)^(2*((h:ℕ)+1)) =
          Fintype.card S.index * (1+Fintype.card ι*d)^(2*(j+1)) *
            (inverseMultiplicity (m+2) (j-h) * (m+2)^((h:ℕ)+1)) := by
        rw [ih (j-h) (by have hh := h.isLt; omega)]
        have hp : 2*(j-h)+2*((h:ℕ)+1) = 2*(j+1) := by have hh := h.isLt; omega
        rw [← hp,pow_add]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      ring
theorem card_inverse_product [DecidableEq ι] (m j : ℕ) :
    Fintype.card ((product : MaskJetExpansion ι (m+3) (Space (m+3))).inverse m j).index =
      inverseMultiplicity (m+2) j * (1+Fintype.card ι*(m+3))^(2*j) := by
  rw [card_inverse]
  change 1 * _ * _ = _
  rw [one_mul]
end Falconer.MaskJetExpansion
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.MaskJetGeometry
section
namespace OAI
namespace Falconer.MaskJetExpansion
open scoped ContDiff
variable {ι τ : Type} {d : ℕ} {E H : Type*}
  [Fintype ι] [Fintype τ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public def GeometryCoveredBy (S : MaskJetExpansion ι d E) (T : MaskJetExpansion τ d E) : Prop :=
  ∀ a, ∃ b, (S.term a).coefficient = (T.term b).coefficient ∧
    (S.term a).point = (T.term b).point
omit [Fintype ι] [Fintype τ] in
theorem GeometryCoveredBy.mulFixed {S : MaskJetExpansion ι d E}
    {T : MaskJetExpansion τ d E} (h : S.GeometryCoveredBy T)
    (c : E → ℂ) (hc : ContDiff ℝ ∞ c) :
    (S.mulFixed c hc).GeometryCoveredBy (T.mulFixed c hc) := by
  intro a
  obtain ⟨b,hc',hp⟩ := h a
  refine ⟨b,?_,hp⟩
  change (fun z => c z*(S.term a).coefficient z) = _
  rw [hc']
  rfl
omit [Fintype ι] [Fintype τ] in
theorem GeometryCoveredBy.pullback {S : MaskJetExpansion ι d E}
    {T : MaskJetExpansion τ d E} (h : S.GeometryCoveredBy T)
    (g : H → E) (hg : ContDiff ℝ ∞ g) :
    (S.pullback g hg).GeometryCoveredBy (T.pullback g hg) := by
  intro a
  obtain ⟨b,hc,hp⟩ := h a
  refine ⟨b,?_,?_⟩
  · change (S.term a).coefficient ∘ g = _
    rw [hc]
    rfl
  · change (S.term a).point ∘ g = _
    rw [hp]
    rfl
omit [Fintype ι] [Fintype τ] in
theorem sum_geometryCoveredBy {J : Type} [Fintype J]
    (S : J → MaskJetExpansion ι d E) (T : J → MaskJetExpansion τ d E)
    (h : ∀ j, (S j).GeometryCoveredBy (T j)) : (sum S).GeometryCoveredBy (sum T) := by
  rintro ⟨j,a⟩
  obtain ⟨b,hc,hp⟩ := h j a
  exact ⟨⟨j,b⟩,hc,hp⟩
theorem GeometryCoveredBy.derivative [DecidableEq ι] [DecidableEq τ] [Nonempty τ]
    {S : MaskJetExpansion ι d E} {T : MaskJetExpansion τ d E}
    (h : S.GeometryCoveredBy T) (v : E) :
    (S.derivative v).GeometryCoveredBy (T.derivative v) := by
  classical
  rintro ⟨a,c⟩
  obtain ⟨b,hc,hp⟩ := h a
  cases c with
  | inl c =>
    refine ⟨(b,.inl c),?_,?_⟩
    · change (fun z => fderiv ℝ (S.term a).coefficient z v) = _
      rw [hc]
      rfl
    · exact hp
  | inr c =>
    rcases c with ⟨i,j⟩
    refine ⟨(b,.inr (Classical.choice inferInstance,j)),?_,?_⟩
    · change (fun z => (S.term a).coefficient z *
        ((fderiv ℝ (S.term a).point z v) j : ℂ)) = _
      rw [hc,hp]
      rfl
    · exact hp
theorem GeometryCoveredBy.laplacian [DecidableEq ι] [DecidableEq τ] [Nonempty τ]
    {n : ℕ} {S : MaskJetExpansion ι d E} {T : MaskJetExpansion τ d E}
    (h : S.GeometryCoveredBy T) (v : Fin n → E) :
    (S.laplacian v).GeometryCoveredBy (T.laplacian v) :=
  sum_geometryCoveredBy _ _ (fun j => (h.derivative (v j)).derivative (v j))
theorem GeometryCoveredBy.iteratedLaplacian [DecidableEq ι] [DecidableEq τ] [Nonempty τ]
    {n : ℕ} {S : MaskJetExpansion ι d E} {T : MaskJetExpansion τ d E}
    (h : S.GeometryCoveredBy T) (v : Fin n → E) (j : ℕ) :
    (S.iteratedLaplacian v j).GeometryCoveredBy (T.iteratedLaplacian v j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    simpa only [MaskJetExpansion.iteratedLaplacian,Function.iterate_succ_apply'] using
      ih.laplacian v
theorem GeometryCoveredBy.stationaryJet [DecidableEq ι] [DecidableEq τ] [Nonempty τ]
    {m : ℕ} {S : MaskJetExpansion ι d (Space (m+3))}
    {T : MaskJetExpansion τ d (Space (m+3))} (h : S.GeometryCoveredBy T) (j : ℕ) :
    (S.stationaryJet m j).GeometryCoveredBy (T.stationaryJet m j) := by
  unfold MaskJetExpansion.stationaryJet
  exact (((h.pullback _ (safeStationaryChart_contDiff m)).mulFixed _
    (SmoothSeparation.stationaryJointDensity_contDiff m)).iteratedLaplacian _ j).pullback _
      (contDiff_id.prodMk contDiff_const) |>.mulFixed _
        (SmoothSeparation.stationaryJetMultiplier_contDiff m j)
theorem GeometryCoveredBy.inverse [DecidableEq ι] [DecidableEq τ] [Nonempty τ]
    {m : ℕ} {S : MaskJetExpansion ι d (Space (m+3))}
    {T : MaskJetExpansion τ d (Space (m+3))} (h : S.GeometryCoveredBy T) (j : ℕ) :
    (S.inverse m j).GeometryCoveredBy (T.inverse m j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [MaskJetExpansion.inverse,MaskJetExpansion.inverse]
      exact h.mulFixed _ _
    | succ j =>
      rw [MaskJetExpansion.inverse,MaskJetExpansion.inverse]
      apply GeometryCoveredBy.mulFixed
      apply sum_geometryCoveredBy
      intro k
      exact (ih (j-k) (by have hk := k.isLt; omega)).stationaryJet _
omit [Fintype ι] [Fintype τ] in
theorem coefficient_derivatives_bounded_on (T : MaskJetExpansion τ d E)
    (k : ℕ) {s : Set E} (hs : IsCompact s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a z, z ∈ s →
      ‖iteratedFDeriv ℝ k (T.term a).coefficient z‖ ≤ C := by
  classical
  have hbound (a : T.index) := hs.exists_bound_of_continuousOn
    (((T.term a).coefficient_smooth.iteratedFDeriv_right (m := ∞) (i := k) (by exact_mod_cast (le_top : (⊤ : ℕ∞) + k ≤ ⊤))).continuous.continuousOn)
  choose c hc using hbound
  refine ⟨∑ a : T.index, |c a|,Finset.sum_nonneg (fun a _ => abs_nonneg _),?_⟩
  intro a z hz
  exact (hc a z hz).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun b _ => abs_nonneg (c b)) (Finset.mem_univ a)))
end Falconer.MaskJetExpansion
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.MaskJetSeed
section
namespace OAI
namespace Falconer.MaskJetExpansion
open scoped ContDiff
variable {ι : Type} {d : ℕ} {E H X : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public noncomputable def seed (k : ι → MaskJetIndex d) : MaskJetExpansion ι d (Space d) where
  index := Unit
  finite := inferInstance
  term := fun _ => ⟨fun _ => 1,id,k,contDiff_const,contDiff_id⟩
omit [DecidableEq ι] in
theorem seed_value (k : ι → MaskJetIndex d) (B : ι → X → Space d → ℂ)
    (x : X) (z : Space d) :
    (seed k).value B x z = ∏ i, (k i).value (B i x) z := by
  change (∑ _a : Unit, (1 : ℂ)*∏ i, (k i).value (B i x) z) = _
  simp
omit [DecidableEq ι] in
theorem seed_hasOrder (k : ι → MaskJetIndex d) :
    (seed k).HasOrder (∑ i, (k i).order) := fun _ => le_rfl
omit [Fintype ι] [DecidableEq ι] in
theorem seed_hasPointAt (k : ι → MaskJetIndex d) (z : Space d) :
    (seed k).HasPointAt z z := fun _ => rfl
omit [Fintype ι] [DecidableEq ι] in
theorem seed_geometryCoveredBy_unit (k : ι → MaskJetIndex d) :
    (seed k).GeometryCoveredBy (product : MaskJetExpansion Unit d (Space d)) :=
  fun _ => ⟨(),rfl,rfl⟩
public def OrdersExtend (S : MaskJetExpansion ι d E) (k : ι → MaskJetIndex d) : Prop :=
  ∀ a i, (k i).order ≤ ((S.term a).jet i).order
omit [Fintype ι] [DecidableEq ι] in
theorem seed_ordersExtend (k : ι → MaskJetIndex d) : (seed k).OrdersExtend k :=
  fun _ _ => le_rfl
omit [Fintype ι] [DecidableEq ι] in
theorem OrdersExtend.mulFixed {S : MaskJetExpansion ι d E} {k : ι → MaskJetIndex d}
    (h : S.OrdersExtend k) (c : E → ℂ) (hc : ContDiff ℝ ∞ c) :
    (S.mulFixed c hc).OrdersExtend k := h
omit [Fintype ι] [DecidableEq ι] in
theorem OrdersExtend.pullback {S : MaskJetExpansion ι d E} {k : ι → MaskJetIndex d}
    (h : S.OrdersExtend k) (g : H → E) (hg : ContDiff ℝ ∞ g) :
    (S.pullback g hg).OrdersExtend k := h
omit [Fintype ι] [DecidableEq ι] in
theorem sum_ordersExtend {J : Type} [Fintype J] (S : J → MaskJetExpansion ι d E)
    (k : ι → MaskJetIndex d) (h : ∀ j, (S j).OrdersExtend k) :
    (sum S).OrdersExtend k := fun a => h a.1 a.2
theorem OrdersExtend.derivative {S : MaskJetExpansion ι d E} {k : ι → MaskJetIndex d}
    (h : S.OrdersExtend k) (v : E) : (S.derivative v).OrdersExtend k := by
  rintro ⟨a,b⟩ i
  cases b with
  | inl b => exact h a i
  | inr b =>
    rcases b with ⟨l,t⟩
    change (k i).order ≤ (Function.update (S.term a).jet l _ i).order
    by_cases hi : i = l
    · subst i
      rw [Function.update_self]
      exact (h a l).trans (Nat.le_succ _)
    · rw [Function.update_of_ne hi]
      exact h a i
theorem OrdersExtend.laplacian {n : ℕ} {S : MaskJetExpansion ι d E}
    {k : ι → MaskJetIndex d} (h : S.OrdersExtend k) (v : Fin n → E) :
    (S.laplacian v).OrdersExtend k :=
  sum_ordersExtend _ _ (fun j => (h.derivative (v j)).derivative (v j))
theorem OrdersExtend.iteratedLaplacian {n : ℕ} {S : MaskJetExpansion ι d E}
    {k : ι → MaskJetIndex d} (h : S.OrdersExtend k) (v : Fin n → E) (j : ℕ) :
    (S.iteratedLaplacian v j).OrdersExtend k := by
  induction j with
  | zero => exact h
  | succ j ih =>
    simpa only [MaskJetExpansion.iteratedLaplacian,Function.iterate_succ_apply'] using
      ih.laplacian v
theorem OrdersExtend.stationaryJet {m : ℕ} {S : MaskJetExpansion ι d (Space (m+3))}
    {k : ι → MaskJetIndex d} (h : S.OrdersExtend k) (j : ℕ) :
    (S.stationaryJet m j).OrdersExtend k := by
  unfold MaskJetExpansion.stationaryJet
  exact (((h.pullback _ (safeStationaryChart_contDiff m)).mulFixed _
    (SmoothSeparation.stationaryJointDensity_contDiff m)).iteratedLaplacian _ j).pullback _
      (contDiff_id.prodMk contDiff_const) |>.mulFixed _
        (SmoothSeparation.stationaryJetMultiplier_contDiff m j)
theorem OrdersExtend.inverse {m : ℕ} {S : MaskJetExpansion ι d (Space (m+3))}
    {k : ι → MaskJetIndex d} (h : S.OrdersExtend k) (j : ℕ) :
    (S.inverse m j).OrdersExtend k := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [MaskJetExpansion.inverse]
      exact h.mulFixed _ _
    | succ j =>
      rw [MaskJetExpansion.inverse]
      apply OrdersExtend.mulFixed
      apply sum_ordersExtend
      intro l
      exact (ih (j-l) (by have hl := l.isLt; omega)).stationaryJet _
theorem seed_inverse_added_order (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (a : ((seed k).inverse m j).index) :
    (∑ i, (((((seed k).inverse m j).term a).jet i).order-(k i).order)) ≤ 2*j := by
  have hbase := (seed_ordersExtend k).inverse j a
  have htotal := (seed_hasOrder k).inverse j a
  have heq :
      (∑ i, (((((seed k).inverse m j).term a).jet i).order-(k i).order)) +
        (∑ i, (k i).order) = (((seed k).inverse m j).term a).order := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel (hbase i)
  omega
omit [Fintype ι] [DecidableEq ι] in
theorem radius_power_cancel {r : ℝ} (hr : r ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    r^a * (r⁻¹)^b = (r⁻¹)^(b-a) := by
  calc
    _ = r^a * ((r⁻¹)^a * (r⁻¹)^(b-a)) := by
      rw [← pow_add,Nat.add_sub_of_le hab]
    _ = (r*r⁻¹)^a * (r⁻¹)^(b-a) := by rw [mul_pow]; ring
    _ = _ := by rw [mul_inv_cancel₀ hr,one_pow,one_mul]
theorem seed_inverse_radius_cancel (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (a : ((seed k).inverse m j).index) :
    (∏ i, (r i)^(k i).order) *
      (∏ i, (r i)⁻¹^((((seed k).inverse m j).term a).jet i).order) =
    ∏ i, (r i)⁻¹^(((((seed k).inverse m j).term a).jet i).order-(k i).order) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact radius_power_cancel (hr i) ((seed_ordersExtend k).inverse j a i)
theorem seed_inverse_radius_le (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) {D : ℝ} (hD : 1 ≤ D)
    (hscale : ∀ i, (r i)⁻¹ ≤ D) (a : ((seed k).inverse m j).index) :
    (∏ i, (r i)^(k i).order) *
      (∏ i, (r i)⁻¹^((((seed k).inverse m j).term a).jet i).order) ≤ D^(2*j) := by
  rw [seed_inverse_radius_cancel m j k r (fun i => (hr i).ne') a]
  calc
    _ ≤ ∏ i, D^(((((seed k).inverse m j).term a).jet i).order-(k i).order) := by
      apply Finset.prod_le_prod (fun i _ => pow_nonneg (inv_nonneg.mpr (hr i).le) _)
      intro i _
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hr i).le) (hscale i) _
    _ = D^(∑ i, (((((seed k).inverse m j).term a).jet i).order-(k i).order)) :=
      Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ D^(2*j) := pow_le_pow_right₀ hD (seed_inverse_added_order m j k a)
end Falconer.MaskJetExpansion
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SeededInverse
section
namespace OAI
namespace Falconer
open scoped ContDiff
namespace MaskJetIndex
theorem value_scaled_input {d : ℕ} (j : MaskJetIndex d) (k : ℕ)
    (hkj : k ≤ j.order) (r : ℝ) (hr : r ≠ 0) (f : Space d → ℂ)
    (hf : ContDiff ℝ ∞ f) (z : Space d) :
    j.value (fun w => r^k • f w) z =
      (((r⁻¹)^(j.order-k) : ℝ) : ℂ) * j.scaledValue r f z := by
  rw [j.value_real_smul (r^k) f hf z,j.value_eq_inv_radius_scaled r hr f z,
    Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,
    MaskJetExpansion.radius_power_cancel hr hkj]
end MaskJetIndex
namespace MaskJetExpansion
variable {ι : Type} {X : Type*} [Fintype ι] [DecidableEq ι]
public noncomputable def seededRadiusWeight (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (r : ι → ℝ) (a : ((seed k).inverse m j).index) : ℝ :=
  ∏ i, (r i)⁻¹^(((((seed k).inverse m j).term a).jet i).order-(k i).order)
theorem seededRadiusWeight_nonneg (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (a : ((seed k).inverse m j).index) :
    0 ≤ seededRadiusWeight m j k r a :=
  Finset.prod_nonneg (fun i _ => pow_nonneg (inv_nonneg.mpr (hr i).le) _)
theorem seededRadiusWeight_le (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) {D : ℝ} (hD : 1 ≤ D)
    (hscale : ∀ i, (r i)⁻¹ ≤ D) (a : ((seed k).inverse m j).index) :
    seededRadiusWeight m j k r a ≤ D^(2*j) := by
  rw [seededRadiusWeight,← seed_inverse_radius_cancel m j k r (fun i => (hr i).ne') a]
  exact seed_inverse_radius_le m j k r hr hD hscale a
theorem inverse_seed_term_normalized (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (B : ι → X → Space (m+3) → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (e : Sphere (m+3)) :
    let T := (seed k).inverse m j
    ∀ a : T.index,
      (T.term a).value (fun i x z => (r i)^(k i).order • B i x z) x e =
        (T.term a).coefficient e * (seededRadiusWeight m j k r a : ℂ) *
          ∏ i, ((T.term a).jet i).scaledValue (r i) (B i x) e := by
  intro T a
  by_cases he : stationaryPatchMask m e = 0
  · have hc : (T.term a).coefficient e = 0 := inverse_coefficient_eq_zero m j (seed k) a e he
    simp only [MaskJetTerm.value,hc,zero_mul]
  · have hnear : ‖(e : Space (m+3))-
        (gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/2 :=
      (poleCutoff_support _ _ he).le.trans (by norm_num)
    have hp : (T.term a).point e = (e : Space (m+3)) :=
      ((seed_hasPointAt k (e : Space (m+3))).inverse hnear j a)
    have hi (i : ι) :
        ((T.term a).jet i).value (fun z => (r i)^(k i).order • B i x z) e =
          (((r i)⁻¹^(((T.term a).jet i).order-(k i).order) : ℝ) : ℂ) *
            ((T.term a).jet i).scaledValue (r i) (B i x) e :=
      MaskJetIndex.value_scaled_input _ _ ((seed_ordersExtend k).inverse j a i)
        (r i) (hr i) (B i x) (hB i x) e
    unfold MaskJetTerm.value
    rw [hp]
    simp_rw [hi]
    have hw : (∏ i, (((r i)⁻¹^(((T.term a).jet i).order-(k i).order) : ℝ) : ℂ)) =
        (seededRadiusWeight m j k r a : ℂ) := by
      exact_mod_cast (rfl :
      (∏ i, (r i)⁻¹^(((T.term a).jet i).order-(k i).order)) =
        seededRadiusWeight m j k r a)
    rw [Finset.prod_mul_distrib,hw,mul_assoc]
theorem localInverseAmplitude_seeded_jets (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (B : ι → X → Space (m+3) → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (e : Sphere (m+3)) :
    let T := (seed k).inverse m j
    localInverseAmplitude m (fun z => ∏ i, (k i).scaledValue (r i) (B i x) z) j e =
      ∑ a : T.index, (T.term a).coefficient e * (seededRadiusWeight m j k r a : ℂ) *
        ∏ i, ((T.term a).jet i).scaledValue (r i) (B i x) e := by
  intro T
  let C : ι → X → Space (m+3) → ℂ := fun i x z => (r i)^(k i).order • B i x z
  have hC (i : ι) (x : X) : ContDiff ℝ ∞ (C i x) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Space (m+3) => (r i)^(k i).order)).smul (hB i x)
  have hseed : (seed k).value C x = fun z => ∏ i, (k i).scaledValue (r i) (B i x) z := by
    funext z
    rw [seed_value]
    apply Finset.prod_congr rfl
    intro i _
    exact (k i).value_real_smul _ _ (hB i x) z
  have hv := inverse_value m j (seed k) C hC x e
  rw [hseed] at hv
  rw [← hv]
  apply Finset.sum_congr rfl
  intro a _
  exact inverse_seed_term_normalized m j k r hr B hB x e a
theorem card_inverse_seed (m j : ℕ) (k : ι → MaskJetIndex (m+3)) :
    Fintype.card ((seed k).inverse m j).index =
      inverseMultiplicity (m+2) j * (1+Fintype.card ι*(m+3))^(2*j) := by
  rw [card_inverse]
  change Fintype.card Unit * _ * _ = _
  rw [Fintype.card_unique,one_mul]
theorem inverse_seed_geometryCoveredBy_unit (m j : ℕ) (k : ι → MaskJetIndex (m+3)) :
    ((seed k).inverse m j).GeometryCoveredBy
      ((product : MaskJetExpansion Unit (m+3) (Space (m+3))).inverse m j) :=
  (seed_geometryCoveredBy_unit k).inverse j
omit [Fintype ι] [DecidableEq ι] in
theorem inverse_seed_coefficient_derivatives (m j t : ℕ)
    {s : Set (Space (m+3))} (hs : IsCompact s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      ∀ (k : ι → MaskJetIndex (m+3)) (a : ((seed k).inverse m j).index),
        ∀ z ∈ s, ‖iteratedFDeriv ℝ t (((seed k).inverse m j).term a).coefficient z‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := coefficient_derivatives_bounded_on
    ((product : MaskJetExpansion Unit (m+3) (Space (m+3))).inverse m j) t hs
  refine ⟨C,hC,?_⟩
  intro ι _ _ k a z hz
  obtain ⟨b,hcoeff,_⟩ := inverse_seed_geometryCoveredBy_unit m j k a
  rw [hcoeff]
  exact hbound b z hz
end MaskJetExpansion
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.InverseAngularSymbol
section
namespace OAI
namespace Falconer
open Set Metric
open scoped ContDiff
theorem inverse_seed_coefficient_budget (m j K : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      ∀ (k : ι → MaskJetIndex (m+3))
        (a : ((MaskJetExpansion.seed k).inverse m j).index),
      ∀ t ≤ K, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ t (((MaskJetExpansion.seed k).inverse m j).term a).coefficient w‖ ≤ C := by
  classical
  have hs : IsCompact (Sphere (m+3)) := isCompact_sphere (0 : Space (m+3)) 1
  choose c hc hb using fun t : Fin (K+1) =>
    MaskJetExpansion.inverse_seed_coefficient_derivatives m j t.val hs
  let C := 1+∑ t : Fin (K+1), c t
  have hsum : 0 ≤ ∑ t : Fin (K+1), c t := Finset.sum_nonneg (fun t _ => hc t)
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro ι _ _ k a t ht w
  let q : Fin (K+1) := ⟨t,Nat.lt_succ_of_le ht⟩
  have hsingle : c q ≤ ∑ t : Fin (K+1), c t :=
    Finset.single_le_sum (fun t _ => hc t) (Finset.mem_univ q)
  exact (hb q ι k a w w.property).trans (by dsimp [C]; linarith)
theorem inverse_angular_symbol (m j K : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      ∀ (k : ι → MaskJetIndex (m+3))
        (a : ((MaskJetExpansion.seed k).inverse m j).index)
        (p : MaskJetIndex (m+3)) (L : ℕ) (f : Space (m+3) → ℂ),
      ContDiff ℝ ∞ f → ∀ D : ℝ, 1 ≤ D → p.order+K ≤ L →
      (∀ t ≤ L, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t f w‖ ≤ D^t) →
      let g := fun z => (((MaskJetExpansion.seed k).inverse m j).term a).coefficient z *
        p.scaledValue D⁻¹ f z
      ContDiff ℝ ∞ (normalizedAngular A g) ∧
      (∀ t ≤ K, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ t (normalizedAngular A g) w‖ ≤ D^t) ∧
      ChartSymbolControl K
        (fun (_ : Space (m+3)) (w : Sphere (m+3)) => normalizedAngular A g w) 1 D := by
  obtain ⟨C,hC,hcoeff⟩ := inverse_seed_coefficient_budget m j K
  obtain ⟨H,hH,hnormalize⟩ := ambient_angular_normalization (m+1) K
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hpow : 1 ≤ (2 : ℝ)^K := one_le_pow₀ (by norm_num)
  have hP : 1 ≤ (2 : ℝ)^K*C :=
    (show 1 = (1:ℝ)*1 by ring).le.trans (mul_le_mul hpow hC (by norm_num) (by positivity))
  have hA : 1 ≤ H*((2 : ℝ)^K*C) :=
    (show 1 = (1:ℝ)*1 by ring).le.trans (mul_le_mul hH hP (by norm_num) (by positivity))
  refine ⟨H*((2 : ℝ)^K*C),hA,?_⟩
  intro ι _ _ k a p L f hf D hD hLK hb g
  have hg : ContDiff ℝ ∞ g :=
    (((MaskJetExpansion.seed k).inverse m j).term a).coefficient_smooth.mul
      (p.scaledValue_contDiff D⁻¹ f hf)
  have hp := p.angular_budget_shift f hf hD (by omega) hb
  have hbudget : ∀ t ≤ K, ∀ w : Sphere (m+3),
      ‖iteratedFDeriv ℝ t g w‖ ≤ ((2 : ℝ)^K*C)*D^t := by
    intro t ht w
    have hprod := mixed_product_uniform_bound_at
      ((((MaskJetExpansion.seed k).inverse m j).term a).coefficient_smooth.contDiffAt)
      ((p.scaledValue_contDiff D⁻¹ f hf).contDiffAt) hC0.le
      (pow_nonneg (zero_le_one.trans hD) t) t
      (fun l hl => hcoeff ι k a l (hl.trans ht) w)
      (fun l hl => (hp l (by omega) w).trans (pow_le_pow_right₀ hD hl))
    exact hprod.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht) hC0.le)
      (pow_nonneg (zero_le_one.trans hD) t))
  exact hnormalize g hg ((2 : ℝ)^K*C) D (zero_lt_one.trans_le hP) hD hbudget
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RotatedInverse
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
public noncomputable def rotatedInverseAmplitude (m : ℕ) (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3))
    (B : Space (m+3) → ℂ) (j : ℕ) (w : Space (m+3)) : ℂ :=
  localInverseAmplitude m (B ∘ T.symm) j (T w)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.MaskJetIsometry
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
namespace MaskJetIndex
variable {d : ℕ}
public noncomputable def mapIsometry (j : MaskJetIndex d) (T : Space d ≃ₗᵢ[ℝ] Space d) : MaskJetIndex d where
  order := j.order
  vectors := fun i => T (j.vectors i)
  norm_vectors := fun i => by rw [T.norm_map]; exact j.norm_vectors i
theorem normalizedValue_comp_isometry (j : MaskJetIndex d) (T : Space d ≃ₗᵢ[ℝ] Space d)
    (r : ℝ) {B : Space d → ℝ} (hB : ContDiff ℝ ∞ B) (z : Space d) :
    j.normalizedValue r (B ∘ T) z = (j.mapIsometry T).normalizedValue r B (T z) := by
  unfold normalizedValue
  change ((r^j.order*(iteratedFDeriv ℝ j.order
    (B ∘ (T.toContinuousLinearEquiv.toContinuousLinearMap : Space d → Space d)) z) j.vectors:ℝ):ℂ) = _
  rw [T.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right hB z (WithTop.coe_le_coe.mpr le_top)]
  rfl
end MaskJetIndex
namespace MaskJetExpansion
variable {ι : Type} {X : Type*} [Fintype ι] [DecidableEq ι]
theorem rotatedInverseAmplitude_product_radius_jets (m j : ℕ)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3))
    (r : ι → ℝ) (hr : ∀ i, r i ≠ 0) (B : ι → X → Space (m+3) → ℝ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (x : X) (e : Sphere (m+3)) :
    let S := (product : MaskJetExpansion ι (m+3) (Space (m+3))).inverse m j
    rotatedInverseAmplitude m T (fun z => ∏ i, (B i x z:ℂ)) j e =
      ∑ a : S.index, (S.term a).radiusCoefficient r (T e) *
        ∏ i, (((S.term a).jet i).mapIsometry T.symm).normalizedValue (r i) (B i x) e := by
  intro S
  have hh := localInverseAmplitude_product_radius_jets_global m j r hr
    (fun i x => B i x ∘ T.symm) (fun i x => (hB i x).comp T.symm.contDiff) x (sphereMap T e)
  change localInverseAmplitude m (fun z => ∏ i, (B i x (T.symm z):ℂ)) j (T e) = _ at hh
  change localInverseAmplitude m (fun z => ∏ i, (B i x (T.symm z):ℂ)) j (T e) = _
  rw [hh]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [MaskJetIndex.normalizedValue_comp_isometry _ _ _ (hB i x)]
  simp only [sphereMap,T.symm_apply_apply]
  rfl
end MaskJetExpansion
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.RotatedInverseSymbols
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
public abbrev RootInverseIndex (m j : ℕ) (F : Finset PolicyDescriptor) :=
  ((MaskJetExpansion.product : MaskJetExpansion ({b // b ∈ F} ⊕ {b // b ∈ F})
    (m+3) (Space (m+3))).inverse m j).index
public noncomputable def rootInverseTerm (m j : ℕ) (F : Finset PolicyDescriptor)
    (a : RootInverseIndex m j F) :=
  (((MaskJetExpansion.product : MaskJetExpansion ({b // b ∈ F} ⊕ {b // b ∈ F})
    (m+3) (Space (m+3))).inverse m j).term a)
theorem rotated_inverse_coefficient_symbol (m j L : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (F : Finset PolicyDescriptor)
      (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (a : RootInverseIndex m j F),
      let g := normalizedAngular A ((rootInverseTerm m j F a).coefficient ∘ T)
      ContDiff ℝ ∞ g ∧
      (∀ t ≤ L, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t g w‖ ≤ (1:ℝ)^t) ∧
      ChartSymbolControl L (fun (_ : Space (m+3)) (w : Sphere (m+3)) => g w) 1 1 := by
  obtain ⟨C,hC,hcoeff⟩ := inverse_seed_coefficient_budget m j L
  obtain ⟨H,hH,hnormalize⟩ := ambient_angular_normalization (m+1) L
  refine ⟨H*C,one_le_mul_of_one_le_of_one_le hH hC,?_⟩
  intro F T a
  let B := (rootInverseTerm m j F a).coefficient
  have hB : ContDiff ℝ ∞ (B ∘ T) := (rootInverseTerm m j F a).coefficient_smooth.comp T.contDiff
  have hb : ∀ t ≤ L, ∀ w : Sphere (m+3), ‖iteratedFDeriv ℝ t (B ∘ T) w‖ ≤ C*(1:ℝ)^t := by
    intro t ht w
    rw [T.norm_iteratedFDeriv_comp_right,one_pow,mul_one]
    exact hcoeff ({b // b ∈ F} ⊕ {b // b ∈ F}) (fun _ => MaskJetIndex.zero (m+3)) a t ht (sphereMap T w)
  exact hnormalize (B ∘ T) hB C 1 (zero_lt_one.trans_le hC) le_rfl hb
public noncomputable def rootInverseLeftJets (m j : ℕ) (F : Finset PolicyDescriptor)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (a : RootInverseIndex m j F) :
    PolicyDescriptor → MaskJetIndex (m+3) :=
  fun b => if hb : b ∈ F then ((rootInverseTerm m j F a).jet (.inl ⟨b,hb⟩)).mapIsometry T.symm
    else MaskJetIndex.zero (m+3)
public noncomputable def rootInverseRightJets (m j : ℕ) (F : Finset PolicyDescriptor)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (a : RootInverseIndex m j F) :
    PolicyDescriptor → MaskJetIndex (m+3) :=
  fun b => if hb : b ∈ F then ((rootInverseTerm m j F a).jet (.inr ⟨b,hb⟩)).mapIsometry T.symm
    else MaskJetIndex.zero (m+3)
theorem rootInverseLeftJets_order (m j : ℕ) (F : Finset PolicyDescriptor)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (a : RootInverseIndex m j F) :
    (∑ b ∈ F, (rootInverseLeftJets m j F T a b).order) ≤ 2*j := by
  have h := (MaskJetExpansion.product_hasOrder (ι := {b // b ∈ F} ⊕ {b // b ∈ F})).inverse j a
  change (∑ b, ((rootInverseTerm m j F a).jet b).order) ≤ 0+2*j at h
  rw [Fintype.sum_sum_type] at h
  have he : (∑ b ∈ F, (rootInverseLeftJets m j F T a b).order) =
      ∑ b : {b // b ∈ F}, ((rootInverseTerm m j F a).jet (.inl b)).order := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro b _
    simp only [rootInverseLeftJets,dif_pos b.property,MaskJetIndex.mapIsometry]
  rw [he]
  omega
theorem rootInverseRightJets_order (m j : ℕ) (F : Finset PolicyDescriptor)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (a : RootInverseIndex m j F) :
    (∑ b ∈ F, (rootInverseRightJets m j F T a b).order) ≤ 2*j := by
  have h := (MaskJetExpansion.product_hasOrder (ι := {b // b ∈ F} ⊕ {b // b ∈ F})).inverse j a
  change (∑ b, ((rootInverseTerm m j F a).jet b).order) ≤ 0+2*j at h
  rw [Fintype.sum_sum_type] at h
  have he : (∑ b ∈ F, (rootInverseRightJets m j F T a b).order) =
      ∑ b : {b // b ∈ F}, ((rootInverseTerm m j F a).jet (.inr b)).order := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro b _
    simp only [rootInverseRightJets,dif_pos b.property,MaskJetIndex.mapIsometry]
  rw [he]
  omega
public structure RotatedRootSymbols (m j L : ℕ) (F : Finset PolicyDescriptor)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (A : ℝ) where
  left : RootInverseIndex m j F → DescriptorJetSymbol (m+1) (2*j) L F 1
  right : RootInverseIndex m j F → DescriptorJetSymbol (m+1) (2*j) L F 1
  left_jet : ∀ a, (left a).jet = rootInverseLeftJets m j F T a
  right_jet : ∀ a, (right a).jet = rootInverseRightJets m j F T a
  left_angular : ∀ a, (left a).angular = normalizedAngular A ((rootInverseTerm m j F a).coefficient ∘ T)
  right_angular : ∀ a, (right a).angular = fun _ => 1
  left_spatial : ∀ a, (left a).spatial = fun _ => 1
  right_spatial : ∀ a, (right a).spatial = fun _ => 1
theorem exists_rotatedRootSymbols (m j L : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (F : Finset PolicyDescriptor)
      (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)), Nonempty (RotatedRootSymbols m j L F T A) := by
  obtain ⟨A,hA,hcoeff⟩ := rotated_inverse_coefficient_symbol m j L
  refine ⟨A,hA,?_⟩
  intro F T
  let base := DescriptorJetSymbol.base (n := m+1) F (2*j) L 1 (by norm_num)
    (fun _ => 1) measurable_const (by simp)
  let left (a : RootInverseIndex m j F) : DescriptorJetSymbol (m+1) (2*j) L F 1 :=
    { base with
      jet := rootInverseLeftJets m j F T a
      order_le := rootInverseLeftJets_order m j F T a
      angular := normalizedAngular A ((rootInverseTerm m j F a).coefficient ∘ T)
      angular_smooth := (hcoeff F T a).1
      angular_derivative := (hcoeff F T a).2.1
      angular_control := (hcoeff F T a).2.2 }
  let right (a : RootInverseIndex m j F) : DescriptorJetSymbol (m+1) (2*j) L F 1 :=
    { base with jet := rootInverseRightJets m j F T a, order_le := rootInverseRightJets_order m j F T a }
  exact ⟨⟨left,right,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RotatedInverseExpansion
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
public noncomputable def rootInverseRadii (F : Finset PolicyDescriptor) (N : ℕ) (σ : ℝ) :
    {b // b ∈ F} ⊕ {b // b ∈ F} → ℝ :=
  Sum.elim (fun b => descriptorMaskRadius N σ b) (fun b => descriptorMaskRadius N σ b)
public noncomputable def rootInverseWeight (m j : ℕ) (F : Finset PolicyDescriptor) (N : ℕ) (σ : ℝ)
    (a : RootInverseIndex m j F) : ℝ :=
  ∏ b, (rootInverseRadii F N σ b)⁻¹^((rootInverseTerm m j F a).jet b).order
namespace RotatedRootSymbols
variable {m j L : ℕ} {F : Finset PolicyDescriptor}
  {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} {A : ℝ}
theorem left_value (H : RotatedRootSymbols m j L F T A)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (U : ℝ) (a : RootInverseIndex m j F) (x : Space (m+3)) (w : Sphere (m+3)) :
    (H.left a).value Q ρ profile N σ J i S U x w =
      (∏ b : {b // b ∈ F}, (((rootInverseTerm m j F a).jet (.inl b)).mapIsometry T.symm).normalizedValue
        (descriptorMaskRadius N σ b) (descriptorAmbientMask Q ρ profile N σ J i b (S b) x) w) *
      ((U⁻¹:ℝ):ℂ)*normalizedAngular A ((rootInverseTerm m j F a).coefficient ∘ T) w := by
  simp only [DescriptorJetSymbol.value,DescriptorJetSymbol.multiplier,descriptorJetProduct,H.left_spatial,
    H.left_angular,one_mul,id_eq]
  rw [H.left_jet a]
  rw [← Finset.prod_coe_sort]
  have hp : (∏ b : {b // b ∈ F},
      normalizedDescriptorJet Q ρ profile N σ J i b (S b)
        (rootInverseLeftJets m j F T a b).order (rootInverseLeftJets m j F T a b).vectors x w) =
      ∏ b : {b // b ∈ F}, (((rootInverseTerm m j F a).jet (.inl b)).mapIsometry T.symm).normalizedValue
        (descriptorMaskRadius N σ b) (descriptorAmbientMask Q ρ profile N σ J i b (S b) x) w := by
    apply Finset.prod_congr rfl
    intro b _
    have hj : rootInverseLeftJets m j F T a b =
        ((rootInverseTerm m j F a).jet (.inl b)).mapIsometry T.symm := by
      unfold rootInverseLeftJets
      exact dif_pos b.property
    rw [hj]
    rfl
  change (∏ b : {b // b ∈ F}, _) * _ = _
  rw [hp]
  ring
theorem right_value (H : RotatedRootSymbols m j L F T A)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (U : ℝ) (a : RootInverseIndex m j F) (y : Space (m+3)) (w : Sphere (m+3)) :
    (H.right a).value Q ρ profile N σ J i S U y w =
      (∏ b : {b // b ∈ F}, (((rootInverseTerm m j F a).jet (.inr b)).mapIsometry T.symm).normalizedValue
        (descriptorMaskRadius N σ b) (descriptorAmbientMask Q ρ profile N σ J i b (S b) y) w) *
      ((U⁻¹:ℝ):ℂ) := by
  simp only [DescriptorJetSymbol.value,DescriptorJetSymbol.multiplier,descriptorJetProduct,H.right_spatial,
    H.right_angular,one_mul,mul_one,id_eq]
  rw [H.right_jet a]
  rw [← Finset.prod_coe_sort]
  congr 1
  apply Finset.prod_congr rfl
  intro b _
  have hj : rootInverseRightJets m j F T a b =
      ((rootInverseTerm m j F a).jet (.inr b)).mapIsometry T.symm := by
    unfold rootInverseRightJets
    exact dif_pos b.property
  rw [hj]
  rfl
theorem expansion (H : RotatedRootSymbols m j L F T A) (hA : 0 < A)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    {U : ℝ} (hU : 0 < U) (x y : Space (m+3)) (w : Sphere (m+3)) :
    rotatedInverseAmplitude m T (descriptorPairAmplitude Q ρ profile N σ J i F S x y) j w =
      ∑ a : RootInverseIndex m j F, ((rootInverseWeight m j F N σ a*(U*A)*U:ℝ):ℂ) *
        ((H.left a).value Q ρ profile N σ J i S U x w *
          (H.right a).value Q ρ profile N σ J i S U y w) := by
  let B : ({b // b ∈ F} ⊕ {b // b ∈ F}) → (Space (m+3) × Space (m+3)) → Space (m+3) → ℝ :=
    fun b xy => Sum.elim (fun c : {b // b ∈ F} => descriptorAmbientMask Q ρ profile N σ J i c (S c) xy.1)
      (fun c : {b // b ∈ F} => descriptorAmbientMask Q ρ profile N σ J i c (S c) xy.2) b
  have hB (b) (xy : Space (m+3) × Space (m+3)) : ContDiff ℝ ∞ (B b xy) := by
    cases b with
    | inl b => exact descriptorAmbientMask_contDiff Q ρ profile N σ J i b (S b) xy.1
    | inr b => exact descriptorAmbientMask_contDiff Q ρ profile N σ J i b (S b) xy.2
  have hp : descriptorPairAmplitude Q ρ profile N σ J i F S x y =
      fun z => ∏ b, (B b (x,y) z:ℂ) := by
    funext z
    simp only [B,descriptorPairAmplitude,descriptorAmbientProduct,Fintype.prod_sum_type,
      Sum.elim_inl,Sum.elim_inr,Complex.ofReal_prod]
    rw [← Finset.prod_coe_sort F,← Finset.prod_coe_sort F]
  rw [hp]
  have hr : ∀ b, rootInverseRadii F N σ b ≠ 0 := by
    intro b
    cases b with
    | inl b => exact (descriptorMaskRadius_pos N σ b).ne'
    | inr b => exact (descriptorMaskRadius_pos N σ b).ne'
  rw [MaskJetExpansion.rotatedInverseAmplitude_product_radius_jets m j T _ hr B hB (x,y) w]
  apply Finset.sum_congr rfl
  intro a _
  change (rootInverseTerm m j F a).radiusCoefficient (rootInverseRadii F N σ) (T w) *
      (∏ b, (((rootInverseTerm m j F a).jet b).mapIsometry T.symm).normalizedValue
        (rootInverseRadii F N σ b) (B b (x,y)) w) = _
  rw [MaskJetTerm.radiusCoefficient]
  change (rootInverseTerm m j F a).coefficient (T w) * (rootInverseWeight m j F N σ a : ℂ) *
      (∏ b, (((rootInverseTerm m j F a).jet b).mapIsometry T.symm).normalizedValue
        (rootInverseRadii F N σ b) (B b (x,y)) w) = _
  rw [Fintype.prod_sum_type,H.left_value,H.right_value]
  simp only [rootInverseRadii,B,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_mul]
  have hn := normalizedAngular_restore hA ((rootInverseTerm m j F a).coefficient ∘ T) (w:Space (m+3))
  simp only [Function.comp_apply] at hn
  have hu : (U:ℂ)*(U⁻¹:ℝ) = 1 := by
    rw [← Complex.ofReal_mul,mul_inv_cancel₀ hU.ne',Complex.ofReal_one]
  rw [← hn]
  symm
  calc
    _ = ((A:ℂ)*normalizedAngular A ((rootInverseTerm m j F a).coefficient ∘ T) w) *
        (rootInverseWeight m j F N σ a : ℂ) *
        ((∏ b : {b // b ∈ F}, (((rootInverseTerm m j F a).jet (.inl b)).mapIsometry T.symm).normalizedValue
          (descriptorMaskRadius N σ b) (descriptorAmbientMask Q ρ profile N σ J i b (S b) x) w) *
        (∏ b : {b // b ∈ F}, (((rootInverseTerm m j F a).jet (.inr b)).mapIsometry T.symm).normalizedValue
          (descriptorMaskRadius N σ b) (descriptorAmbientMask Q ρ profile N σ J i b (S b) y) w)) *
        ((U:ℂ)*(U⁻¹:ℝ))*((U:ℂ)*(U⁻¹:ℝ)) := by ring
    _ = _ := by rw [hu]; ring
end RotatedRootSymbols
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.NormalizedShellCoefficients
section
namespace OAI
namespace Falconer
theorem normalized_stationary_coefficient_le {p q j : ℕ}
    (hpq : p+q ≤ 2*j) {Λ D s h : ℝ} (hΛ : 0 < Λ) (hD : 1 ≤ D)
    (hs : 0 < s) (hh : 0 ≤ h) (hDΛ : D^2 ≤ Λ) (hΛs : Λ ≤ 4*s) :
    |Λ^h*(Λ^j)⁻¹*D^(p+q)/(s^h)| ≤ 4^h := by
  have hc : 0 ≤ Λ^h*(Λ^j)⁻¹*D^(p+q) := by positivity
  rw [abs_of_nonneg (div_nonneg hc (Real.rpow_nonneg hs.le _))]
  have hratio : D^2/Λ ≤ 1 := (div_le_one hΛ).mpr hDΛ
  have hpow : (D^2/Λ)^j ≤ 1 := pow_le_one₀ (by positivity) hratio
  have hnum : Λ^h*(Λ^j)⁻¹*D^(p+q) ≤ Λ^h :=
    (stationary_normalized_coefficient_le hpq hΛ hD h).trans
      ((mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hΛ.le _)).trans_eq (mul_one _))
  calc
    _ ≤ Λ^h/s^h := div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hs.le _)
    _ = (Λ/s)^h := (Real.div_rpow hΛ.le hs.le h).symm
    _ ≤ 4^h := Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hs).mpr hΛs) hh
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RotatedInverseCoefficient
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem rootInverseTerm_order (m j : ℕ) (F : Finset PolicyDescriptor)
    (a : RootInverseIndex m j F) :
    (∑ b, ((rootInverseTerm m j F a).jet b).order) ≤ 2*j := by
  simpa only [MaskJetTerm.order,Nat.zero_add,rootInverseTerm] using
    (MaskJetExpansion.product_hasOrder (ι := {b // b ∈ F} ⊕ {b // b ∈ F})).inverse (m := m) j a
theorem card_rootInverseIndex (m j : ℕ) (F : Finset PolicyDescriptor) :
    Fintype.card (RootInverseIndex m j F) =
      MaskJetExpansion.inverseMultiplicity (m+2) j*(1+2*F.card*(m+3))^(2*j) := by
  rw [MaskJetExpansion.card_inverse_product,Fintype.card_sum]
  simp only [Fintype.card_coe]
  congr 3
  ring
theorem rootInverseWeight_nonneg (m j : ℕ) (F : Finset PolicyDescriptor) (N : ℕ) (σ : ℝ)
    (a : RootInverseIndex m j F) : 0 ≤ rootInverseWeight m j F N σ a := by
  apply Finset.prod_nonneg
  intro b _
  apply pow_nonneg
  apply inv_nonneg.mpr
  cases b with
  | inl b => exact (descriptorMaskRadius_pos N σ b).le
  | inr b => exact (descriptorMaskRadius_pos N σ b).le
theorem rootInverseWeight_le (m j : ℕ) (F : Finset PolicyDescriptor) (N : ℕ) (σ : ℝ)
    {E : ℝ} (hE : 1 ≤ E)
    (hF : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (a : RootInverseIndex m j F) : rootInverseWeight m j F N σ a ≤ E^(2*j) := by
  have hr (b) : 0 ≤ (rootInverseRadii F N σ b)⁻¹ := by
    cases b with
    | inl b => exact inv_nonneg.mpr (descriptorMaskRadius_pos N σ b).le
    | inr b => exact inv_nonneg.mpr (descriptorMaskRadius_pos N σ b).le
  have hbound (b) : (rootInverseRadii F N σ b)⁻¹ ≤ E := by
    cases b with
    | inl b => exact hF b b.property
    | inr b => exact hF b b.property
  calc
    _ ≤ ∏ b : {b // b ∈ F} ⊕ {b // b ∈ F}, E^((rootInverseTerm m j F a).jet b).order :=
      Finset.prod_le_prod (fun b _ => pow_nonneg (hr b) _)
        (fun b _ => pow_le_pow_left₀ (hr b) (hbound b) _)
    _ = E^(∑ b, ((rootInverseTerm m j F a).jet b).order) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ E^(2*j) := pow_le_pow_right₀ hE (rootInverseTerm_order m j F a)
theorem rotated_root_normalized_coefficient_le (m j : ℕ) (F : Finset PolicyDescriptor)
    (N : ℕ) (σ U A : ℝ) {E Λ V h : ℝ} (hE : 1 ≤ E)
    (hF : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hΛ : 0 < Λ) (hV : 0 < V) (hh : 0 ≤ h)
    (hEΛ : E^2 ≤ Λ) (hΛV : Λ ≤ 4*V) (a : RootInverseIndex m j F) :
    ‖((Λ^h*(Λ^j)⁻¹/(V^h) : ℝ) : ℂ)*
      (rootInverseWeight m j F N σ a*(U*A)*U : ℝ)‖ ≤ (|U*A| * |U|)*4^h := by
  have hγ : 0 ≤ Λ^h*(Λ^j)⁻¹/(V^h) := by positivity
  have hr := normalized_stationary_coefficient_le
    (p := 2*j) (q := 0) (j := j) (by omega) hΛ hE hV hh hEΛ hΛV
  simp only [add_zero] at hr
  have hr' : Λ^h*(Λ^j)⁻¹*E^(2*j)/(V^h) ≤ (4:ℝ)^h := (le_abs_self _).trans hr
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hγ,abs_mul,abs_mul,abs_of_nonneg (rootInverseWeight_nonneg m j F N σ a)]
  calc
    _ ≤ (Λ^h*(Λ^j)⁻¹/(V^h))*(E^(2*j)*|U*A| * |U|) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (rootInverseWeight_le m j F N σ hE hF a) (abs_nonneg _))
          (abs_nonneg _)) hγ
    _ = (|U*A| * |U|)*(Λ^h*(Λ^j)⁻¹*E^(2*j)/(V^h)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr' (by positivity)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.InverseSphereFubini
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
variable {d : ℕ}
theorem spatial_inverse_sphere_joint_integrable
    (δ : ℝ) (hδ : 0 < δ) (j : ℕ) (s : ℝ)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) :
    Integrable (fun p : Sphere d × (Space d × Space d) =>
      (↑((dist p.2.1 p.2.2/s)^j)⁻¹ : ℂ) *
        (Complex.exp (Complex.I*((r*inner ℝ (p.1 : Space d) (p.2.1-p.2.2) : ℝ) : ℂ))*
          (b p.2.1 p.1*star (c p.2.2 p.1)))) ((sphereMeasure d).prod (μ.prod ν)) := by
  let K : Sphere d × (Space d × Space d) → ℂ := fun p =>
    (↑((dist p.2.1 p.2.2/s)^j)⁻¹ : ℂ) *
      (Complex.exp (Complex.I*((r*inner ℝ (p.1 : Space d) (p.2.1-p.2.2) : ℝ) : ℂ))*
        (b p.2.1 p.1*star (c p.2.2 p.1)))
  have hK : Measurable K := by
    apply Measurable.mul
    · exact Complex.measurable_ofReal.comp
        (((measurable_snd.fst.dist measurable_snd.snd).div_const s).pow_const j).inv
    · apply Measurable.mul
      · fun_prop
      · exact (hb.comp (measurable_snd.fst.prodMk measurable_fst)).mul
          (continuous_star.measurable.comp (hc.comp (measurable_snd.snd.prodMk measurable_fst)))
  have hbound : ∀ᵐ p ∂(sphereMeasure d).prod (μ.prod ν), ‖K p‖ ≤ (δ^j)⁻¹*(B*C) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hsep] with p hp
    have hp0 : 0 ≤ dist p.2.1 p.2.2/s := (hδ.trans_le hp).le
    have hpower : ((dist p.2.1 p.2.2/s)^j)⁻¹ ≤ (δ^j)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hδ j)
        (pow_le_pow_left₀ hδ.le hp j)
    have hphase : ‖Complex.exp
        (Complex.I*((r*inner ℝ (p.1 : Space d) (p.2.1-p.2.2) : ℝ) : ℂ))‖ = 1 := by
      simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
    simp only [K,norm_mul,hphase,one_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hp0 j))]
    exact mul_le_mul hpower (mul_le_mul (hbB _ _) (hcC _ _) (norm_nonneg _) hB)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr (pow_nonneg hδ.le j))
  exact Integrable.of_bound hK.aestronglyMeasurable ((δ^j)⁻¹*(B*C)) hbound
theorem spatial_inverse_sphere_term_integrable
    (δ : ℝ) (hδ : 0 < δ) (j : ℕ) (s : ℝ)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s)
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) :
    Integrable (fun z : Space d × Space d =>
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        ∫ w : Sphere d,
          Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
            (b z.1 w*star (c z.2 w)) ∂sphereMeasure d) (μ.prod ν) := by
  simpa only [integral_const_mul] using
    (spatial_inverse_sphere_joint_integrable δ hδ j s μ ν hsep b c hb hc hB hbB hcC r).integral_prod_right
theorem spatial_inverse_sphere_separation
    (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ℕ) {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ L)
    (M P : ℝ) (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) :
    (M⁻¹*P⁻¹) • ∫ z : Space d × Space d,
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        ∫ w : Sphere d,
          Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
            (b z.1 w*star (c z.2 w)) ∂sphereMeasure d ∂μ.prod ν =
    ∫ w : Sphere d, (∫ ξ : Space d, spatialFourierCoeff (d := d) δ L hδ hL j ξ *
      (endpointTransform μ M (fun x w => spatialFourierPhase s ξ x*b x w) r w *
        star (endpointTransform ν P (fun x w => spatialFourierPhase s ξ x*c x w) r w)))
      ∂sphereMeasure d := by
  let K : Sphere d × (Space d × Space d) → ℂ := fun p =>
    (↑((dist p.2.1 p.2.2/s)^j)⁻¹ : ℂ) *
      (Complex.exp (Complex.I*((r*inner ℝ (p.1 : Space d) (p.2.1-p.2.2) : ℝ) : ℂ))*
        (b p.2.1 p.1*star (c p.2.2 p.1)))
  have hi : Integrable K ((sphereMeasure d).prod (μ.prod ν)) :=
    spatial_inverse_sphere_joint_integrable δ hδ j s μ ν
      (hsep.mono fun _ hz => hz.1) b c hb hc hB hbB hcC r
  have hswap := (integral_integral_swap (f := fun w z => K (w,z)) hi).symm
  have he : (∫ z : Space d × Space d,
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        ∫ w : Sphere d,
          Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
            (b z.1 w*star (c z.2 w)) ∂sphereMeasure d ∂μ.prod ν) =
        ∫ w : Sphere d, ∫ z : Space d × Space d, K (w,z) ∂μ.prod ν ∂sphereMeasure d := by
    simpa only [K,integral_const_mul] using hswap
  rw [he,← integral_smul]
  apply integral_congr_ae
  filter_upwards with w
  exact spatial_inverse_endpoint_separation δ L hδ hL j hs μ ν hsep M P b c hb hc hB hbB hcC r w
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.InverseScalarPullout
section
namespace OAI
namespace Falconer
open scoped ContDiff
private theorem localInverseAmplitude_single_jet (m j : ℕ)
    (f : Space (m+3) → ℂ) (hf : ContDiff ℝ ∞ f) (e : Space (m+3)) :
    let T := (MaskJetExpansion.product :
      MaskJetExpansion Unit (m+3) (Space (m+3))).inverse m j
    localInverseAmplitude m f j e =
      ∑ a : T.index, (T.term a).coefficient e *
        ((T.term a).jet ()).value f ((T.term a).point e) := by
  intro T
  let B : Unit → Unit → Space (m+3) → ℂ := fun _ _ => f
  have hv := MaskJetExpansion.inverse_value m j MaskJetExpansion.product B
    (fun _ _ => hf) () e
  have hp : (MaskJetExpansion.product : MaskJetExpansion Unit (m+3) (Space (m+3))).value
      B () = f := by
    funext z
    simp only [MaskJetExpansion.product_value,Fintype.prod_unique]
    rfl
  rw [hp] at hv
  simpa only [MaskJetExpansion.value,MaskJetTerm.value,Fintype.prod_unique] using hv.symm
theorem localInverseAmplitude_const_mul (m j : ℕ) (c : ℂ)
    (f : Space (m+3) → ℂ) (hf : ContDiff ℝ ∞ f) (e : Space (m+3)) :
    localInverseAmplitude m (fun z => c*f z) j e = c*localInverseAmplitude m f j e := by
  rw [localInverseAmplitude_single_jet m j _ (contDiff_const.mul hf) e,
    localInverseAmplitude_single_jet m j f hf e,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [MaskJetIndex.value_const_mul _ c f hf]
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.MaskJetSeparation
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
namespace MaskJetIndex
theorem normalizedValue_contDiff {d : ℕ} (j : MaskJetIndex d) (r : ℝ)
    (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (j.normalizedValue r f) := by
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j.order => Space d) ℝ j.vectors).contDiff.comp
      (hf.iteratedFDeriv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + _ ≤ ⊤)))))
end MaskJetIndex
namespace SmoothSeparation
variable {X Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
public noncomputable def scaleTerms (S : SmoothSeparation X Y E) (c : S.index → ℂ) :
    SmoothSeparation X Y E where
  index := S.index
  finite := S.finite
  left := fun i x z => c i*S.left i x z
  right := S.right
  left_smooth := fun i x => contDiff_const.mul (S.left_smooth i x)
  right_smooth := S.right_smooth
theorem scaleTerms_value (S : SmoothSeparation X Y E) (c : S.index → ℂ)
    (x : X) (y : Y) (z : E) :
    (S.scaleTerms c).value x y z = ∑ i : S.index, c i*(S.left i x z*S.right i y z) := by
  apply Finset.sum_congr rfl
  intro i _
  exact mul_assoc _ _ _
end SmoothSeparation
variable {ι τ : Type} {X Y : Type*} [Fintype ι] [Fintype τ]
  [DecidableEq ι] [DecidableEq τ]
public noncomputable abbrev inversePairJets (m j : ℕ) :
    MaskJetExpansion (ι ⊕ τ) (m+3) (Space (m+3)) :=
  (MaskJetExpansion.product : MaskJetExpansion (ι ⊕ τ) (m+3) (Space (m+3))).inverse m j
public noncomputable def inverseJetRadiusWeight (m j : ℕ) (r : ι ⊕ τ → ℝ)
    (a : (inversePairJets (ι := ι) (τ := τ) m j).index) : ℝ :=
  ∏ i, (r i)⁻¹^(((inversePairJets (ι := ι) (τ := τ) m j).term a).jet i).order
public noncomputable def inverseJetSeparation (m j : ℕ) (r : ι ⊕ τ → ℝ)
    (B : ι → X → Space (m+3) → ℝ) (C : τ → Y → Space (m+3) → ℝ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (hC : ∀ i y, ContDiff ℝ ∞ (C i y)) :
    SmoothSeparation X Y (Space (m+3)) where
  index := (inversePairJets (ι := ι) (τ := τ) m j).index
  finite := inferInstance
  left := fun a x z => ((inversePairJets (ι := ι) (τ := τ) m j).term a).coefficient z *
    ∏ i, (((inversePairJets (ι := ι) (τ := τ) m j).term a).jet (.inl i)).normalizedValue (r (.inl i)) (B i x) z
  right := fun a y z =>
    ∏ i, (((inversePairJets (ι := ι) (τ := τ) m j).term a).jet (.inr i)).normalizedValue (r (.inr i)) (C i y) z
  left_smooth := fun a x => ((inversePairJets (ι := ι) (τ := τ) m j).term a).coefficient_smooth.mul
    (contDiff_prod (fun i _ => MaskJetIndex.normalizedValue_contDiff _ _ _ (hB i x)))
  right_smooth := fun _a y =>
    contDiff_prod (fun i _ => MaskJetIndex.normalizedValue_contDiff _ _ _ (hC i y))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.SeededSeparation
section
namespace OAI
namespace Falconer
open scoped ContDiff
variable {ι τ : Type} {X Y : Type*} [Fintype ι] [Fintype τ]
  [DecidableEq ι] [DecidableEq τ]
public noncomputable abbrev seededPairJets (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3)) :
    MaskJetExpansion (ι ⊕ τ) (m+3) (Space (m+3)) :=
  (MaskJetExpansion.seed k).inverse m j
public noncomputable def seededJetSeparation (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3))
    (r : ι ⊕ τ → ℝ) (B : ι → X → Space (m+3) → ℂ)
    (C : τ → Y → Space (m+3) → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (hC : ∀ i y, ContDiff ℝ ∞ (C i y)) :
    SmoothSeparation X Y (Space (m+3)) where
  index := (seededPairJets m j k).index
  finite := inferInstance
  left := fun a x z => ((seededPairJets m j k).term a).coefficient z *
    ∏ i, (((seededPairJets m j k).term a).jet (.inl i)).scaledValue (r (.inl i)) (B i x) z
  right := fun a y z =>
    ∏ i, (((seededPairJets m j k).term a).jet (.inr i)).scaledValue (r (.inr i)) (C i y) z
  left_smooth := fun a x => ((seededPairJets m j k).term a).coefficient_smooth.mul
    (contDiff_prod (fun i _ => MaskJetIndex.scaledValue_contDiff _ _ _ (hB i x)))
  right_smooth := fun _a y =>
    contDiff_prod (fun i _ => MaskJetIndex.scaledValue_contDiff _ _ _ (hC i y))
theorem seededJetSeparation_left (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3))
    (r : ι ⊕ τ → ℝ) (B : ι → X → Space (m+3) → ℂ)
    (C : τ → Y → Space (m+3) → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (hC : ∀ i y, ContDiff ℝ ∞ (C i y))
    (a : (seededPairJets m j k).index) (x : X) (z : Space (m+3)) :
    (seededJetSeparation m j k r B C hB hC).left a x z =
      ((seededPairJets m j k).term a).coefficient z *
        ∏ i, (((seededPairJets m j k).term a).jet (.inl i)).scaledValue
          (r (.inl i)) (B i x) z := rfl
theorem seededJetSeparation_right (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3))
    (r : ι ⊕ τ → ℝ) (B : ι → X → Space (m+3) → ℂ)
    (C : τ → Y → Space (m+3) → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (hC : ∀ i y, ContDiff ℝ ∞ (C i y))
    (a : (seededPairJets m j k).index) (y : Y) (z : Space (m+3)) :
    (seededJetSeparation m j k r B C hB hC).right a y z =
      ∏ i, (((seededPairJets m j k).term a).jet (.inr i)).scaledValue
        (r (.inr i)) (C i y) z := rfl
theorem seededJetSeparation_exact (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3))
    (r : ι ⊕ τ → ℝ) (hr : ∀ i, r i ≠ 0)
    (B : ι → X → Space (m+3) → ℂ) (C : τ → Y → Space (m+3) → ℂ)
    (hB : ∀ i x, ContDiff ℝ ∞ (B i x)) (hC : ∀ i y, ContDiff ℝ ∞ (C i y))
    (x : X) (y : Y) (e : Sphere (m+3)) :
    localInverseAmplitude m
      (fun z => (∏ i, (k (.inl i)).scaledValue (r (.inl i)) (B i x) z) *
        (∏ i, (k (.inr i)).scaledValue (r (.inr i)) (C i y) z)) j e =
      ((seededJetSeparation m j k r B C hB hC).scaleTerms
        (fun a => (MaskJetExpansion.seededRadiusWeight m j k r a : ℂ))).value x y e := by
  let F : ι ⊕ τ → X × Y → Space (m+3) → ℂ :=
    fun i xy z => Sum.elim (fun a => B a xy.1 z) (fun b => C b xy.2 z) i
  have hF (i : ι ⊕ τ) (xy : X × Y) : ContDiff ℝ ∞ (F i xy) := by
    cases i with
    | inl i => exact hB i xy.1
    | inr i => exact hC i xy.2
  have heq :
      (fun z => (∏ i, (k (.inl i)).scaledValue (r (.inl i)) (B i x) z) *
        (∏ i, (k (.inr i)).scaledValue (r (.inr i)) (C i y) z)) =
      fun z => ∏ i, (k i).scaledValue (r i) (F i (x,y)) z := by
    funext z
    rw [Fintype.prod_sum_type]
    rfl
  rw [heq,MaskJetExpansion.localInverseAmplitude_seeded_jets m j k r hr F hF (x,y) e,
    SmoothSeparation.scaleTerms_value]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.prod_sum_type,seededJetSeparation_left,seededJetSeparation_right]
  dsimp only [F,Sum.elim_inl,Sum.elim_inr]
  change (((seededPairJets m j k).term a).coefficient e *
      (MaskJetExpansion.seededRadiusWeight m j k r a : ℂ)) * (_ * _) =
    (MaskJetExpansion.seededRadiusWeight m j k r a : ℂ) *
      ((((seededPairJets m j k).term a).coefficient e * _) * _)
  ring
theorem seededJetSeparation_added_order (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3))
    (a : (seededPairJets m j k).index) :
    (∑ i, ((((seededPairJets m j k).term a).jet (.inl i)).order-(k (.inl i)).order)) +
      (∑ i, ((((seededPairJets m j k).term a).jet (.inr i)).order-(k (.inr i)).order)) ≤ 2*j := by
  have h := MaskJetExpansion.seed_inverse_added_order m j k a
  rw [Fintype.sum_sum_type] at h
  exact h
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.InverseJetState
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
public abbrev DescriptorInverseLabel (F : Finset PolicyDescriptor) := Unit ⊕ {b // b ∈ F}
public noncomputable def descriptorInverseSeed {m KL KR L : ℕ} {F G : Finset PolicyDescriptor}
    {D : ℝ} (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) :
    DescriptorInverseLabel F ⊕ DescriptorInverseLabel G → MaskJetIndex (m+3) :=
  Sum.elim (Sum.elim (fun _ => MaskJetIndex.zero (m+3)) (fun b => f.jet b))
    (Sum.elim (fun _ => MaskJetIndex.zero (m+3)) (fun b => g.jet b))
namespace MaskJetExpansion
variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
theorem seed_inverse_single_order (m j : ℕ) (k : ι → MaskJetIndex (m+3))
    (a : ((seed k).inverse m j).index) (i : ι) :
    ((((seed k).inverse m j).term a).jet i).order ≤ (k i).order+2*j := by
  have hbase := (seed_ordersExtend k).inverse j a i
  have hsingle : ((((seed k).inverse m j).term a).jet i).order-(k i).order ≤
      ∑ t, (((((seed k).inverse m j).term a).jet t).order-(k t).order) :=
    Finset.single_le_sum
      (f := fun t => ((((seed k).inverse m j).term a).jet t).order-(k t).order)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have htotal := seed_inverse_added_order m j k a
  omega
theorem seed_inverse_left_order (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3))
    (a : ((seed k).inverse m j).index) :
    (∑ i, ((((seed k).inverse m j).term a).jet (.inl i)).order) ≤
      (∑ i, (k (.inl i)).order)+2*j := by
  have htotal := seededJetSeparation_added_order m j k a
  change
    (∑ i, (((((seed k).inverse m j).term a).jet (.inl i)).order-(k (.inl i)).order)) +
      (∑ i, (((((seed k).inverse m j).term a).jet (.inr i)).order-(k (.inr i)).order)) ≤ 2*j
    at htotal
  have hsum :
      (∑ i, (((((seed k).inverse m j).term a).jet (.inl i)).order-(k (.inl i)).order)) +
        (∑ i, (k (.inl i)).order) =
        ∑ i, ((((seed k).inverse m j).term a).jet (.inl i)).order := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel ((seed_ordersExtend k).inverse j a (.inl i))
  omega
end MaskJetExpansion
namespace DescriptorJetSymbol
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
public noncomputable def inverseLeftJets (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (j : ℕ)
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index) :
    PolicyDescriptor → MaskJetIndex (m+3) :=
  fun b => if hb : b ∈ F then
    (((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
      (.inl (.inr ⟨b,hb⟩)) else MaskJetIndex.zero (m+3)
theorem inverseLeftJets_order (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (j : ℕ)
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index) :
    (∑ b ∈ F, (f.inverseLeftJets g j a b).order) ≤ KL+2*j := by
  let k := descriptorInverseSeed f g
  let T := (MaskJetExpansion.seed k).inverse m j
  have hleft := MaskJetExpansion.seed_inverse_left_order m j k a
  have hinitial : (∑ i : DescriptorInverseLabel F, (k (.inl i)).order) =
      ∑ b ∈ F, (f.jet b).order := by
    rw [Fintype.sum_sum_type]
    simp only [k,descriptorInverseSeed,Sum.elim_inl,Sum.elim_inr,MaskJetIndex.zero,
      Fintype.sum_unique,zero_add]
    exact Finset.sum_coe_sort F (fun b => (f.jet b).order)
  have hout : (∑ b ∈ F, (f.inverseLeftJets g j a b).order) =
      ∑ b : {b // b ∈ F}, ((T.term a).jet (.inl (.inr b))).order := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro b _
    simp only [inverseLeftJets,dif_pos b.property]
    rfl
  rw [hinitial] at hleft
  rw [hout]
  have hpartial : (∑ b : {b // b ∈ F}, ((T.term a).jet (.inl (.inr b))).order) ≤
      ∑ i : DescriptorInverseLabel F, ((T.term a).jet (.inl i)).order := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    omega
  exact hpartial.trans (hleft.trans (Nat.add_le_add_right f.order_le (2*j)))
end DescriptorJetSymbol
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.InverseJetSymbols
section
namespace OAI
namespace Falconer
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
namespace MaskJetExpansion
variable {ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
theorem seed_inverse_right_order (m j : ℕ) (k : ι ⊕ τ → MaskJetIndex (m+3))
    (a : ((seed k).inverse m j).index) :
    (∑ i, ((((seed k).inverse m j).term a).jet (.inr i)).order) ≤
      (∑ i, (k (.inr i)).order)+2*j := by
  have htotal := seededJetSeparation_added_order m j k a
  change
    (∑ i, (((((seed k).inverse m j).term a).jet (.inl i)).order-(k (.inl i)).order)) +
      (∑ i, (((((seed k).inverse m j).term a).jet (.inr i)).order-(k (.inr i)).order)) ≤ 2*j
    at htotal
  have hsum :
      (∑ i, (((((seed k).inverse m j).term a).jet (.inr i)).order-(k (.inr i)).order)) +
        (∑ i, (k (.inr i)).order) =
        ∑ i, ((((seed k).inverse m j).term a).jet (.inr i)).order := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel ((seed_ordersExtend k).inverse j a (.inr i))
  omega
end MaskJetExpansion
namespace DescriptorJetSymbol
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
public noncomputable def inverseRightJets (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (j : ℕ)
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index) :
    PolicyDescriptor → MaskJetIndex (m+3) :=
  fun b => if hb : b ∈ G then
    (((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
      (.inr (.inr ⟨b,hb⟩)) else MaskJetIndex.zero (m+3)
theorem inverseRightJets_order (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (j : ℕ)
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index) :
    (∑ b ∈ G, (f.inverseRightJets g j a b).order) ≤ KR+2*j := by
  let k := descriptorInverseSeed f g
  let T := (MaskJetExpansion.seed k).inverse m j
  have hright := MaskJetExpansion.seed_inverse_right_order m j k a
  have hinitial : (∑ i : DescriptorInverseLabel G, (k (.inr i)).order) =
      ∑ b ∈ G, (g.jet b).order := by
    rw [Fintype.sum_sum_type]
    simp only [k,descriptorInverseSeed,Sum.elim_inl,Sum.elim_inr,MaskJetIndex.zero,
      Fintype.sum_unique,zero_add]
    exact Finset.sum_coe_sort G (fun b => (g.jet b).order)
  have hout : (∑ b ∈ G, (f.inverseRightJets g j a b).order) =
      ∑ b : {b // b ∈ G}, ((T.term a).jet (.inr (.inr b))).order := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro b _
    simp only [inverseRightJets,dif_pos b.property]
    rfl
  rw [hinitial] at hright
  rw [hout]
  have hpartial : (∑ b : {b // b ∈ G}, ((T.term a).jet (.inr (.inr b))).order) ≤
      ∑ i : DescriptorInverseLabel G, ((T.term a).jet (.inr i)).order := by
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    omega
  exact hpartial.trans (hright.trans (Nat.add_le_add_right g.order_le (2*j)))
end DescriptorJetSymbol
theorem exists_inverse_left_symbol (m j R : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (KL KR L : ℕ) (F G : Finset PolicyDescriptor) (D : ℝ)
      (f : DescriptorJetSymbol (m+1) KL L F D)
      (g : DescriptorJetSymbol (m+1) KR L G D),
      1 ≤ D → R+2*j ≤ L →
      ∀ a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index,
      ∃ u : DescriptorJetSymbol (m+1) (KL+2*j) R F D,
        u.jet = f.inverseLeftJets g j a ∧ u.spatial = f.spatial ∧
        u.angular = normalizedAngular A
          (fun z => (((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).coefficient z *
            ((((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
              (.inl (.inl ()))).scaledValue D⁻¹ f.angular z) := by
  obtain ⟨A,hA,hnormalize⟩ := inverse_angular_symbol m j R
  refine ⟨A,hA,?_⟩
  intro KL KR L F G D f g hD hL a
  let k := descriptorInverseSeed f g
  let p := (((MaskJetExpansion.seed k).inverse m j).term a).jet (.inl (.inl ()))
  have hp : p.order ≤ 2*j := by
    have h := MaskJetExpansion.seed_inverse_single_order m j k a (.inl (.inl ()))
    simpa only [p,k,descriptorInverseSeed,Sum.elim_inl,MaskJetIndex.zero,Nat.zero_add] using h
  have hbudget := hnormalize (DescriptorInverseLabel F ⊕ DescriptorInverseLabel G)
    k a p L f.angular f.angular_smooth D hD (by omega) f.angular_derivative
  rcases hbudget with ⟨hsmooth,hderivative,hcontrol⟩
  refine ⟨{
    jet := f.inverseLeftJets g j a
    order_le := f.inverseLeftJets_order g j a
    angular := normalizedAngular A (fun z =>
      (((MaskJetExpansion.seed k).inverse m j).term a).coefficient z *
        p.scaledValue D⁻¹ f.angular z)
    angular_smooth := hsmooth
    angular_derivative := hderivative
    angular_control := hcontrol
    spatial := f.spatial
    spatial_measurable := f.spatial_measurable
    spatial_bound := f.spatial_bound },rfl,rfl,rfl⟩
theorem exists_inverse_right_symbol (m j R : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (KL KR L : ℕ) (F G : Finset PolicyDescriptor) (D : ℝ)
      (f : DescriptorJetSymbol (m+1) KL L F D)
      (g : DescriptorJetSymbol (m+1) KR L G D),
      1 ≤ D → R+2*j ≤ L →
      ∀ a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index,
      ∃ u : DescriptorJetSymbol (m+1) (KR+2*j) R G D,
        u.jet = f.inverseRightJets g j a ∧ u.spatial = g.spatial ∧
        u.angular = normalizedAngular A
          (((((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
              (.inr (.inl ()))).scaledValue D⁻¹ g.angular) := by
  obtain ⟨A,hA,hnormalize⟩ := angular_jet_symbol (m+1) R
  refine ⟨A,hA,?_⟩
  intro KL KR L F G D f g hD hL a
  let k := descriptorInverseSeed f g
  let p := (((MaskJetExpansion.seed k).inverse m j).term a).jet (.inr (.inl ()))
  have hp : p.order ≤ 2*j := by
    have h := MaskJetExpansion.seed_inverse_single_order m j k a (.inr (.inl ()))
    simpa only [p,k,descriptorInverseSeed,Sum.elim_inl,Sum.elim_inr,MaskJetIndex.zero,
      Nat.zero_add] using h
  have hbudget := hnormalize L p g.angular g.angular_smooth D hD (by omega)
    g.angular_derivative
  rcases hbudget with ⟨hsmooth,hderivative,hcontrol⟩
  refine ⟨{
    jet := f.inverseRightJets g j a
    order_le := f.inverseRightJets_order g j a
    angular := normalizedAngular A (p.scaledValue D⁻¹ g.angular)
    angular_smooth := hsmooth
    angular_derivative := hderivative
    angular_control := hcontrol
    spatial := g.spatial
    spatial_measurable := g.spatial_measurable
    spatial_bound := g.spatial_bound },rfl,rfl,rfl⟩
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.InverseJetValues
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
variable {m K L : ℕ} {F : Finset PolicyDescriptor} {D : ℝ}
public noncomputable def seedJet (f : DescriptorJetSymbol (m+1) K L F D) :
    DescriptorInverseLabel F → MaskJetIndex (m+3) :=
  Sum.elim (fun _ => MaskJetIndex.zero (m+3)) (fun b => f.jet b)
public noncomputable def seedRadius (_f : DescriptorJetSymbol (m+1) K L F D)
    (N : ℕ) (σ : ℝ) : DescriptorInverseLabel F → ℝ :=
  Sum.elim (fun _ => D⁻¹) (fun b => descriptorMaskRadius N σ b)
public noncomputable def seedMask (f : DescriptorJetSymbol (m+1) K L F D)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3))) :
    DescriptorInverseLabel F → Space (m+3) → Space (m+3) → ℂ :=
  Sum.elim (fun _ _ => f.angular)
    (fun b x z => (descriptorAmbientMask Q ρ profile N σ J i b (S b) x z : ℂ))
 theorem seedMask_smooth (f : DescriptorJetSymbol (m+1) K L F D)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (a : DescriptorInverseLabel F) (x : Space (m+3)) :
    ContDiff ℝ ∞ (f.seedMask Q ρ profile N σ J i S a x) := by
  cases a with
  | inl a => exact f.angular_smooth
  | inr b =>
    exact Complex.ofRealCLM.contDiff.comp
      (descriptorAmbientMask_contDiff Q ρ profile N σ J i b (S b) x)
 theorem seedRadius_pos (f : DescriptorJetSymbol (m+1) K L F D) (hD : 0 < D)
    (N : ℕ) (σ : ℝ) (a : DescriptorInverseLabel F) : 0 < f.seedRadius N σ a := by
  cases a with
  | inl a => exact inv_pos.mpr hD
  | inr b => exact descriptorMaskRadius_pos N σ b
 theorem seedProduct (f : DescriptorJetSymbol (m+1) K L F D)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (x z : Space (m+3)) :
    (∏ a : DescriptorInverseLabel F, (f.seedJet a).scaledValue (f.seedRadius N σ a)
      (f.seedMask Q ρ profile N σ J i S a x) z) =
      (∏ b ∈ F, normalizedAmbientDescriptorJet Q ρ profile N σ J i b (S b)
        (f.jet b).order (f.jet b).vectors x z : ℝ)*f.angular z := by
  have hzero : (f.seedJet (.inl ())).scaledValue (f.seedRadius N σ (.inl ()))
      (f.seedMask Q ρ profile N σ J i S (.inl ()) x) z = f.angular z := by
    change (MaskJetIndex.zero (m+3)).scaledValue D⁻¹ f.angular z = _
    rw [MaskJetIndex.scaledValue,MaskJetIndex.zero_value]
    change (1 : ℝ) • f.angular z = _
    exact one_smul ℝ _
  have hmask (b : {b // b ∈ F}) :
      (f.seedJet (.inr b)).scaledValue (f.seedRadius N σ (.inr b))
        (f.seedMask Q ρ profile N σ J i S (.inr b) x) z =
      (normalizedAmbientDescriptorJet Q ρ profile N σ J i b (S b)
        (f.jet b).order (f.jet b).vectors x z : ℂ) := by
    change (f.jet b).scaledValue (descriptorMaskRadius N σ b)
      (fun z => (descriptorAmbientMask Q ρ profile N σ J i b (S b) x z : ℂ)) z = _
    rw [MaskJetIndex.scaledValue_ofReal _ _ _
      (descriptorAmbientMask_contDiff Q ρ profile N σ J i b (S b) x)]
    rfl
  rw [Fintype.prod_sum_type]
  simp only [Fintype.prod_unique]
  rw [hzero]
  simp_rw [hmask]
  rw [Finset.prod_coe_sort F (fun b =>
    (normalizedAmbientDescriptorJet Q ρ profile N σ J i b (S b)
      (f.jet b).order (f.jet b).vectors x z : ℂ)),← Complex.ofReal_prod]
  ring
 theorem ambient_eq_seedProduct (f : DescriptorJetSymbol (m+1) K L F D)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (A : ℝ) (x z : Space (m+3)) :
    f.ambient Q ρ profile N σ J i S A x z = f.spatial x*(A⁻¹ : ℝ)*
      (∏ a : DescriptorInverseLabel F, (f.seedJet a).scaledValue (f.seedRadius N σ a)
        (f.seedMask Q ρ profile N σ J i S a x) z) := by
  rw [f.seedProduct]
  rfl
end DescriptorJetSymbol
public noncomputable def descriptorInverseSeparation {m KL KR L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    (f : DescriptorJetSymbol (m+1) KL L F D) (g : DescriptorJetSymbol (m+1) KR L G D)
    (j : ℕ) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3))) :
    SmoothSeparation (Space (m+3)) (Space (m+3)) (Space (m+3)) :=
  seededJetSeparation m j (descriptorInverseSeed f g)
    (Sum.elim (f.seedRadius N σ) (g.seedRadius N σ))
    (f.seedMask Q ρ profile N σ J i S) (g.seedMask Q ρ profile N σ J i S)
    (f.seedMask_smooth Q ρ profile N σ J i S) (g.seedMask_smooth Q ρ profile N σ J i S)
theorem descriptorInverseSeparation_left {m KL KR L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    (f : DescriptorJetSymbol (m+1) KL L F D) (g : DescriptorJetSymbol (m+1) KR L G D)
    (j : ℕ) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index)
    (x : Space (m+3)) (w : Sphere (m+3)) :
    (descriptorInverseSeparation f g j Q ρ profile N σ J i S).left a x w =
      (((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).coefficient w *
        (((((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
          (.inl (.inl ()))).scaledValue D⁻¹ f.angular w) *
        descriptorJetProduct Q ρ profile N σ J i F id S
          (fun b => (f.inverseLeftJets g j a b).order)
          (fun b _ => (f.inverseLeftJets g j a b).vectors) x w := by
  let T := (MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j
  have hmask (b : {b // b ∈ F}) :
      ((T.term a).jet (.inl (.inr b))).scaledValue
        (f.seedRadius N σ (.inr b))
        (f.seedMask Q ρ profile N σ J i S (.inr b) x) w =
      normalizedDescriptorJet Q ρ profile N σ J i b (S b)
        (f.inverseLeftJets g j a b).order (f.inverseLeftJets g j a b).vectors x w := by
    change ((T.term a).jet (.inl (.inr b))).scaledValue (descriptorMaskRadius N σ b)
      (fun z => (descriptorAmbientMask Q ρ profile N σ J i b (S b) x z : ℂ)) w = _
    rw [MaskJetIndex.scaledValue_ofReal _ _ _
      (descriptorAmbientMask_contDiff Q ρ profile N σ J i b (S b) x)]
    have hj : f.inverseLeftJets g j a b = (T.term a).jet (.inl (.inr b)) := by
      simp only [DescriptorJetSymbol.inverseLeftJets,dif_pos b.property]
      rfl
    rw [← hj]
    rfl
  change (T.term a).coefficient w *
    (∏ l : DescriptorInverseLabel F, ((T.term a).jet (.inl l)).scaledValue
      (f.seedRadius N σ l) (f.seedMask Q ρ profile N σ J i S l x) w) = _
  rw [Fintype.prod_sum_type]
  simp only [Fintype.prod_unique]
  change (T.term a).coefficient w *
      (((T.term a).jet (.inl (.inl ()))).scaledValue D⁻¹ f.angular w *
        ∏ b : {b // b ∈ F}, ((T.term a).jet (.inl (.inr b))).scaledValue
          (f.seedRadius N σ (.inr b)) (f.seedMask Q ρ profile N σ J i S (.inr b) x) w) = _
  simp_rw [hmask]
  rw [Finset.prod_coe_sort F (fun b =>
    normalizedDescriptorJet Q ρ profile N σ J i b (S b)
      (f.inverseLeftJets g j a b).order (f.inverseLeftJets g j a b).vectors x w)]
  change _ = (T.term a).coefficient w *
    (((T.term a).jet (.inl (.inl ()))).scaledValue D⁻¹ f.angular w) * _
  exact (mul_assoc _ _ _).symm
theorem descriptorInverseSeparation_right {m KL KR L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    (f : DescriptorJetSymbol (m+1) KL L F D) (g : DescriptorJetSymbol (m+1) KR L G D)
    (j : ℕ) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index)
    (x : Space (m+3)) (w : Sphere (m+3)) :
    (descriptorInverseSeparation f g j Q ρ profile N σ J i S).right a x w =
      (((((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
          (.inr (.inl ()))).scaledValue D⁻¹ g.angular w) *
        descriptorJetProduct Q ρ profile N σ J i G id S
          (fun b => (f.inverseRightJets g j a b).order)
          (fun b _ => (f.inverseRightJets g j a b).vectors) x w := by
  let T := (MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j
  have hmask (b : {b // b ∈ G}) :
      ((T.term a).jet (.inr (.inr b))).scaledValue
        (g.seedRadius N σ (.inr b))
        (g.seedMask Q ρ profile N σ J i S (.inr b) x) w =
      normalizedDescriptorJet Q ρ profile N σ J i b (S b)
        (f.inverseRightJets g j a b).order (f.inverseRightJets g j a b).vectors x w := by
    change ((T.term a).jet (.inr (.inr b))).scaledValue (descriptorMaskRadius N σ b)
      (fun z => (descriptorAmbientMask Q ρ profile N σ J i b (S b) x z : ℂ)) w = _
    rw [MaskJetIndex.scaledValue_ofReal _ _ _
      (descriptorAmbientMask_contDiff Q ρ profile N σ J i b (S b) x)]
    have hj : f.inverseRightJets g j a b = (T.term a).jet (.inr (.inr b)) := by
      simp only [DescriptorJetSymbol.inverseRightJets,dif_pos b.property]
      rfl
    rw [← hj]
    rfl
  change (∏ l : DescriptorInverseLabel G, ((T.term a).jet (.inr l)).scaledValue
    (g.seedRadius N σ l) (g.seedMask Q ρ profile N σ J i S l x) w) = _
  rw [Fintype.prod_sum_type]
  simp only [Fintype.prod_unique]
  change ((T.term a).jet (.inr (.inl ()))).scaledValue D⁻¹ g.angular w *
      (∏ b : {b // b ∈ G}, ((T.term a).jet (.inr (.inr b))).scaledValue
          (g.seedRadius N σ (.inr b)) (g.seedMask Q ρ profile N σ J i S (.inr b) x) w) = _
  simp_rw [hmask]
  rw [Finset.prod_coe_sort G (fun b =>
    normalizedDescriptorJet Q ρ profile N σ J i b (S b)
      (f.inverseRightJets g j a b).order (f.inverseRightJets g j a b).vectors x w)]
  rfl
namespace DescriptorJetSymbol
theorem value_normalized_angular_restore {n K L : ℕ} {F : Finset PolicyDescriptor}
    {D : ℝ} (u : DescriptorJetSymbol n K L F D)
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (q : Space (n+2) → ℂ)
    (hq : u.angular = normalizedAngular B q) (x : Space (n+2)) (w : Sphere (n+2)) :
    ((A*B : ℝ) : ℂ)*u.value Q ρ profile N σ J i S A x w =
      u.spatial x*q w*descriptorJetProduct Q ρ profile N σ J i F id S
        (fun b => (u.jet b).order) (fun b _ => (u.jet b).vectors) x w := by
  let P := descriptorJetProduct Q ρ profile N σ J i F id S
    (fun b => (u.jet b).order) (fun b _ => (u.jet b).vectors) x w
  have ha : (A : ℂ)*((A⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,mul_inv_cancel₀ hA.ne',Complex.ofReal_one]
  have hb : (B : ℂ)*((B⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,mul_inv_cancel₀ hB.ne',Complex.ofReal_one]
  change ((A*B : ℝ) : ℂ)*(P*(u.spatial x*((A⁻¹ : ℝ) : ℂ)*u.angular w)) =
    u.spatial x*q w*P
  rw [hq]
  simp only [normalizedAngular,Complex.real_smul,Complex.ofReal_mul]
  calc
    _ = ((A : ℂ)*((A⁻¹ : ℝ) : ℂ))*((B : ℂ)*((B⁻¹ : ℝ) : ℂ))*
        (u.spatial x*q w*P) := by ring
    _ = _ := by rw [ha,hb,one_mul,one_mul]
end DescriptorJetSymbol
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DescriptorSeededInverse
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ContDiff
open PlanarFalconer (PolicyDescriptor)
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
public noncomputable def descriptorInverseRadius
    (f : DescriptorJetSymbol (m+1) KL L F D) (g : DescriptorJetSymbol (m+1) KR L G D)
    (N : ℕ) (σ : ℝ) : DescriptorInverseLabel F ⊕ DescriptorInverseLabel G → ℝ :=
  Sum.elim (f.seedRadius N σ) (g.seedRadius N σ)
public noncomputable def descriptorInverseWeight
    (f : DescriptorJetSymbol (m+1) KL L F D) (g : DescriptorJetSymbol (m+1) KR L G D)
    (j N : ℕ) (σ : ℝ)
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index) : ℝ :=
  MaskJetExpansion.seededRadiusWeight m j (descriptorInverseSeed f g)
    (descriptorInverseRadius f g N σ) a
theorem descriptorInverseRadius_pos
    (f : DescriptorJetSymbol (m+1) KL L F D) (g : DescriptorJetSymbol (m+1) KR L G D)
    (hD : 0 < D) (N : ℕ) (σ : ℝ)
    (a : DescriptorInverseLabel F ⊕ DescriptorInverseLabel G) :
    0 < descriptorInverseRadius f g N σ a := by
  cases a with
  | inl a => exact f.seedRadius_pos hD N σ a
  | inr a => exact g.seedRadius_pos hD N σ a
theorem descriptorInverseWeight_le
    (f : DescriptorJetSymbol (m+1) KL L F D) (g : DescriptorJetSymbol (m+1) KR L G D)
    (hD : 0 < D) (j N : ℕ) (σ : ℝ) {E : ℝ} (hE : 1 ≤ E) (hDE : D ≤ E)
    (hF : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hG : ∀ b ∈ G, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (a : ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index) :
    descriptorInverseWeight f g j N σ a ≤ E^(2*j) := by
  apply MaskJetExpansion.seededRadiusWeight_le m j (descriptorInverseSeed f g)
    (descriptorInverseRadius f g N σ) (descriptorInverseRadius_pos f g hD N σ) hE
  intro l
  rcases l with l | l <;> rcases l with l | b
  · simpa only [descriptorInverseRadius,Sum.elim_inl,DescriptorJetSymbol.seedRadius,inv_inv]
      using hDE
  · exact hF b b.property
  · simpa only [descriptorInverseRadius,Sum.elim_inr,DescriptorJetSymbol.seedRadius,
      Sum.elim_inl,inv_inv] using hDE
  · exact hG b b.property
theorem descriptor_seeded_inverse
    (f : DescriptorJetSymbol (m+1) KL L F D) (g : DescriptorJetSymbol (m+1) KR L G D)
    (hD : 0 < D) (j : ℕ) (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3)))
    (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (S : PolicyDescriptor → Finset (Sphere (m+3))) (Af Ag : ℝ)
    (x y : Space (m+3)) (e : Sphere (m+3)) :
    localInverseAmplitude m
      (fun z => f.ambient Q ρ profile N σ J i S Af x z *
        g.ambient Q ρ profile N σ J i S Ag y z) j e =
      (f.spatial x*(Af⁻¹ : ℝ))*(g.spatial y*(Ag⁻¹ : ℝ))*
        ((descriptorInverseSeparation f g j Q ρ profile N σ J i S).scaleTerms
          (fun a => (descriptorInverseWeight f g j N σ a : ℂ))).value x y e := by
  let k := descriptorInverseSeed f g
  let r := descriptorInverseRadius f g N σ
  let B := f.seedMask Q ρ profile N σ J i S
  let C := g.seedMask Q ρ profile N σ J i S
  let H := fun z => (∏ l, (f.seedJet l).scaledValue (f.seedRadius N σ l) (B l x) z)*
    (∏ l, (g.seedJet l).scaledValue (g.seedRadius N σ l) (C l y) z)
  have hH : ContDiff ℝ ∞ H :=
    (contDiff_prod (fun l _ => MaskJetIndex.scaledValue_contDiff _ _ _
      (f.seedMask_smooth Q ρ profile N σ J i S l x))).mul
    (contDiff_prod (fun l _ => MaskJetIndex.scaledValue_contDiff _ _ _
      (g.seedMask_smooth Q ρ profile N σ J i S l y)))
  have heq : (fun z => f.ambient Q ρ profile N σ J i S Af x z *
      g.ambient Q ρ profile N σ J i S Ag y z) =
      fun z => ((f.spatial x*(Af⁻¹ : ℝ))*(g.spatial y*(Ag⁻¹ : ℝ)))*H z := by
    funext z
    rw [f.ambient_eq_seedProduct,g.ambient_eq_seedProduct]
    dsimp only [H,B,C]
    ring
  rw [heq,localInverseAmplitude_const_mul m j _ H hH]
  congr 1
  have hinv := seededJetSeparation_exact m j k r
    (fun l => (descriptorInverseRadius_pos f g hD N σ l).ne') B C
    (f.seedMask_smooth Q ρ profile N σ J i S)
    (g.seedMask_smooth Q ρ profile N σ J i S) x y e
  exact hinv
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.InverseClassExpansion
section
namespace OAI
namespace Falconer
open MeasureTheory
open PlanarFalconer (PolicyDescriptor)
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
public abbrev DescriptorInverseIndex
    (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (j : ℕ) :=
  ((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).index
theorem card_descriptorInverseIndex
    (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (j : ℕ) :
    Fintype.card (DescriptorInverseIndex f g j) =
      MaskJetExpansion.inverseMultiplicity (m+2) j *
        (1+(2+F.card+G.card)*(m+3))^(2*j) := by
  rw [MaskJetExpansion.card_inverse_seed]
  simp only [DescriptorInverseLabel,Fintype.card_sum,Fintype.card_unique,
    Fintype.card_coe]
  congr 2
  ring
theorem descriptorInverseWeight_nonneg
    (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (hD : 0 < D)
    (j N : ℕ) (σ : ℝ) (a : DescriptorInverseIndex f g j) :
    0 ≤ descriptorInverseWeight f g j N σ a :=
  MaskJetExpansion.seededRadiusWeight_nonneg m j (descriptorInverseSeed f g)
    (descriptorInverseRadius f g N σ) (descriptorInverseRadius_pos f g hD N σ) a
public structure DescriptorInverseSymbols
    (f : DescriptorJetSymbol (m+1) KL L F D)
    (g : DescriptorJetSymbol (m+1) KR L G D) (j R : ℕ) (A B : ℝ) where
  left : DescriptorInverseIndex f g j → DescriptorJetSymbol (m+1) (KL+2*j) R F D
  right : DescriptorInverseIndex f g j → DescriptorJetSymbol (m+1) (KR+2*j) R G D
  left_jet : ∀ a, (left a).jet = f.inverseLeftJets g j a
  right_jet : ∀ a, (right a).jet = f.inverseRightJets g j a
  left_spatial : ∀ a, (left a).spatial = f.spatial
  right_spatial : ∀ a, (right a).spatial = g.spatial
  left_angular : ∀ a, (left a).angular = normalizedAngular A
    (fun z => (((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).coefficient z *
      (((((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
        (.inl (.inl ()))).scaledValue D⁻¹ f.angular z))
  right_angular : ∀ a, (right a).angular = normalizedAngular B
    (((((MaskJetExpansion.seed (descriptorInverseSeed f g)).inverse m j).term a).jet
      (.inr (.inl ()))).scaledValue D⁻¹ g.angular)
theorem exists_descriptorInverseSymbols (m j R : ℕ) :
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
      ∀ (KL KR L : ℕ) (F G : Finset PolicyDescriptor) (D : ℝ)
        (f : DescriptorJetSymbol (m+1) KL L F D)
        (g : DescriptorJetSymbol (m+1) KR L G D),
        1 ≤ D → R+2*j ≤ L → Nonempty (DescriptorInverseSymbols f g j R A B) := by
  obtain ⟨A,hA,hleft⟩ := exists_inverse_left_symbol m j R
  obtain ⟨B,hB,hright⟩ := exists_inverse_right_symbol m j R
  refine ⟨A,B,hA,hB,?_⟩
  intro KL KR L F G D f g hD hL
  classical
  choose u hujet huspatial huangular using hleft KL KR L F G D f g hD hL
  choose v hvjet hvspatial hvangular using hright KL KR L F G D f g hD hL
  exact ⟨⟨u,v,hujet,hvjet,huspatial,hvspatial,huangular,hvangular⟩⟩
namespace DescriptorInverseSymbols
variable {f : DescriptorJetSymbol (m+1) KL L F D}
  {g : DescriptorJetSymbol (m+1) KR L G D} {j R : ℕ} {A B : ℝ}
theorem left_restore (T : DescriptorInverseSymbols f g j R A B)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    {U : ℝ} (hU : 0 < U) (hA : 0 < A)
    (a : DescriptorInverseIndex f g j) (x : Space (m+3)) (e : Sphere (m+3)) :
    ((U*A : ℝ) : ℂ)*(T.left a).value Q ρ profile N σ J i S U x e =
      f.spatial x*(descriptorInverseSeparation f g j Q ρ profile N σ J i S).left a x e := by
  have h := (T.left a).value_normalized_angular_restore Q ρ profile N σ J i S
    hU hA _ (T.left_angular a) x e
  rw [T.left_spatial a,T.left_jet a] at h
  rw [descriptorInverseSeparation_left]
  exact h.trans (by ring)
theorem right_restore (T : DescriptorInverseSymbols f g j R A B)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    {V : ℝ} (hV : 0 < V) (hB : 0 < B)
    (a : DescriptorInverseIndex f g j) (y : Space (m+3)) (e : Sphere (m+3)) :
    ((V*B : ℝ) : ℂ)*(T.right a).value Q ρ profile N σ J i S V y e =
      g.spatial y*(descriptorInverseSeparation f g j Q ρ profile N σ J i S).right a y e := by
  have h := (T.right a).value_normalized_angular_restore Q ρ profile N σ J i S
    hV hB _ (T.right_angular a) y e
  rw [T.right_spatial a,T.right_jet a] at h
  rw [descriptorInverseSeparation_right]
  exact h.trans (by ring)
theorem expansion (T : DescriptorInverseSymbols f g j R A B)
    (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (Af Ag : ℝ) {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (x y : Space (m+3)) (e : Sphere (m+3)) :
    localInverseAmplitude m
      (fun z => f.ambient Q ρ profile N σ J i S Af x z *
        g.ambient Q ρ profile N σ J i S Ag y z) j e =
      ∑ a : DescriptorInverseIndex f g j,
        ((descriptorInverseWeight f g j N σ a * (U*A) * (V*B) * Af⁻¹ * Ag⁻¹ : ℝ) : ℂ) *
          ((T.left a).value Q ρ profile N σ J i S U x e *
            (T.right a).value Q ρ profile N σ J i S V y e) := by
  rw [descriptor_seeded_inverse f g hD]
  change (f.spatial x*(Af⁻¹ : ℝ))*(g.spatial y*(Ag⁻¹ : ℝ))*
    (∑ a : DescriptorInverseIndex f g j,
      (descriptorInverseWeight f g j N σ a : ℂ)*
        (descriptorInverseSeparation f g j Q ρ profile N σ J i S).left a x e *
        (descriptorInverseSeparation f g j Q ρ profile N σ J i S).right a y e) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hl := T.left_restore Q ρ profile N σ J i S hU hA a x e
  have hr := T.right_restore Q ρ profile N σ J i S hV hB a y e
  simp only [Complex.ofReal_mul]
  calc
    _ = ((Af⁻¹ : ℝ) : ℂ)*((Ag⁻¹ : ℝ) : ℂ)*
        (descriptorInverseWeight f g j N σ a : ℂ)*
        (f.spatial x*(descriptorInverseSeparation f g j Q ρ profile N σ J i S).left a x e)*
        (g.spatial y*(descriptorInverseSeparation f g j Q ρ profile N σ J i S).right a y e) := by ring
    _ = _ := by rw [← hl,← hr]; simp only [Complex.ofReal_mul]; ring
end DescriptorInverseSymbols
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.InverseClassIntegration
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
private theorem bounded_sphere_phase_integrable_1661 {d : ℕ}
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) (z : Space d × Space d) :
    Integrable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) (sphereMeasure d) := by
  have hm : Measurable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) := by
    apply Measurable.mul
    · fun_prop
    · exact (hb.comp (measurable_const.prodMk measurable_id)).mul
        (hc.comp (measurable_const.prodMk measurable_id))
  apply Integrable.of_bound hm.aestronglyMeasurable (B*C)
  filter_upwards with w
  have he : ‖Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [norm_mul,he,one_mul,norm_mul]
  exact mul_le_mul (hbB z.1 w) (hcC z.2 w) (norm_nonneg _) hB
namespace DescriptorInverseSymbols
variable {m KL KR L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) KL L F D}
  {g : DescriptorJetSymbol (m+1) KR L G D} {j R : ℕ} {A B : ℝ}
public noncomputable def coefficient (_T : DescriptorInverseSymbols f g j R A B)
    (N : ℕ) (σ Af Ag U V : ℝ) (a : DescriptorInverseIndex f g j) : ℝ :=
  descriptorInverseWeight f g j N σ a * (U*A) * (V*B) * Af⁻¹ * Ag⁻¹
theorem coefficient_abs_le (T : DescriptorInverseSymbols f g j R A B)
    (hD : 0 < D) (N : ℕ) (σ Af Ag U V : ℝ) {E : ℝ}
    (hE : 1 ≤ E) (hDE : D ≤ E)
    (hF : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hG : ∀ b ∈ G, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (a : DescriptorInverseIndex f g j) :
    |T.coefficient N σ Af Ag U V a| ≤
      E^(2*j) * |U*A| * |V*B| * |Af⁻¹| * |Ag⁻¹| := by
  calc
    _ = descriptorInverseWeight f g j N σ a * |U*A| * |V*B| * |Af⁻¹| * |Ag⁻¹| := by
      simp only [coefficient,abs_mul,
        abs_of_nonneg (descriptorInverseWeight_nonneg f g hD j N σ a)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (descriptorInverseWeight_le f g hD j N σ hE hDE hF hG a) (abs_nonneg (U*A)))
          (abs_nonneg (V*B))) (abs_nonneg (Af⁻¹))) (abs_nonneg (Ag⁻¹))
theorem integration (T : DescriptorInverseSymbols f g j R A B)
    (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W)
    (M P r : ℝ) :
    (M⁻¹*P⁻¹) • ∫ z : Space (m+3) × Space (m+3),
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        ∫ w : Sphere (m+3),
          Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            localInverseAmplitude m
              (fun t => f.ambient Q ρ profile N σ J i S Af z.1 t *
                g.ambient Q ρ profile N σ J i S Ag z.2 t) j w
          ∂sphereMeasure (m+3) ∂μ.prod ν =
      ∑ a : DescriptorInverseIndex f g j, (T.coefficient N σ Af Ag U V a : ℂ) *
        spatialSharedAmplitude (spatialFourierCoeff δ W hδ hW j)
          (spatialEndpointFamily μ M s ((T.left a).value Q ρ profile N σ J i S U))
          (spatialEndpointFamily ν P s
            (fun x w => star ((T.right a).value Q ρ profile N σ J i S V x w))) r := by
  let b := fun a : DescriptorInverseIndex f g j => (T.left a).value Q ρ profile N σ J i S U
  let c := fun a : DescriptorInverseIndex f g j => (T.right a).value Q ρ profile N σ J i S V
  let α := fun a : DescriptorInverseIndex f g j => (T.coefficient N σ Af Ag U V a : ℂ)
  let Z := fun (a : DescriptorInverseIndex f g j) (z : Space (m+3) × Space (m+3)) =>
    (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w) ∂sphereMeasure (m+3)
  let C₁ := (descriptorJetBound (m+3) (KL+2*j))^(KL+2*j)*U⁻¹
  let C₂ := (descriptorJetBound (m+3) (KR+2*j))^(KR+2*j)*V⁻¹
  have hC₁ : 0 ≤ C₁ := mul_nonneg
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _) (inv_nonneg.mpr hU.le)
  have hb (a : DescriptorInverseIndex f g j) : Measurable (Function.uncurry (b a)) :=
    (T.left a).value_measurable Q ρ profile N σ J i S U
  have hc (a : DescriptorInverseIndex f g j) : Measurable (Function.uncurry (c a)) :=
    (T.right a).value_measurable Q ρ profile N σ J i S V
  have hbB (a : DescriptorInverseIndex f g j) (x) (w) : ‖b a x w‖ ≤ C₁ :=
    (T.left a).value_norm_le Q ρ profile N σ J i S hF hU x w
  have hcC (a : DescriptorInverseIndex f g j) (x) (w) : ‖c a x w‖ ≤ C₂ :=
    (T.right a).value_norm_le Q ρ profile N σ J i S hG hV x w
  have hi (a : DescriptorInverseIndex f g j) : Integrable (Z a) (μ.prod ν) := by
    simpa only [Z,star_star] using spatial_inverse_sphere_term_integrable δ hδ j s μ ν
      (hsep.mono fun _ hz => hz.1) (b a) (fun x w => star (c a x w))
      (hb a) (continuous_star.measurable.comp (hc a)) hC₁ (hbB a)
      (fun x w => (norm_star _).le.trans (hcC a x w)) r
  have hsphere (a : DescriptorInverseIndex f g j) (z : Space (m+3) × Space (m+3)) :
      Integrable (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w)) (sphereMeasure (m+3)) :=
    bounded_sphere_phase_integrable_1661 (b a) (c a) (hb a) (hc a) hC₁ (hbB a) (hcC a) r z
  have he (z : Space (m+3) × Space (m+3)) :
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        (∫ w : Sphere (m+3),
          Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            localInverseAmplitude m
              (fun t => f.ambient Q ρ profile N σ J i S Af z.1 t *
                g.ambient Q ρ profile N σ J i S Ag z.2 t) j w
          ∂sphereMeasure (m+3)) = ∑ a : DescriptorInverseIndex f g j, α a*Z a z := by
    have hf : (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          localInverseAmplitude m
            (fun t => f.ambient Q ρ profile N σ J i S Af z.1 t *
              g.ambient Q ρ profile N σ J i S Ag z.2 t) j w) =
        fun w : Sphere (m+3) => ∑ a : DescriptorInverseIndex f g j, α a*
          (Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            (b a z.1 w*c a z.2 w)) := by
      funext w
      rw [T.expansion hD hA hB Q ρ profile N σ J i S Af Ag hU hV]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change _*(α a*(b a z.1 w*c a z.2 w)) = _
      ring
    rw [hf,integral_finsetSum Finset.univ (fun a _ => (hsphere a z).const_mul (α a))]
    simp only [integral_const_mul,Finset.mul_sum,Z]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun a _ => (hi a).const_mul (α a)),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul]
  have hsep' := spatial_inverse_sphere_separation δ W hδ hW j hs μ ν hsep M P
    (b a) (fun x w => star (c a x w)) (hb a) (continuous_star.measurable.comp (hc a))
    hC₁ (hbB a) (fun x w => (norm_star _).le.trans (hcC a x w)) r
  simp only [star_star] at hsep'
  calc
    _ = α a*((M⁻¹*P⁻¹) • ∫ z, Z a z ∂μ.prod ν) := by
      simp only [Complex.real_smul]; ring
    _ = _ := by rw [hsep']; rfl
end DescriptorInverseSymbols
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.InverseJetCoefficient
section
namespace OAI
namespace Falconer
open MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorInverseSymbols
variable {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) K L F D}
  {g : DescriptorJetSymbol (m+1) K L G D} {j R : ℕ} {A B : ℝ}
theorem normalized_coefficient_le (T : DescriptorInverseSymbols f g j R A B)
    (hD : 0 < D) (N : ℕ) (σ Af Ag U : ℝ) {E Λ V h : ℝ}
    (hE : 1 ≤ E) (hDE : D ≤ E)
    (hF : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hG : ∀ b ∈ G, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (hΛ : 0 < Λ) (hV : 0 < V) (hh : 0 ≤ h)
    (hEΛ : E^2 ≤ Λ) (hΛV : Λ ≤ 4*V) (a : DescriptorInverseIndex f g j) :
    ‖((Λ^h*(Λ^j)⁻¹/(V^h) : ℝ) : ℂ)*
      (T.coefficient N σ Af Ag U U a : ℂ)‖ ≤
      (|U*A| *|U*B| *|Af⁻¹| *|Ag⁻¹|)*4^h := by
  have hγ : 0 ≤ Λ^h*(Λ^j)⁻¹/(V^h) := by positivity
  have hc := T.coefficient_abs_le hD N σ Af Ag U U hE hDE hF hG a
  have hr := normalized_stationary_coefficient_le
    (p := 2*j) (q := 0) (j := j) (by omega) hΛ hE hV hh hEΛ hΛV
  simp only [add_zero] at hr
  have hr' : Λ^h*(Λ^j)⁻¹*E^(2*j)/(V^h) ≤ (4:ℝ)^h :=
    (le_abs_self _).trans hr
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hγ]
  calc
    _ ≤ (Λ^h*(Λ^j)⁻¹/(V^h))*(E^(2*j)*|U*A| *|U*B| *|Af⁻¹| *|Ag⁻¹|) :=
      mul_le_mul_of_nonneg_left hc hγ
    _ = (|U*A| *|U*B| *|Af⁻¹| *|Ag⁻¹|)*(Λ^h*(Λ^j)⁻¹*E^(2*j)/(V^h)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr' (by positivity)
end DescriptorInverseSymbols
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.SeparatedSupport
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
variable {X Y V W E H : Type*}
  [NormedAddCommGroup V]
  [NormedAddCommGroup W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public structure SeparationSupport (S : SmoothSeparation X Y E) (B : X → V → ℂ) (C : Y → W → ℂ) where
  leftAnchor : S.index → E → V
  rightAnchor : S.index → E → W
  left_continuous : ∀ i, Continuous (leftAnchor i)
  right_continuous : ∀ i, Continuous (rightAnchor i)
  left_support : ∀ i x, tsupport (S.left i x) ⊆ leftAnchor i ⁻¹' tsupport (B x)
  right_support : ∀ i y, tsupport (S.right i y) ⊆ rightAnchor i ⁻¹' tsupport (C y)
namespace SeparationSupport
public def At {S : SmoothSeparation X Y E} {B : X → V → ℂ} {C : Y → W → ℂ}
    (A : SeparationSupport S B C) (z : E) (v : V) (w : W) : Prop :=
  ∀ i, A.leftAnchor i z = v ∧ A.rightAnchor i z = w
public noncomputable def product (B : X → E → ℂ) (C : Y → E → ℂ)
    (hB : ∀ x, ContDiff ℝ ∞ (B x)) (hC : ∀ y, ContDiff ℝ ∞ (C y)) :
    SeparationSupport (SmoothSeparation.product B C hB hC) B C where
  leftAnchor := fun _ => id
  rightAnchor := fun _ => id
  left_continuous := fun _ => continuous_id
  right_continuous := fun _ => continuous_id
  left_support := fun _ _ => Subset.rfl
  right_support := fun _ _ => Subset.rfl
public noncomputable def mulLeft {S : SmoothSeparation X Y E} {B : X → V → ℂ} {C : Y → W → ℂ}
    (A : SeparationSupport S B C) (c : E → ℂ) (hc : ContDiff ℝ ∞ c) :
    SeparationSupport (S.mulLeft c hc) B C where
  leftAnchor := A.leftAnchor
  rightAnchor := A.rightAnchor
  left_continuous := A.left_continuous
  right_continuous := A.right_continuous
  left_support := fun i x => tsupport_mul_subset_right.trans (A.left_support i x)
  right_support := A.right_support
public noncomputable def pullback {S : SmoothSeparation X Y E} {B : X → V → ℂ} {C : Y → W → ℂ}
    (A : SeparationSupport S B C) (g : H → E) (hg : ContDiff ℝ ∞ g) :
    SeparationSupport (S.pullback g hg) B C where
  leftAnchor := fun i => A.leftAnchor i ∘ g
  rightAnchor := fun i => A.rightAnchor i ∘ g
  left_continuous := fun i => (A.left_continuous i).comp hg.continuous
  right_continuous := fun i => (A.right_continuous i).comp hg.continuous
  left_support := fun i x => (tsupport_comp_subset_preimage _ hg.continuous).trans
    (preimage_mono (A.left_support i x))
  right_support := fun i y => (tsupport_comp_subset_preimage _ hg.continuous).trans
    (preimage_mono (A.right_support i y))
public noncomputable def derivative {S : SmoothSeparation X Y E} {B : X → V → ℂ} {C : Y → W → ℂ}
    (A : SeparationSupport S B C) (v : E) : SeparationSupport (S.derivative v) B C where
  leftAnchor := Sum.elim A.leftAnchor A.leftAnchor
  rightAnchor := Sum.elim A.rightAnchor A.rightAnchor
  left_continuous := by intro i; cases i <;> exact A.left_continuous _
  right_continuous := by intro i; cases i <;> exact A.right_continuous _
  left_support := by
    intro i x
    cases i with
    | inl i => exact (tsupport_fderiv_apply_subset ℝ v).trans (A.left_support i x)
    | inr i => exact A.left_support i x
  right_support := by
    intro i y
    cases i with
    | inl i => exact A.right_support i y
    | inr i => exact (tsupport_fderiv_apply_subset ℝ v).trans (A.right_support i y)
public noncomputable def sum {I : Type} [Fintype I] {S : I → SmoothSeparation X Y E}
    {B : X → V → ℂ} {C : Y → W → ℂ} (A : ∀ i, SeparationSupport (S i) B C) :
    SeparationSupport (SmoothSeparation.sum S) B C where
  leftAnchor := fun i => (A i.1).leftAnchor i.2
  rightAnchor := fun i => (A i.1).rightAnchor i.2
  left_continuous := fun i => (A i.1).left_continuous i.2
  right_continuous := fun i => (A i.1).right_continuous i.2
  left_support := fun i => (A i.1).left_support i.2
  right_support := fun i => (A i.1).right_support i.2
public noncomputable def laplacian {S : SmoothSeparation X Y E} {B : X → V → ℂ} {C : Y → W → ℂ}
    (A : SeparationSupport S B C) {n : ℕ} (v : Fin n → E) :
    SeparationSupport (S.laplacian v) B C :=
  sum (fun i => (A.derivative (v i)).derivative (v i))
theorem derivative_at {S : SmoothSeparation X Y E} {B : X → V → ℂ} {C : Y → W → ℂ}
    (A : SeparationSupport S B C) {z : E} {v : V} {w : W} (ha : A.At z v w) (u : E) :
    (A.derivative u).At z v w := by
  intro i
  cases i <;> exact ha _
theorem laplacian_at {S : SmoothSeparation X Y E} {B : X → V → ℂ} {C : Y → W → ℂ}
    (A : SeparationSupport S B C) {z : E} {v : V} {w : W} (ha : A.At z v w)
    {n : ℕ} (u : Fin n → E) : (A.laplacian u).At z v w := by
  intro i
  exact ((A.derivative (u i.1)).derivative_at (A.derivative_at ha (u i.1)) (u i.1)) i.2
theorem iteratedLaplacian {S : SmoothSeparation X Y E} {B : X → V → ℂ} {C : Y → W → ℂ}
    (A : SeparationSupport S B C) {n : ℕ} (v : Fin n → E) (j : ℕ) :
    ∃ U : SeparationSupport (S.iteratedLaplacian v j) B C,
      ∀ z a b, A.At z a b → U.At z a b := by
  induction j with
  | zero => exact ⟨A,fun _ _ _ h => h⟩
  | succ j ih =>
    obtain ⟨U,hU⟩ := ih
    rw [SmoothSeparation.iteratedLaplacian,Function.iterate_succ_apply']
    exact ⟨U.laplacian v,fun z a b h => U.laplacian_at (hU z a b h) v⟩
theorem stationaryJet {m j : ℕ} {S : SmoothSeparation X Y (Space (m+3))}
    {B : X → Space (m+3) → ℂ} {C : Y → Space (m+3) → ℂ}
    (A : SeparationSupport S B C) :
    ∃ U : SeparationSupport (S.stationaryJet m j) B C,
      ∀ e : Sphere (m+3),
        ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/2 →
        A.At e e e → U.At e e e := by
  let T := (A.pullback (safeStationaryChart m) (safeStationaryChart_contDiff m)).mulLeft
    (SmoothSeparation.stationaryJointDensity m) (SmoothSeparation.stationaryJointDensity_contDiff m)
  obtain ⟨L,hL⟩ := T.iteratedLaplacian (verticalDirections (m+2)) j
  let U := (L.pullback (fun e => (e,(0 : Space (m+2))))
    (contDiff_id.prodMk contDiff_const)).mulLeft
      (SmoothSeparation.stationaryJetMultiplier m j)
      (SmoothSeparation.stationaryJetMultiplier_contDiff m j)
  refine ⟨U,?_⟩
  intro e he hAe
  change L.At (e,0) e e
  apply hL
  change A.At (safeStationaryChart m (e,0)) e e
  rw [safeStationaryChart_zero m e he]
  exact hAe
theorem inverse {m : ℕ} {S : SmoothSeparation X Y (Space (m+3))}
    {B : X → Space (m+3) → ℂ} {C : Y → Space (m+3) → ℂ}
    (A : SeparationSupport S B C) (j : ℕ) :
    ∃ U : SeparationSupport (S.inverse m j) B C,
      ∀ e : Sphere (m+3),
        ‖(e : Space (m+3))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/2 →
        A.At e e e → U.At e e e := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      rw [SmoothSeparation.inverse]
      exact ⟨A.mulLeft _ _,fun _ _ h => h⟩
    | succ j =>
      have hh (k : Fin (j+1)) := ih (j-k) (by have hk := k.isLt; omega)
      choose U hU using hh
      have hj (k : Fin (j+1)) := (U k).stationaryJet (j := (k:ℕ)+1)
      choose T hT using hj
      rw [SmoothSeparation.inverse]
      refine ⟨(sum T).mulLeft _ _,?_⟩
      intro e he hAe i
      exact hT i.1 e he (hU i.1 e he hAe) i.2
end SeparationSupport
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FiniteClassFactors
section
namespace OAI
namespace Falconer
open MeasureTheory
open scoped ContDiff
variable {I J X Y E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
namespace SymbolOrder
theorem reindex {B : I → V → ℂ} {F : I → E → ℂ} {q : ℕ}
    (h : SymbolOrder B F q) (a : X → I) :
    SymbolOrder (fun x => B (a x)) (fun x => F (a x)) q := by
  refine ⟨fun x => h.smooth (a x),?_⟩
  intro K hK r
  obtain ⟨A,hA,hAb⟩ := h.bound K hK r
  exact ⟨A,hA,fun x => hAb (a x)⟩
end SymbolOrder
namespace SmoothSeparation
public noncomputable def reindex (S : SmoothSeparation I J E) (a : X → I) (b : Y → J) :
    SmoothSeparation X Y E where
  index := S.index
  finite := S.finite
  left := fun i x => S.left i (a x)
  right := fun i y => S.right i (b y)
  left_smooth := fun i x => S.left_smooth i (a x)
  right_smooth := fun i y => S.right_smooth i (b y)
@[simp] theorem reindex_value (S : SmoothSeparation I J E) (a : X → I) (b : Y → J)
    (x : X) (y : Y) (e : E) :
    (S.reindex a b).value x y e = S.value (a x) (b y) e := rfl
theorem HasOrder.reindex {S : SmoothSeparation I J E} {B : I → V → ℂ}
    {C : J → W → ℂ} {N : ℕ} (h : S.HasOrder B C N) (a : X → I) (b : Y → J) :
    (S.reindex a b).HasOrder (fun x => B (a x)) (fun y => C (b y)) N := by
  obtain ⟨p,q,hpq⟩ := h
  exact ⟨p,q,fun i => ⟨(hpq i).1,(hpq i).2.1.reindex a,(hpq i).2.2.reindex b⟩⟩
end SmoothSeparation
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PatchedInverseFactors
section
namespace OAI
namespace Falconer
open Set
open scoped ContDiff
public noncomputable def inverseFactorPatch (m : ℕ) (x : Space (m+3)) : ℂ :=
  (capBump (1/2) (by norm_num) (gnomonicChart (0 : Space (m+2))) x : ℝ)
namespace SmoothSeparation
public noncomputable def bilateralCutoff {X Y E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : SmoothSeparation X Y E) (ψ : E → ℂ) (hψ : ContDiff ℝ ∞ ψ) :
    SmoothSeparation X Y E where
  index := S.index
  finite := S.finite
  left := fun i x z => ψ z*S.left i x z
  right := fun i y z => ψ z*S.right i y z
  left_smooth := fun i x => hψ.mul (S.left_smooth i x)
  right_smooth := fun i y => hψ.mul (S.right_smooth i y)
theorem HasOrder.bilateralCutoff {X Y E V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : SmoothSeparation X Y E} {B : X → V → ℂ} {C : Y → W → ℂ} {N : ℕ}
    (h : S.HasOrder B C N) (ψ : E → ℂ) (hψ : ContDiff ℝ ∞ ψ) :
    (S.bilateralCutoff ψ hψ).HasOrder B C N := by
  obtain ⟨p,q,hpq⟩ := h
  exact ⟨p,q,fun i => ⟨(hpq i).1,(hpq i).2.1.mul_fixed ψ hψ,
    (hpq i).2.2.mul_fixed ψ hψ⟩⟩
end SmoothSeparation
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.SeparatedInverseIntegration
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
variable {d : ℕ}
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.ScaledInverseIntegration
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ComplexConjugate
public noncomputable def scaledInverseTerm (m j : ℕ) (s r : ℝ)
    (B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ)
    (z : Space (m+3) × Space (m+3)) : ℂ :=
  (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
    ∫ w : Sphere (m+3),
      Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
        localInverseAmplitude m (B z.1 z.2) j w ∂sphereMeasure (m+3)
theorem scaledWeightedInverseSum_eq_terms (m J : ℕ) (s r : ℝ)
    (B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ)
    (z : Space (m+3) × Space (m+3)) :
    scaledWeightedInverseSum m J s r (z.1-z.2) (B z.1 z.2) =
      ∑ j ∈ Finset.range (J+1),
        (((r*s)^(((m+2 : ℕ) : ℝ)/2)*((r*s)^j)⁻¹ : ℝ) : ℂ)*
          scaledInverseTerm m j s r B z := by
  unfold scaledWeightedInverseSum scaledInverseTerm
  apply Finset.sum_congr rfl
  intro j _
  simp only [dist_eq_norm,Complex.ofReal_mul,mul_assoc]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SpatialSharedRegularity
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
theorem spatialSharedAmplitude_norm_le
    (c : Space d → ℂ) (hc : Integrable c)
    (U V : Space d × (ℝ × Sphere d) → ℂ)
    {B C : ℝ} (hB : 0 ≤ B)
    (hbU : ∀ z, ‖U z‖ ≤ B) (hbV : ∀ z, ‖V z‖ ≤ C) (r : ℝ) :
    ‖spatialSharedAmplitude c U V r‖ ≤
      ((∫ ξ : Space d, ‖c ξ‖)*(B*C))*(sphereMeasure d).real univ := by
  apply norm_integral_le_of_norm_le_const
  apply Filter.Eventually.of_forall
  intro w
  calc
    _ ≤ ∫ ξ : Space d, ‖c ξ‖*(B*C) := by
      apply norm_integral_le_of_norm_le (hc.norm.mul_const (B*C))
      apply Filter.Eventually.of_forall
      intro ξ
      rw [norm_mul,norm_mul,norm_star]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hbU (ξ,(r,w))) (hbV (ξ,(r,w))) (norm_nonneg _) hB)
        (norm_nonneg _)
    _ = _ := integral_mul_const _ _
theorem spatialSharedAmplitude_sq_integrable
    (c : Space d → ℂ) (hcm : Measurable c) (hc : Integrable c)
    (U V : Space d × (ℝ × Sphere d) → ℂ)
    (hU : Measurable U) (hV : Measurable V)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbU : ∀ z, ‖U z‖ ≤ B) (hbV : ∀ z, ‖V z‖ ≤ C)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun r => ‖spatialSharedAmplitude c U V r‖^2) μ := by
  let K := ((∫ ξ : Space d, ‖c ξ‖)*(B*C))*(sphereMeasure d).real univ
  have hK : 0 ≤ K := mul_nonneg
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg hB hC))
    measureReal_nonneg
  apply (integrable_const (K^2)).mono'
    ((spatialSharedAmplitude_measurable c hcm U V hU hV).norm.pow_const 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro r
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) hK).mpr
    (spatialSharedAmplitude_norm_le c hc U V hB hbU hbV r)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.FiniteShellSum
section
namespace OAI
namespace Falconer
open Set MeasureTheory
private theorem norm_sum_sq_le_card {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ S, f i‖^2 ≤ (S.card:ℝ)*∑ i ∈ S, ‖f i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2).trans
  simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one]
    using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖f i‖)
theorem finite_shell_sum_sq_integrable {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Finset ι) (c F : ι → α → ℂ) (C : ι → ℝ)
    (hc : ∀ i ∈ S, Measurable (c i)) (hF : ∀ i ∈ S, Measurable (F i))
    (hFi : ∀ i ∈ S, Integrable (fun r => ‖F i r‖^2) μ)
    (hC : ∀ i ∈ S, 0 ≤ C i)
    (hbound : ∀ᵐ r ∂μ, ∀ i ∈ S, ‖c i r‖ ≤ C i) :
    Integrable (fun r => ‖∑ i ∈ S, c i r*F i r‖^2) μ := by
  have hr : Integrable (fun r => (S.card:ℝ)*∑ i ∈ S, (C i)^2*‖F i r‖^2) μ :=
    (integrable_finsetSum S (fun i hi => (hFi i hi).const_mul ((C i)^2))).const_mul _
  have hm : Measurable (fun r => ‖∑ i ∈ S, c i r*F i r‖^2) :=
    (Finset.measurable_sum S (fun i hi => (hc i hi).mul (hF i hi))).norm.pow_const 2
  apply hr.mono' hm.aestronglyMeasurable
  filter_upwards [hbound] with r h
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply (norm_sum_sq_le_card S (fun i => c i r*F i r)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (norm_nonneg _) (hC i hi)).mpr (h i hi)) (sq_nonneg _)
theorem finite_shell_sum_le {ι : Type*} (S : Finset ι) (v : ℝ) (Ψ : ℝ → ℝ)
    (c F : ι → ℝ → ℂ) (C E : ι → ℝ)
    (hc : ∀ i ∈ S, Measurable (c i)) (hF : ∀ i ∈ S, Measurable (F i))
    (hFi : ∀ i ∈ S, Integrable (fun r => ‖F i r‖^2)
      (PlanarFalconer.sourceAngularShellMeasure v Ψ))
    (hC : ∀ i ∈ S, 0 ≤ C i)
    (hbound : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ∀ i ∈ S, ‖c i r‖ ≤ C i)
    {P : ℝ} (hP : 0 ≤ P)
    (hE : ∀ i ∈ S, P*(∫ r, ‖F i r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤ E i) :
    P*(∫ r, ‖∑ i ∈ S, c i r*F i r‖^2
      ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      (S.card:ℝ)*∑ i ∈ S, (C i)^2*E i := by
  let μ := PlanarFalconer.sourceAngularShellMeasure v Ψ
  have hr : Integrable (fun r => (S.card:ℝ)*∑ i ∈ S, (C i)^2*‖F i r‖^2) μ :=
    (integrable_finsetSum S (fun i hi => (hFi i hi).const_mul ((C i)^2))).const_mul _
  have hm : Measurable (fun r => ‖∑ i ∈ S, c i r*F i r‖^2) :=
    (Finset.measurable_sum S (fun i hi => (hc i hi).mul (hF i hi))).norm.pow_const 2
  have hb : ∀ᵐ r ∂μ, ‖∑ i ∈ S, c i r*F i r‖^2 ≤
      (S.card:ℝ)*∑ i ∈ S, (C i)^2*‖F i r‖^2 := by
    filter_upwards [hbound] with r hr
    apply (norm_sum_sq_le_card S (fun i => c i r*F i r)).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) (hC i hi)).mpr (hr i hi)) (sq_nonneg _)
  have hi : Integrable (fun r => ‖∑ i ∈ S, c i r*F i r‖^2) μ := by
    apply hr.mono' hm.aestronglyMeasurable
    filter_upwards [hb] with r h
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ P*(∫ r, (S.card:ℝ)*∑ i ∈ S, (C i)^2*‖F i r‖^2 ∂μ) :=
      mul_le_mul_of_nonneg_left (integral_mono_ae hi hr hb) hP
    _ = (S.card:ℝ)*∑ i ∈ S,
        (C i)^2*(P*(∫ r, ‖F i r‖^2 ∂μ)) := by
      rw [integral_const_mul,integral_finsetSum S (fun i hi => (hFi i hi).const_mul _)]
      simp only [integral_const_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hE i hi) (sq_nonneg _)))
      (Nat.cast_nonneg _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.FiniteSpatialShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
variable {d : ℕ}
theorem finite_spatial_shell_sum_integrable {ι : Type*} (S : Finset ι)
    (_a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ι → ℕ)
    (U V : ι → Space d × (ℝ × Sphere d) → ℂ)
    (hU : ∀ i ∈ S, Measurable (U i)) (hV : ∀ i ∈ S, Measurable (V i))
    (B C : ι → ℝ) (hB : ∀ i ∈ S, 0 ≤ B i) (hC : ∀ i ∈ S, 0 ≤ C i)
    (hbU : ∀ i ∈ S, ∀ z, ‖U i z‖ ≤ B i)
    (hbV : ∀ i ∈ S, ∀ z, ‖V i z‖ ≤ C i)
    (c : ι → ℝ → ℂ) (A : ι → ℝ)
    (hc : ∀ i ∈ S, Measurable (c i)) (hA : ∀ i ∈ S, 0 ≤ A i)
    (hbound : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ∀ i ∈ S, ‖c i r‖ ≤ A i) :
    Integrable (fun r => ‖∑ i ∈ S, c i r *
      spatialSharedAmplitude (spatialFourierCoeff δ L hδ hL (j i)) (U i) (V i) r‖^2)
      (PlanarFalconer.sourceAngularShellMeasure v Ψ) := by
  apply finite_shell_sum_sq_integrable (PlanarFalconer.sourceAngularShellMeasure v Ψ) S c
    (fun i => spatialSharedAmplitude (spatialFourierCoeff δ L hδ hL (j i)) (U i) (V i)) A hc
  · intro i hi
    exact spatialSharedAmplitude_measurable _
      (spatialFourierCoeff (d := d) δ L hδ hL (j i)).continuous.measurable
      (U i) (V i) (hU i hi) (hV i hi)
  · intro i hi
    exact spatialSharedAmplitude_sq_integrable _
      (spatialFourierCoeff (d := d) δ L hδ hL (j i)).continuous.measurable
      (spatialFourierCoeff_integrable δ L hδ hL (j i))
      (U i) (V i) (hU i hi) (hV i hi) (hB i hi) (hC i hi)
      (hbU i hi) (hbV i hi) _
  · exact hA
  · exact hbound
theorem finite_spatial_shell_le {ι : Type*} (S : Finset ι)
    (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L) (j : ι → ℕ)
    (U V : ι → Space d × (ℝ × Sphere d) → ℂ)
    (hU : ∀ i ∈ S, Measurable (U i)) (hV : ∀ i ∈ S, Measurable (V i))
    (B C : ι → ℝ) (hB : ∀ i ∈ S, 0 ≤ B i) (hC : ∀ i ∈ S, 0 ≤ C i)
    (hbU : ∀ i ∈ S, ∀ z, ‖U i z‖ ≤ B i)
    (hbV : ∀ i ∈ S, ∀ z, ‖V i z‖ ≤ C i)
    (c : ι → ℝ → ℂ) (A H : ι → ℝ)
    (hc : ∀ i ∈ S, Measurable (c i)) (hA : ∀ i ∈ S, 0 ≤ A i)
    (hbound : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ∀ i ∈ S, ‖c i r‖ ≤ A i)
    (hH : ∀ i ∈ S, ∀ ξ : Space d, independentAngularEnergy a v Ψ
      (fun p => U i (ξ,p)) (fun p => V i (ξ,p)) ≤ H i) :
    (2:ℝ)^((d:ℝ)*(v-a)) *
      (∫ r, ‖∑ i ∈ S, c i r *
        spatialSharedAmplitude (spatialFourierCoeff δ L hδ hL (j i)) (U i) (V i) r‖^2
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      (S.card:ℝ)*∑ i ∈ S, (A i)^2*
        ((spatialFourierCost (d := d) δ L hδ hL (j i))^2*H i) := by
  apply finite_shell_sum_le S v Ψ c
    (fun i => spatialSharedAmplitude (spatialFourierCoeff δ L hδ hL (j i)) (U i) (V i))
    A (fun i => (spatialFourierCost (d := d) δ L hδ hL (j i))^2*H i) hc
  · intro i hi
    exact spatialSharedAmplitude_measurable _
      (spatialFourierCoeff (d := d) δ L hδ hL (j i)).continuous.measurable
      (U i) (V i) (hU i hi) (hV i hi)
  · intro i hi
    exact spatialSharedAmplitude_sq_integrable _
      (spatialFourierCoeff (d := d) δ L hδ hL (j i)).continuous.measurable
      (spatialFourierCoeff_integrable δ L hδ hL (j i))
      (U i) (V i) (hU i hi) (hV i hi) (hB i hi) (hC i hi)
      (hbU i hi) (hbV i hi) _
  · exact hA
  · exact hbound
  · positivity
  · intro i hi
    exact spatial_fourier_shared_shell_le a v Ψ δ L hδ hL (j i)
      (U i) (V i) (hU i hi) (hV i hi) (hB i hi) (hC i hi)
      (hbU i hi) (hbV i hi) (H i) (hH i hi)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateSpatialShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
variable {n K L : ℕ} {F : Finset PolicyDescriptor} {D : ℝ}
public noncomputable def spatialFourier (f : DescriptorJetSymbol n K L F D)
    (s : ℝ) (ξ : Space (n+2)) : DescriptorJetSymbol n K L F D :=
  f.spatialMultiplier (spatialFourierPhase s ξ) (by (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; have := @OAI.Falconer.spatialFourierPhase_continuous; fun_prop))
    (fun x => (spatialFourierPhase_norm s ξ x).le)
theorem spatialFourier_value (f : DescriptorJetSymbol n K L F D)
    (s : ℝ) (ξ : Space (n+2))
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (x : Space (n+2)) (w : Sphere (n+2)) :
    (f.spatialFourier s ξ).value Q ρ profile N σ J i S A x w =
      spatialFourierPhase s ξ x*f.value Q ρ profile N σ J i S A x w :=
  f.spatialMultiplier_value _ _ _ Q ρ profile N σ J i S A x w
end DescriptorJetSymbol
theorem spatial_endpoint_energy_le_jetStateEnvelope
    {n K L : ℕ} {D : ℝ} {F G : Finset PolicyDescriptor}
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (μ ν : Measure (Space (n+2)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {M P : ℝ} (hM : 0 < M) (hP : 0 < P)
    (s a v : ℝ) (Ψ : ℝ → ℝ) [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (f : DescriptorJetSymbol n K L F D) (g : DescriptorJetSymbol n K L G D)
    (ξ : Space (n+2)) :
    independentAngularEnergy a v Ψ
      (fun p => spatialEndpointFamily μ M s (f.value Q ρ profile N σ J i S A) (ξ,p))
      (fun p => spatialEndpointFamily ν P s
        (fun x w => star (g.value Q ρ profile N σ J i S A x w)) (ξ,p)) ≤
      jetStateEnvelope n K L D F G Q ρ profile N σ J i S A μ ν M P a v Ψ := by
  have h := jetStateEnergy_le_envelope Q ρ profile N σ J i S hF hG hA μ ν hM hP
    a v Ψ (f.spatialFourier s ξ) (g.conj.spatialFourier s ξ)
  have hf : (f.spatialFourier s ξ).value Q ρ profile N σ J i S A =
      fun x w => spatialFourierPhase s ξ x*f.value Q ρ profile N σ J i S A x w := by
    funext x w
    exact f.spatialFourier_value s ξ Q ρ profile N σ J i S A x w
  have hg : (g.conj.spatialFourier s ξ).value Q ρ profile N σ J i S A =
      fun x w => spatialFourierPhase s ξ x*star (g.value Q ρ profile N σ J i S A x w) := by
    funext x w
    rw [DescriptorJetSymbol.spatialFourier_value,DescriptorJetSymbol.conj_value]
  simpa only [jetStateEnergy,hf,hg,spatialEndpointFamily] using h
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.InverseClassShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorInverseSymbols
variable {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) K L F D}
  {g : DescriptorJetSymbol (m+1) K L G D} {j R : ℕ} {A B : ℝ}
end DescriptorInverseSymbols
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.OriginalInverseStateShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorInverseSymbols
variable {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) K L F D}
  {g : DescriptorJetSymbol (m+1) K L G D} {j R : ℕ} {A B : ℝ}
public noncomputable def pairIntegral (_T : DescriptorInverseSymbols f g j R A B)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (Af Ag s : ℝ) (μ ν : Measure (Space (m+3))) (M P r : ℝ) : ℂ :=
  (M⁻¹*P⁻¹) • ∫ z : Space (m+3) × Space (m+3),
    (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          localInverseAmplitude m
            (fun t => f.ambient Q ρ profile N σ J i S Af z.1 t *
              g.ambient Q ρ profile N σ J i S Ag z.2 t) j w
        ∂sphereMeasure (m+3) ∂μ.prod ν
end DescriptorInverseSymbols
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.InverseJetIntegration
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
private theorem bounded_sphere_phase_integrable_1674 {d : ℕ}
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) (z : Space d × Space d) :
    Integrable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) (sphereMeasure d) := by
  have hm : Measurable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) := by
    apply Measurable.mul
    · fun_prop
    · exact (hb.comp (measurable_const.prodMk measurable_id)).mul
        (hc.comp (measurable_const.prodMk measurable_id))
  apply Integrable.of_bound hm.aestronglyMeasurable (B*C)
  filter_upwards with w
  have he : ‖Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [norm_mul,he,one_mul,norm_mul]
  exact mul_le_mul (hbB z.1 w) (hcC z.2 w) (norm_nonneg _) hB
namespace DescriptorInverseSymbols
variable {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
  {f : DescriptorJetSymbol (m+1) K L F D}
  {g : DescriptorJetSymbol (m+1) K L G D} {j R : ℕ} {A B : ℝ}
theorem original_term_integrable (T : DescriptorInverseSymbols f g j R A B)
    (hD : 0 < D) (hA : 0 < A) (hB : 0 < B)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (Af Ag : ℝ) {U : ℝ} (hU : 0 < U)
    (δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) (r : ℝ) :
    Integrable (scaledInverseTerm m j s r
      (fun x y z => f.ambient Q ρ profile N σ J i S Af x z *
        g.ambient Q ρ profile N σ J i S Ag y z)) (μ.prod ν) := by
  let b := fun a : DescriptorInverseIndex f g j => (T.left a).value Q ρ profile N σ J i S U
  let c := fun a : DescriptorInverseIndex f g j => (T.right a).value Q ρ profile N σ J i S U
  let α := fun a : DescriptorInverseIndex f g j => (T.coefficient N σ Af Ag U U a : ℂ)
  let Z := fun (a : DescriptorInverseIndex f g j) (z : Space (m+3) × Space (m+3)) =>
    (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w) ∂sphereMeasure (m+3)
  let C₀ := (descriptorJetBound (m+3) (K+2*j))^(K+2*j)*U⁻¹
  have hC₀ : 0 ≤ C₀ := mul_nonneg
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _) (inv_nonneg.mpr hU.le)
  have hb (a : DescriptorInverseIndex f g j) : Measurable (Function.uncurry (b a)) :=
    (T.left a).value_measurable Q ρ profile N σ J i S U
  have hc (a : DescriptorInverseIndex f g j) : Measurable (Function.uncurry (c a)) :=
    (T.right a).value_measurable Q ρ profile N σ J i S U
  have hbB (a : DescriptorInverseIndex f g j) (x) (w) : ‖b a x w‖ ≤ C₀ :=
    (T.left a).value_norm_le Q ρ profile N σ J i S hF hU x w
  have hcC (a : DescriptorInverseIndex f g j) (x) (w) : ‖c a x w‖ ≤ C₀ :=
    (T.right a).value_norm_le Q ρ profile N σ J i S hG hU x w
  have hi (a : DescriptorInverseIndex f g j) : Integrable (Z a) (μ.prod ν) := by
    simpa only [Z,star_star] using spatial_inverse_sphere_term_integrable δ hδ j s μ ν
      hsep (b a) (fun x w => star (c a x w))
      (hb a) (continuous_star.measurable.comp (hc a)) hC₀ (hbB a)
      (fun x w => (norm_star _).le.trans (hcC a x w)) r
  have hsphere (a : DescriptorInverseIndex f g j) (z : Space (m+3) × Space (m+3)) :
      Integrable (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w)) (sphereMeasure (m+3)) :=
    bounded_sphere_phase_integrable_1674 (b a) (c a) (hb a) (hc a) hC₀ (hbB a) (hcC a) r z
  have he : scaledInverseTerm m j s r
      (fun x y z => f.ambient Q ρ profile N σ J i S Af x z *
        g.ambient Q ρ profile N σ J i S Ag y z) =
      fun z => ∑ a : DescriptorInverseIndex f g j, α a*Z a z := by
    funext z
    unfold scaledInverseTerm
    have hf : (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          localInverseAmplitude m
            (fun t => f.ambient Q ρ profile N σ J i S Af z.1 t *
              g.ambient Q ρ profile N σ J i S Ag z.2 t) j w) =
        fun w : Sphere (m+3) => ∑ a : DescriptorInverseIndex f g j, α a*
          (Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            (b a z.1 w*c a z.2 w)) := by
      funext w
      rw [T.expansion hD hA hB Q ρ profile N σ J i S Af Ag hU hU]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change _*(α a*(b a z.1 w*c a z.2 w)) = _
      ring
    rw [hf,integral_finsetSum Finset.univ (fun a _ => (hsphere a z).const_mul (α a))]
    simp only [integral_const_mul,Finset.mul_sum,Z]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he]
  exact integrable_finsetSum _ (fun a _ => (hi a).const_mul (α a))
end DescriptorInverseSymbols
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.JetStateBudgetOrder
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
namespace DescriptorJetSymbol
public noncomputable def relax {n K K' L L' : ℕ} {F : Finset PolicyDescriptor} {D D' : ℝ}
    (f : DescriptorJetSymbol n K L F D) (hK : K ≤ K') (hL : L' ≤ L)
    (hD : 0 ≤ D) (hDD' : D ≤ D') : DescriptorJetSymbol n K' L' F D' where
  jet := f.jet
  order_le := f.order_le.trans hK
  angular := f.angular
  angular_smooth := f.angular_smooth
  angular_derivative := fun t ht w => (f.angular_derivative t (ht.trans hL) w).trans
    (pow_le_pow_left₀ hD hDD' t)
  angular_control := {
    measurable := f.angular_control.measurable
    bound := f.angular_control.bound
    smooth := f.angular_control.smooth
    derivative := by
      intro e t ht x y hy u hu
      exact (f.angular_control.derivative e t (ht.trans hL) x y hy u hu).trans
        (by simpa only [one_mul] using pow_le_pow_left₀ hD hDD' t) }
  spatial := f.spatial
  spatial_measurable := f.spatial_measurable
  spatial_bound := f.spatial_bound
theorem relax_value {n K K' L L' : ℕ} {F : Finset PolicyDescriptor} {D D' : ℝ}
    (f : DescriptorJetSymbol n K L F D) (hK : K ≤ K') (hL : L' ≤ L)
    (hD : 0 ≤ D) (hDD' : D ≤ D')
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2))) (A : ℝ) :
    (f.relax hK hL hD hDD').value Q ρ m N σ J i S A = f.value Q ρ m N σ J i S A := rfl
end DescriptorJetSymbol
theorem jetStateValues_budget_subset {n K K' L L' : ℕ} {D D' : ℝ}
    {F G : Finset PolicyDescriptor} (hK : K ≤ K') (hL : L' ≤ L)
    (hD : 0 ≤ D) (hDD' : D ≤ D')
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (A : ℝ) (μ ν : Measure (Space (n+2))) (M P a v : ℝ) (Ψ : ℝ → ℝ) :
    jetStateValues n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ ⊆
      jetStateValues n K' L' D' F G Q ρ m N σ J i S A μ ν M P a v Ψ := by
  intro h hh
  rcases hh with rfl | ⟨f,g,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨f.relax hK hL hD hDD',g.relax hK hL hD hDD',rfl⟩
theorem jetStateEnvelope_budget_mono {n K K' L L' : ℕ} {D D' : ℝ}
    {F G : Finset PolicyDescriptor} (hK : K ≤ K') (hL : L' ≤ L)
    (hD : 0 ≤ D) (hDD' : D ≤ D')
    (Q : DyadicCube (n+2)) (ρ : Measure (Space (n+2))) (m : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (n+2)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    (hG : ∀ b ∈ G, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {A : ℝ} (hA : 0 < A) (μ ν : Measure (Space (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)] :
    jetStateEnvelope n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ ≤
      jetStateEnvelope n K' L' D' F G Q ρ m N σ J i S A μ ν M P a v Ψ := by
  apply csSup_le (show (jetStateValues n K L D F G Q ρ m N σ J i S A μ ν M P a v Ψ).Nonempty
    from ⟨0,Or.inl rfl⟩)
  intro h hh
  exact le_csSup (jetStateValues_bddAbove (K := K') (L := L') (D := D') Q ρ m N σ J i S
    hF hG hA μ ν hM hP a v Ψ)
    (jetStateValues_budget_subset hK hL hD hDD' Q ρ m N σ J i S A μ ν M P a v Ψ hh)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.InverseJetShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
public abbrev DescriptorInverseFamilyIndex {m K L : ℕ} {F G : Finset PolicyDescriptor} {D : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F D)
    (g : DescriptorJetSymbol (m+1) K L G D) (k : ℕ) :=
  (j : Fin (k+1)) × DescriptorInverseIndex f g j.val
public noncomputable def descriptorInverseShellCost {m K L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    (f : DescriptorJetSymbol (m+1) K L F D)
    (g : DescriptorJetSymbol (m+1) K L G D)
    (k : ℕ) (A B : Fin (k+1) → ℝ) (Af Ag U δ W : ℝ)
    (hδ : 0 < δ) (hW : 0 < W) : ℝ :=
  (Fintype.card (DescriptorInverseFamilyIndex f g k) : ℝ)*
    ∑ z : DescriptorInverseFamilyIndex f g k,
      ((|U*A z.1| *|U*B z.1| *|Af⁻¹| *|Ag⁻¹|)*4^(((m+2:ℕ):ℝ)/2))^2*
        (spatialFourierCost (d := m+3) δ W hδ hW z.1.val)^2
public noncomputable def descriptorInverseNormalizedSum {m K L : ℕ}
    {F G : Finset PolicyDescriptor} {D : ℝ}
    {f : DescriptorJetSymbol (m+1) K L F D}
    {g : DescriptorJetSymbol (m+1) K L G D}
    (k R : ℕ) (A B : Fin (k+1) → ℝ)
    (T : (j : Fin (k+1)) → DescriptorInverseSymbols f g j.val R (A j) (B j))
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (Af Ag U δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (s : ℝ) (μ ν : Measure (Space (m+3))) (M P a v r : ℝ) : ℂ :=
  ∑ z : DescriptorInverseFamilyIndex f g k,
    ((((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^z.1.val)⁻¹ /
      (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2))) : ℝ) : ℂ)*
      ((T z.1).coefficient N σ Af Ag U U z.2 : ℂ)*
        spatialSharedAmplitude (spatialFourierCoeff δ W hδ hW z.1.val)
          (spatialEndpointFamily μ M s (((T z.1).left z.2).value Q ρ profile N σ J i S U))
          (spatialEndpointFamily ν P s
            (fun x w => star (((T z.1).right z.2).value Q ρ profile N σ J i S U x w))) r
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RotatedWeightedInverse
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ContDiff
public noncomputable def rotatedScaledWeightedInverseSum (m J : ℕ)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (s r : ℝ)
    (z : Space (m+3)) (B : Space (m+3) → ℂ) : ℂ :=
  scaledWeightedInverseSum m J s r (T z) (B ∘ T.symm)
public noncomputable def rotatedScaledInverseTerm (m j : ℕ)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (s r : ℝ)
    (B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ)
    (z : Space (m+3) × Space (m+3)) : ℂ :=
  (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
    ∫ w : Sphere (m+3),
      Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
        rotatedInverseAmplitude m T (B z.1 z.2) j w ∂sphereMeasure (m+3)
theorem rotatedScaledWeightedInverseSum_eq_terms (m J : ℕ)
    (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (s r : ℝ)
    (B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ)
    (z : Space (m+3) × Space (m+3)) :
    rotatedScaledWeightedInverseSum m J T s r (z.1-z.2) (B z.1 z.2) =
      ∑ j ∈ Finset.range (J+1),
        (((r*s)^(((m+2 : ℕ) : ℝ)/2)*((r*s)^j)⁻¹ : ℝ) : ℂ)*
          rotatedScaledInverseTerm m j T s r B z := by
  unfold rotatedScaledWeightedInverseSum scaledWeightedInverseSum rotatedScaledInverseTerm
  apply Finset.sum_congr rfl
  intro j _
  rw [← sphere_integral_rotation T]
  simp only [T.norm_map,dist_eq_norm,Complex.ofReal_mul,mul_assoc]
  congr 3
  apply integral_congr_ae
  filter_upwards with w
  simp only [sphereMap,T.inner_map_map,rotatedInverseAmplitude]
 theorem exists_rotated_scaled_weighted_inverse_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {κ E : ℝ} (hκ : 0 < κ) :
    ∃ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ R D : ℝ, 1 ≤ R → 1 ≤ D → D ≤ R^2 →
      ∀ (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)) (z : Space (m+3)), z ≠ 0 →
      ‖T (normalize z)-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 →
      ∀ B : Space (m+3) → ℂ, ContDiff ℝ ∞ B →
      ∀ C : ℝ, 0 ≤ C →
      (∀ j ≤ 2*(J+1)+(m+2)+1, ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ j B w‖ ≤ C*D^j) →
      ∀ s r : ℝ, 0 < s → 1 ≤ r*‖z‖ → D^2/(r*‖z‖) ≤ R^(-κ) →
      ‖rotatedScaledWeightedInverseSum m J T s r z B -
          (((‖z‖/s)^(-(((m+2 : ℕ) : ℝ)/2)) : ℝ) : ℂ)*
            Complex.exp (Complex.I*((r*‖z‖ : ℝ) : ℂ))*B (normalize z)‖ ≤
        (‖z‖/s)^(-(((m+2 : ℕ) : ℝ)/2))*A*C*R^(-E) := by
  obtain ⟨J,A,hA,hi⟩ := exists_scaled_weighted_inverse_order hgnomonic hquadratic m (T := E) hκ
  refine ⟨J,A,hA,?_⟩
  intro R D hR hD hDR T z hz hnear B hB C hC hderiv s r hs hfreq hratio
  have hTz : T z ≠ 0 := by
    intro h
    exact hz (T.injective (h.trans T.map_zero.symm))
  have hb : ∀ j ≤ 2*(J+1)+(m+2)+1, ∀ w : Sphere (m+3),
      ‖iteratedFDeriv ℝ j (B ∘ T.symm) w‖ ≤ C*D^j := by
    intro j hj w
    rw [T.symm.norm_iteratedFDeriv_comp_right]
    exact hderiv j hj (sphereMap T.symm w)
  have he := hi R D hR hD hDR (T z) hTz
    (by simpa only [linearIsometryEquiv_normalize] using hnear)
    (B ∘ T.symm) (hB.comp T.symm.contDiff) C hC hb s r hs
    (by simpa only [T.norm_map] using hfreq) (by simpa only [T.norm_map] using hratio)
  simpa only [rotatedScaledWeightedInverseSum,T.norm_map,linearIsometryEquiv_normalize,
    Function.comp_apply,T.symm_apply_apply] using he
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.RotatedInverseIntegration
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
private theorem bounded_sphere_phase_integrable_1678 {d : ℕ}
    (b c : Space d → Sphere d → ℂ)
    (hb : Measurable (Function.uncurry b)) (hc : Measurable (Function.uncurry c))
    {B C : ℝ} (hB : 0 ≤ B) (hbB : ∀ x w, ‖b x w‖ ≤ B)
    (hcC : ∀ x w, ‖c x w‖ ≤ C) (r : ℝ) (z : Space d × Space d) :
    Integrable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) (sphereMeasure d) := by
  have hm : Measurable (fun w : Sphere d =>
      Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))*
        (b z.1 w*c z.2 w)) := by
    apply Measurable.mul
    · fun_prop
    · exact (hb.comp (measurable_const.prodMk measurable_id)).mul
        (hc.comp (measurable_const.prodMk measurable_id))
  apply Integrable.of_bound hm.aestronglyMeasurable (B*C)
  filter_upwards with w
  have he : ‖Complex.exp (Complex.I*((r*inner ℝ (w : Space d) (z.1-z.2) : ℝ) : ℂ))‖ = 1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [norm_mul,he,one_mul,norm_mul]
  exact mul_le_mul (hbB z.1 w) (hcC z.2 w) (norm_nonneg _) hB
namespace RotatedRootSymbols
variable {m j L : ℕ} {F : Finset PolicyDescriptor}
  {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} {A : ℝ}
theorem integration (H : RotatedRootSymbols m j L F T A) (hA : 0 < A)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U : ℝ} (hU : 0 < U)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W)
    (M P r : ℝ) :
    (M⁻¹*P⁻¹) • ∫ z : Space (m+3) × Space (m+3),
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        ∫ w : Sphere (m+3),
          Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            rotatedInverseAmplitude m T
              (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2) j w
          ∂sphereMeasure (m+3) ∂μ.prod ν =
      ∑ a : RootInverseIndex m j F, ((rootInverseWeight m j F N σ a*(U*A)*U : ℝ) : ℂ) *
        spatialSharedAmplitude (spatialFourierCoeff δ W hδ hW j)
          (spatialEndpointFamily μ M s ((H.left a).value Q ρ profile N σ J i S U))
          (spatialEndpointFamily ν P s
            (fun x w => star ((H.right a).value Q ρ profile N σ J i S U x w))) r := by
  let b := fun a : RootInverseIndex m j F => (H.left a).value Q ρ profile N σ J i S U
  let c := fun a : RootInverseIndex m j F => (H.right a).value Q ρ profile N σ J i S U
  let α := fun a : RootInverseIndex m j F => ((rootInverseWeight m j F N σ a*(U*A)*U : ℝ) : ℂ)
  let Z := fun (a : RootInverseIndex m j F) (z : Space (m+3) × Space (m+3)) =>
    (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w) ∂sphereMeasure (m+3)
  let C₁ := (descriptorJetBound (m+3) (2*j))^(2*j)*U⁻¹
  let C₂ := (descriptorJetBound (m+3) (2*j))^(2*j)*U⁻¹
  have hC₁ : 0 ≤ C₁ := mul_nonneg
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _) (inv_nonneg.mpr hU.le)
  have hb (a : RootInverseIndex m j F) : Measurable (Function.uncurry (b a)) :=
    (H.left a).value_measurable Q ρ profile N σ J i S U
  have hc (a : RootInverseIndex m j F) : Measurable (Function.uncurry (c a)) :=
    (H.right a).value_measurable Q ρ profile N σ J i S U
  have hbB (a : RootInverseIndex m j F) (x) (w) : ‖b a x w‖ ≤ C₁ :=
    (H.left a).value_norm_le Q ρ profile N σ J i S hF hU x w
  have hcC (a : RootInverseIndex m j F) (x) (w) : ‖c a x w‖ ≤ C₂ :=
    (H.right a).value_norm_le Q ρ profile N σ J i S hF hU x w
  have hi (a : RootInverseIndex m j F) : Integrable (Z a) (μ.prod ν) := by
    simpa only [Z,star_star] using spatial_inverse_sphere_term_integrable δ hδ j s μ ν
      (hsep.mono fun _ hz => hz.1) (b a) (fun x w => star (c a x w))
      (hb a) (continuous_star.measurable.comp (hc a)) hC₁ (hbB a)
      (fun x w => (norm_star _).le.trans (hcC a x w)) r
  have hsphere (a : RootInverseIndex m j F) (z : Space (m+3) × Space (m+3)) :
      Integrable (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w)) (sphereMeasure (m+3)) :=
    bounded_sphere_phase_integrable_1678 (b a) (c a) (hb a) (hc a) hC₁ (hbB a) (hcC a) r z
  have he (z : Space (m+3) × Space (m+3)) :
      (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
        (∫ w : Sphere (m+3),
          Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            rotatedInverseAmplitude m T
              (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2) j w
          ∂sphereMeasure (m+3)) = ∑ a : RootInverseIndex m j F, α a*Z a z := by
    have hf : (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          rotatedInverseAmplitude m T
            (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2) j w) =
        fun w : Sphere (m+3) => ∑ a : RootInverseIndex m j F, α a*
          (Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            (b a z.1 w*c a z.2 w)) := by
      funext w
      rw [H.expansion hA Q ρ profile N σ J i S hU]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change _*(α a*(b a z.1 w*c a z.2 w)) = _
      ring
    rw [hf,integral_finsetSum Finset.univ (fun a _ => (hsphere a z).const_mul (α a))]
    simp only [integral_const_mul,Finset.mul_sum,Z]
    apply Finset.sum_congr rfl
    intro a _
    ring
  simp_rw [he]
  rw [integral_finsetSum Finset.univ (fun a _ => (hi a).const_mul (α a)),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul]
  have hsep' := spatial_inverse_sphere_separation δ W hδ hW j hs μ ν hsep M P
    (b a) (fun x w => star (c a x w)) (hb a) (continuous_star.measurable.comp (hc a))
    hC₁ (hbB a) (fun x w => (norm_star _).le.trans (hcC a x w)) r
  simp only [star_star] at hsep'
  calc
    _ = α a*((M⁻¹*P⁻¹) • ∫ z, Z a z ∂μ.prod ν) := by
      simp only [Complex.real_smul]; ring
    _ = _ := by rw [hsep']; rfl
theorem original_term_integrable (H : RotatedRootSymbols m j L F T A) (hA : 0 < A)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U : ℝ} (hU : 0 < U)
    (δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) (r : ℝ) :
    Integrable (rotatedScaledInverseTerm m j T s r
      (descriptorPairAmplitude Q ρ profile N σ J i F S)) (μ.prod ν) := by
  let b := fun a : RootInverseIndex m j F => (H.left a).value Q ρ profile N σ J i S U
  let c := fun a : RootInverseIndex m j F => (H.right a).value Q ρ profile N σ J i S U
  let α := fun a : RootInverseIndex m j F => ((rootInverseWeight m j F N σ a*(U*A)*U : ℝ) : ℂ)
  let Z := fun (a : RootInverseIndex m j F) (z : Space (m+3) × Space (m+3)) =>
    (↑((dist z.1 z.2/s)^j)⁻¹ : ℂ) *
      ∫ w : Sphere (m+3),
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w) ∂sphereMeasure (m+3)
  let C₀ := (descriptorJetBound (m+3) (2*j))^(2*j)*U⁻¹
  have hC₀ : 0 ≤ C₀ := mul_nonneg
    (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _) (inv_nonneg.mpr hU.le)
  have hb (a : RootInverseIndex m j F) : Measurable (Function.uncurry (b a)) :=
    (H.left a).value_measurable Q ρ profile N σ J i S U
  have hc (a : RootInverseIndex m j F) : Measurable (Function.uncurry (c a)) :=
    (H.right a).value_measurable Q ρ profile N σ J i S U
  have hbB (a : RootInverseIndex m j F) (x) (w) : ‖b a x w‖ ≤ C₀ :=
    (H.left a).value_norm_le Q ρ profile N σ J i S hF hU x w
  have hcC (a : RootInverseIndex m j F) (x) (w) : ‖c a x w‖ ≤ C₀ :=
    (H.right a).value_norm_le Q ρ profile N σ J i S hF hU x w
  have hi (a : RootInverseIndex m j F) : Integrable (Z a) (μ.prod ν) := by
    simpa only [Z,star_star] using spatial_inverse_sphere_term_integrable δ hδ j s μ ν
      hsep (b a) (fun x w => star (c a x w))
      (hb a) (continuous_star.measurable.comp (hc a)) hC₀ (hbB a)
      (fun x w => (norm_star _).le.trans (hcC a x w)) r
  have hsphere (a : RootInverseIndex m j F) (z : Space (m+3) × Space (m+3)) :
      Integrable (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          (b a z.1 w*c a z.2 w)) (sphereMeasure (m+3)) :=
    bounded_sphere_phase_integrable_1678 (b a) (c a) (hb a) (hc a) hC₀ (hbB a) (hcC a) r z
  have he : rotatedScaledInverseTerm m j T s r
      (descriptorPairAmplitude Q ρ profile N σ J i F S) =
      fun z => ∑ a : RootInverseIndex m j F, α a*Z a z := by
    funext z
    unfold rotatedScaledInverseTerm
    have hf : (fun w : Sphere (m+3) =>
        Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
          rotatedInverseAmplitude m T
            (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2) j w) =
        fun w : Sphere (m+3) => ∑ a : RootInverseIndex m j F, α a*
          (Complex.exp (Complex.I*((r*inner ℝ (w : Space (m+3)) (z.1-z.2) : ℝ) : ℂ))*
            (b a z.1 w*c a z.2 w)) := by
      funext w
      rw [H.expansion hA Q ρ profile N σ J i S hU]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change _*(α a*(b a z.1 w*c a z.2 w)) = _
      ring
    rw [hf,integral_finsetSum Finset.univ (fun a _ => (hsphere a z).const_mul (α a))]
    simp only [integral_const_mul,Finset.mul_sum,Z]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he]
  exact integrable_finsetSum _ (fun a _ => (hi a).const_mul (α a))
end RotatedRootSymbols
theorem rotated_inverse_jet_integrable {m L : ℕ} {F : Finset PolicyDescriptor}
    {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} (k : ℕ)
    (A : Fin (k+1) → ℝ)
    (H : (j : Fin (k+1)) → RotatedRootSymbols m j.val L F T (A j))
    (hA : ∀ j, 0 < A j)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U : ℝ} (hU : 0 < U)
    (δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) (r : ℝ) :
    Integrable (fun z : Space (m+3) × Space (m+3) =>
      rotatedScaledWeightedInverseSum m k T s r (z.1-z.2)
        (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2)) (μ.prod ν) := by
  let V := descriptorPairAmplitude Q ρ profile N σ J i F S
  have hi (j : Fin (k+1)) : Integrable (rotatedScaledInverseTerm m j.val T s r V) (μ.prod ν) :=
    (H j).original_term_integrable (hA j) Q ρ profile N σ J i S hF hU δ hδ s μ ν hsep r
  have hs : Integrable (fun z => ∑ j ∈ Finset.range (k+1),
      (((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^j)⁻¹ : ℝ) : ℂ)*
        rotatedScaledInverseTerm m j T s r V z) (μ.prod ν) := by
    apply integrable_finsetSum
    intro j hj
    exact (hi ⟨j,Finset.mem_range.mp hj⟩).const_mul _
  apply hs.congr
  filter_upwards with z
  exact (rotatedScaledWeightedInverseSum_eq_terms m k T s r V z).symm
theorem rotated_inverse_jet_integration {m L : ℕ} {F : Finset PolicyDescriptor}
    {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} (k : ℕ)
    (A : Fin (k+1) → ℝ)
    (H : (j : Fin (k+1)) → RotatedRootSymbols m j.val L F T (A j))
    (hA : ∀ j, 0 < A j)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U : ℝ} (hU : 0 < U)
    (δ : ℝ) (hδ : 0 < δ) (s : ℝ)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) (M P r : ℝ) :
    (M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
      rotatedScaledWeightedInverseSum m k T s r (z.1-z.2)
        (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2) ∂μ.prod ν) =
      ∑ j : Fin (k+1), (((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^j.val)⁻¹ : ℝ) : ℂ)*
        ((M⁻¹*P⁻¹) • ∫ z : Space (m+3) × Space (m+3),
          rotatedScaledInverseTerm m j.val T s r
            (descriptorPairAmplitude Q ρ profile N σ J i F S) z ∂μ.prod ν) := by
  let V := descriptorPairAmplitude Q ρ profile N σ J i F S
  have hi (j : Fin (k+1)) : Integrable (rotatedScaledInverseTerm m j.val T s r V) (μ.prod ν) :=
    (H j).original_term_integrable (hA j) Q ρ profile N σ J i S hF hU δ hδ s μ ν hsep r
  change (M⁻¹*P⁻¹) • (∫ z, rotatedScaledWeightedInverseSum m k T s r (z.1-z.2) (V z.1 z.2) ∂μ.prod ν) = _
  simp_rw [rotatedScaledWeightedInverseSum_eq_terms,← Fin.sum_univ_eq_sum_range]
  rw [integral_finsetSum Finset.univ (fun j _ => (hi j).const_mul _),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,← mul_smul_comm]
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.RotatedInverseShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
public abbrev RootInverseFamilyIndex (m k : ℕ) (F : Finset PolicyDescriptor) :=
  (j : Fin (k+1)) × RootInverseIndex m j.val F
public noncomputable def rotatedInverseShellCost (m k : ℕ) (F : Finset PolicyDescriptor)
    (A : Fin (k+1) → ℝ) (U δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) : ℝ :=
  (Fintype.card (RootInverseFamilyIndex m k F) : ℝ)*
    ∑ z : RootInverseFamilyIndex m k F,
      ((|U*A z.1| *|U|)*4^(((m+2:ℕ):ℝ)/2))^2*
        (spatialFourierCost (d := m+3) δ W hδ hW z.1.val)^2
public noncomputable def rotatedInverseNormalizedSum {m L : ℕ} {F : Finset PolicyDescriptor}
    {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} (k : ℕ)
    (A : Fin (k+1) → ℝ)
    (H : (j : Fin (k+1)) → RotatedRootSymbols m j.val L F T (A j))
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (U δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (s : ℝ) (μ ν : Measure (Space (m+3))) (M P a v r : ℝ) : ℂ :=
  ∑ z : RootInverseFamilyIndex m k F,
    ((((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^z.1.val)⁻¹ /
      (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2))) : ℝ) : ℂ)*
      ((rootInverseWeight m z.1.val F N σ z.2*(U*A z.1)*U : ℝ) : ℂ)*
        spatialSharedAmplitude (spatialFourierCoeff δ W hδ hW z.1.val)
          (spatialEndpointFamily μ M s (((H z.1).left z.2).value Q ρ profile N σ J i S U))
          (spatialEndpointFamily ν P s
            (fun x w => star (((H z.1).right z.2).value Q ρ profile N σ J i S U x w))) r
theorem rotated_inverse_family_shell_integrable {m L : ℕ} {F : Finset PolicyDescriptor}
    {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} (k : ℕ)
    (A : Fin (k+1) → ℝ)
    (H : (j : Fin (k+1)) → RotatedRootSymbols m j.val L F T (A j))
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U E : ℝ} (hU : 0 < U) (hE : 1 ≤ E)
    (hFE : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (s : ℝ) (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hregime : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      0 < r*s ∧ E^2 ≤ r*s ∧ r*s ≤ 4*(2:ℝ)^(v-a)) :
    Integrable (fun r => ‖rotatedInverseNormalizedSum k A H Q ρ profile N σ J i S
      U δ W hδ hW s μ ν M P a v r‖^2)
      (PlanarFalconer.sourceAngularShellMeasure v Ψ) := by
  unfold rotatedInverseNormalizedSum
  let C₀ (z : RootInverseFamilyIndex m k F) :=
    (descriptorJetBound (m+3) (2*z.1.val))^(2*z.1.val)*U⁻¹
  have hC₀ (z : RootInverseFamilyIndex m k F) : 0 ≤ C₀ z :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _)
      (inv_nonneg.mpr hU.le)
  apply finite_spatial_shell_sum_integrable (ι := RootInverseFamilyIndex m k F) Finset.univ a v Ψ δ W hδ hW (fun (z : RootInverseFamilyIndex m k F) => z.1.val)
    (fun (z : RootInverseFamilyIndex m k F) => spatialEndpointFamily μ M s (((H z.1).left z.2).value Q ρ profile N σ J i S U))
    (fun (z : RootInverseFamilyIndex m k F) => spatialEndpointFamily ν P s
      (fun x w => star (((H z.1).right z.2).value Q ρ profile N σ J i S U x w)))
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_measurable μ M s _
      (((H z.1).left z.2).value_measurable Q ρ profile N σ J i S U))
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_measurable ν P s _
      (continuous_star.measurable.comp
        (((H z.1).right z.2).value_measurable Q ρ profile N σ J i S U)))
    (fun (z : RootInverseFamilyIndex m k F) => C₀ z*μ.real univ/M) (fun (z : RootInverseFamilyIndex m k F) => C₀ z*ν.real univ/P)
    (fun (z : RootInverseFamilyIndex m k F) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hM.le)
    (fun (z : RootInverseFamilyIndex m k F) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hP.le)
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_norm_le μ hM s _
      (((H z.1).left z.2).value_norm_le Q ρ profile N σ J i S hF hU))
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_norm_le ν hP s _
      (fun x w => (norm_star _).le.trans
        (((H z.1).right z.2).value_norm_le Q ρ profile N σ J i S hF hU x w)))
    (fun z r =>
      ((((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^z.1.val)⁻¹ /
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2))) : ℝ) : ℂ)*
        ((rootInverseWeight m z.1.val F N σ z.2*(U*A z.1)*U : ℝ) : ℂ))
    (fun z => (|U*A z.1| *|U|)*4^(((m+2:ℕ):ℝ)/2))
  · intro z _
    fun_prop
  · intro z _
    positivity
  · filter_upwards [hregime] with r hr
    intro z _
    have hp : ((2:ℝ)^(v-a))^(((m+2:ℕ):ℝ)/2) =
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) :=
      (Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) _ _).symm
    rw [← hp]
    exact rotated_root_normalized_coefficient_le m z.1.val F N σ U (A z.1) hE hFE
      hr.1 (by positivity) (by positivity) hr.2.1 hr.2.2 z.2
theorem rotated_inverse_family_shell_le {m L : ℕ} {F : Finset PolicyDescriptor}
    {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} (k : ℕ)
    (A : Fin (k+1) → ℝ)
    (H : (j : Fin (k+1)) → RotatedRootSymbols m j.val L F T (A j))
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U E : ℝ} (hU : 0 < U) (hE : 1 ≤ E)
    (hFE : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (s : ℝ) (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hregime : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      0 < r*s ∧ E^2 ≤ r*s ∧ r*s ≤ 4*(2:ℝ)^(v-a)) :
    (2:ℝ)^(((m+3:ℕ):ℝ)*(v-a)) *
      (∫ r, ‖rotatedInverseNormalizedSum k A H Q ρ profile N σ J i S
        U δ W hδ hW s μ ν M P a v r‖^2
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      (Fintype.card (RootInverseFamilyIndex m k F) : ℝ)*
        ∑ z : RootInverseFamilyIndex m k F,
          ((|U*A z.1| *|U|)*4^(((m+2:ℕ):ℝ)/2))^2*
            ((spatialFourierCost (d := m+3) δ W hδ hW z.1.val)^2*
              jetStateEnvelope (m+1) (2*k) L 1 F F Q ρ profile N σ J i S U μ ν M P a v Ψ) := by
  unfold rotatedInverseNormalizedSum
  let C₀ (z : RootInverseFamilyIndex m k F) :=
    (descriptorJetBound (m+3) (2*z.1.val))^(2*z.1.val)*U⁻¹
  have hC₀ (z : RootInverseFamilyIndex m k F) : 0 ≤ C₀ z :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (descriptorJetBound_one_le _ _)) _)
      (inv_nonneg.mpr hU.le)
  apply finite_spatial_shell_le (ι := RootInverseFamilyIndex m k F) Finset.univ a v Ψ δ W hδ hW (fun (z : RootInverseFamilyIndex m k F) => z.1.val)
    (fun (z : RootInverseFamilyIndex m k F) => spatialEndpointFamily μ M s (((H z.1).left z.2).value Q ρ profile N σ J i S U))
    (fun (z : RootInverseFamilyIndex m k F) => spatialEndpointFamily ν P s
      (fun x w => star (((H z.1).right z.2).value Q ρ profile N σ J i S U x w)))
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_measurable μ M s _
      (((H z.1).left z.2).value_measurable Q ρ profile N σ J i S U))
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_measurable ν P s _
      (continuous_star.measurable.comp
        (((H z.1).right z.2).value_measurable Q ρ profile N σ J i S U)))
    (fun (z : RootInverseFamilyIndex m k F) => C₀ z*μ.real univ/M) (fun (z : RootInverseFamilyIndex m k F) => C₀ z*ν.real univ/P)
    (fun (z : RootInverseFamilyIndex m k F) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hM.le)
    (fun (z : RootInverseFamilyIndex m k F) _ => div_nonneg (mul_nonneg (hC₀ z) measureReal_nonneg) hP.le)
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_norm_le μ hM s _
      (((H z.1).left z.2).value_norm_le Q ρ profile N σ J i S hF hU))
    (fun (z : RootInverseFamilyIndex m k F) _ => spatialEndpointFamily_norm_le ν hP s _
      (fun x w => (norm_star _).le.trans
        (((H z.1).right z.2).value_norm_le Q ρ profile N σ J i S hF hU x w)))
    (fun z r =>
      ((((r*s)^(((m+2:ℕ):ℝ)/2)*((r*s)^z.1.val)⁻¹ /
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2))) : ℝ) : ℂ)*
        ((rootInverseWeight m z.1.val F N σ z.2*(U*A z.1)*U : ℝ) : ℂ))
    (fun z => (|U*A z.1| *|U|)*4^(((m+2:ℕ):ℝ)/2))
    (fun _ => jetStateEnvelope (m+1) (2*k) L 1 F F Q ρ profile N σ J i S U μ ν M P a v Ψ)
  · intro z _
    fun_prop
  · intro z _
    positivity
  · filter_upwards [hregime] with r hr
    intro z _
    have hp : ((2:ℝ)^(v-a))^(((m+2:ℕ):ℝ)/2) =
        (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) :=
      (Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) _ _).symm
    rw [← hp]
    exact rotated_root_normalized_coefficient_le m z.1.val F N σ U (A z.1) hE hFE
      hr.1 (by positivity) (by positivity) hr.2.1 hr.2.2 z.2
  · intro z _ ξ
    have hK : 2*z.1.val ≤ 2*k := by have := z.1.isLt; omega
    exact (spatial_endpoint_energy_le_jetStateEnvelope Q ρ profile N σ J i S hF hF hU
      μ ν hM hP s a v Ψ ((H z.1).left z.2) ((H z.1).right z.2) ξ).trans
      (jetStateEnvelope_budget_mono hK le_rfl (by norm_num) le_rfl Q ρ profile N σ J i S
        hF hF hU μ ν hM hP a v Ψ)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RotatedInverseCost
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem exists_rotated_root_shell_cost (m k : ℕ) (A : Fin (k+1) → ℝ)
    (U δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Finset PolicyDescriptor),
      rotatedInverseShellCost m k F A U δ W hδ hW ≤
        C*((1+2*F.card*(m+3):ℕ):ℝ)^(4*k) := by
  let c : Fin (k+1) → ℝ := fun j => MaskJetExpansion.inverseMultiplicity (m+2) j.val
  let b : Fin (k+1) → ℝ := fun j =>
    ((|U*A j| *|U|)*4^(((m+2:ℕ):ℝ)/2))^2*
      (spatialFourierCost (d := m+3) δ W hδ hW j.val)^2
  let C₁ : ℝ := ∑ j, c j
  let C₂ : ℝ := ∑ j, b j
  have hc (j) : 0 ≤ c j := Nat.cast_nonneg _
  have hb (j) : 0 ≤ b j := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg (fun j _ => hc j)
  have hC₂ : 0 ≤ C₂ := Finset.sum_nonneg (fun j _ => hb j)
  refine ⟨C₁^2*C₂,mul_nonneg (sq_nonneg _) hC₂,?_⟩
  intro F
  let I := RootInverseFamilyIndex m k F
  let Q : ℝ := ((1+2*F.card*(m+3):ℕ):ℝ)
  have hQ : 1 ≤ Q := by dsimp [Q]; exact_mod_cast Nat.le_add_right 1 _
  have hcard : (Fintype.card I : ℝ) ≤ C₁*Q^(2*k) := by
    have he : (Fintype.card I : ℝ) = ∑ j : Fin (k+1), c j*Q^(2*j.val) := by
      simp only [I,RootInverseFamilyIndex,Fintype.card_sigma,card_rootInverseIndex,
        Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,c,Q]
    rw [he]
    dsimp only [C₁]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hc j)
    exact pow_le_pow_right₀ hQ (by have := j.isLt; omega)
  have hsum : (∑ z : I, b z.1) ≤ (Fintype.card I:ℝ)*C₂ := by
    calc
      _ ≤ ∑ _z : I, C₂ := Finset.sum_le_sum (fun z _ =>
        Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ z.1))
      _ = _ := by simp
  have hcost : rotatedInverseShellCost m k F A U δ W hδ hW ≤
      (Fintype.card I:ℝ)^2*C₂ := by
    change (Fintype.card I:ℝ)*(∑ z : I, b z.1) ≤ _
    exact (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans_eq (by ring)
  apply hcost.trans
  calc
    _ ≤ (C₁*Q^(2*k))^2*C₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hC₂
    _ = (C₁^2*C₂)*Q^(4*k) := by
      rw [mul_pow,← pow_mul]
      have he : 2*k*2 = 4*k := by omega
      rw [he]
      ring
theorem eventual_rotated_root_shell_cost (m k : ℕ) (A : Fin (k+1) → ℝ)
    (U δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (F : Finset PolicyDescriptor),
      F.card ≤ (N+1)^3 →
      rotatedInverseShellCost m k F A U δ W hδ hW ≤ ((2:ℝ)^N)^ε := by
  obtain ⟨C,hC,hbound⟩ := exists_rotated_root_shell_cost m k A U δ W hδ hW
  let H : ℝ := 1+4*(m+3:ℕ)
  obtain ⟨N₁,hN₁⟩ := PlanarFalconer.fixed_polynomial_subpower (12*k) (half_pos hε)
  obtain ⟨N₂,hN₂⟩ := Regularization.fixed_constant_absorbed (half_pos hε) (C*H^(4*k))
  refine ⟨max N₁ N₂,?_⟩
  intro N hN F hF
  have hx : (1:ℝ) ≤ (N:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hX : (1:ℝ) ≤ ((N:ℝ)+1)^3 := one_le_pow₀ hx
  have hFc : (F.card:ℝ) ≤ ((N:ℝ)+1)^3 := by exact_mod_cast hF
  have hM : (0:ℝ) ≤ (m+3:ℕ) := Nat.cast_nonneg _
  have hQ : ((1+2*F.card*(m+3):ℕ):ℝ) ≤ H*((N:ℝ)+1)^3 := by
    dsimp [H]
    push_cast at hM ⊢
    calc
      _ ≤ 1+2*((N:ℝ)+1)^3*((m:ℝ)+3) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hM (sub_nonneg.mpr hX)]
  have hp : ((1+2*F.card*(m+3):ℕ):ℝ)^(4*k) ≤
      H^(4*k)*((N:ℝ)+1)^(12*k) := by
    calc
      _ ≤ (H*((N:ℝ)+1)^3)^(4*k) := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _
      _ = _ := by rw [mul_pow,← pow_mul]; congr 2; omega
  calc
    _ ≤ C*((1+2*F.card*(m+3):ℕ):ℝ)^(4*k) := hbound F
    _ ≤ (C*H^(4*k))*((N:ℝ)+1)^(12*k) := by
      exact (mul_le_mul_of_nonneg_left hp hC).trans_eq (by ring)
    _ ≤ (C*H^(4*k))*(4*(N:ℝ)+1)^(12*k) := by
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) N]
    _ ≤ ((2:ℝ)^N)^(ε/2)*((2:ℝ)^N)^(ε/2) :=
      mul_le_mul (hN₂ N ((le_max_right _ _).trans hN))
        (hN₁ N ((le_max_left _ _).trans hN)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarErrorBudget
section
namespace OAI
namespace Falconer
theorem eventual_scalar_shell_error_budget (T : ℝ) {C W : ℝ}
    (_hC : 0 ≤ C) (hW : 0 ≤ W) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q ε : ℝ, q ≤ N → 0 ≤ ε →
      ε ≤ C*((2:ℝ)^N)^(-((T+2)/2)) →
      2*(2:ℝ)^q*ε^2*W ≤ ((2:ℝ)^N)^(-T) := by
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed
    (by norm_num : (0:ℝ) < 1) (2*C^2*W)
  refine ⟨N₀,?_⟩
  intro N hN q ε hq hε hbound
  let R : ℝ := (2:ℝ)^N
  have hR : 0 < R := by dsimp [R]; positivity
  have hqR : (2:ℝ)^q ≤ R := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hq
  have hconst : 2*C^2*W ≤ R := by simpa only [Real.rpow_one] using hN₀ N hN
  have he : ε^2 ≤ C^2*R^(-(T+2)) := by
    have hpow := pow_le_pow_left₀ hε hbound 2
    exact hpow.trans_eq (by rw [mul_pow, ← Real.rpow_mul_natCast hR.le]; congr 2; ring)
  calc
    _ ≤ 2*R*(C^2*R^(-(T+2)))*W := by gcongr
    _ = (2*C^2*W)*R*R^(-(T+2)) := by ring
    _ ≤ R*R*R^(-(T+2)) := by gcongr
    _ = R^(-T) := by
      rw [← sq,← Real.rpow_two,← Real.rpow_add hR]
      congr 1
      ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.CellClassifier
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
variable {d : ℕ}
open scoped Classical
public instance cellLabelMeasurableSpace (d : ℕ) : MeasurableSpace (Option (List (Fin d → Bool))) := ⊤
public instance cellLabelMeasurableSingletonClass (d : ℕ) :
    MeasurableSingletonClass (Option (List (Fin d → Bool))) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
public noncomputable def cellLabel (Q : DyadicCube d) (t : ℕ) (x : Space d) :
    Option (List (Fin d → Bool)) :=
  if hx : x ∈ Q.carrier then some (Classical.choose (Q.mem_descendant_at_depth t hx)) else none
public noncomputable def descriptorClassProduct (Q : DyadicCube d) (ρ : Measure (Space d))
    (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i : ℕ)
    (B : Finset PlanarFalconer.PolicyDescriptor)
    (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)) :
    Option (List (Fin d → Bool)) → Space d → ℝ
  | some p => descriptorAmbientProduct Q ρ m N σ J i B S (Q.descendant p).center
  | none => fun _ => if B = ∅ then 1 else 0
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.DescriptorInverseFactors
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.UniformDescriptorFactors
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.NormalizedDescriptorFamily
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem equal_scale_product_derivatives {d K : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (B C : Space d → ℂ) (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C)
    (hb : ∀ k ≤ K, ∀ x, ‖iteratedFDeriv ℝ k B x‖ ≤ D^k)
    (hc : ∀ k ≤ K, ∀ x, ‖iteratedFDeriv ℝ k C x‖ ≤ D^k) :
    ∀ k ≤ K, ∀ x, ‖iteratedFDeriv ℝ k (fun z => B z*C z) x‖ ≤ (2 : ℝ)^K*D^k := by
  classical
  let f : Fin 2 → Space d → ℂ := fun i => if i = 0 then B else C
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ContDiff ℝ ∞ (f i) := by
    intro i _
    fin_cases i
    · simpa [f] using hB
    · simpa [f] using hC
  intro k hk x
  have hfb : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ l ≤ K,
      ‖iteratedFDeriv ℝ l (f i) x‖ ≤ D^l := by
    intro i _ l hl
    fin_cases i
    · simpa [f] using hb l hl x
    · simpa [f] using hc l hl x
  have h := ambient_mask_product_derivatives Finset.univ f hD K x hf hfb k hk
  have hprod : (fun z => ∏ i : Fin 2, f i z) = fun z => B z*C z := by
    funext z
    simp [Fin.prod_univ_two,f]
  rw [hprod] at h
  have htwo : ((Finset.univ : Finset (Fin 2)).card : ℝ) = 2 := by simp
  rw [htwo,mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk) (pow_nonneg hD _))
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.DescriptorPairDerivativeScale
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_descriptor_pair_derivatives (d K P : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (Q : DyadicCube d) (ρ : Measure (Space d)) (f : ℝ → ℝ) (J i L : ℕ)
        (B : Finset PlanarFalconer.PolicyDescriptor)
        (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere d)),
      B.card ≤ (N+1)^P →
      (∀ b ∈ B, PlanarFalconer.descriptorLength b ≤ L) →
      (∀ b ∈ B, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z →
        descriptorMaskRadius N σ b/2 ≤ dist w z) →
      ∀ x y k, k ≤ K → ∀ w : Space d,
        ‖iteratedFDeriv ℝ k (descriptorPairAmplitude Q ρ f N σ J i B S x y) w‖ ≤
          (2:ℝ)^K*(descriptorDerivativeScale N σ L)^k := by
  obtain ⟨N₀,hN₀⟩ := uniform_descriptor_global_scale d K P hσ
  refine ⟨N₀,?_⟩
  intro N hN Q ρ f J i L B S hB hL hsep x y k hk w
  have hs (z : Space d) : ContDiff ℝ ∞ (fun v =>
      (descriptorAmbientProduct Q ρ f N σ J i B S z v : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (descriptorAmbientProduct_contDiff Q ρ f N σ J i B S z)
  have hb (z : Space d) : ∀ l ≤ K, ∀ v,
      ‖iteratedFDeriv ℝ l (fun u => (descriptorAmbientProduct Q ρ f N σ J i B S z u : ℂ)) v‖ ≤
        (descriptorDerivativeScale N σ L)^l := by
    intro l hl v
    exact hN₀ N hN Q ρ f J i L B S hB hL hsep z v l hl
  exact equal_scale_product_derivatives
    (zero_le_one.trans (descriptorDerivativeScale_ge_one N hσ.le L))
    _ _ (hs x) (hs y) (hb x) (hb y) k hk w
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ScalarAngularShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem scalar_angular_shell_normalization (d : ℕ) (a v : ℝ) :
    (2:ℝ)^(-a)*(2:ℝ)^v*((2:ℝ)^((v-a)*((d:ℝ)-1)/2))^2 =
      (2:ℝ)^((d:ℝ)*(v-a)) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
  congr 1
  ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.LocalizedScalarShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
private theorem source_shell_weighted_integrable (v : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x) (hzero : ∀ x ≤ 0, Ψ x = 0)
    (g : ℝ → ℝ) (hg : Integrable g (PlanarFalconer.sourceAngularShellMeasure v Ψ)) :
    Integrable (fun r => Ψ (r/(2:ℝ)^v)*g r) := by
  have hR : 0 < (2:ℝ)^v := by positivity
  have hd : Measurable (fun r : ℝ => ENNReal.ofReal (Ψ (r/(2:ℝ)^v)/(2:ℝ)^v)) := by
    fun_prop
  have hi := (integrable_withDensity_iff_integrable_smul' hd
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hg
  have he (r : ℝ) : (ENNReal.ofReal (Ψ (r/(2:ℝ)^v)/(2:ℝ)^v)).toReal =
      Ψ (r/(2:ℝ)^v)/(2:ℝ)^v := ENNReal.toReal_ofReal (div_nonneg (hpos _) hR.le)
  simp only [he,smul_eq_mul] at hi
  have hm := hi.const_mul ((2:ℝ)^v)
  have hm' : IntegrableOn (fun r => Ψ (r/(2:ℝ)^v)*g r) (Ioi (0:ℝ)) := by
    have heq : (fun r => (2:ℝ)^v*((Ψ (r/(2:ℝ)^v)/(2:ℝ)^v)*g r)) =
        fun r => Ψ (r/(2:ℝ)^v)*g r := by
      funext r
      field_simp [hR.ne']
    rw [heq] at hm
    exact hm
  apply (hm'.integrable_indicator measurableSet_Ioi).congr
  filter_upwards with r
  by_cases hr : r ∈ Ioi (0:ℝ)
  · exact indicator_of_mem hr _
  · rw [indicator_of_notMem hr]
    have hz := hzero (r/(2:ℝ)^v)
      (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hr) hR.le)
    simp only [hz,zero_mul]
theorem localized_dyadic_shell_domination (v : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x) (hzero : ∀ x ≤ 0, Ψ x = 0)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x)
    (F : ℝ → ℂ) (hF : Measurable F)
    (hi : Integrable (fun r => ‖F r‖^2) (PlanarFalconer.sourceAngularShellMeasure v Ψ)) :
    IntegrableOn (fun r => ‖F r‖^2) (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))) ∧
      (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖F r‖^2) ≤
        (2:ℝ)^v*(∫ r, ‖F r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) := by
  have hR : 0 < (2:ℝ)^v := by positivity
  have hwi := source_shell_weighted_integrable v Ψ hΨ hpos hzero
    (fun r => ‖F r‖^2) hi
  let T := Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))
  have hb (r : ℝ) : T.indicator (fun r => ‖F r‖^2) r ≤
      Ψ (r/(2:ℝ)^v)*‖F r‖^2 := by
    by_cases hr : r ∈ T
    · rw [indicator_of_mem hr]
      have he₁ : (2:ℝ)^(v-1) = (2:ℝ)^v/2 := by
        rw [Real.rpow_sub (by norm_num)]; norm_num
      have he₂ : (2:ℝ)^(v+1) = 2*(2:ℝ)^v := by
        rw [Real.rpow_add (by norm_num)]; norm_num; ring
      have hh : r/(2:ℝ)^v ∈ Icc (1/2:ℝ) 2 := by
        constructor
        · apply (le_div_iff₀ hR).mpr
          change (2:ℝ)^(v-1) ≤ r ∧ r ≤ (2:ℝ)^(v+1) at hr
          rw [he₁] at hr
          linarith [hr.1]
        · apply (div_le_iff₀ hR).mpr
          exact hr.2.trans_eq he₂
      exact le_mul_of_one_le_left (sq_nonneg _) (hone _ hh)
    · rw [indicator_of_notMem hr]
      exact mul_nonneg (hpos _) (sq_nonneg _)
  have hfi : Integrable (T.indicator (fun r => ‖F r‖^2)) := by
    apply hwi.mono' ((hF.norm.pow_const 2).indicator measurableSet_Icc).aestronglyMeasurable
    filter_upwards with r
    rw [Real.norm_eq_abs,abs_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) r)]
    exact hb r
  refine ⟨(integrable_indicator_iff measurableSet_Icc).mp hfi,?_⟩
  rw [PlanarFalconer.sourceAngularShellMeasure_integral v hΨ hpos hzero,
    smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hR.ne',one_mul,
    ← integral_indicator measurableSet_Icc]
  exact integral_mono hfi hwi hb
theorem localized_scalar_shell_from_angular_energy (d : ℕ) (a v : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x) (hzero : ∀ x ≤ 0, Ψ x = 0)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x)
    (F : ℝ → ℂ) (hF : Measurable F)
    (hi : Integrable (fun r => ‖F r‖^2) (PlanarFalconer.sourceAngularShellMeasure v Ψ))
    {H : ℝ} (hH : (2:ℝ)^((d:ℝ)*(v-a))*
      (∫ r, ‖F r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤ H) :
    IntegrableOn (fun r => ‖(((2:ℝ)^((v-a)*((d:ℝ)-1)/2) : ℝ) : ℂ)*F r‖^2)
      (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))) ∧
      (2:ℝ)^(-a)*(∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)),
        ‖(((2:ℝ)^((v-a)*((d:ℝ)-1)/2) : ℝ) : ℂ)*F r‖^2) ≤ H := by
  have hdom := localized_dyadic_shell_domination v Ψ hΨ hpos hzero hone F hF hi
  have hp : 0 ≤ (2:ℝ)^((v-a)*((d:ℝ)-1)/2) := by positivity
  have he : (fun r => ‖(((2:ℝ)^((v-a)*((d:ℝ)-1)/2) : ℝ) : ℂ)*F r‖^2) =
      fun r => ((2:ℝ)^((v-a)*((d:ℝ)-1)/2))^2*‖F r‖^2 := by
    funext r
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,mul_pow]
  rw [he]
  refine ⟨hdom.1.const_mul _,?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ (2:ℝ)^(-a)*(((2:ℝ)^((v-a)*((d:ℝ)-1)/2))^2*
        ((2:ℝ)^v*(∫ r, ‖F r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdom.2 (sq_nonneg _)) (by positivity)
    _ = (2:ℝ)^((d:ℝ)*(v-a))*
        (∫ r, ‖F r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) := by
      rw [show (2:ℝ)^(-a)*(((2:ℝ)^((v-a)*((d:ℝ)-1)/2))^2*
          ((2:ℝ)^v*(∫ r, ‖F r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ))) =
          ((2:ℝ)^(-a)*(2:ℝ)^v*((2:ℝ)^((v-a)*((d:ℝ)-1)/2))^2)*
            (∫ r, ‖F r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) by ring,
        scalar_angular_shell_normalization]
    _ ≤ H := hH
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ScalarShellError
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem norm_sq_le_of_norm_sub_le {z w : ℂ} {ε : ℝ}
    (h : ‖z-w‖ ≤ ε) : ‖z‖^2 ≤ 2*‖w‖^2+2*ε^2 := by
  have hzw : ‖z‖ ≤ ‖w‖+ε := by
    calc
      ‖z‖ = ‖(z-w)+w‖ := by congr 1; ring
      _ ≤ ‖z-w‖+‖w‖ := norm_add_le _ _
      _ ≤ ‖w‖+ε := by linarith
  have hs := pow_le_pow_left₀ (norm_nonneg z) hzw 2
  nlinarith [sq_nonneg (‖w‖-ε)]
theorem scalar_shell_error_transfer {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (F G : α → ℂ)
    (hF : Measurable F) (hG : Integrable (fun x => ‖G x‖^2) μ)
    {ε P H : ℝ} (hP : 0 ≤ P)
    (herr : ∀ᵐ x ∂μ, ‖F x-G x‖ ≤ ε)
    (hH : P*(∫ x, ‖G x‖^2 ∂μ) ≤ H) :
    Integrable (fun x => ‖F x‖^2) μ ∧
      P*(∫ x, ‖F x‖^2 ∂μ) ≤ 2*H+2*P*ε^2*μ.real univ := by
  have hb : ∀ᵐ x ∂μ, ‖F x‖^2 ≤ 2*‖G x‖^2+2*ε^2 :=
    herr.mono fun x hx => norm_sq_le_of_norm_sub_le hx
  have hupper : Integrable (fun x => 2*‖G x‖^2+2*ε^2) μ :=
    (hG.const_mul 2).add (integrable_const _)
  have hFi : Integrable (fun x => ‖F x‖^2) μ := by
    apply hupper.mono' (hF.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [hb] with x hx
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine ⟨hFi,?_⟩
  calc
    _ ≤ P*(∫ x, 2*‖G x‖^2+2*ε^2 ∂μ) :=
      mul_le_mul_of_nonneg_left (integral_mono_ae hFi hupper hb) hP
    _ = 2*(P*(∫ x, ‖G x‖^2 ∂μ))+2*P*ε^2*μ.real univ := by
      rw [integral_add (hG.const_mul 2) (integrable_const _),integral_const_mul,
        integral_const]
      simp only [smul_eq_mul]
      ring
    _ ≤ _ := by linarith
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ScalarInverseTransfer
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem scalar_shell_of_stationary_approximation (d : ℕ) (a v : ℝ)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hzero : ∀ x ≤ 0, Ψ x = 0)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (F G : ℝ → ℂ) (hF : Measurable F)
    (hG : Integrable (fun r => ‖G r‖^2) (PlanarFalconer.sourceAngularShellMeasure v Ψ))
    {ε H : ℝ}
    (herr : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ‖F r-(((2:ℝ)^((v-a)*((d:ℝ)-1)/2):ℝ):ℂ)*G r‖ ≤ ε)
    (hH : (2:ℝ)^((d:ℝ)*(v-a)) *
      (∫ r, ‖G r‖^2 ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤ H) :
    IntegrableOn (fun r => ‖F r‖^2) (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))) ∧
      (2:ℝ)^(-a)*(∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖F r‖^2) ≤
        2*H+2*(2:ℝ)^(v-a)*ε^2*
          (PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ := by
  let C : ℝ := (2:ℝ)^((v-a)*((d:ℝ)-1)/2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCc : (C:ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  let F₀ : ℝ → ℂ := fun r => F r/(C:ℂ)
  have hF₀ : Measurable F₀ := hF.div_const _
  have herr₀ : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ‖F₀ r-G r‖ ≤ ε/C := by
    filter_upwards [herr] with r hr
    have he : F₀ r-G r = (F r-(C:ℂ)*G r)/(C:ℂ) := by
      dsimp [F₀]
      field_simp [hCc]
    rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
    exact div_le_div_of_nonneg_right hr hC.le
  obtain ⟨hF₀i,hF₀bound⟩ := scalar_shell_error_transfer
    (PlanarFalconer.sourceAngularShellMeasure v Ψ) F₀ G hF₀ hG
    (show 0 ≤ (2:ℝ)^((d:ℝ)*(v-a)) by positivity) herr₀ hH
  obtain ⟨hFi,hbound⟩ := localized_scalar_shell_from_angular_energy d a v Ψ
    hΨ hpos hzero hone F₀ hF₀ hF₀i hF₀bound
  have hrestore (r : ℝ) : (((2:ℝ)^((v-a)*((d:ℝ)-1)/2):ℝ):ℂ)*F₀ r = F r := by
    change (C:ℂ)*(F r/(C:ℂ)) = F r
    exact mul_div_cancel₀ (F r) hCc
  simp_rw [hrestore] at hFi hbound
  refine ⟨hFi,hbound.trans_eq ?_⟩
  have htwo : (2:ℝ)^(-a)*(2:ℝ)^v = (2:ℝ)^(v-a) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  have hscale : (2:ℝ)^((d:ℝ)*(v-a)) = (2:ℝ)^(v-a)*C^2 := by
    rw [← scalar_angular_shell_normalization d a v,htwo]
  rw [hscale,div_pow]
  field_simp [hC.ne']
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RotatedInverseScalar
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem rotated_inverse_normalized_sum_eq {m L : ℕ} {F : Finset PolicyDescriptor}
    {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} (k : ℕ)
    (A : Fin (k+1) → ℝ)
    (H : (j : Fin (k+1)) → RotatedRootSymbols m j.val L F T (A j))
    (hA : ∀ j, 0 < A j)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U : ℝ} (hU : 0 < U)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W) {s : ℝ} (hs : 0 < s)
    (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W)
    (M P a v r : ℝ) :
    ((M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
      rotatedScaledWeightedInverseSum m k T s r (z.1-z.2)
        (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2) ∂μ.prod ν)) /
      (((2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) : ℝ) : ℂ) =
      rotatedInverseNormalizedSum k A H Q ρ profile N σ J i S
        U δ W hδ hW s μ ν M P a v r := by
  rw [rotated_inverse_jet_integration k A H hA Q ρ profile N σ J i S hF hU δ hδ s μ ν (hsep.mono fun _ hz => hz.1) M P r,Finset.sum_div]
  unfold rotatedInverseNormalizedSum
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  simp only [rotatedScaledInverseTerm]
  rw [(H j).integration (hA j) Q ρ profile N σ J i S hF hU
      δ W hδ hW hs μ ν hsep M P r,
    Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Complex.ofReal_div,Complex.ofReal_mul]
  ring
theorem scalar_shell_of_rotated_inverse {m L : ℕ} {F : Finset PolicyDescriptor}
    {T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)} (k : ℕ)
    (A : Fin (k+1) → ℝ)
    (H : (j : Fin (k+1)) → RotatedRootSymbols m j.val L F T (A j))
    (hA : ∀ j, 0 < A j)
    (Q : DyadicCube (m+3)) (ρ : Measure (Space (m+3))) (profile : ℝ → ℝ)
    (N : ℕ) (σ : ℝ) (J i : ℕ) (S : PolicyDescriptor → Finset (Sphere (m+3)))
    (hF : ∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z)
    {U E : ℝ} (hU : 0 < U) (hE : 1 ≤ E)
    (hFE : ∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E)
    (δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    {s : ℝ} (hs : 0 < s) (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hsep : ∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s ∧ dist z.1 z.2/s ≤ W)
    {M P : ℝ} (hM : 0 < M) (hP : 0 < P) (a v : ℝ) (Ψ : ℝ → ℝ)
    (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hzero : ∀ x ≤ 0, Ψ x = 0) (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x)
    [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)]
    (hregime : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      0 < r*s ∧ E^2 ≤ r*s ∧ r*s ≤ 4*(2:ℝ)^(v-a))
    (Qhat : ℝ → ℂ) (hQhat : Measurable Qhat) {ε : ℝ}
    (herr : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      ‖Qhat r-(M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
        rotatedScaledWeightedInverseSum m k T s r (z.1-z.2)
          (descriptorPairAmplitude Q ρ profile N σ J i F S z.1 z.2) ∂μ.prod ν)‖ ≤ ε) :
    IntegrableOn (fun r => ‖Qhat r‖^2) (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1))) ∧
      (2:ℝ)^(-a)*(∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖Qhat r‖^2) ≤
        2*(rotatedInverseShellCost m k F A U δ W hδ hW *
          jetStateEnvelope (m+1) (2*k) L 1 F F Q ρ profile N σ J i S U μ ν M P a v Ψ) +
        2*(2:ℝ)^(v-a)*ε^2*(PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ := by
  have hi := rotated_inverse_family_shell_integrable k A H Q ρ profile N σ J i S
    hF hU hE hFE δ W hδ hW s μ ν hM hP a v Ψ hregime
  have hb := rotated_inverse_family_shell_le k A H Q ρ profile N σ J i S
    hF hU hE hFE δ W hδ hW s μ ν hM hP a v Ψ hregime
  have hb' : (2:ℝ)^(((m+3:ℕ):ℝ)*(v-a)) *
      (∫ r, ‖rotatedInverseNormalizedSum k A H Q ρ profile N σ J i S
        U δ W hδ hW s μ ν M P a v r‖^2
        ∂PlanarFalconer.sourceAngularShellMeasure v Ψ) ≤
      rotatedInverseShellCost m k F A U δ W hδ hW *
        jetStateEnvelope (m+1) (2*k) L 1 F F Q ρ profile N σ J i S U μ ν M P a v Ψ := by
    apply hb.trans_eq
    unfold rotatedInverseShellCost
    rw [mul_assoc,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    ring
  apply scalar_shell_of_stationary_approximation (m+3) a v Ψ hΨ hpos hzero hone Qhat
    (rotatedInverseNormalizedSum k A H Q ρ profile N σ J i S
      U δ W hδ hW s μ ν M P a v) hQhat hi _ hb'
  filter_upwards [herr] with r hr
  rw [← rotated_inverse_normalized_sum_eq k A H hA Q ρ profile N σ J i S
    hF hU δ W hδ hW hs μ ν hsep M P a v r]
  have he : (v-a)*(((m+3:ℕ):ℝ)-1)/2 = (v-a)*(((m+2:ℕ):ℝ)/2) := by
    push_cast
    ring
  rw [he,mul_div_cancel₀ _ (by exact_mod_cast
    (ne_of_gt (show 0 < (2:ℝ)^((v-a)*(((m+2:ℕ):ℝ)/2)) by positivity)))]
  exact hr
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RotatedInverseRemainder
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
open scoped ContDiff
theorem exists_integrated_rotated_inverse_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {κ E : ℝ} (hκ : 0 < κ) :
    ∃ J : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ (T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3)), ∀ R D s r δ : ℝ, 1 ≤ R → 1 ≤ D → D ≤ R^2 → 0 < s → 0 < δ →
      ∀ (μ ν : Measure (Space (m+3))) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/s) →
      (∀ᵐ z : Space (m+3) × Space (m+3) ∂μ.prod ν,
        ‖T (NormedSpace.normalize (z.1-z.2))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8) →
      (∀ᵐ z ∂μ.prod ν, 1 ≤ r*dist z.1 z.2 ∧ D^2/(r*dist z.1 z.2) ≤ R^(-κ)) →
      ∀ B : Space (m+3) → Space (m+3) → Space (m+3) → ℂ,
      Measurable (fun p : (Space (m+3) × Space (m+3)) × Space (m+3) => B p.1.1 p.1.2 p.2) →
      (∀ x y, ContDiff ℝ ∞ (B x y)) →
      ∀ C : ℝ, 0 ≤ C → (∀ x y w, ‖B x y w‖ ≤ C) →
      (∀ x y k, k ≤ 2*(J+1)+(m+2)+1 → ∀ w : Sphere (m+3),
        ‖iteratedFDeriv ℝ k (B x y) w‖ ≤ C*D^k) →
      Integrable (fun z : Space (m+3) × Space (m+3) =>
        rotatedScaledWeightedInverseSum m J T s r (z.1-z.2) (B z.1 z.2)) (μ.prod ν) →
      ∀ M P : ℝ,
      ‖(M⁻¹*P⁻¹) • (∫ z : Space (m+3) × Space (m+3),
          rotatedScaledWeightedInverseSum m J T s r (z.1-z.2) (B z.1 z.2) ∂μ.prod ν) -
        (M⁻¹*P⁻¹) • (∫ z, scaledDistanceKernel m s r B z ∂μ.prod ν)‖ ≤
      |M⁻¹*P⁻¹| *((δ^(-(((m+2 : ℕ) : ℝ)/2))*A*C*R^(-E))*(μ.prod ν).real univ) := by
  obtain ⟨J,A,hA,hi⟩ := exists_rotated_scaled_weighted_inverse_order hgnomonic hquadratic m (E := E) hκ
  refine ⟨J,A,hA,?_⟩
  intro T R D s r δ hR hD hDR hs hδ μ ν _ _ hsep hnear hfreq B hBm hBs C hC hbound hderiv hInt M P
  have ht := scaledDistanceKernel_integrable m s r δ hδ μ ν hsep B hBm hbound
  have he : ∀ᵐ z ∂μ.prod ν,
      ‖rotatedScaledWeightedInverseSum m J T s r (z.1-z.2) (B z.1 z.2) -
        scaledDistanceKernel m s r B z‖ ≤ δ^(-(((m+2 : ℕ) : ℝ)/2))*A*C*R^(-E) := by
    filter_upwards [hsep,hnear,hfreq] with z hz hn hf
    have hdist : 0 < dist z.1 z.2 := (div_pos_iff_of_pos_right hs).mp (hδ.trans_le hz)
    have hzne : z.1-z.2 ≠ 0 := by
      intro h
      exact (ne_of_gt hdist) (by rw [sub_eq_zero.mp h,dist_self])
    have hnorm : ‖z.1-z.2‖ = dist z.1 z.2 := rfl
    have hh := hi R D hR hD hDR T (z.1-z.2) hzne hn (B z.1 z.2) (hBs _ _)
      C hC (hderiv _ _) s r hs (by simpa only [hnorm] using hf.1)
      (by simpa only [hnorm] using hf.2)
    simp only [hnorm] at hh
    change ‖rotatedScaledWeightedInverseSum m J T s r (z.1-z.2) (B z.1 z.2) -
      scaledDistanceKernel m s r B z‖ ≤ _ at hh
    apply hh.trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hδ hz (neg_nonpos.mpr (by positivity))) hA) hC)
      (Real.rpow_nonneg (zero_le_one.trans hR) _)
  rw [← smul_sub,← integral_sub hInt ht,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const he) (abs_nonneg _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RotatedMaskedRemainder
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ContDiff
theorem exists_rotated_masked_fourier_inverse_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (n : ℕ) {κ Z : ℝ} (hκ : 0 < κ) :
    ∃ K : ℕ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ (T : Space (n+3) ≃ₗᵢ[ℝ] Space (n+3)), ∀ R D r δ : ℝ, 1 ≤ R → 1 ≤ D → D ≤ R^2 → 0 < δ →
      ∀ (w₀ : Sphere (n+3)) (Q : DyadicCube (n+3)) (ρ : Measure (Space (n+3)))
        [IsFiniteMeasure ρ] (m : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
        (B : Finset PlanarFalconer.PolicyDescriptor)
        (S : PlanarFalconer.PolicyDescriptor → Finset (Sphere (n+3)))
        (X Y : DyadicCube (n+3)),
      (∀ b ∈ B, ∀ w : Sphere (n+3), ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2) →
      (∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
        δ ≤ dist z.1 z.2*(2:ℝ)^a) →
      (∀ᵐ z : Space (n+3) × Space (n+3) ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
        ‖T (NormedSpace.normalize (z.1-z.2))-(gnomonicChart (0 : Space (n+2)) : Space (n+3))‖ ≤ 1/8) →
      (∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
        1 ≤ r*dist z.1 z.2 ∧ D^2/(r*dist z.1 z.2) ≤ R^(-κ)) →
      ∀ C : ℝ, 1 ≤ C →
      (∀ x y k, k ≤ 2*(K+1)+(n+2)+1 → ∀ w : Sphere (n+3),
        ‖iteratedFDeriv ℝ k (descriptorPairAmplitude Q ρ (fun u => m (u/N)) N σ J i B S x y) w‖ ≤ C*D^k) →
      Integrable (fun z : Space (n+3) × Space (n+3) =>
        rotatedScaledWeightedInverseSum n K T ((2:ℝ)^a)⁻¹ r (z.1-z.2)
          (descriptorPairAmplitude Q ρ (fun u => m (u/N)) N σ J i B S z.1 z.2))
        ((ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)) →
      ‖((profileModelMass m N a)⁻¹*(profileModelMass m N a)⁻¹) •
          (∫ z : Space (n+3) × Space (n+3),
            rotatedScaledWeightedInverseSum n K T ((2:ℝ)^a)⁻¹ r (z.1-z.2)
              (descriptorPairAmplitude Q ρ (fun u => m (u/N)) N σ J i B S z.1 z.2)
            ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)) -
        charFun (maskedCellDistance w₀ Q ρ m N σ J i a B S X Y) r‖ ≤
      |(profileModelMass m N a)⁻¹*(profileModelMass m N a)⁻¹| *
        ((δ^(-(((n+2:ℕ):ℝ)/2))*A*C*R^(-Z))*
          ((ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)).real univ) := by
  obtain ⟨K,A,hA,hbound⟩ := exists_integrated_rotated_inverse_order hgnomonic hquadratic n (E := Z) hκ
  refine ⟨K,A,hA,?_⟩
  intro T R D r δ hR hD hDR hδ w₀ Q ρ _ m N σ J i a B S X Y hcover hsep hnear hfreq C hC hderiv hInt
  have hs : 0 < ((2:ℝ)^a)⁻¹ := by positivity
  have hsep' : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
      δ ≤ dist z.1 z.2/((2:ℝ)^a)⁻¹ := by
    simpa only [div_inv_eq_mul] using hsep
  have hne : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier), z.1-z.2 ≠ 0 := by
    filter_upwards [hsep] with z hz
    have hd : 0 < dist z.1 z.2 :=
      (mul_pos_iff_of_pos_right (show 0 < (2:ℝ)^a by positivity)).mp (hδ.trans_le hz)
    exact sub_ne_zero.mpr (dist_pos.mp hd)
  rw [maskedCellDistance_fourier_scaled_kernel n w₀ Q ρ m N σ J i a B S hcover X Y hne]
  exact hbound T R D ((2:ℝ)^a)⁻¹ r δ hR hD hDR hs hδ
    (ρ.restrict X.carrier) (ρ.restrict Y.carrier) hsep' hnear hfreq
    (descriptorPairAmplitude Q ρ (fun u => m (u/N)) N σ J i B S)
    (descriptorPairAmplitude_measurable Q ρ (fun u => m (u/N)) N σ J i B S)
    (descriptorPairAmplitude_contDiff Q ρ (fun u => m (u/N)) N σ J i B S)
    C (zero_le_one.trans hC)
    (fun x y w => (descriptorPairAmplitude_norm_le Q ρ (fun u => m (u/N)) N σ J i B S x y w).trans hC)
    hderiv hInt (profileModelMass m N a) (profileModelMass m N a)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.RotatedMaskedJetShell
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem exists_rotated_masked_jet_shell_order
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (n : ℕ) {κ Z : ℝ} (hκ : 0 < κ) :
    ∃ k : ℕ, ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ L : ℕ,
      ∃ A : Fin (k+1) → ℝ, (∀ j, 1 ≤ A j) ∧
      ∀ R E δ W C : ℝ, 1 ≤ R → 1 ≤ E → E ≤ R^2 → ∀ (hδ : 0 < δ) (hW : 0 < W), 1 ≤ C →
      ∀ (T : Space (n+3) ≃ₗᵢ[ℝ] Space (n+3)) (w₀ : Sphere (n+3)) (Q : DyadicCube (n+3)) (ρ : Measure (Space (n+3)))
        [IsFiniteMeasure ρ] (profile : ℝ → ℝ) (N : ℕ) (σ : ℝ) (J i a : ℕ)
        (F : Finset PolicyDescriptor) (S : PolicyDescriptor → Finset (Sphere (n+3)))
        (X Y : DyadicCube (n+3)),
      (∀ b ∈ F, ∀ w : Sphere (n+3), ∃ c ∈ S b, dist w c ≤ descriptorMaskRadius N σ b/2) →
      (∀ b ∈ F, ∀ w ∈ S b, ∀ z ∈ S b, w ≠ z → descriptorMaskRadius N σ b/2 ≤ dist w z) →
      (∀ b ∈ F, (descriptorMaskRadius N σ b)⁻¹ ≤ E) →
      (∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
        δ ≤ dist z.1 z.2*(2:ℝ)^a ∧ dist z.1 z.2*(2:ℝ)^a ≤ W) →
      (∀ᵐ z : Space (n+3) × Space (n+3) ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
        ‖T (NormedSpace.normalize (z.1-z.2))-(gnomonicChart (0 : Space (n+2)) : Space (n+3))‖ ≤ 1/8) →
      (∀ x y l, l ≤ 2*(k+1)+(n+2)+1 → ∀ w : Sphere (n+3),
        ‖iteratedFDeriv ℝ l (descriptorPairAmplitude Q ρ (fun u => profile (u/N)) N σ J i F S x y) w‖ ≤ C*E^l) →
      ∀ U : ℝ, 0 < U → ∀ (v : ℝ) (Ψ : ℝ → ℝ),
      Measurable Ψ → (∀ x, 0 ≤ Ψ x) → (∀ x ≤ 0, Ψ x = 0) →
      (∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) →
      ∀ [IsFiniteMeasure (PlanarFalconer.sourceAngularShellMeasure v Ψ)],
      (∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
        0 < r*((2:ℝ)^a)⁻¹ ∧ E^2 ≤ r*((2:ℝ)^a)⁻¹ ∧
          r*((2:ℝ)^a)⁻¹ ≤ 4*(2:ℝ)^(v-a)) →
      (∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
        ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
          1 ≤ r*dist z.1 z.2 ∧ E^2/(r*dist z.1 z.2) ≤ R^(-κ)) →
      (2:ℝ)^(-(a:ℝ)) *
          (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)),
            ‖charFun (maskedCellDistance w₀ Q ρ profile N σ J i a F S X Y) r‖^2) ≤
        2*(rotatedInverseShellCost n k F A U δ W hδ hW *
          jetStateEnvelope (n+1) (2*k) L 1 F F Q ρ (fun u => profile (u/N)) N σ J i S U
            (ρ.restrict X.carrier) (ρ.restrict Y.carrier)
            (profileModelMass profile N a) (profileModelMass profile N a) a v Ψ) +
        2*(2:ℝ)^(v-a)*
          (|(profileModelMass profile N a)⁻¹*(profileModelMass profile N a)⁻¹| *
            ((δ^(-(((n+2:ℕ):ℝ)/2))*A₀*C*R^(-Z))*
              ((ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)).real univ))^2*
          (PlanarFalconer.sourceAngularShellMeasure v Ψ).real univ := by
  obtain ⟨k,A₀,hA₀,hrem⟩ := exists_rotated_masked_fourier_inverse_order hgnomonic hquadratic n (Z := Z) hκ
  refine ⟨k,A₀,hA₀,?_⟩
  intro L
  choose A hA hfamily using fun j : Fin (k+1) => exists_rotatedRootSymbols n j.val L
  refine ⟨A,hA,?_⟩
  intro R E δ W C hR hE hER hδ hW hC T w₀ Q ρ _ profile N σ J i a F S X Y
    hcover hseparated hradius hsep hnear hderiv U hU v Ψ hΨ hpos hzero hone _ hregime hfreq
  let family (j : Fin (k+1)) : RotatedRootSymbols n j.val L F T (A j) :=
    Classical.choice (hfamily j F T)
  have hM : 0 < profileModelMass profile N a := by unfold profileModelMass; positivity
  have hsep' : ∀ᵐ z ∂(ρ.restrict X.carrier).prod (ρ.restrict Y.carrier),
      δ ≤ dist z.1 z.2/((2:ℝ)^a)⁻¹ ∧ dist z.1 z.2/((2:ℝ)^a)⁻¹ ≤ W := by
    simpa only [div_inv_eq_mul] using hsep
  have hInt (r : ℝ) : Integrable (fun z : Space (n+3) × Space (n+3) =>
      rotatedScaledWeightedInverseSum n k T ((2:ℝ)^a)⁻¹ r (z.1-z.2)
        (descriptorPairAmplitude Q ρ (fun u => profile (u/N)) N σ J i F S z.1 z.2))
      ((ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)) := by
    exact rotated_inverse_jet_integrable k A family (fun j => zero_lt_one.trans_le (hA j))
      Q ρ (fun u => profile (u/N)) N σ J i S hseparated hU δ hδ
      ((2:ℝ)^a)⁻¹ (ρ.restrict X.carrier) (ρ.restrict Y.carrier) (hsep'.mono fun _ hz => hz.1) r
  let := maskedCellDistance_finite w₀ Q ρ profile N σ J i a F S hcover (by omega)
    hδ X Y (hsep.mono fun _ hz => hz.1)
  have hscalar := scalar_shell_of_rotated_inverse k A family
    (fun j => zero_lt_one.trans_le (hA j))
    Q ρ (fun u => profile (u/N)) N σ J i S hseparated hU hE
    hradius δ W hδ hW (by positivity) (ρ.restrict X.carrier) (ρ.restrict Y.carrier)
    hsep' hM hM a v Ψ hΨ hpos hzero hone hregime
    (charFun (maskedCellDistance w₀ Q ρ profile N σ J i a F S X Y)) measurable_charFun
    (ε := |(profileModelMass profile N a)⁻¹*(profileModelMass profile N a)⁻¹| *
      (δ^(-(((n+2:ℕ):ℝ)/2))*A₀*C*R^(-Z)*
        ((ρ.restrict X.carrier).prod (ρ.restrict Y.carrier)).real univ))
  have hb := hscalar (by
    filter_upwards [hfreq] with r hr
    rw [norm_sub_rev]
    exact hrem T R E r δ hR hE hER hδ w₀ Q ρ profile N σ J i a F S X Y hcover
      (hsep.mono fun _ hz => hz.1) hnear hr C hC hderiv (hInt r))
  exact hb.2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.CellNorthFrame
section
namespace OAI
namespace Falconer
open Set MeasureTheory NormedSpace
theorem separated_cells_north_frame (m : ℕ) (P Q : DyadicCube (m+3))
    (hP : 0 < P.side) (hQ : Q.side = P.side)
    (hsep : 125*(((m+3:ℕ):ℝ)+1)*P.side ≤ ‖P.center-Q.center‖) :
    ∃ T : Space (m+3) ≃ₗᵢ[ℝ] Space (m+3),
      ∀ x ∈ P.carrier, ∀ y ∈ Q.carrier,
        ‖T (normalize (x-y))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 := by
  have hs : 0 < 125*(((m+3:ℕ):ℝ)+1)*P.side := by positivity
  have hc : P.center-Q.center ≠ 0 := norm_pos_iff.mp (hs.trans_le hsep)
  let u : Sphere (m+3) := ⟨normalize (P.center-Q.center),by
    rw [Metric.mem_sphere,dist_zero_right,norm_normalize hc]⟩
  refine ⟨northRotation u,?_⟩
  intro x hx y hy
  have hpoints := P.separated_pairs_lower Q hP hQ hsep hx hy
  have hxy : x-y ≠ 0 := norm_pos_iff.mp
    ((show 0 < 100*(((m+3:ℕ):ℝ)+1)*P.side by positivity).trans_le hpoints)
  have hx' := P.dist_le hP.le (P.center_mem hP) hx
  have hy' := Q.dist_le (by rw [hQ]; exact hP.le) hy
    (Q.center_mem (by rw [hQ]; exact hP))
  rw [hQ] at hy'
  have hd : dist (P.center-Q.center) (x-y) ≤ 2*Real.sqrt (m+3:ℕ)*P.side := by
    rw [dist_eq_norm,show (P.center-Q.center)-(x-y) = (P.center-x)+(y-Q.center) by abel]
    exact (norm_add_le _ _).trans (by rw [← dist_eq_norm,← dist_eq_norm]; linarith)
  have hn := normalize_distance_scaled hsep hxy
  have hsmall : dist (normalize (x-y)) (normalize (P.center-Q.center)) ≤ 1/8 := by
    rw [dist_comm] at hn
    have hdim := mul_le_mul_of_nonneg_right (sqrt_dimension_le (m+3)) hP.le
    nlinarith
  rw [← linearIsometryEquiv_normalize_sub,northRotation_cap_norm]
  exact hsmall
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ProfilePairMass
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem regularized_pair_model_mass {d : ℕ} (Q : DyadicCube d) (ρ : Measure (Space d))
    {profile : ℝ → ℝ} {N : ℕ} {s lam : ℝ}
    (hreg : Regularization.RegularizedProfileData Q ρ N s lam profile)
    {a : ℕ} (ha : a ≤ N) (X Y : List (Fin d → Bool))
    (hX : X.length = a) (hY : Y.length = a) :
    |(profileModelMass profile N a)⁻¹*(profileModelMass profile N a)⁻¹| *
      ((ρ.restrict (Q.descendant X).carrier).prod
        (ρ.restrict (Q.descendant Y).carrier)).real univ ≤
      ((2:ℝ)^N)^(2*((d:ℝ)+1)*lam) := by
  let := hreg.probability
  have hR : 0 < (2:ℝ)^N := by positivity
  have hM : 0 < profileModelMass profile N a := by unfold profileModelMass; positivity
  have hm (Z : List (Fin d → Bool)) (hZ : Z.length = a) :
      (ρ.restrict (Q.descendant Z).carrier).real univ/profileModelMass profile N a ≤
        ((2:ℝ)^N)^(((d:ℝ)+1)*lam) := by
    rw [measureReal_def,Measure.restrict_apply_univ]
    apply (div_le_iff₀ hM).mpr
    exact (hreg.cell_mass_upper ha Z hZ).trans_eq
      (by rw [profileModelMass,← Real.rpow_add hR]; rfl)
  have hp : ((ρ.restrict (Q.descendant X).carrier).prod
      (ρ.restrict (Q.descendant Y).carrier)).real univ =
      (ρ.restrict (Q.descendant X).carrier).real univ *
        (ρ.restrict (Q.descendant Y).carrier).real univ := by
    simp only [measureReal_def,← univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul]
  rw [hp,abs_of_pos (mul_pos (inv_pos.mpr hM) (inv_pos.mpr hM))]
  calc
    _ = ((ρ.restrict (Q.descendant X).carrier).real univ/profileModelMass profile N a)*
        ((ρ.restrict (Q.descendant Y).carrier).real univ/profileModelMass profile N a) := by ring
    _ ≤ ((2:ℝ)^N)^(((d:ℝ)+1)*lam)*((2:ℝ)^N)^(((d:ℝ)+1)*lam) :=
      mul_le_mul (hm X hX) (hm Y hY) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.DescriptorShellRegime
section
namespace OAI
namespace Falconer
open Set MeasureTheory
theorem source_shell_frequency_bounds (v : ℝ) (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) :
    ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      (2:ℝ)^v/4 < r ∧ r < 4*(2:ℝ)^v := by
  have hn : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
      Ψ (r/(2:ℝ)^v) ≠ 0 := by
    unfold PlanarFalconer.sourceAngularShellMeasure
    apply (ae_withDensity_iff (by fun_prop)).mpr
    filter_upwards with r hr
    intro hz
    apply hr
    simp only [hz,zero_div,ENNReal.ofReal_zero]
  filter_upwards [hn] with r hr
  have h := hsupp _ hr
  constructor
  · have hl := (lt_div_iff₀ (show 0 < (2:ℝ)^v by positivity)).mp h.1
    linarith
  · exact (div_lt_iff₀ (show 0 < (2:ℝ)^v by positivity)).mp h.2
theorem eventual_descriptor_source_shell_regime {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (L : ℕ) (a v : ℝ), L ≤ N →
      20*σ*(N:ℝ) ≤ v-a → (L:ℝ) ≤ (v-a)/2+σ*(N:ℝ) →
      ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
        1 ≤ descriptorDerivativeScale N σ L ∧
        descriptorDerivativeScale N σ L ≤ ((2:ℝ)^N)^2 ∧
        1 ≤ r*(2:ℝ)^(-a) ∧
        (descriptorDerivativeScale N σ L)^2 ≤ r*(2:ℝ)^(-a) ∧
        r*(2:ℝ)^(-a) ≤ 4*(2:ℝ)^(v-a) ∧
        (descriptorDerivativeScale N σ L)^2/(r*(2:ℝ)^(-a)) ≤ ((2:ℝ)^N)^(-17*σ) := by
  obtain ⟨N₀,hN₀⟩ := eventual_descriptor_inverse_frequency hσ hσ1
  refine ⟨N₀,?_⟩
  intro N hN L a v hLN hq hL
  filter_upwards [source_shell_frequency_bounds v Ψ hΨ hsupp] with r hr
  obtain ⟨hD,hDu,hΛ,hR⟩ := hN₀ N hN L (v-a) (r*(2:ℝ)^(-a)) hLN hq hL
    (dyadic_shell_frequency_lower hr.1.le)
  have hΛpos : 0 < r*(2:ℝ)^(-a) := zero_lt_one.trans_le hΛ
  have hsmall : ((2:ℝ)^N)^(-17*σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by linarith)
  refine ⟨hD,hDu,hΛ,(div_le_one hΛpos).mp (hR.trans hsmall),?_,hR⟩
  calc
    _ ≤ (4*(2:ℝ)^v)*(2:ℝ)^(-a) :=
      mul_le_mul_of_nonneg_right hr.2.le (by positivity)
    _ = 4*(2:ℝ)^(v-a) := by
      rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 2
theorem eventually_separated_inverse_frequency {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ D r s t : ℝ, 1 ≤ D → 0 < s → δ ≤ t/s →
      0 < r*s → D^2/(r*s) ≤ ((2:ℝ)^N)^(-17*σ) →
      1 ≤ r*t ∧ D^2/(r*t) ≤ ((2:ℝ)^N)^(-16*σ) := by
  obtain ⟨N₀,hN₀⟩ := Regularization.fixed_constant_absorbed hσ δ⁻¹
  refine ⟨N₀,?_⟩
  intro N hN D r s t hD hs ht hΛ hratio
  have hr : 0 < r := (mul_pos_iff_of_pos_right hs).mp hΛ
  have hst : δ*s ≤ t := (le_div_iff₀ hs).mp ht
  have hδΛ : 0 < (r*s)*δ := mul_pos hΛ hδ
  have hlower : (r*s)*δ ≤ r*t := by nlinarith [mul_le_mul_of_nonneg_left hst hr.le]
  have hrt : 0 < r*t := hδΛ.trans_le hlower
  have hbound : D^2/(r*t) ≤ ((2:ℝ)^N)^(-16*σ) := by
    calc
      _ ≤ D^2/((r*s)*δ) := div_le_div_of_nonneg_left (sq_nonneg _) hδΛ hlower
      _ = δ⁻¹*(D^2/(r*s)) := by ring
      _ ≤ δ⁻¹*((2:ℝ)^N)^(-17*σ) :=
        mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hδ.le)
      _ ≤ ((2:ℝ)^N)^σ*((2:ℝ)^N)^(-17*σ) :=
        mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
      _ = ((2:ℝ)^N)^(-16*σ) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1
        ring
  have hsmall : ((2:ℝ)^N)^(-16*σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by linarith)
  exact ⟨(one_le_pow₀ hD).trans ((div_le_one hrt).mp (hbound.trans hsmall)),hbound⟩
theorem eventual_descriptor_pair_shell_regime {d : ℕ} {σ δ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hδ : 0 < δ)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (L : ℕ) (a v : ℝ), L ≤ N →
      20*σ*(N:ℝ) ≤ v-a → (L:ℝ) ≤ (v-a)/2+σ*(N:ℝ) →
      ∀ (μ ν : Measure (Space d)),
      (∀ᵐ z ∂μ.prod ν, δ ≤ dist z.1 z.2/(2:ℝ)^(-a)) →
      ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure v Ψ,
        1 ≤ descriptorDerivativeScale N σ L ∧
        descriptorDerivativeScale N σ L ≤ ((2:ℝ)^N)^2 ∧
        (0 < r*(2:ℝ)^(-a) ∧
          (descriptorDerivativeScale N σ L)^2 ≤ r*(2:ℝ)^(-a) ∧
          r*(2:ℝ)^(-a) ≤ 4*(2:ℝ)^(v-a)) ∧
        ∀ᵐ z ∂μ.prod ν, 1 ≤ r*dist z.1 z.2 ∧
          (descriptorDerivativeScale N σ L)^2/(r*dist z.1 z.2) ≤ ((2:ℝ)^N)^(-16*σ) := by
  obtain ⟨N₁,hN₁⟩ := eventual_descriptor_source_shell_regime hσ hσ1 Ψ hΨ hsupp
  obtain ⟨N₂,hN₂⟩ := eventually_separated_inverse_frequency hσ hδ
  refine ⟨max N₁ N₂,?_⟩
  intro N hN L a v hLN hq hL μ ν hsep
  filter_upwards [hN₁ N ((le_max_left _ _).trans hN) L a v hLN hq hL] with r hr
  obtain ⟨hD,hDu,hΛ,hDΛ,hΛu,hratio⟩ := hr
  have hΛpos : 0 < r*(2:ℝ)^(-a) := zero_lt_one.trans_le hΛ
  refine ⟨hD,hDu,⟨hΛpos,hDΛ,hΛu⟩,?_⟩
  filter_upwards [hsep] with z hz
  exact hN₂ N ((le_max_right _ _).trans hN) _ r ((2:ℝ)^(-a)) (dist z.1 z.2)
    hD (by positivity) hz hΛpos hratio
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PolicyScalarConversion
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open PlanarFalconer (PolicyDescriptor)
theorem exists_policy_scalar_conversion
    (hgnomonic : PublishedGnomonicSurface) (hquadratic : PublishedQuadraticStationary)
    (m : ℕ) {σ ε : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hε : 0 < ε)
    (lam T δ W : ℝ) (hδ : 0 < δ) (hW : 0 < W)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) (hpos : ∀ r, 0 ≤ Ψ r)
    (hzero : ∀ r ≤ 0, Ψ r = 0) (hone : ∀ r ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ r)
    {V : ℝ} (hV : 0 ≤ V) (hΨV : ∀ r, Ψ r ≤ V)
    (hsupp : ∀ r, Ψ r ≠ 0 → r ∈ Ioo (1/4:ℝ) 4) (minJet : ℕ := 0) :
    ∃ K : ℕ, minJet ≤ K ∧ ∀ L : ℕ, ∀ Z : ℝ, 0 < Z → ∃ N₀ : ℕ,
      ∀ P : PolicyJetData m, P.σ = σ → P.lam = lam → P.Z = Z → N₀ ≤ P.N →
      (∀ b ∈ P.list, ∀ w : Sphere (m+3), ∃ c ∈ P.masks b,
        dist w c ≤ descriptorMaskRadius P.N P.σ b/2) →
      (∀ᵐ z ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
        (P.ρ.restrict (P.Q.descendant P.Y).carrier),
        δ ≤ dist z.1 z.2*(2:ℝ)^P.a ∧ dist z.1 z.2*(2:ℝ)^P.a ≤ W) →
      125*(((m+3:ℕ):ℝ)+1)*(P.Q.descendant P.X).side ≤
        ‖(P.Q.descendant P.X).center-(P.Q.descendant P.Y).center‖ →
      20*P.σ*(P.N:ℝ) ≤ (P.t:ℝ)-P.a →
      (P.longest:ℝ) ≤ ((P.t:ℝ)-P.a)/2+P.σ*P.N →
      ∀ w₀ : Sphere (m+3),
      (2:ℝ)^(-(P.a:ℝ))*
        (∫ r in Icc ((2:ℝ)^((P.t:ℝ)-1)) ((2:ℝ)^((P.t:ℝ)+1)),
          ‖charFun (maskedCellDistance w₀ P.Q P.ρ P.profile P.N P.σ P.J P.i P.a P.list
            P.masks (P.Q.descendant P.X) (P.Q.descendant P.Y)) r‖^2) ≤
      ((2:ℝ)^P.N)^ε*P.envelope K L Ψ+((2:ℝ)^P.N)^(-T) := by
  let β : ℝ := 2*((m+3:ℕ)+1)*lam
  let accuracy : ℝ := β+(T+2)/2
  obtain ⟨k,A₀,hA₀,horder⟩ := exists_rotated_masked_jet_shell_order hgnomonic hquadratic m
    (κ := 16*σ) (Z := accuracy) (by positivity)
  let order := 2*(k+1)+(m+2)+1
  let C : ℝ := (2:ℝ)^order
  let Cerr : ℝ := δ^(-(((m+2:ℕ):ℝ)/2))*A₀*C
  have hCerr : 0 ≤ Cerr := by dsimp [Cerr,C]; positivity
  obtain ⟨Nder,hder⟩ := uniform_descriptor_pair_derivatives (m+3) order 3 hσ
  obtain ⟨Nfreq,hfreq⟩ := eventual_descriptor_pair_shell_regime (d := m+3) hσ hσ1 hδ Ψ hΨ hsupp
  obtain ⟨Nrad,hrad⟩ := Regularization.fixed_constant_absorbed hσ 8
  obtain ⟨Ntwo,htwo⟩ := Regularization.fixed_constant_absorbed (half_pos hε) 2
  obtain ⟨Nerr,herr⟩ := eventual_scalar_shell_error_budget T hCerr
    (show 0 ≤ 4*V from mul_nonneg (by norm_num) hV)
  refine ⟨max (2*k) minJet,le_max_right _ _,?_⟩
  intro L Z hZ
  obtain ⟨A,hA,hshell⟩ := horder L
  obtain ⟨Ncost,hcost⟩ := eventual_rotated_root_shell_cost m k A Z δ W hδ hW (half_pos hε)
  refine ⟨max (max Nder Nfreq) (max (max Nrad Ntwo) (max Nerr Ncost)),?_⟩
  intro P hσP hlam hZP hN hcover hsep hcenter hgap hlength w₀
  let := P.regular.probability
  obtain ⟨e,he⟩ := separated_cells_north_frame m (P.Q.descendant P.X) (P.Q.descendant P.Y)
    (P.Q.descendant_side_pos (by rw [P.unit]; norm_num) P.X)
    (by rw [P.Q.descendant_side,P.Q.descendant_side,P.X_length,P.Y_length]) hcenter
  have hnear : ∀ᵐ z : Space (m+3) × Space (m+3)
      ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod (P.ρ.restrict (P.Q.descendant P.Y).carrier),
      ‖e (NormedSpace.normalize (z.1-z.2))-(gnomonicChart (0 : Space (m+2)) : Space (m+3))‖ ≤ 1/8 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (P.Q.descendant P.X).measurable),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (P.Q.descendant P.Y).measurable)] with z hx hy
    exact he z.1 hx z.2 hy
  have hNd : Nder ≤ P.N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNf : Nfreq ≤ P.N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNr : Nrad ≤ P.N := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hNt : Ntwo ≤ P.N := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hNe : Nerr ≤ P.N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNc : Ncost ≤ P.N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have htN : P.t ≤ P.N := P.base_right.trans P.base_N
  have haN : P.a ≤ P.N := by
    have hp : 0 ≤ 20*P.σ*(P.N:ℝ) := by rw [hσP]; positivity
    have hat : (P.a:ℝ) ≤ P.t := by linarith
    exact (Nat.cast_le.mp hat).trans htN
  have hsp : ∀ r, 4 < r → Ψ r = 0 := by
    intro r hr
    by_contra hn
    exact (not_lt_of_ge hr.le) (hsupp r hn).2
  let := PlanarFalconer.sourceAngularShellMeasure_finite (P.t:ℝ) Ψ hV hΨV hsp
  let E := descriptorDerivativeScale P.N P.σ P.longest
  have hE : 1 ≤ E := descriptorDerivativeScale_ge_one P.N (by simpa [hσP] using hσ.le) _
  have hEupper : E ≤ ((2:ℝ)^P.N)^2 := descriptorDerivativeScale_le_square P.N P.longest
    (by simpa [hσP] using hσ.le) (by simpa [hσP] using hσ1) P.longest_le_N
  have hradius : ∀ b ∈ P.list, (descriptorMaskRadius P.N P.σ b)⁻¹ ≤ E := by
    intro b hb
    apply (descriptorMaskRadius_inv_le P.N P.σ b (Finset.le_sup hb)).trans
    change 8*max 1 _ ≤ ((2:ℝ)^P.N)^P.σ*max 1 _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [hσP] using hrad P.N hNr
  have hsep' : ∀ᵐ z ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
      (P.ρ.restrict (P.Q.descendant P.Y).carrier), δ ≤ dist z.1 z.2/(2:ℝ)^(-(P.a:ℝ)) := by
    simpa only [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,div_inv_eq_mul]
      using hsep.mono (fun _ hz => hz.1)
  have hfreqP := hfreq P.N hNf P.longest P.a P.t P.longest_le_N
    (by simpa only [hσP] using hgap) (by simpa only [hσP] using hlength)
    (P.ρ.restrict (P.Q.descendant P.X).carrier) (P.ρ.restrict (P.Q.descendant P.Y).carrier) hsep'
  have hregime : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure (P.t:ℝ) Ψ,
      0 < r*((2:ℝ)^P.a)⁻¹ ∧ E^2 ≤ r*((2:ℝ)^P.a)⁻¹ ∧
        r*((2:ℝ)^P.a)⁻¹ ≤ 4*(2:ℝ)^((P.t:ℝ)-P.a) := by
    simpa only [E,hσP,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
      using hfreqP.mono (fun _ hr => hr.2.2.1)
  have hf : ∀ᵐ r ∂PlanarFalconer.sourceAngularShellMeasure (P.t:ℝ) Ψ,
      ∀ᵐ z ∂(P.ρ.restrict (P.Q.descendant P.X).carrier).prod
        (P.ρ.restrict (P.Q.descendant P.Y).carrier),
        1 ≤ r*dist z.1 z.2 ∧ E^2/(r*dist z.1 z.2) ≤ ((2:ℝ)^P.N)^(-(16*σ)) := by
    simpa only [E,hσP,neg_mul] using hfreqP.mono (fun _ hr => hr.2.2.2)
  have hd := hder P.N hNd P.Q P.ρ (fun u => P.profile (u/P.N)) P.J P.i P.longest
    P.list P.masks P.list_card (fun b hb => Finset.le_sup hb)
    (by simpa only [PolicyJetData.list,hσP] using P.separated)
  have hd' : ∀ x y l, l ≤ 2*(k+1)+(m+2)+1 → ∀ w : Sphere (m+3),
      ‖iteratedFDeriv ℝ l (descriptorPairAmplitude P.Q P.ρ (fun u => P.profile (u/P.N))
        P.N P.σ P.J P.i P.list P.masks x y) w‖ ≤ C*E^l := by
    simpa only [order,C,E,hσP] using fun x y l hl (w : Sphere (m+3)) => hd x y l hl w
  have hb := hshell ((2:ℝ)^P.N) E δ W C (one_le_pow₀ (by norm_num)) hE hEupper hδ hW
    (one_le_pow₀ (by norm_num)) e w₀ P.Q P.ρ P.profile P.N P.σ P.J P.i P.a P.list P.masks
    (P.Q.descendant P.X) (P.Q.descendant P.Y) hcover P.separated hradius hsep hnear hd'
    Z hZ P.t Ψ hΨ hpos hzero hone hregime hf
  let η : ℝ := |(profileModelMass P.profile P.N P.a)⁻¹*(profileModelMass P.profile P.N P.a)⁻¹| *
    ((δ^(-(((m+2:ℕ):ℝ)/2))*A₀*C*((2:ℝ)^P.N)^(-accuracy))*
      ((P.ρ.restrict (P.Q.descendant P.X).carrier).prod
        (P.ρ.restrict (P.Q.descendant P.Y).carrier)).real univ)
  have hη : 0 ≤ η := by dsimp [η,C]; positivity
  have hm := regularized_pair_model_mass P.Q P.ρ P.regular haN P.X P.Y P.X_length P.Y_length
  have hηbound : η ≤ Cerr*((2:ℝ)^P.N)^(-((T+2)/2)) := by
    calc
      _ = Cerr*(|(profileModelMass P.profile P.N P.a)⁻¹*(profileModelMass P.profile P.N P.a)⁻¹| *
          ((P.ρ.restrict (P.Q.descendant P.X).carrier).prod
            (P.ρ.restrict (P.Q.descendant P.Y).carrier)).real univ)*((2:ℝ)^P.N)^(-accuracy) := by
        dsimp [η,Cerr]; ring
      _ ≤ Cerr*((2:ℝ)^P.N)^β*((2:ℝ)^P.N)^(-accuracy) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hCerr
        simpa only [hlam,β,Nat.cast_add,Nat.cast_ofNat] using hm
      _ = _ := by rw [mul_assoc,← Real.rpow_add (by positivity)]; dsimp [accuracy]; congr 2; ring
  have he : 2*(2:ℝ)^((P.t:ℝ)-P.a)*η^2*
      (PlanarFalconer.sourceAngularShellMeasure (P.t:ℝ) Ψ).real univ ≤ ((2:ℝ)^P.N)^(-T) := by
    apply (mul_le_mul_of_nonneg_left
      (PlanarFalconer.sourceAngularShellMeasure_real_mass_le (P.t:ℝ) Ψ hV hΨV hsp)
      (by positivity : 0 ≤ 2*(2:ℝ)^((P.t:ℝ)-P.a)*η^2)).trans
    exact herr P.N hNe _ η (by have hh : (P.t:ℝ) ≤ P.N := Nat.cast_le.mpr htN; linarith [Nat.cast_nonneg (α := ℝ) P.a]) hη hηbound
  have hcoeff : 2*rotatedInverseShellCost m k P.list A Z δ W hδ hW ≤ ((2:ℝ)^P.N)^ε := by
    calc
      _ ≤ ((2:ℝ)^P.N)^(ε/2)*((2:ℝ)^P.N)^(ε/2) :=
        mul_le_mul (htwo P.N hNt) (hcost P.N hNc P.list P.list_card)
          (by unfold rotatedInverseShellCost; positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hM : 0 < profileModelMass P.profile P.N P.a := by unfold profileModelMass; positivity
  have henv : 0 ≤ P.envelope (2*k) L Ψ :=
    le_csSup (jetStateValues_bddAbove P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i
      P.masks P.separated P.separated P.Z_pos _ _ hM hM P.a P.t Ψ) (Or.inl rfl)
  rw [← hZP] at hb
  change _ ≤ 2*(_*P.envelope (2*k) L Ψ)+2*(2:ℝ)^((P.t:ℝ)-P.a)*η^2*_ at hb
  rw [← hZP] at hcoeff
  have hmain : 2*(rotatedInverseShellCost m k P.list A P.Z δ W hδ hW *
      P.envelope (2*k) L Ψ) ≤ ((2:ℝ)^P.N)^ε*P.envelope (2*k) L Ψ := by
    nlinarith only [mul_le_mul_of_nonneg_right hcoeff henv]
  have hbase := hb.trans (add_le_add hmain he)
  have hmono : P.envelope (2*k) L Ψ ≤ P.envelope (max (2*k) minJet) L Ψ :=
    jetStateEnvelope_budget_mono (le_max_left _ _) le_rfl (by norm_num) le_rfl
      P.Q P.ρ (fun u => P.profile (u/P.N)) P.N P.σ P.J P.i P.masks
      P.separated P.separated P.Z_pos _ _ hM hM P.a P.t Ψ
  exact hbase.trans (add_le_add
    (mul_le_mul_of_nonneg_left hmono (show 0 ≤ ((2:ℝ)^P.N)^ε by positivity)) le_rfl)
end Falconer
end OAI
end


namespace OAI.Falconer
public def _falcMilestone_12 : Prop := ∀ (k : ℕ), 12 ≤ k + 12
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.Falconer._falcMilestone_12

def H2 : Prop := OAI.Falconer._falcMilestone_12 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
