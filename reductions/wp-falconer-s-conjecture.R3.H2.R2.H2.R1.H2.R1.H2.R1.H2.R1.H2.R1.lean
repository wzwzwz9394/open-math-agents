import OMAReductions.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The Falconer distance conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/MeasureTheory/Falconer, license Apache-2.0.
Statement wp-falconer-s-conjecture and reduction R3 credited to @Dugongue.
This closed atomic R2 tree packages the dead-code-pruned formal proof of
`OAI.Falconer.falconer_distance_conjecture` directly closing `OMA.R_wp_falconer_s_conjecture_R3.H2`.
-/

noncomputable section


-- OAI.MeasureTheory.Falconer.Estimates.ActualNoncomparableFar
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
open scoped Classical
public noncomputable def angularNoncomparableFarContribution (Q₁ Q₂ : DyadicSquare)
    (ρ ν : Measure Plane) (A B : CellPath) (a d : ℕ) (v Ma₁ Ma₂ : ℝ)
    (F : (Fin 4 → Plane) → ℂ) : ℂ :=
  (((2:ℝ)^(2*(v-a)))/(Ma₁^2*Ma₂^2)) •
    ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d,
      ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d,
        if ¬ angularNear Q₁ Q₂ (a+d) row col then
          ∫ x in (angularLengthLeft ∪ angularLengthRight), F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col
        else 0
theorem uniform_actual_noncomparable_far {sig T lam : ℝ} (hsig : 0 < sig) (K : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (b : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L ≤ N, (∀ l t, t ∈ S l → descriptorLength (b l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) (m : Fin 2 → ℝ → ℝ) (B : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (m l)) →
    ∀ (J i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l, Measurable (hsp l)) → (∀ l x, ‖hsp l x‖ ≤ 1) →
    ∀ a ≤ N, ∀ A : Fin 2 → CellPath, (∀ l, (A l).length = a) →
    ∀ d : ℕ, ∀ v L₀ : ℝ, v ≤ N → v-(a+d:ℕ) = 2*L₀ →
    (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
      N lam sig (J l) (i l) (hsp l)
    let M := fun l => ((2:ℝ)^N)^(-m l a)
    ‖angularNoncomparableFarContribution (Q 0) (Q 1) (ρ 0) (ρ 1) (A 0) (A 1) a d v (M 0) (M 1)
        (angularOriginalSpatialKernel (β 0) (β 1) v Ψ)‖ ≤ ((2:ℝ)^N)^(-T) := by
  obtain ⟨N₀,h₀⟩ := uniform_actual_noncomparable_spatial (T := T+12*lam+2) hsig K hΨ hpos hs hW hw
  refine ⟨N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hLN hL Q hQ ρ m B δ hd J i hsp hm hb a ha A hA
    d v L₀ hvN hv hLL hL₀
  let : ∀ l, IsProbabilityMeasure (ρ l) := fun l => (hd l).probability
  let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
    N lam sig (J l) (i l) (hsp l)
  let M := fun l => ((2:ℝ)^N)^(-m l a)
  have hQp (l : Fin 2) : 0 < (Q l).side := by rw [hQ l]; norm_num
  have hc : (2:ℝ)^(2*(v-a)) ≤ ((2:ℝ)^N)^2 := by
    rw [← Real.rpow_natCast ((2:ℝ)^N) 2,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (0:ℝ) ≤ a := Nat.cast_nonneg a
    norm_num
    linarith
  have he := angular_four_sum_error_power (Q 0) (Q 1) (hQp 0) (hQp 1) (ρ 0) (ρ 1)
    (A 0) (A 1) d N lam (T+12*lam+2) ((2:ℝ)^(2*(v-a))) (M 0) (M 1)
    (by positivity) hc (by dsimp [M]; positivity) (by dsimp [M]; positivity)
    ((hd 0).normalized_cell_mass_le ha (hA 0)) ((hd 1).normalized_cell_mass_le ha (hA 1))
    (fun row col => ¬ angularNear (Q 0) (Q 1) (a+d) row col)
    (fun row col => ∫ x in (angularLengthLeft ∪ angularLengthRight), angularOriginalSpatialKernel (β 0) (β 1) v Ψ x
      ∂angularFourCellMeasure (Q 0) (Q 1) (ρ 0) (ρ 1) row col)
    (fun _ _ => 0) (by
      intro row hr col hcol hfar
      have hp := h₀ N hN S b k hcard hK L hLN hL Q hQp ρ m (fun _ => lam) J i hsp hm hb
        v (a+d:ℕ) L₀ hv hLL hL₀ (angularFourCellMeasure (Q 0) (Q 1) (ρ 0) (ρ 1) row col)
        (angularLengthLeft ∪ angularLengthRight) (measurable_angularLengthLeft.union measurable_angularLengthRight)
        (angular_noncomparable_far_ae (Q 0) (Q 1) (hQ 0) (hQ 1) (ρ 0) (ρ 1) (a+d) row col
          (sourceProductVertices_subset _ _ _ _ _ _ a d (hA 0) (hA 1) hr)
          (sourceProductVertices_subset _ _ _ _ _ _ a d (hA 0) (hA 1) hcol) hfar)
      simp only [sub_zero]
      apply hp.2.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _)))
  dsimp only [angularNoncomparableFarContribution]
  simp only [ite_self,Finset.sum_const_zero,sub_zero] at he
  convert he using 1
  congr 1
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.FarComparableSplit
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped Classical
theorem integral_noncomparable_comparable (μ : Measure (Fin 4 → Plane))
    (F : (Fin 4 → Plane) → ℂ) (hF : Integrable F μ) :
    (∫ x, F x ∂μ) = (∫ x in angularLengthLeft ∪ angularLengthRight, F x ∂μ) +
      (∫ x in angularLengthComparable, F x ∂μ) := by
  have hu : (angularLengthLeft ∪ angularLengthRight) ∪ angularLengthComparable = univ := by
    apply Set.eq_univ_of_forall
    intro x
    rcases angular_length_trichotomy x with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hd : Disjoint (angularLengthLeft ∪ angularLengthRight) angularLengthComparable :=
    disjoint_union_left.mpr ⟨angular_length_left_comparable_disjoint,angular_length_right_comparable_disjoint⟩
  have hh := setIntegral_union hd measurable_angularLengthComparable hF.integrableOn hF.integrableOn
  simpa only [hu,Measure.restrict_univ] using hh
theorem angular_far_comparable_split (Q₁ Q₂ : DyadicSquare)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (A B : CellPath) (a d : ℕ) (v : ℝ) {Ψ : ℝ → ℝ}
    (hΨ : Measurable Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W)
    (Ma₁ Ma₂ : ℝ) {Mp₁ Mp₂ : ℝ} (hMp₁ : 0 < Mp₁) (hMp₂ : 0 < Mp₂)
    (β γ : Plane → UnitCircle → ℂ)
    (hβ : Measurable (fun z : Plane × UnitCircle => β z.1 z.2))
    (hγ : Measurable (fun z : Plane × UnitCircle => γ z.1 z.2))
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hbβ : ∀ x u, ‖β x u‖ ≤ D₁) (hbγ : ∀ x u, ‖γ x u‖ ≤ D₂) :
    angularCellContribution Q₁ Q₂ ρ ν A B d a v Ψ Ma₁ Ma₂ Mp₁ Mp₂ β γ
      (fun row col => ¬ angularNear Q₁ Q₂ (a+d) row col) =
    angularNoncomparableFarContribution Q₁ Q₂ ρ ν A B a d v Ma₁ Ma₂
      (angularOriginalSpatialKernel β γ v Ψ) +
    angularComparableFarContribution Q₁ Q₂ ρ ν A B a d v Ma₁ Ma₂
      (angularOriginalSpatialKernel β γ v Ψ) := by
  rw [angular_contribution_spatial_sum Q₁ Q₂ ρ ν A B d a v hΨ hpos hs hW hw
    Ma₁ Ma₂ hMp₁ hMp₂ β γ hβ hγ hD₁ hD₂ hbβ hbγ]
  unfold angularNoncomparableFarContribution angularComparableFarContribution
  rw [← smul_add,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro row hr
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro col hc
  by_cases hf : ¬ angularNear Q₁ Q₂ (a+d) row col
  · simp only [hf,not_false_eq_true,↓reduceIte]
    rw [angularCellSpatialIntegral_pair]
    exact integral_noncomparable_comparable (angularFourCellMeasure Q₁ Q₂ ρ ν row col) _
      (angularOriginalSpatialKernel_integrable _ β γ hβ hγ hD₁ hD₂ hbβ hbγ v hΨ hs hW
        (fun t => by rw [abs_of_nonneg (hpos t)]; exact hw t))
  · simp [hf]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualFarStationaryReduction
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
open scoped Classical
theorem uniform_actual_far_stationary_reduction {sig T lam : ℝ} (hsig : 0 < sig) (K : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hs : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ t, Ψ t ≤ W) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (b : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L ≤ N, (∀ l t, t ∈ S l → descriptorLength (b l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) (m : Fin 2 → ℝ → ℝ) (B : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (m l)) →
    ∀ (J i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l, Measurable (hsp l)) → (∀ l x, ‖hsp l x‖ ≤ 1) →
    ∀ a ≤ N, ∀ A : Fin 2 → CellPath, (∀ l, (A l).length = a) →
    ∀ d : ℕ, ∀ v L₀ : ℝ, v ≤ N → v-(a+d:ℕ) = 2*L₀ →
    (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
      N lam sig (J l) (i l) (hsp l)
    let M := fun l => ((2:ℝ)^N)^(-m l a)
    ‖angularCellContribution (Q 0) (Q 1) (ρ 0) (ρ 1) (A 0) (A 1) d a v Ψ
        (M 0) (M 1) (((2:ℝ)^N)^(-m 0 (a+d))) (((2:ℝ)^N)^(-m 1 (a+d))) (β 0) (β 1)
        (fun row col => ¬ angularNear (Q 0) (Q 1) (a+d) row col) -
      angularComparableFarContribution (Q 0) (Q 1) (ρ 0) (ρ 1) (A 0) (A 1) a d v (M 0) (M 1)
        (angularStationarySpatialKernel (β 0) (β 1) n v Ψ)‖ ≤ ((2:ℝ)^N)^(-T) := by
  obtain ⟨N₁,h₁⟩ := uniform_actual_noncomparable_far (T := T+1) (lam := lam) hsig K hΨ hpos hs hW hw
  obtain ⟨n,N₂,h₂⟩ := uniform_actual_comparable_far_error (T := T+1) (lam := lam) hsig K
    hΨ.continuous.measurable hpos hs hW hw
  refine ⟨n,max 1 (max N₁ N₂),?_⟩
  intro N hN ι inst S b k hcard hK L hLN hL Q hQ ρ m B δ hd J i hsp hm hb a ha A hA
    d v L₀ hvN hv hLL hL₀
  let : ∀ l, IsProbabilityMeasure (ρ l) := fun l => (hd l).probability
  let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
    N lam sig (J l) (i l) (hsp l)
  let M := fun l => ((2:ℝ)^N)^(-m l a)
  have hQp (l : Fin 2) : 0 < (Q l).side := by rw [hQ l]; norm_num
  have hβ (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => β l z.1 z.2) :=
    measurable_inheritedCircleSymbol _ _ _ _ _ _ _ _ _ _ _ _ (hm l)
  have hbd (l : Fin 2) (x : Plane) := inheritedCircleSymbol_norm_le
    (S l) (b l) (k l) (Q l) (hQp l) (ρ l) (m l) N lam sig (J l) (i l) (hsp l) K (hK l) x (hb l x)
  have hD : 0 ≤ symbolDerivativeConstant K^K := pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K
  have he₁ := h₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) S b k hcard hK
    L hLN hL Q hQ ρ m B δ hd J i hsp hm hb a ha A hA d v L₀ hvN hv hLL hL₀
  have he₂ := h₂ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) S b k hcard hK
    L hLN hL Q hQ ρ m B δ hd J i hsp hm hb a ha A hA d v L₀ hvN hv hLL hL₀
  dsimp only
  rw [angular_far_comparable_split (Q 0) (Q 1) (ρ 0) (ρ 1) (A 0) (A 1) a d v
    hΨ.continuous.measurable hpos hs hW hw (M 0) (M 1) (by positivity) (by positivity)
    (β 0) (β 1) (hβ 0) (hβ 1) hD hD (hbd 0) (hbd 1),add_sub_assoc]
  apply ((norm_add_le _ _).trans (add_le_add he₁ he₂)).trans
  have hR : (2:ℝ) ≤ (2:ℝ)^N := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ((le_max_left _ _).trans hN)
  calc
    _ = 2*((2:ℝ)^N)^(-(T+1)) := by ring
    _ ≤ (2:ℝ)^N*((2:ℝ)^N)^(-(T+1)) := mul_le_mul_of_nonneg_right hR (by positivity)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one ((2:ℝ)^N)]
      rw [← Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ)^N)]
      congr 1
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualStationarySpatialIntegrability
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem uniform_actual_far_stationary_integrable {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hsΨ : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {sig : ℝ} (hsig : 0 < sig) (K o : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ {ι : Fin 2 → Type} [∀ l, DecidableEq (ι l)],
    ∀ (S : ∀ l, Finset (ι l)) (b : ∀ l, ι l → PolicyDescriptor) (k : ∀ l, ι l → ℕ),
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength (b l t) ≤ L) →
    ∀ Q : Fin 2 → DyadicSquare, (∀ l, 0 < (Q l).side) →
    ∀ (ρ : Fin 2 → Measure Plane) (m : Fin 2 → ℝ → ℝ)
    (lam : Fin 2 → ℝ) (J i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l, Measurable (hsp l)) → (∀ l x, ‖hsp l x‖ ≤ 1) →
    ∀ v h L₀ : ℝ, v-h = 2*L₀ → (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    ∀ (μ : Measure (Fin 4 → Plane)) [IsFiniteMeasure μ],
    ∀ Z : Set (Fin 4 → Plane),
    (∀ᵐ x ∂μ.restrict Z, 4*(2:ℝ)^(-h) ≤ ‖x 0-x 1‖ ∧ 4*(2:ℝ)^(-h) ≤ ‖x 2-x 3‖) →
    let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
      N (lam l) sig (J l) (i l) (hsp l)
    IntegrableOn (angularStationarySpatialKernel (β 0) (β 1) o v Ψ) Z μ := by
  obtain ⟨H,hH,N₀,h₀⟩ := uniform_actual_stationary_product_kernel hΨ hsΨ hsig K o
  refine ⟨N₀,?_⟩
  intro N hN ι inst S b k hcard hK L hL Q hQ ρ m lam J i hsp hm hb v h L₀ hv hLL hL₀ μ instμ Z hgeom
  let β := fun l => inheritedCircleSymbol (S l) (b l) (k l) (Q l) (ρ l) (m l)
    N (lam l) sig (J l) (i l) (hsp l)
  have hβ (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => β l z.1 z.2) :=
    measurable_inheritedCircleSymbol _ _ _ _ _ _ _ _ _ _ _ _ (hm l)
  have hG := angularStationarySpatialKernel_measurable (β 0) (β 1) (hβ 0) (hβ 1)
    (inheritedCircleSymbol_contDiff _ _ _ _ (hQ 0) _ _ _ _ _ _ _ _)
    (inheritedCircleSymbol_contDiff _ _ _ _ (hQ 1) _ _ _ _ _ _ _ _) o v hΨ.continuous.measurable
  apply (integrable_const (H*(2:ℝ)^(-(v-h)))).mono' hG.aestronglyMeasurable
  filter_upwards [hgeom] with x hx
  have hpos : 0 < (2:ℝ)^(-h) := by positivity
  have hdist : ∀ l : Fin 2, (2:ℝ)^(-h) ≤ ‖(![x 0,x 2] : Fin 2 → Plane) l-(![x 1,x 3] : Fin 2 → Plane) l‖ := by
    intro l
    fin_cases l
    · change (2:ℝ)^(-h) ≤ ‖x 0-x 1‖; linarith [hx.1]
    · change (2:ℝ)^(-h) ≤ ‖x 2-x 3‖; linarith [hx.2]
  have hD : ∀ l : Fin 2, sourceSymbolScale N sig L^2 ≤
      (2:ℝ)^v*‖(![x 0,x 2] : Fin 2 → Plane) l-(![x 1,x 3] : Fin 2 → Plane) l‖ := by
    intro l
    apply sourceSymbolScale_far_frequency_le hsig.le N L hv hLL hL₀
    fin_cases l
    · exact hx.1
    · exact hx.2
  have he := h₀ N hN S b k hcard hK L hL Q hQ ρ m lam J i hsp ![x 0,x 2] ![x 1,x 3]
    (fun l => hb l _) (fun l => hb l _) v h hdist hD
  have hxvec : (![x 0,x 1,x 2,x 3] : Fin 4 → Plane) = x := by ext j; fin_cases j <;> rfl
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,hxvec] at he
  apply he.trans
  apply div_le_self (by positivity)
  apply one_le_pow₀
  have : 0 ≤ (2:ℝ)^v*|‖x 0-x 1‖-‖x 2-x 3‖| := by positivity
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ComparableIntegralPartition
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem angular_comparable_integral_partition (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (A B : CellPath) (a d : ℕ) (hA : A.length = a) (hB : B.length = a)
    (row col : CellPath × CellPath)
    (hr : row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d)
    (hc : col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d)
    (hfar : ¬ angularNear Q₁ Q₂ (a+d) row col)
    (F : (Fin 4 → Plane) → ℂ)
    (hF : IntegrableOn F angularLengthComparable (angularFourCellMeasure Q₁ Q₂ ρ ν row col)) :
    (∫ x in angularLengthComparable, F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col) =
      ∑ b ∈ Finset.Icc (a+9) (a+d+5),
        ∫ x in angularLengthShell b, F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col := by
  have hp₁ : 0 < Q₁.side := by rw [hQ₁]; norm_num
  have hp₂ : 0 < Q₂.side := by rw [hQ₂]; norm_num
  have hparentr := sourceProductVertices_parent Q₁ Q₂ hp₁ hp₂ ρ ν A B d hr
  have hparentc := sourceProductVertices_parent Q₁ Q₂ hp₁ hp₂ ρ ν A B d hc
  let ρs : Fin 4 → Measure Plane := ![ρ,ρ,ν,ν]
  let : ∀ i, IsFiniteMeasure (ρs i) := by intro i; fin_cases i <;> dsimp [ρs] <;> infer_instance
  let X : Fin 4 → Set Plane := ![(Q₁.descendant row.1).carrier,(Q₁.descendant col.1).carrier,
    (Q₂.descendant row.2).carrier,(Q₂.descendant col.2).carrier]
  let μ := angularFourCellMeasure Q₁ Q₂ ρ ν row col
  let S : Set (Fin 4 → Plane) := {x | ∀ i, x i ∈ X i}
  have hX : ∀ i, MeasurableSet (X i) := by intro i; fin_cases i <;> exact DyadicSquare.measurable _
  have hS : MeasurableSet S := by
    convert MeasurableSet.iInter (fun i => (hX i).preimage (measurable_pi_apply i)) using 1
    ext x
    simp [S]
  have hae : ∀ᵐ x ∂μ, x ∈ S := graph_four_spatial_ae_carrier ρs X hX
  have he (T : Set (Fin 4 → Plane)) : μ.restrict (S ∩ T) = μ.restrict T := by
    apply Measure.restrict_congr_set
    filter_upwards [hae] with x hx
    exact propext (and_iff_right hx)
  have hu : ∀ x ∈ S, max (dist (x 0) (x 1)) (dist (x 2) (x 3)) ≤ 2*(2:ℝ)^(-(a:ℝ)) := by
    intro x hx
    exact parent_cell_displacement_bound Q₁ Q₂ hQ₁ hQ₂ a A B hA hB x
      (hparentr.1 (hx 0)) (hparentc.1 (hx 1)) (hparentr.2 (hx 2)) (hparentc.2 (hx 3))
  have hf : ∀ x ∈ S, 16*(2:ℝ)^(-((a+d:ℕ):ℝ)) < max (dist (x 0) (x 1)) (dist (x 2) (x 3)) := by
    intro x hx
    exact angular_far_max_displacement Q₁ Q₂ hQ₁ hQ₂ (a+d) row col
      (sourceProductVertices_subset Q₁ Q₂ ρ ν A B a d hA hB hr)
      (sourceProductVertices_subset Q₁ Q₂ ρ ν A B a d hA hB hc) hfar x
      (hx 0) (hx 1) (hx 2) (hx 3)
  have hint : (∫ x in S ∩ angularLengthComparable, F x ∂μ) =
      ∑ b ∈ Finset.Icc (a+9) (a+d+5), ∫ x in S ∩ angularLengthShell b, F x ∂μ := by
    rw [angular_comparable_shell_union S a (a+d) hu hf]
    apply integral_biUnion_finset
    · exact fun b _ => hS.inter (measurable_angularLengthShell b)
    · intro b _ c _ hbc
      exact (angularLengthShell_disjoint hbc).mono inter_subset_right inter_subset_right
    · intro b hb
      exact hF.mono_set (fun x hx => hx.2.1)
  simpa only [he] using hint
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ComparableContributionPartition
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped Classical
theorem angular_comparable_contribution_partition (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (A B : CellPath) (a d : ℕ) (hA : A.length = a) (hB : B.length = a)
    (v Ma₁ Ma₂ : ℝ) (F : (Fin 4 → Plane) → ℂ)
    (hF : ∀ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d,
      ∀ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d,
      ¬ angularNear Q₁ Q₂ (a+d) row col →
      IntegrableOn F angularLengthComparable (angularFourCellMeasure Q₁ Q₂ ρ ν row col)) :
    angularComparableFarContribution Q₁ Q₂ ρ ν A B a d v Ma₁ Ma₂ F =
      ∑ b ∈ Finset.Icc (a+9) (a+d+5),
        (((2:ℝ)^(2*(v-a)))/(Ma₁^2*Ma₂^2)) •
          ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d,
            ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d,
              if ¬ angularNear Q₁ Q₂ (a+d) row col then
                ∫ x in angularLengthShell b, F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col
              else 0 := by
  unfold angularComparableFarContribution
  rw [← Finset.smul_sum]
  congr 1
  calc
    _ = ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d,
        ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B d,
          ∑ b ∈ Finset.Icc (a+9) (a+d+5),
            if ¬ angularNear Q₁ Q₂ (a+d) row col then
              ∫ x in angularLengthShell b, F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col
            else 0 := by
      apply Finset.sum_congr rfl
      intro row hr
      apply Finset.sum_congr rfl
      intro col hc
      by_cases hf : ¬ angularNear Q₁ Q₂ (a+d) row col
      · simp only [if_pos hf]
        exact angular_comparable_integral_partition Q₁ Q₂ hQ₁ hQ₂ ρ ν A B a d hA hB row col hr hc hf F
          (hF row hr col hc hf)
      · simp [hf]
    _ = _ := by
      simp_rw [Finset.sum_comm (s := sourceProductVertices Q₁ Q₂ ρ ν A B d)
        (t := Finset.Icc (a+9) (a+d+5))]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ComparableProfileFactor
section
namespace OAI
namespace PlanarFalconer
theorem comparable_profile_factor (N : ℕ) (hN : 0 < N)
    (m : ℝ → ℝ) (a b v lam : ℝ) :
    ((2:ℝ)^(2*(v-a))/(((2:ℝ)^N)^(-m a))^4) *
      ((((2:ℝ)^N)^(-m b))^4*(2:ℝ)^(-2*(v-b))) *
      (4096*((2:ℝ)^N)^(2*(m b-m a)+12*lam)) =
    4096*((2:ℝ)^N)^(-2*(m b-b/N-(m a-a/N))+12*lam) := by
  have hR : 0 < (2:ℝ)^N := by positivity
  have hMa : ((2:ℝ)^N)^(-m a) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have rearrange :
      ((2:ℝ)^(2*(v-a))/(((2:ℝ)^N)^(-m a))^4) *
        ((((2:ℝ)^N)^(-m b))^4*(2:ℝ)^(-2*(v-b))) *
        (4096*((2:ℝ)^N)^(2*(m b-m a)+12*lam)) =
      4096*((2:ℝ)^(2*(v-a))*(2:ℝ)^(-2*(v-b))) *
        (((2:ℝ)^N)^(-m b)/((2:ℝ)^N)^(-m a))^4 *
        ((2:ℝ)^N)^(2*(m b-m a)+12*lam) := by field_simp
  rw [rearrange,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  rw [show 2*(v-a)+ -2*(v-b) = 2*(b-a) by ring,two_rpow_as_scale N hN]
  rw [← Real.rpow_sub hR]
  simp only [pow_succ,pow_zero,one_mul]
  have he (x y z : ℝ) : 4096*x*(y*y*y*y)*z = 4096*(x*y*y*y*y*z) := by ring
  rw [he]
  simp only [← Real.rpow_add hR]
  congr 2
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.PositiveDistanceSpatialKernel
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
theorem width_kernel (d : PositiveDistanceData) (z : ℝ × ℝ) :
    1/(1+|z.1-z.2|/d.width)^2 = 1/(1+(2:ℝ)^d.t*|z.1-z.2|)^2 := by
  simp only [width,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_natCast,div_eq_mul_inv,inv_inv,mul_comm]
theorem spatial_kernel_max (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (ht : d.t = e.t) (hn : d.normalization = e.normalization)
    (S : Set ((Plane × Plane) × (Plane × Plane))) :
    (∫⁻ z in S, ENNReal.ofReal
      (1/(1+(2:ℝ)^d.t*|dist z.1.1 z.1.2-dist z.2.1 z.2.2|)^2)
      ∂d.pair.prod e.pair) ≤
      binKernelConstant * ENNReal.ofReal
        (d.levelMass^4*(2:ℝ)^(-((d.t:ℝ)-d.a))) * max d.coincidence e.coincidence := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (1/(1+(2:ℝ)^d.t*|z.1-z.2|)^2)
  have hF : Measurable F := by unfold F; fun_prop
  apply (d.lintegral_drop_extra_restriction e F hF S).trans
  have he : F = fun z => ENNReal.ofReal (1/(1+|z.1-z.2|/d.width)^2) := by
    funext z
    rw [d.width_kernel]
  rw [he]
  exact common_profile_distance_kernel_max d e ht hn
theorem spatial_stationary_kernel_max (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (ht : d.t = e.t) (hn : d.normalization = e.normalization)
    (S : Set ((Plane × Plane) × (Plane × Plane))) :
    ENNReal.ofReal ((2:ℝ)^(-((d.t:ℝ)-d.a))) *
      (∫⁻ z in S, ENNReal.ofReal
        (1/(1+(2:ℝ)^d.t*|dist z.1.1 z.1.2-dist z.2.1 z.2.2|)^2)
        ∂d.pair.prod e.pair) ≤
      binKernelConstant * ENNReal.ofReal
        (d.levelMass^4*(2:ℝ)^(-2*((d.t:ℝ)-d.a))) * max d.coincidence e.coincidence := by
  have hh := mul_le_mul_right (spatial_kernel_max d e ht hn S)
    (ENNReal.ofReal ((2:ℝ)^(-((d.t:ℝ)-d.a))))
  have he : (2:ℝ)^(-((d.t:ℝ)-d.a)) *
      (d.levelMass^4*(2:ℝ)^(-((d.t:ℝ)-d.a))) =
      d.levelMass^4*(2:ℝ)^(-2*((d.t:ℝ)-d.a)) := by
    rw [mul_left_comm,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 2
    ring
  have hc (x y z w : ℝ≥0∞) : x*(y*z*w) = y*(x*z)*w := by ring
  rw [hc,← ENNReal.ofReal_mul (by positivity),he] at hh
  exact hh
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.FourSpatialPairMeasure
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public def fourSpatialPairEquiv : (Fin 4 → Plane) ≃ᵐ ((Plane × Plane) × (Plane × Plane)) where
  toFun x := ((x 0,x 1),(x 2,x 3))
  invFun z := ![z.1.1,z.1.2,z.2.1,z.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv z := by rcases z with ⟨⟨x,y⟩,⟨u,v⟩⟩; rfl
  measurable_toFun := by
    change Measurable (fun x : Fin 4 → Plane => ((x 0,x 1),(x 2,x 3)))
    fun_prop
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro i
    change Measurable (fun z : (Plane × Plane) × (Plane × Plane) =>
      (![z.1.1,z.1.2,z.2.1,z.2.2] : Fin 4 → Plane) i)
    fin_cases i <;> fun_prop
theorem measurePreserving_fourSpatialPair (μ : Fin 4 → Measure Plane)
    [∀ i, IsFiniteMeasure (μ i)] :
    MeasurePreserving fourSpatialPairEquiv (Measure.pi μ)
      ((μ 0).prod (μ 1) |>.prod ((μ 2).prod (μ 3))) := by
  apply MeasurePreserving.symm fourSpatialPairEquiv.symm
  refine ⟨fourSpatialPairEquiv.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply fourSpatialPairEquiv.symm.measurable (MeasurableSet.univ_pi hs)]
  have he : fourSpatialPairEquiv.symm ⁻¹' Set.pi univ s =
      (s 0 ×ˢ s 1) ×ˢ (s 2 ×ˢ s 3) := by
    ext z
    simp only [mem_preimage,mem_pi,mem_univ,true_implies,mem_prod]
    constructor
    · intro h
      exact ⟨⟨h 0,h 1⟩,⟨h 2,h 3⟩⟩
    · intro h i
      fin_cases i
      · exact h.1.1
      · exact h.1.2
      · exact h.2.1
      · exact h.2.2
  rw [he,Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,Fin.prod_univ_four]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PositiveDistanceOriginalSpatial
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
public noncomputable def fourCells (d e : PositiveDistanceData) : Fin 4 → Measure Plane :=
  ![d.ρ.restrict (d.Q.descendant d.X).carrier,d.ρ.restrict (d.Q.descendant d.Y).carrier,
    e.ρ.restrict (e.Q.descendant e.X).carrier,e.ρ.restrict (e.Q.descendant e.Y).carrier]
public instance fourCells_finite (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ] (i : Fin 4) :
    IsFiniteMeasure (fourCells d e i) := by
  fin_cases i <;> dsimp [fourCells] <;> infer_instance
theorem fourCells_preserving (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ] :
    MeasurePreserving fourSpatialPairEquiv (Measure.pi (fourCells d e))
      (d.cellPair.prod e.cellPair) := measurePreserving_fourSpatialPair (fourCells d e)
theorem original_spatial_kernel_max (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (ht : d.t = e.t) (hn : d.normalization = e.normalization)
    (S : Set ((Plane × Plane) × (Plane × Plane))) (hS : MeasurableSet S) :
    ENNReal.ofReal ((2:ℝ)^(-((d.t:ℝ)-d.a))) *
      (∫⁻ x in fourSpatialPairEquiv ⁻¹' (S ∩ (d.good ×ˢ e.good)), ENNReal.ofReal
        (1/(1+(2:ℝ)^d.t*|dist (x 0) (x 1)-dist (x 2) (x 3)|)^2)
        ∂Measure.pi (fourCells d e)) ≤
      binKernelConstant * ENNReal.ofReal
        (d.levelMass^4*(2:ℝ)^(-2*((d.t:ℝ)-d.a))) * max d.coincidence e.coincidence := by
  let F : ((Plane × Plane) × (Plane × Plane)) → ℝ≥0∞ := fun z => ENNReal.ofReal
    (1/(1+(2:ℝ)^d.t*|dist z.1.1 z.1.2-dist z.2.1 z.2.2|)^2)
  have hF : Measurable F := by unfold F; fun_prop
  have he := (fourCells_preserving d e).setLIntegral_comp_preimage
    (hS.inter (d.measurable_good.prod e.measurable_good)) hF
  change (∫⁻ x in fourSpatialPairEquiv ⁻¹' (S ∩ (d.good ×ˢ e.good)),
    ENNReal.ofReal (1/(1+(2:ℝ)^d.t*|dist (x 0) (x 1)-dist (x 2) (x 3)|)^2)
    ∂Measure.pi (fourCells d e)) = _ at he
  rw [he]
  have hr : (d.cellPair.prod e.cellPair).restrict (S ∩ (d.good ×ˢ e.good)) =
      (d.pair.prod e.pair).restrict S := by
    rw [pair,pair,Measure.prod_restrict,Measure.restrict_restrict hS]
  rw [hr]
  exact spatial_stationary_kernel_max d e ht hn S
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.GoodSupportedKernelMajorant
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def distanceDifferenceKernel (v : ℝ) (x : Fin 4 → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (1/(1+(2:ℝ)^v*|dist (x 0) (x 1)-dist (x 2) (x 3)|)^2)
public def fourPairGood (G H : Set (Plane × Plane)) : Set (Fin 4 → Plane) :=
  fourSpatialPairEquiv ⁻¹' (G ×ˢ H)
theorem measurable_fourPairGood {G H : Set (Plane × Plane)}
    (hG : MeasurableSet G) (hH : MeasurableSet H) : MeasurableSet (fourPairGood G H) :=
  (hG.prod hH).preimage fourSpatialPairEquiv.measurable
theorem enorm_setIntegral_le_good_kernel (μ : Measure (Fin 4 → Plane))
    (S G : Set (Fin 4 → Plane)) (hG : MeasurableSet G)
    (F : (Fin 4 → Plane) → ℂ) (K : (Fin 4 → Plane) → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hb : ∀ᵐ x ∂μ.restrict S, ‖F x‖ₑ ≤ c*K x)
    (hs : ∀ᵐ x ∂μ.restrict S, F x ≠ 0 → x ∈ G) :
    ‖∫ x in S, F x ∂μ‖ₑ ≤ c*(∫⁻ x in S ∩ G, K x ∂μ) := by
  apply (enorm_integral_le_lintegral_enorm F).trans
  calc
    (∫⁻ x in S, ‖F x‖ₑ ∂μ) ≤ ∫⁻ x in S, c*G.indicator K x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hb,hs] with x hx hxs
      by_cases h : F x = 0
      · simp only [h,enorm_zero]; exact zero_le
      · rw [Set.indicator_of_mem (hxs h)]
        exact hx
    _ = c*(∫⁻ x in S ∩ G, K x ∂μ) := by
      rw [lintegral_const_mul' c _ hc,lintegral_indicator hG,Measure.restrict_restrict hG]
      rw [inter_comm]
namespace PositiveDistanceData
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.ComparableNormalization
section
namespace OAI
namespace PlanarFalconer
open scoped ENNReal
theorem comparable_normalized_bound (N : ℕ) (hN : 0 < N)
    (m : ℝ → ℝ) (a b v lam : ℝ) (c : ℕ) (H D : ℝ≥0∞) (F : ℂ)
    (hc : (c:ℝ) ≤ 4096*((2:ℝ)^N)^(2*(m b-m a)+12*lam))
    (hF : ‖F‖ₑ ≤ H * ENNReal.ofReal
      ((((2:ℝ)^N)^(-m b))^4*(2:ℝ)^(-2*(v-b))) * (c:ℝ≥0∞) * 257025537024256 * D) :
    ‖((2:ℝ)^(2*(v-a))/(((2:ℝ)^N)^(-m a))^4) • F‖ₑ ≤
      (H*257025537024256*4096) *
        ENNReal.ofReal (((2:ℝ)^N)^(-2*(m b-b/N-(m a-a/N))+12*lam)) * D := by
  let p : ℝ := (2:ℝ)^(2*(v-a))/(((2:ℝ)^N)^(-m a))^4
  let g : ℝ := (((2:ℝ)^N)^(-m b))^4*(2:ℝ)^(-2*(v-b))
  let r : ℝ := 4096*((2:ℝ)^N)^(2*(m b-m a)+12*lam)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hce : (c:ℝ≥0∞) ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hc
  have hn : ‖p • F‖ₑ = ENNReal.ofReal p * ‖F‖ₑ := by
    simp only [← ofReal_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp,ENNReal.ofReal_mul hp]
  rw [hn]
  calc
    _ ≤ ENNReal.ofReal p * (H*ENNReal.ofReal g*(c:ℝ≥0∞)*257025537024256*D) :=
      mul_le_mul_right hF (ENNReal.ofReal p)
    _ ≤ ENNReal.ofReal p * (H*ENNReal.ofReal g*ENNReal.ofReal r*257025537024256*D) := by
      gcongr
    _ = H*257025537024256*ENNReal.ofReal (p*g*r)*D := by
      rw [ENNReal.ofReal_mul (mul_nonneg hp hg),ENNReal.ofReal_mul hp]
      ring
    _ = _ := by
      have he : p*g*r = 4096*((2:ℝ)^N)^(-2*(m b-b/N-(m a-a/N))+12*lam) :=
        comparable_profile_factor N hN m a b v lam
      rw [he,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4096)]
      norm_num only [ENNReal.ofReal_ofNat]
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularFarSeparation
section
namespace OAI
namespace PlanarFalconer
open Set Metric
 theorem comparable_cells_strong_separation (P Q : DyadicSquare)
    (hP : 0 < P.side) (hQ : 0 < Q.side) {l : ℝ} (hl : 0 < l)
    (hsP : P.side ≤ l) (hsQ : Q.side ≤ l) {x y : Plane}
    (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier)
    (hlo : 256*l < dist x y) (hhi : dist x y ≤ 1024*l) :
    100*l ≤ dist P.center Q.center ∧ dist P.center Q.center ≤ 2000*l := by
  have hpx := (P.dist_le hP.le (P.center_mem hP) hx).trans (mul_le_mul_of_nonneg_left hsP (by norm_num))
  have hqy := (Q.dist_le hQ.le hy (Q.center_mem hQ)).trans (mul_le_mul_of_nonneg_left hsQ (by norm_num))
  have ht₁ := (dist_triangle P.center x Q.center).trans
    (add_le_add (le_refl _) (dist_triangle x y Q.center))
  have ht₂ := (dist_triangle x P.center y).trans
    (add_le_add (le_refl _) (dist_triangle P.center Q.center y))
  rw [dist_comm x P.center,dist_comm Q.center y] at ht₂
  constructor <;> linarith
 theorem comparable_dyadic_cells_strong_separation (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1) (b : ℕ) (P Q : CellPath)
    (hP : P.length = b) (hQ : Q.length = b) {x y : Plane}
    (hx : x ∈ (Q₁.descendant P).carrier) (hy : y ∈ (Q₂.descendant Q).carrier)
    (hlo : 256*(2:ℝ)^(-(b:ℝ)) < dist x y) (hhi : dist x y ≤ 1024*(2:ℝ)^(-(b:ℝ))) :
    100*(2:ℝ)^(-(b:ℝ)) ≤ dist (Q₁.descendant P).center (Q₂.descendant Q).center ∧
      dist (Q₁.descendant P).center (Q₂.descendant Q).center ≤ 2000*(2:ℝ)^(-(b:ℝ)) := by
  have hp : 0 < Q₁.side := by rw [hQ₁]; norm_num
  have hq : 0 < Q₂.side := by rw [hQ₂]; norm_num
  apply comparable_cells_strong_separation (Q₁.descendant P) (Q₂.descendant Q)
    (Q₁.descendant_side_pos hp P) (Q₂.descendant_side_pos hq Q) (by positivity) _ _ hx hy hlo hhi
  · rw [Q₁.descendant_side,hP,hQ₁,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
    simp
  · rw [Q₂.descendant_side,hQ,hQ₂,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
    simp
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.DyadicMeasureSplitting
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
 theorem DyadicSquare.measure_split_occupied (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (n : ℕ) :
    ρ.restrict Q.carrier =
      ∑ P ∈ occupiedAnchorPaths Q ρ n, ρ.restrict (Q.descendant P).carrier := by
  classical
  have hall : ρ.restrict Q.carrier =
      ∑ P ∈ dyadicPaths n, ρ.restrict (Q.descendant P).carrier := by
    rw [← Q.biUnion_descendants hQ n]
    rw [Measure.restrict_biUnion_finset]
    · rw [Measure.sum_fintype]
      exact Finset.sum_coe_sort (dyadicPaths n) (fun P => ρ.restrict (Q.descendant P).carrier)
    · intro P hP S hS hne
      exact Q.descendants_disjoint hQ
        (((mem_dyadicPaths n P).mp hP).trans ((mem_dyadicPaths n S).mp hS).symm) hne
    · exact fun P => (Q.descendant P).measurable
  rw [hall]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro P hP hnot
  apply Measure.restrict_eq_zero.mpr
  by_contra hne
  exact hnot (Finset.mem_filter.mpr ⟨hP,bot_lt_iff_ne_bot.mpr hne⟩)
 theorem occupied_absolute_measure_sum (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (A : CellPath) (n : ℕ) :
    (∑ P ∈ (occupiedAnchorPaths (Q.descendant A) ρ n).image (fun c => A++c),
      ρ.restrict (Q.descendant P).carrier) = ρ.restrict (Q.descendant A).carrier := by
  classical
  rw [Finset.sum_image (fun _ _ _ _ he => List.append_cancel_left he)]
  simp only [DyadicSquare.descendant_append]
  exact ((Q.descendant A).measure_split_occupied (Q.descendant_side_pos hQ A) ρ n).symm
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.FourCellMeasureSplitting
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem angularFourCellMeasure_pi (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (row col : CellPath × CellPath)
    (s : Fin 4 → Set Plane) :
    angularFourCellMeasure Q₁ Q₂ ρ ν row col (Set.pi univ s) =
      (ρ.restrict (Q₁.descendant row.1).carrier (s 0) *
       ν.restrict (Q₂.descendant row.2).carrier (s 2)) *
      (ρ.restrict (Q₁.descendant col.1).carrier (s 1) *
       ν.restrict (Q₂.descendant col.2).carrier (s 3)) := by
  let ρs : Fin 4 → Measure Plane := ![ρ,ρ,ν,ν]
  let : ∀ i, IsFiniteMeasure (ρs i) := by intro i; fin_cases i <;> dsimp [ρs] <;> infer_instance
  change Measure.pi (fun i => (ρs i).restrict _) (Set.pi univ s) = _
  rw [Measure.pi_pi,Fin.prod_univ_four]
  dsimp [ρs]
  ring
theorem angularFourCellMeasure_split (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (A B : CellPath) (n : ℕ) :
    angularFourCellMeasure Q₁ Q₂ ρ ν (A,B) (A,B) =
      ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
          angularFourCellMeasure Q₁ Q₂ ρ ν row col := by
  let ρs : Fin 4 → Measure Plane := ![ρ,ρ,ν,ν]
  let : ∀ i, IsFiniteMeasure (ρs i) := by intro i; fin_cases i <;> dsimp [ρs] <;> infer_instance
  change Measure.pi (fun i => (ρs i).restrict _) = _
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.finsetSum_apply,angularFourCellMeasure_pi]
  simp only [sourceProductVertices,Finset.sum_product,← Finset.mul_sum,← Finset.sum_mul]
  have he (Q : DyadicSquare) (hQ : 0 < Q.side) (μ : Measure Plane) (P : CellPath)
      (t : Set Plane) :
      (∑ c ∈ (occupiedAnchorPaths (Q.descendant P) μ n).image (fun c => P++c),
        μ.restrict (Q.descendant c).carrier t) = μ.restrict (Q.descendant P).carrier t := by
    rw [← Measure.finsetSum_apply,occupied_absolute_measure_sum Q hQ]
  simp only [he Q₁ hQ₁,he Q₂ hQ₂,Fin.prod_univ_four]
  dsimp [ρs]
  ring
theorem angularFourCellMeasure_lintegral_split (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (A B : CellPath) (n : ℕ) (F : (Fin 4 → Plane) → ℝ≥0∞) :
    (∫⁻ x, F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν (A,B) (A,B)) =
      ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
          ∫⁻ x, F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col := by
  rw [angularFourCellMeasure_split Q₁ Q₂ hQ₁ hQ₂ ρ ν A B n]
  simp only [lintegral_finsetSum_measure]
theorem angularFourCellMeasure_positive_rebin (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : 0 < Q₁.side) (hQ₂ : 0 < Q₂.side)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (A B : CellPath) (h b : ℕ) (F : (Fin 4 → Plane) → ℝ≥0∞) :
    (∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h,
      ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h,
        ∫⁻ x, F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col) =
    ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B b,
      ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B b,
        ∫⁻ x, F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col := by
  rw [← angularFourCellMeasure_lintegral_split Q₁ Q₂ hQ₁ hQ₂,
    ← angularFourCellMeasure_lintegral_split Q₁ Q₂ hQ₁ hQ₂]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ComparablePositiveRebin
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
open scoped Classical
public def angularSeparated (Q₁ Q₂ : DyadicSquare) (b : ℕ)
    (row col : CellPath × CellPath) : Prop :=
  (100*(2:ℝ)^(-(b:ℝ)) ≤ dist (Q₁.descendant row.1).center (Q₁.descendant col.1).center ∧
    dist (Q₁.descendant row.1).center (Q₁.descendant col.1).center ≤ 2000*(2:ℝ)^(-(b:ℝ))) ∧
  (100*(2:ℝ)^(-(b:ℝ)) ≤ dist (Q₂.descendant row.2).center (Q₂.descendant col.2).center ∧
    dist (Q₂.descendant row.2).center (Q₂.descendant col.2).center ≤ 2000*(2:ℝ)^(-(b:ℝ)))
theorem angular_shell_lintegral_zero_of_not_separated (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (b : ℕ) (row col : CellPath × CellPath)
    (hr : row ∈ (dyadicPaths b) ×ˢ (dyadicPaths b))
    (hc : col ∈ (dyadicPaths b) ×ˢ (dyadicPaths b))
    (hn : ¬ angularSeparated Q₁ Q₂ b row col) (F : (Fin 4 → Plane) → ℝ≥0∞) :
    (∫⁻ x in angularLengthShell b, F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col) = 0 := by
  let ρs : Fin 4 → Measure Plane := ![ρ,ρ,ν,ν]
  let : ∀ i, IsFiniteMeasure (ρs i) := by intro i; fin_cases i <;> dsimp [ρs] <;> infer_instance
  let X : Fin 4 → Set Plane := ![(Q₁.descendant row.1).carrier,(Q₁.descendant col.1).carrier,
    (Q₂.descendant row.2).carrier,(Q₂.descendant col.2).carrier]
  have hae := graph_four_spatial_ae_carrier ρs X
    (by intro i; fin_cases i <;> exact DyadicSquare.measurable _)
  rw [← lintegral_indicator (measurable_angularLengthShell b)]
  calc
    _ = ∫⁻ _ : Fin 4 → Plane, 0 ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col := by
      apply lintegral_congr_ae
      filter_upwards [hae] with x hx
      apply Set.indicator_of_notMem
      intro hs
      have hl := angularLengthShell_lengths b hs
      apply hn
      constructor
      · exact comparable_dyadic_cells_strong_separation Q₁ Q₁ hQ₁ hQ₁ b row.1 col.1
          ((mem_dyadicPaths b _).mp (Finset.mem_product.mp hr).1)
          ((mem_dyadicPaths b _).mp (Finset.mem_product.mp hc).1)
          (hx 0) (hx 1) hl.1.1 hl.1.2
      · exact comparable_dyadic_cells_strong_separation Q₂ Q₂ hQ₂ hQ₂ b row.2 col.2
          ((mem_dyadicPaths b _).mp (Finset.mem_product.mp hr).2)
          ((mem_dyadicPaths b _).mp (Finset.mem_product.mp hc).2)
          (hx 2) (hx 3) hl.2.1 hl.2.2
    _ = 0 := by simp
theorem angular_shell_positive_rebin (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (A B : CellPath) (a h n : ℕ) (hA : A.length = a) (hB : B.length = a)
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop)
    (F : (Fin 4 → Plane) → ℝ≥0∞) :
    (∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h,
      ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h,
        if G row col then
          ∫⁻ x in angularLengthShell (a+n), F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col
        else 0) ≤
    ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
      ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        if angularSeparated Q₁ Q₂ (a+n) row col then
          ∫⁻ x in angularLengthShell (a+n), F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col
        else 0 := by
  have hp₁ : 0 < Q₁.side := by rw [hQ₁]; norm_num
  have hp₂ : 0 < Q₂.side := by rw [hQ₂]; norm_num
  calc
    _ ≤ ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h,
        ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h,
          ∫⁻ x in angularLengthShell (a+n), F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col := by
      apply Finset.sum_le_sum
      intro row _
      apply Finset.sum_le_sum
      intro col _
      split_ifs <;> simp
    _ = ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
          ∫⁻ x in angularLengthShell (a+n), F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col := by
      simp_rw [← lintegral_indicator (measurable_angularLengthShell (a+n))]
      exact angularFourCellMeasure_positive_rebin Q₁ Q₂ hp₁ hp₂ ρ ν A B h n _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro row hr
      apply Finset.sum_congr rfl
      intro col hc
      by_cases hs : angularSeparated Q₁ Q₂ (a+n) row col
      · simp [hs]
      · simp only [hs,↓reduceIte]
        exact angular_shell_lintegral_zero_of_not_separated Q₁ Q₂ hQ₁ hQ₂ ρ ν (a+n) row col
          (sourceProductVertices_subset Q₁ Q₂ ρ ν A B a n hA hB hr)
          (sourceProductVertices_subset Q₁ Q₂ ρ ν A B a n hA hB hc) hs F
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PositiveDistanceRebinBound
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
open scoped Classical
namespace PositiveDistanceData
public abbrev atCells (d : PositiveDistanceData) (X Y : CellPath) : PositiveDistanceData :=
  {d with X := X, Y := Y}
theorem angularFourCellMeasure_eq (d e : PositiveDistanceData) (row col : CellPath × CellPath) :
    angularFourCellMeasure d.Q e.Q d.ρ e.ρ row col =
      Measure.pi (fourCells (d.atCells row.1 col.1) (e.atCells row.2 col.2)) := by
  unfold angularFourCellMeasure
  congr 1
  funext j
  fin_cases j <;> rfl
theorem cell_shell_positive_kernel_max (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (ht : d.t = e.t) (hn : d.normalization = e.normalization)
    (row col : CellPath × CellPath) (b : ℕ) :
    ENNReal.ofReal ((2:ℝ)^(-((d.t:ℝ)-d.a))) *
      (∫⁻ x in angularLengthShell b,
        (fourPairGood d.good e.good).indicator (distanceDifferenceKernel d.t) x
          ∂angularFourCellMeasure d.Q e.Q d.ρ e.ρ row col) ≤
      binKernelConstant * ENNReal.ofReal (d.levelMass^4*(2:ℝ)^(-2*((d.t:ℝ)-d.a))) *
        max (d.atCells row.1 col.1).coincidence (e.atCells row.2 col.2).coincidence := by
  let D := d.atCells row.1 col.1
  let E := e.atCells row.2 col.2
  let T := fourSpatialPairEquiv.symm ⁻¹' angularLengthShell b
  have hT : MeasurableSet T := (measurable_angularLengthShell b).preimage fourSpatialPairEquiv.symm.measurable
  have he : fourPairGood d.good e.good ∩ angularLengthShell b =
      fourSpatialPairEquiv ⁻¹' (T ∩ (D.good ×ˢ E.good)) := by
    ext x
    simp only [T,D,E,good,fourPairGood,mem_inter_iff,mem_preimage,
      MeasurableEquiv.symm_apply_apply]
    exact and_comm
  rw [lintegral_indicator (measurable_fourPairGood d.measurable_good e.measurable_good),
    Measure.restrict_restrict (measurable_fourPairGood d.measurable_good e.measurable_good),
    he,angularFourCellMeasure_eq]
  simpa only [D,E,atCells,levelMass,distanceDifferenceKernel,Real.rpow_natCast] using
    original_spatial_kernel_max D E ht hn T hT
theorem rebinned_positive_kernel_max (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (ht : d.t = e.t) (hn : d.normalization = e.normalization)
    (A B : CellPath) (n b : ℕ) :
    ENNReal.ofReal ((2:ℝ)^(-((d.t:ℝ)-d.a))) *
      (∑ row ∈ sourceProductVertices d.Q e.Q d.ρ e.ρ A B n,
        ∑ col ∈ sourceProductVertices d.Q e.Q d.ρ e.ρ A B n,
          if angularSeparated d.Q e.Q b row col then
            ∫⁻ x in angularLengthShell b,
              (fourPairGood d.good e.good).indicator (distanceDifferenceKernel d.t) x
                ∂angularFourCellMeasure d.Q e.Q d.ρ e.ρ row col
          else 0) ≤
    (binKernelConstant * ENNReal.ofReal (d.levelMass^4*(2:ℝ)^(-2*((d.t:ℝ)-d.a)))) *
      ∑ row ∈ sourceProductVertices d.Q e.Q d.ρ e.ρ A B n,
        ∑ col ∈ sourceProductVertices d.Q e.Q d.ρ e.ρ A B n,
          if angularSeparated d.Q e.Q b row col then
            max (d.atCells row.1 col.1).coincidence (e.atCells row.2 col.2).coincidence
          else 0 := by
  simp only [Finset.mul_sum,mul_ite,mul_zero]
  apply Finset.sum_le_sum
  intro row hr
  apply Finset.sum_le_sum
  intro col hc
  by_cases hs : angularSeparated d.Q e.Q b row col
  · simpa only [hs,↓reduceIte] using cell_shell_positive_kernel_max d e ht hn row col b
  · simp [hs]
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.ComparableCellCounting
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped Classical
theorem dyadic_two_thousand_neighbors (Q : DyadicSquare) (hQ : Q.side = 1)
    (p : ℕ) (x : Plane) :
    (((dyadicPaths p).filter (fun c => dist x (Q.descendant c).center ≤ 2000/(2:ℝ)^p)).card : ℝ) ≤ 16032016 := by
  classical
  have hpos : 0 < Q.side := by rw [hQ]; norm_num
  have hsub : (dyadicPaths p).filter (fun c => dist x (Q.descendant c).center ≤ 2000/(2:ℝ)^p) ⊆
      cellsMeeting Q p x (2001/(2:ℝ)^p) := by
    intro c hc
    obtain ⟨hc,hb⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨hc,(Q.descendant c).center,
      (Q.descendant c).center_mem (Q.descendant_side_pos hpos c),?_⟩
    rw [mem_ball,dist_comm]
    exact hb.trans_lt (div_lt_div_of_pos_right (by norm_num) (by positivity))
  have hh := dyadic_scaled_ball_card_le Q hpos p x (C₀ := 2001) (by norm_num)
    (r := 2001/(2:ℝ)^p) (by rw [hQ]; ring_nf; exact le_rfl)
  norm_num at hh
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by exact_mod_cast hh)
theorem angularSeparated_degree_real (Q₁ Q₂ : DyadicSquare) (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1)
    (p : ℕ) (C : Finset (CellPath × CellPath))
    (hC : C ⊆ (dyadicPaths p) ×ˢ (dyadicPaths p)) (row : CellPath × CellPath) :
    ((C.filter (angularSeparated Q₁ Q₂ p row)).card : ℝ) ≤ 257025537024256 := by
  classical
  let S₁ := (dyadicPaths p).filter (fun c =>
    dist (Q₁.descendant row.1).center (Q₁.descendant c).center ≤ 2000/(2:ℝ)^p)
  let S₂ := (dyadicPaths p).filter (fun c =>
    dist (Q₂.descendant row.2).center (Q₂.descendant c).center ≤ 2000/(2:ℝ)^p)
  have hsub : C.filter (angularSeparated Q₁ Q₂ p row) ⊆ S₁ ×ˢ S₂ := by
    intro col hc
    obtain ⟨hc,hnear⟩ := Finset.mem_filter.mp hc
    simp only [angularSeparated,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,← div_eq_mul_inv] at hnear
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp (hC hc)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨h1,hnear.1.2⟩,
      Finset.mem_filter.mpr ⟨h2,hnear.2.2⟩⟩
  have h1 := dyadic_two_thousand_neighbors Q₁ hQ₁ p (Q₁.descendant row.1).center
  have h2 := dyadic_two_thousand_neighbors Q₂ hQ₂ p (Q₂.descendant row.2).center
  have hh := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)
  rw [Finset.card_product,Nat.cast_mul] at hh
  exact hh.trans (by nlinarith [mul_le_mul h1 h2 (Nat.cast_nonneg S₂.card) (by norm_num : (0:ℝ) ≤ 16032016)])
theorem angularSeparated_degree (Q₁ Q₂ : DyadicSquare) (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1)
    (p : ℕ) (C : Finset (CellPath × CellPath))
    (hC : C ⊆ (dyadicPaths p) ×ˢ (dyadicPaths p)) (row : CellPath × CellPath) :
    (C.filter (angularSeparated Q₁ Q₂ p row)).card ≤ 257025537024256 := by
  exact_mod_cast angularSeparated_degree_real Q₁ Q₂ hQ₁ hQ₂ p C hC row
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.SeparatedDistanceMaximum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
open scoped Classical
theorem filtered_pair_sum_le_degree {α : Type*} [DecidableEq α]
    (C : Finset α) (R : α → α → Prop) [DecidableRel R]
    (W : α → α → ℝ≥0∞) (degree : ℕ)
    (hd : ∀ row ∈ C, (C.filter (R row)).card ≤ degree) :
    (∑ row ∈ C, ∑ col ∈ C, if R row col then W row col else 0) ≤
      (C.card:ℝ≥0∞)*(degree:ℝ≥0∞)*
        ((C ×ˢ C).filter (fun z => R z.1 z.2)).sup (fun z => W z.1 z.2) := by
  let U := ((C ×ˢ C).filter (fun z => R z.1 z.2)).sup (fun z => W z.1 z.2)
  have hrow (row : α) (hr : row ∈ C) :
      (∑ col ∈ C, if R row col then W row col else 0) ≤ (degree:ℝ≥0∞)*U := by
    rw [← Finset.sum_filter]
    have hle (col : α) (hc : col ∈ C.filter (R row)) : W row col ≤ U := by
      exact Finset.le_sup (s := (C ×ˢ C).filter (fun z => R z.1 z.2))
        (b := (row,col)) (f := fun z => W z.1 z.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr,(Finset.mem_filter.mp hc).1⟩,
          (Finset.mem_filter.mp hc).2⟩)
    have hh := Finset.sum_le_sum hle
    rw [Finset.sum_const,nsmul_eq_mul] at hh
    have hhdeg : ((C.filter (R row)).card:ℝ≥0∞) ≤ (degree:ℝ≥0∞) := Nat.cast_le.mpr (hd row hr)
    exact hh.trans (mul_le_mul_left hhdeg U)
  have hh := Finset.sum_le_sum hrow
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_assoc,U] using hh
namespace PositiveDistanceData
public noncomputable def separatedMaximum (d e : PositiveDistanceData)
    (C : Finset (CellPath × CellPath)) (b : ℕ) : ℝ≥0∞ :=
  ((C ×ˢ C).filter (fun z => angularSeparated d.Q e.Q b z.1 z.2)).sup
    (fun z => max (d.atCells z.1.1 z.2.1).coincidence (e.atCells z.1.2 z.2.2).coincidence)
theorem separatedMaximum_ne_top (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (C : Finset (CellPath × CellPath)) (b : ℕ) : d.separatedMaximum e C b ≠ ⊤ := by
  apply ne_of_lt
  apply Finset.sup_lt_iff (by simp : (⊥ : ℝ≥0∞) < ⊤) |>.mpr
  intro z hz
  exact max_lt (lt_top_iff_ne_top.mpr (coincidence_ne_top _))
    (lt_top_iff_ne_top.mpr (coincidence_ne_top _))
theorem separated_sum_le_degree (d e : PositiveDistanceData)
    (b : ℕ) (C : Finset (CellPath × CellPath)) (degree : ℕ)
    (hdegree : ∀ row ∈ C, (C.filter (angularSeparated d.Q e.Q b row)).card ≤ degree) :
    (∑ row ∈ C, ∑ col ∈ C, if angularSeparated d.Q e.Q b row col then
      max (d.atCells row.1 col.1).coincidence (e.atCells row.2 col.2).coincidence else 0) ≤
      (C.card : ℝ≥0∞)*(degree:ℝ≥0∞)*d.separatedMaximum e C b := by
  exact filtered_pair_sum_le_degree C (angularSeparated d.Q e.Q b)
    (fun row col => max (d.atCells row.1 col.1).coincidence (e.atCells row.2 col.2).coincidence) degree hdegree
theorem separated_sum_le_maximum (d e : PositiveDistanceData)
    (hQ : d.Q.side = 1) (hQ' : e.Q.side = 1) (b : ℕ)
    (C : Finset (CellPath × CellPath)) (hC : C ⊆ (dyadicPaths b) ×ˢ (dyadicPaths b)) :
    (∑ row ∈ C, ∑ col ∈ C, if angularSeparated d.Q e.Q b row col then
      max (d.atCells row.1 col.1).coincidence (e.atCells row.2 col.2).coincidence else 0) ≤
      (C.card : ℝ≥0∞)*257025537024256*d.separatedMaximum e C b := by
  simpa only [Nat.cast_ofNat] using separated_sum_le_degree d e b C 257025537024256
    (fun row _ => angularSeparated_degree d.Q e.Q hQ hQ' b C hC row)
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryPairSupport
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate Topology
 theorem normalizedStationaryJet_support (j : ℕ) (f : ℝ → ℂ) (θ Λ : ℝ)
    (hn : normalizedStationaryJet j f θ Λ ≠ 0) : θ ∈ tsupport f := by
  have hd : directStationaryOperator j f θ ≠ 0 := by
    intro hz
    exact hn (by simp [normalizedStationaryJet,hz])
  apply (directStationaryExpr j).apply_tsupport f
  apply subset_tsupport
  simpa only [Function.mem_support,directStationaryExpr_apply] using hd
 theorem signedStationaryJet_support (plus : Bool) (j : ℕ) (f : ℝ → ℂ) (θ Λ : ℝ)
    (hn : signedStationaryJet plus j f θ Λ ≠ 0) :
    (if plus then θ else θ+Real.pi) ∈ tsupport f := by
  cases plus
  · simp only [signedStationaryJet,Bool.false_eq_true,↓reduceIte,map_ne_zero] at hn
    have hh := normalizedStationaryJet_support j (fun t => conj (f (t+Real.pi))) θ Λ hn
    have hc : tsupport (fun t => conj (f (t+Real.pi))) ⊆ tsupport (fun t => f (t+Real.pi)) :=
      tsupport_comp_subset (show conj (0:ℂ) = 0 by simp) _
    exact tsupport_comp_subset_preimage f (continuous_id.add continuous_const) (hc hh)
  · simp only [signedStationaryJet,↓reduceIte] at hn ⊢
    exact normalizedStationaryJet_support j f θ Λ hn
 theorem inheritedCircleSymbol_mask_support {ι : Type*} (S : Finset ι)
    (b : ι → PolicyDescriptor) (k : ι → ℕ) (Q : DyadicSquare) (ρ : Measure Plane)
    (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ) (h : Plane → ℂ) (x : Plane) :
    tsupport (fun θ => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection θ)) ⊆
      tsupport (inheritedMaskProduct S b k Q ρ m N lam sig J i (fun _ => x)) := by
  apply closure_mono
  intro θ ht
  simp only [Function.mem_support,inheritedCircleSymbol_comp] at ht ⊢
  intro hz
  exact ht (by simp [hz])
 theorem pair_tsupport_left_right (f g : ℝ → ℂ) :
    tsupport (fun t => f t*conj (g t)) ⊆ tsupport f ∩ tsupport g := by
  exact subset_inter tsupport_mul_subset_left
    (tsupport_mul_subset_right.trans (tsupport_comp_subset (show conj (0:ℂ) = 0 by simp) g))
 theorem uniform_actual_pair_jet_good {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {ι : Type} [DecidableEq ι],
    ∀ (S : Finset ι) (b : ι → PolicyDescriptor) (k : ι → ℕ),
    ∀ Q : DyadicSquare, Q.side = 1 → ∀ (ρ : Measure Plane) (m : ℝ → ℝ)
    (lam : ℝ) (i : ℕ) (h : Plane → ℂ) (x y : Plane) (plus : Bool) (j : ℕ) (θ Λ : ℝ),
    let f := fun t => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection t) *
      conj (inheritedCircleSymbol S b k Q ρ m N lam sig J i h y (sourceUnitDirection t))
    signedStationaryJet plus j f θ Λ ≠ 0 →
    ∀ a ∈ S, ValidDescriptor N (b a) →
    ∀ Px Py : CellPath,
    Px ∈ occupiedAnchorPaths Q ρ (descriptorAnchor (b a)) →
    Py ∈ occupiedAnchorPaths Q ρ (descriptorAnchor (b a)) →
    x ∈ (Q.descendant Px).carrier → y ∈ (Q.descendant Py).carrier →
    sourceUnitDirection θ ∈ descriptorGoodSet Q ρ m N lam sig J (i+1) Px (b a) ∧
    sourceUnitDirection θ ∈ descriptorGoodSet Q ρ m N lam sig J (i+1) Py (b a) := by
  obtain ⟨N₀,h₀⟩ := uniform_inheritedMaskProduct_support hsig hJ
  refine ⟨N₀,?_⟩
  intro N hN ι inst S b k Q hQ ρ m lam i h x y plus j θ Λ f hn a ha hb Px Py hPx hPy hx hy
  have ht := signedStationaryJet_support plus j f θ Λ hn
  have hpair := pair_tsupport_left_right
    (fun t => inheritedCircleSymbol S b k Q ρ m N lam sig J i h x (sourceUnitDirection t))
    (fun t => inheritedCircleSymbol S b k Q ρ m N lam sig J i h y (sourceUnitDirection t)) ht
  have hmx := inheritedCircleSymbol_mask_support S b k Q ρ m N lam sig J i h x hpair.1
  have hmy := inheritedCircleSymbol_mask_support S b k Q ρ m N lam sig J i h y hpair.2
  have hgx := h₀ N hN S b k Q hQ ρ m lam i (fun _ => x) 0 a ha hb Px hPx hx
  have hgy := h₀ N hN S b k Q hQ ρ m lam i (fun _ => y) 0 a ha hb Py hPy hy
  simp only [iteratedDeriv_zero] at hgx hgy
  have hh := And.intro (hgx hmx) (hgy hmy)
  change sourceUnitDirection (if plus then θ else θ+Real.pi) ∈
      descriptorGoodSet Q ρ m N lam sig J (i+1) Px (b a) ∧
    sourceUnitDirection (if plus then θ else θ+Real.pi) ∈
      descriptorGoodSet Q ρ m N lam sig J (i+1) Py (b a) at hh
  cases plus
  · simpa only [Bool.false_eq_true,↓reduceIte,sourceUnitDirection_add_pi,
      descriptorGoodSet_antipodal] using hh
  · simpa only [↓reduceIte] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.PositiveDistanceJetSupport
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ComplexConjugate
theorem endpointDescriptorGood_of_occupied (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) (m : ℝ → ℝ) (N : ℕ) (lam sig : ℝ) (J i : ℕ)
    (d : PolicyDescriptor) (x : Plane) (dir : UnitCircle) (P : CellPath)
    (hP : P ∈ occupiedAnchorPaths Q ρ (descriptorAnchor d))
    (hx : x ∈ (Q.descendant P).carrier)
    (hg : dir ∈ descriptorGoodSet Q ρ m N lam sig J i P d) :
    (x,dir) ∈ endpointDescriptorGood Q ρ m N lam sig J i d := by
  intro P' hP' hx'
  have hlen := (mem_dyadicPaths _ P).mp (Finset.mem_filter.mp hP).1
  have hlen' := (mem_dyadicPaths _ P').mp hP'
  have he : P' = P := by
    by_contra hne
    exact Set.disjoint_left.mp (Q.descendants_disjoint hQ (hlen'.trans hlen.symm) hne) hx' hx
  simpa only [he] using hg
theorem ae_all_occupied_pair (Q : DyadicSquare) (ρ : Measure Plane) [SFinite ρ]
    (hcarry : ρ Q.carrierᶜ = 0) :
    ∀ᵐ z ∂ρ.prod ρ, ∀ n : ℕ,
      (∃ P ∈ occupiedAnchorPaths Q ρ n, z.1 ∈ (Q.descendant P).carrier) ∧
      (∃ P ∈ occupiedAnchorPaths Q ρ n, z.2 ∈ (Q.descendant P).carrier) := by
  have ha : ∀ᵐ x ∂ρ, ∀ n : ℕ,
      ∃ P ∈ occupiedAnchorPaths Q ρ n, x ∈ (Q.descendant P).carrier :=
    ae_all_iff.mpr (fun n => ae_occupied_anchor Q ρ hcarry n)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae ha] with z hz₁ hz₂
  exact fun n => ⟨hz₁ n,hz₂ n⟩
theorem uniform_actual_pair_minimal_good {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare), Q.side = 1 →
    ∀ (ρ : Measure Plane) [SFinite ρ], ρ Q.carrierᶜ = 0 →
    ∀ (m : ℝ → ℝ) (q a₀ t₀ a b v : ℕ), 0 < q → a₀ ≤ b → v ≤ t₀ →
    a ≤ b → v ≤ N →
    ∀ (S : Finset PolicyDescriptor) (k : PolicyDescriptor → ℕ),
    remainingPolicyDescriptors (fun n => m n-(n:ℝ)/(N:ℝ)) N q a₀ t₀ a ⊆ S →
    ∀ (lam : ℝ) (i : ℕ) (h : Plane → ℂ),
    ∀ᵐ z ∂ρ.prod ρ, ∀ (plus : Bool) (j : ℕ) (θ Λ : ℝ),
    sourceRadialUnit z.2 z.1 = sourceUnitDirection θ →
    signedStationaryJet plus j
      (fun t => inheritedCircleSymbol S id k Q ρ m N lam sig J i h z.1 (sourceUnitDirection t) *
        conj (inheritedCircleSymbol S id k Q ρ m N lam sig J i h z.2 (sourceUnitDirection t))) θ Λ ≠ 0 →
    z ∈ positiveDistanceGoodSet Q ρ m N q b v lam sig J (i+1) := by
  obtain ⟨N₀,h₀⟩ := uniform_actual_pair_jet_good hsig hJ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ _ hcarry m q a₀ t₀ a b v hq hl hr hab hv S k hS lam i h
  have hmin := (minimal_policy_list_survives (fun n => m n-(n:ℝ)/(N:ℝ))
    hq hl hr hab).trans hS
  filter_upwards [ae_all_occupied_pair Q ρ hcarry] with z hz
  intro plus j θ Λ hdir hn d hd
  obtain ⟨⟨Px,hPx,hx⟩,⟨Py,hPy,hy⟩⟩ := hz (descriptorAnchor d)
  have hg := h₀ N hN S id k Q hQ ρ m lam i h z.1 z.2 plus j θ Λ hn d (hmin hd)
    (policyDescriptor_valid _ hq hv hd) Px Py hPx hPy hx hy
  have hQpos : 0 < Q.side := by rw [hQ]; norm_num
  rw [← hdir] at hg
  exact ⟨endpointDescriptorGood_of_occupied Q hQpos ρ m N lam sig J (i+1) d z.1 _ Px hPx hx hg.1,
    endpointDescriptorGood_of_occupied Q hQpos ρ m N lam sig J (i+1) d z.2 _ Py hPy hy hg.2⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.StationaryApproximantSupport
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ComplexConjugate
theorem signedStationaryJet_comp_add_const (plus : Bool) (j : ℕ) (f : ℝ → ℂ) (θ Λ : ℝ) :
    signedStationaryJet plus j (fun t => f (t+θ)) 0 Λ = signedStationaryJet plus j f θ Λ := by
  cases plus <;> simp only [signedStationaryJet,normalizedStationaryJet,directStationaryOperator,
    Bool.false_eq_true,↓reduceIte,add_zero]
  congr 3
  congr 1
  funext t
  rw [add_right_comm]
theorem angularPairStationary_eq_zero_of_jets (β : Plane → UnitCircle → ℂ)
    (x y : Plane) (hd : 0 < ‖x-y‖) (r : ℝ) (hr : 0 < r) (n : ℕ)
    (hβ : ∀ z, ContDiff ℝ ∞ (fun t => β z (sourceUnitDirection t)))
    (hz : ∀ plus j, signedStationaryJet plus j
      (fun t => β x (sourceUnitDirection t)*conj (β y (sourceUnitDirection t)))
      (angularPairAngle x y) (r*‖x-y‖) = 0) :
    angularPairStationary β n x y r = 0 := by
  let f := fun t => β x (sourceUnitDirection t)*conj (β y (sourceUnitDirection t))
  have hf : ContDiff ℝ ∞ f := (hβ x).mul (Complex.conjCLE.contDiff.comp (hβ y))
  change fullCircleStationaryExpansion (r*‖x-y‖) (fun t => f (t+angularPairAngle x y)) n = 0
  rw [fullCircleStationaryExpansion_sum
    (show ContDiff ℝ ∞ (fun t => f (t+angularPairAngle x y)) from
      hf.comp (contDiff_id.add contDiff_const)) (mul_pos hr hd)]
  apply Finset.sum_eq_zero
  intro pair _
  simp only [signedStationaryTerm,signedStationaryJet_comp_add_const]
  rw [show signedStationaryJet pair.1 pair.2 f (angularPairAngle x y) (r*‖x-y‖) = 0 from hz _ _]
  exact mul_zero _
theorem uniform_actual_pair_approximant_good {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare), Q.side = 1 →
    ∀ (ρ : Measure Plane) [SFinite ρ], ρ Q.carrierᶜ = 0 →
    ∀ (m : ℝ → ℝ) (q a₀ t₀ a b v : ℕ), 0 < q → a₀ ≤ b → v ≤ t₀ →
    a ≤ b → v ≤ N →
    ∀ (S : Finset PolicyDescriptor) (k : PolicyDescriptor → ℕ),
    remainingPolicyDescriptors (fun n => m n-(n:ℝ)/(N:ℝ)) N q a₀ t₀ a ⊆ S →
    ∀ (lam : ℝ) (i : ℕ) (h : Plane → ℂ),
    ∀ᵐ z ∂ρ.prod ρ, ∀ (n : ℕ) (r : ℝ), 0 < r → z.1 ≠ z.2 →
    angularPairStationary (inheritedCircleSymbol S id k Q ρ m N lam sig J i h) n z.1 z.2 r ≠ 0 →
    z ∈ positiveDistanceGoodSet Q ρ m N q b v lam sig J (i+1) := by
  obtain ⟨N₀,h₀⟩ := uniform_actual_pair_minimal_good hsig hJ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ _ hcarry m q a₀ t₀ a b v hq hl hr hab hv S k hS lam i h
  filter_upwards [h₀ N hN Q hQ ρ hcarry m q a₀ t₀ a b v hq hl hr hab hv S k hS lam i h]
    with z hz
  intro n r hpos hne hn
  by_contra hbad
  apply hn
  apply angularPairStationary_eq_zero_of_jets _ _ _ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) r hpos n
    (inheritedCircleSymbol_contDiff _ _ _ _ (by rw [hQ]; norm_num) _ _ _ _ _ _ _ _)
  intro plus j
  by_contra hj
  apply hbad
  exact hz plus j (angularPairAngle z.1 z.2) _
    (sourceUnitDirection_sourceAngle (sourceRadialUnit z.2 z.1)).symm hj
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.FourStationarySupport
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem pair_ae_four_restrictions (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (X : Fin 4 → Set Plane) (P Q : Plane × Plane → Prop)
    (hP : ∀ᵐ z ∂ρ.prod ρ, P z) (hQ : ∀ᵐ z ∂ν.prod ν, Q z) :
    ∀ᵐ x ∂Measure.pi (fun i => (![ρ,ρ,ν,ν] i).restrict (X i)),
      P (x 0,x 1) ∧ Q (x 2,x 3) := by
  let μ : Fin 4 → Measure Plane := fun i => (![ρ,ρ,ν,ν] i).restrict (X i)
  let : ∀ i, IsFiniteMeasure (μ i) := by
    intro i; fin_cases i <;> dsimp [μ] <;> infer_instance
  have hP' : ∀ᵐ z ∂(μ 0).prod (μ 1), P z :=
    (ae_mono (Measure.prod_mono (μ' := ρ) (ν' := ρ) Measure.restrict_le_self Measure.restrict_le_self)) hP
  have hQ' : ∀ᵐ z ∂(μ 2).prod (μ 3), Q z :=
    (ae_mono (Measure.prod_mono (μ' := ν) (ν' := ν) Measure.restrict_le_self Measure.restrict_le_self)) hQ
  have hpq : ∀ᵐ z ∂((μ 0).prod (μ 1)).prod ((μ 2).prod (μ 3)), P z.1 ∧ Q z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hP',
      Measure.quasiMeasurePreserving_snd.ae hQ'] with z hz₁ hz₂
    exact ⟨hz₁,hz₂⟩
  exact (measurePreserving_fourSpatialPair μ).quasiMeasurePreserving.ae hpq
theorem stationary_spatial_good_of_pair_good (β γ : Plane → UnitCircle → ℂ)
    (G H : Set (Plane × Plane)) (x : Fin 4 → Plane)
    (hβ : ∀ n r, 0 < r → x 0 ≠ x 1 → angularPairStationary β n (x 0) (x 1) r ≠ 0 → (x 0,x 1) ∈ G)
    (hγ : ∀ n r, 0 < r → x 2 ≠ x 3 → angularPairStationary γ n (x 2) (x 3) r ≠ 0 → (x 2,x 3) ∈ H)
    {Ψ : ℝ → ℝ} (hs : ∀ t, Ψ t ≠ 0 → 0 < t) (n : ℕ) (v : ℝ)
    (hx : x 0 ≠ x 1) (hy : x 2 ≠ x 3)
    (hn : angularStationarySpatialKernel β γ n v Ψ x ≠ 0) :
    (x 0,x 1) ∈ G ∧ (x 2,x 3) ∈ H := by
  by_contra hbad
  apply hn
  unfold angularStationarySpatialKernel
  have hz : (∫ r : ℝ, Ψ (r/(2:ℝ)^v) •
      (angularPairStationary β n (x 0) (x 1) r * angularPairStationary γ n (x 2) (x 3) r)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with r
    by_cases hp : Ψ (r/(2:ℝ)^v) = 0
    · simp [hp]
    · have hr : 0 < r := (div_pos_iff.mp (hs _ hp)).resolve_right (fun hz => (not_lt_of_ge (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) v)) hz.2) |>.1
      by_contra hne
      apply hbad
      constructor
      · apply hβ n r hr hx
        intro hz
        exact hne (by simp [hz])
      · apply hγ n r hr hy
        intro hz
        exact hne (by simp [hz])
  rw [hz,smul_zero]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualFourStationarySupport
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem uniform_actual_four_approximant_good {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : Fin 2 → DyadicSquare), (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)],
    (∀ l, ρ l (Q l).carrierᶜ = 0) →
    ∀ (m : Fin 2 → ℝ → ℝ) (q a₀ t₀ a b v : ℕ), 0 < q → a₀ ≤ b → v ≤ t₀ →
    a ≤ b → v ≤ N →
    ∀ (S : Fin 2 → Finset PolicyDescriptor) (k : Fin 2 → PolicyDescriptor → ℕ),
    (∀ l, remainingPolicyDescriptors (fun n => m l n-(n:ℝ)/(N:ℝ)) N q a₀ t₀ a ⊆ S l) →
    ∀ (lam : Fin 2 → ℝ) (i : Fin 2 → ℕ) (h : Fin 2 → Plane → ℂ) (X : Fin 4 → Set Plane),
    let β := fun l => inheritedCircleSymbol (S l) id (k l) (Q l) (ρ l) (m l) N (lam l) sig J (i l) (h l)
    ∀ᵐ x ∂Measure.pi (fun j => (![ρ 0,ρ 0,ρ 1,ρ 1] j).restrict (X j)),
    ∀ (n : ℕ) (w : ℝ) (Ψ : ℝ → ℝ), (∀ t, Ψ t ≠ 0 → 0 < t) →
    x 0 ≠ x 1 → x 2 ≠ x 3 → angularStationarySpatialKernel (β 0) (β 1) n w Ψ x ≠ 0 →
    (x 0,x 1) ∈ positiveDistanceGoodSet (Q 0) (ρ 0) (m 0) N q b v (lam 0) sig J (i 0+1) ∧
    (x 2,x 3) ∈ positiveDistanceGoodSet (Q 1) (ρ 1) (m 1) N q b v (lam 1) sig J (i 1+1) := by
  obtain ⟨N₀,h₀⟩ := uniform_actual_pair_approximant_good hsig hJ
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ inst hcarry m q a₀ t₀ a b v hq hl hr hab hv S k hS lam i h X
  have hp (l : Fin 2) := h₀ N hN (Q l) (hQ l) (ρ l) (hcarry l) (m l)
    q a₀ t₀ a b v hq hl hr hab hv (S l) (k l) (hS l) (lam l) (i l) (h l)
  have hh := pair_ae_four_restrictions (ρ 0) (ρ 1) X _ _ (hp 0) (hp 1)
  filter_upwards [hh] with x hx
  intro n w Ψ hs hx₁ hx₂ hn
  exact stationary_spatial_good_of_pair_good _ _ _ _ x hx.1 hx.2 hs n w hx₁ hx₂ hn
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ComparableComplexRebin
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
open scoped Classical
theorem angular_complex_shell_rebin (Q₁ Q₂ : DyadicSquare)
    (hQ₁ : Q₁.side = 1) (hQ₂ : Q₂.side = 1)
    (ρ ν : Measure Plane) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (A B : CellPath) (a h n : ℕ) (hA : A.length = a) (hB : B.length = a)
    (G : (CellPath × CellPath) → (CellPath × CellPath) → Prop)
    (F : (Fin 4 → Plane) → ℂ) (K : (Fin 4 → Plane) → ℝ≥0∞)
    (T : Set (Fin 4 → Plane)) (hT : MeasurableSet T) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hb : ∀ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h,
      ∀ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h, G row col →
      ∀ᵐ x ∂(angularFourCellMeasure Q₁ Q₂ ρ ν row col).restrict (angularLengthShell (a+n)),
        ‖F x‖ₑ ≤ c*K x)
    (hs : ∀ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h,
      ∀ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h, G row col →
      ∀ᵐ x ∂(angularFourCellMeasure Q₁ Q₂ ρ ν row col).restrict (angularLengthShell (a+n)),
        F x ≠ 0 → x ∈ T) :
    ‖∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h,
      ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h,
        if G row col then
          ∫ x in angularLengthShell (a+n), F x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col
        else 0‖ₑ ≤
    c * ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
      ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B n,
        if angularSeparated Q₁ Q₂ (a+n) row col then
          ∫⁻ x in angularLengthShell (a+n), T.indicator K x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col
        else 0 := by
  apply (enorm_sum_le _ _).trans
  calc
    _ ≤ ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h,
        ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h,
          if G row col then c *
            ∫⁻ x in angularLengthShell (a+n), T.indicator K x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col
          else 0 := by
      apply Finset.sum_le_sum
      intro row hr
      apply (enorm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro col hcol
      by_cases hg : G row col
      · simp only [hg,↓reduceIte]
        have he := enorm_setIntegral_le_good_kernel (angularFourCellMeasure Q₁ Q₂ ρ ν row col)
          (angularLengthShell (a+n)) T hT F K c hc (hb row hr col hcol hg) (hs row hr col hcol hg)
        rw [lintegral_indicator hT,Measure.restrict_restrict hT,inter_comm]
        exact he
      · simp [hg]
    _ = c * ∑ row ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h,
        ∑ col ∈ sourceProductVertices Q₁ Q₂ ρ ν A B h,
          if G row col then
            ∫⁻ x in angularLengthShell (a+n), T.indicator K x ∂angularFourCellMeasure Q₁ Q₂ ρ ν row col
          else 0 := by simp only [Finset.mul_sum,mul_ite,mul_zero]
    _ ≤ _ := mul_le_mul_right
      (angular_shell_positive_rebin Q₁ Q₂ hQ₁ hQ₂ ρ ν A B a h n hA hB G (T.indicator K)) c
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ActualComparableShellRebin
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open scoped Classical
theorem uniform_actual_comparable_shell_rebin {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hsΨ : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {sig : ℝ} (hsig : 0 < sig) (K o : ℕ) {J : ℕ} (hJ : 0 < J) :
    ∃ H : ℝ, 0 ≤ H ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Q : Fin 2 → DyadicSquare), (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)],
    (∀ l, ρ l (Q l).carrierᶜ = 0) →
    ∀ (m : Fin 2 → ℝ → ℝ) (q a₀ t₀ a d n v : ℕ),
    0 < q → a₀ ≤ a+n → v ≤ t₀ → v ≤ N →
    ∀ (S : Fin 2 → Finset PolicyDescriptor) (k : Fin 2 → PolicyDescriptor → ℕ),
    (∀ l, remainingPolicyDescriptors (fun t => m l t-(t:ℝ)/(N:ℝ)) N q a₀ t₀ a ⊆ S l) →
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength t ≤ L) →
    ∀ L₀ : ℝ, (v:ℝ)-(a+d:ℕ) = 2*L₀ → (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    ∀ (lam : Fin 2 → ℝ) (i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l x, ‖hsp l x‖ ≤ 1) →
    ∀ A B : CellPath, A.length = a → B.length = a →
    let β := fun l => inheritedCircleSymbol (S l) id (k l) (Q l) (ρ l) (m l)
      N (lam l) sig J (i l) (hsp l)
    let good := fun l => positiveDistanceGoodSet (Q l) (ρ l) (m l) N q (a+n) v (lam l) sig J (i l+1)
    ‖∑ row ∈ sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B d,
      ∑ col ∈ sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B d,
        if ¬ angularNear (Q 0) (Q 1) (a+d) row col then
          ∫ x in angularLengthShell (a+n), angularStationarySpatialKernel (β 0) (β 1) o v Ψ x
            ∂angularFourCellMeasure (Q 0) (Q 1) (ρ 0) (ρ 1) row col
        else 0‖ₑ ≤
    (ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(-((v:ℝ)-(a+n:ℕ))))) *
      ∑ row ∈ sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n,
        ∑ col ∈ sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n,
          if angularSeparated (Q 0) (Q 1) (a+n) row col then
            ∫⁻ x in angularLengthShell (a+n),
              (fourPairGood (good 0) (good 1)).indicator (distanceDifferenceKernel v) x
                ∂angularFourCellMeasure (Q 0) (Q 1) (ρ 0) (ρ 1) row col
          else 0 := by
  obtain ⟨H,hH,N₁,h₁⟩ := uniform_actual_stationary_product_kernel hΨ hsΨ hsig K o
  obtain ⟨N₂,h₂⟩ := uniform_actual_four_approximant_good hsig hJ
  refine ⟨H,hH,max N₁ N₂,?_⟩
  intro N hN Q hQ ρ inst hcarry m q a₀ t₀ a d n v hq ha₀ ht hv S k hS hcard hK L hL
    L₀ hvh hLL hL₀ lam i hsp hspb A B hA hB
  let β := fun l => inheritedCircleSymbol (S l) id (k l) (Q l) (ρ l) (m l)
    N (lam l) sig J (i l) (hsp l)
  let good := fun l => positiveDistanceGoodSet (Q l) (ρ l) (m l) N q (a+n) v (lam l) sig J (i l+1)
  have hQp (l : Fin 2) : 0 < (Q l).side := by rw [hQ l]; norm_num
  dsimp only
  convert angular_complex_shell_rebin (Q 0) (Q 1) (hQ 0) (hQ 1) (ρ 0) (ρ 1) A B a d n hA hB
    (fun row col => ¬ angularNear (Q 0) (Q 1) (a+d) row col)
    (angularStationarySpatialKernel (β 0) (β 1) o v Ψ) (distanceDifferenceKernel v)
    (fourPairGood (good 0) (good 1))
    (measurable_fourPairGood (measurable_positiveDistanceGoodSet _ _ _ _ _ _ _ _ _ _ _)
      (measurable_positiveDistanceGoodSet _ _ _ _ _ _ _ _ _ _ _))
    (ENNReal.ofReal H * ENNReal.ofReal ((2:ℝ)^(-((v:ℝ)-(a+n:ℕ))))) (by finiteness) ?_ ?_ using 1
  · congr 1
    apply Finset.sum_congr rfl
    intro row hr
    apply Finset.sum_congr rfl
    intro col hc
    by_cases hg : ¬ angularNear (Q 0) (Q 1) (a+d) row col <;> simp only [hg,↓reduceIte,β]
  · intro row hr col hc hfar
    have hf := angular_comparable_far_ae (Q 0) (Q 1) (hQ 0) (hQ 1) (ρ 0) (ρ 1) (a+d) row col
      (sourceProductVertices_subset _ _ _ _ _ _ a d hA hB hr)
      (sourceProductVertices_subset _ _ _ _ _ _ a d hA hB hc) hfar
    have hf' := ae_restrict_of_ae_restrict_of_subset (show angularLengthShell (a+n) ⊆
      angularLengthComparable from inter_subset_left) hf
    filter_upwards [hf',ae_restrict_mem (measurable_angularLengthShell (a+n))] with x hx hs
    have hl := angularLengthShell_lengths (a+n) hs
    have hd : ∀ l : Fin 2, (2:ℝ)^(-(a+n:ℕ):ℝ) ≤ ‖(![x 0,x 2] : Fin 2 → Plane) l-(![x 1,x 3] : Fin 2 → Plane) l‖ := by
      intro l
      have hp : 0 < (2:ℝ)^(-(a+n:ℕ):ℝ) := by positivity
      fin_cases l
      · change (2:ℝ)^(-((a+n:ℕ):ℝ)) ≤ ‖x 0-x 1‖
        rw [← dist_eq_norm]
        linarith [hl.1.1]
      · change (2:ℝ)^(-((a+n:ℕ):ℝ)) ≤ ‖x 2-x 3‖
        rw [← dist_eq_norm]
        linarith [hl.2.1]
    have hD : ∀ l : Fin 2, sourceSymbolScale N sig L^2 ≤
        (2:ℝ)^(v:ℝ)*‖(![x 0,x 2] : Fin 2 → Plane) l-(![x 1,x 3] : Fin 2 → Plane) l‖ := by
      intro l
      apply sourceSymbolScale_far_frequency_le hsig.le N L hvh hLL hL₀
      fin_cases l
      · exact hx.1
      · exact hx.2
    have he := h₁ N ((le_max_left _ _).trans hN) S (fun _ => id) k hcard hK L hL
      Q hQp ρ m lam (fun _ => J) i hsp ![x 0,x 2] ![x 1,x 3]
      (fun l => hspb l _) (fun l => hspb l _) v (a+n:ℕ) hd hD
    have hxvec : (![x 0,x 1,x 2,x 3] : Fin 4 → Plane) = x := by ext j; fin_cases j <;> rfl
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,hxvec,← dist_eq_norm] at he
    rw [← ofReal_norm]
    have he' := ENNReal.ofReal_le_ofReal he
    convert he' using 1
    dsimp [distanceDifferenceKernel]
    rw [← ENNReal.ofReal_mul hH,← ENNReal.ofReal_mul (mul_nonneg hH (by positivity))]
    congr 1
    ring
  · intro row hr col hc hfar
    let X : Fin 4 → Set Plane := ![((Q 0).descendant row.1).carrier,((Q 0).descendant col.1).carrier,
      ((Q 1).descendant row.2).carrier,((Q 1).descendant col.2).carrier]
    have hs := h₂ N ((le_max_right _ _).trans hN) Q hQ ρ hcarry m q a₀ t₀ a (a+n) v
      hq ha₀ ht (Nat.le_add_right _ _) hv S k hS lam i hsp X
    have hs' : ∀ᵐ x ∂(angularFourCellMeasure (Q 0) (Q 1) (ρ 0) (ρ 1) row col).restrict
        (angularLengthShell (a+n)), ∀ (o : ℕ) (w : ℝ) (Ψ : ℝ → ℝ),
        (∀ t, Ψ t ≠ 0 → 0 < t) → x 0 ≠ x 1 → x 2 ≠ x 3 →
        angularStationarySpatialKernel (β 0) (β 1) o w Ψ x ≠ 0 →
        (x 0,x 1) ∈ good 0 ∧ (x 2,x 3) ∈ good 1 := ae_restrict_of_ae hs
    filter_upwards [hs',ae_restrict_mem (measurable_angularLengthShell (a+n))] with x hx hshell
    have hl := angularLengthShell_lengths (a+n) hshell
    have hp : 0 < 256*(2:ℝ)^(-(a+n:ℕ):ℝ) := by positivity
    exact hx o v Ψ (fun t ht => lt_trans (by norm_num) (hsΨ t ht).1)
      (dist_pos.mp (hp.trans hl.1.1)) (dist_pos.mp (hp.trans hl.2.1))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ActualComparableShellDistance
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open scoped Classical
theorem uniform_actual_comparable_shell_distance {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hsΨ : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {sig : ℝ} (hsig : 0 < sig) (K o : ℕ) {J : ℕ} (hJ : 0 < J) :
    ∃ H : ℝ, 0 ≤ H ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Q : Fin 2 → DyadicSquare), (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)],
    (∀ l, ρ l (Q l).carrierᶜ = 0) →
    ∀ (m : ℝ → ℝ) (q a₀ t₀ a d n v : ℕ),
    0 < q → a₀ ≤ a+n → v ≤ t₀ → v ≤ N →
    ∀ (S : Fin 2 → Finset PolicyDescriptor) (k : Fin 2 → PolicyDescriptor → ℕ),
    (∀ l, remainingPolicyDescriptors (fun t => m t-(t:ℝ)/(N:ℝ)) N q a₀ t₀ a ⊆ S l) →
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength t ≤ L) →
    ∀ L₀ : ℝ, (v:ℝ)-(a+d:ℕ) = 2*L₀ → (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    ∀ (lam : ℝ) (i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l x, ‖hsp l x‖ ≤ 1) →
    ∀ A B : CellPath, A.length = a → B.length = a →
    let β := fun l => inheritedCircleSymbol (S l) id (k l) (Q l) (ρ l) (m)
      N (lam) sig J (i l) (hsp l)
    let D : Fin 2 → PositiveDistanceData := fun l =>
      ⟨Q l,ρ l,m,N,q,a+n,v,lam,sig,J,i l+1,[],[]⟩
    ‖∑ row ∈ sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B d,
      ∑ col ∈ sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B d,
        if ¬ angularNear (Q 0) (Q 1) (a+d) row col then
          ∫ x in angularLengthShell (a+n), angularStationarySpatialKernel (β 0) (β 1) o v Ψ x
            ∂angularFourCellMeasure (Q 0) (Q 1) (ρ 0) (ρ 1) row col
        else 0‖ₑ ≤
    ENNReal.ofReal H * binKernelConstant *
      ENNReal.ofReal ((((2:ℝ)^N)^(-m (a+n)))^4*(2:ℝ)^(-2*((v:ℝ)-(a+n:ℕ)))) *
      ((sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n).card:ℝ≥0∞) *
      257025537024256 *
      (D 0).separatedMaximum (D 1) (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n) (a+n) := by
  obtain ⟨H,hH,N₀,h₀⟩ := uniform_actual_comparable_shell_rebin hΨ hsΨ hsig K o hJ
  refine ⟨H,hH,N₀,?_⟩
  intro N hN Q hQ ρ inst hcarry m q a₀ t₀ a d n v hq ha₀ ht hv S k hS hcard hK L hL
    L₀ hvh hLL hL₀ lam i hsp hspb A B hA hB
  let D : Fin 2 → PositiveDistanceData := fun l =>
    ⟨Q l,ρ l,m,N,q,a+n,v,lam,sig,J,i l+1,[],[]⟩
  have he := h₀ N hN Q hQ ρ hcarry (fun _ => m) q a₀ t₀ a d n v hq ha₀ ht hv
    S k hS hcard hK L hL L₀ hvh hLL hL₀ (fun _ => lam) i hsp hspb A B hA hB
  have hn : (D 0).normalization = (D 1).normalization := rfl
  have hk := PositiveDistanceData.rebinned_positive_kernel_max (D 0) (D 1) rfl hn A B n (a+n)
  have hc := PositiveDistanceData.separated_sum_le_maximum (D 0) (D 1) (hQ 0) (hQ 1) (a+n)
    (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n)
    (sourceProductVertices_subset _ _ _ _ _ _ a n hA hB)
  dsimp only at he ⊢
  rw [mul_assoc] at he
  have hh := he.trans (mul_le_mul_right hk (ENNReal.ofReal H))
  have hh' := hh.trans (mul_le_mul_right
    (mul_le_mul_right hc (binKernelConstant * ENNReal.ofReal
      ((D 0).levelMass^4*(2:ℝ)^(-2*((v:ℝ)-(a+n:ℕ)))))) (ENNReal.ofReal H))
  simpa only [D,PositiveDistanceData.levelMass,mul_assoc,Nat.cast_add] using hh'
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ActualComparableShellNormalized
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open scoped Classical
theorem uniform_actual_comparable_shell_normalized {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hsΨ : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {sig : ℝ} (hsig : 0 < sig) (K o : ℕ) {J : ℕ} (hJ : 0 < J) :
    ∃ H : ℝ, 0 ≤ H ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Q : Fin 2 → DyadicSquare), (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)],
    (∀ l, ρ l (Q l).carrierᶜ = 0) →
    ∀ (m : ℝ → ℝ) (q a₀ t₀ a d n v : ℕ),
    0 < q → a₀ ≤ a+n → v ≤ t₀ → v ≤ N →
    ∀ (S : Fin 2 → Finset PolicyDescriptor) (k : Fin 2 → PolicyDescriptor → ℕ),
    (∀ l, remainingPolicyDescriptors (fun t => m t-(t:ℝ)/(N:ℝ)) N q a₀ t₀ a ⊆ S l) →
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength t ≤ L) →
    ∀ L₀ : ℝ, (v:ℝ)-(a+d:ℕ) = 2*L₀ → (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    ∀ (B₀ : ℕ) (δ lam : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B₀ δ lam m) → a+n ≤ N →
    ∀ (i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l x, ‖hsp l x‖ ≤ 1) →
    ∀ A B : CellPath, A.length = a → B.length = a →
    let β := fun l => inheritedCircleSymbol (S l) id (k l) (Q l) (ρ l) (m)
      N (lam) sig J (i l) (hsp l)
    let D : Fin 2 → PositiveDistanceData := fun l =>
      ⟨Q l,ρ l,m,N,q,a+n,v,lam,sig,J,i l+1,[],[]⟩
    ‖((2:ℝ)^(2*((v:ℝ)-a))/(((2:ℝ)^N)^(-m a))^4) •
      (∑ row ∈ sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B d,
      ∑ col ∈ sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B d,
        if ¬ angularNear (Q 0) (Q 1) (a+d) row col then
          ∫ x in angularLengthShell (a+n), angularStationarySpatialKernel (β 0) (β 1) o v Ψ x
            ∂angularFourCellMeasure (Q 0) (Q 1) (ρ 0) (ρ 1) row col
        else 0)‖ ≤
    H * ((2:ℝ)^N)^(-2*(m (a+n)-(a+n:ℕ)/N-(m a-(a:ℝ)/N))+12*lam) *
      ((D 0).separatedMaximum (D 1) (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n) (a+n)).toReal := by
  obtain ⟨H,hH,N₀,h₀⟩ := uniform_actual_comparable_shell_distance hΨ hsΨ hsig K o hJ
  let C : ℝ≥0∞ := ENNReal.ofReal H*binKernelConstant*257025537024256*4096
  have hC : C ≠ ⊤ := by
    dsimp only [C]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top binKernelConstant_ne_top) (by norm_num))
      (by norm_num)
  refine ⟨C.toReal,ENNReal.toReal_nonneg,max 1 N₀,?_⟩
  intro N hN Q hQ ρ inst hcarry m q a₀ t₀ a d n v hq ha₀ ht hv S k hS hcard hK L hL
    L₀ hvh hLL hL₀ B₀ δ lam hd hp i hsp hspb A B hA hB
  let D : Fin 2 → PositiveDistanceData := fun l =>
    ⟨Q l,ρ l,m,N,q,a+n,v,lam,sig,J,i l+1,[],[]⟩
  have hNp : 0 < N := lt_of_lt_of_le (by norm_num : 0 < 1) ((le_max_left _ _).trans hN)
  have he := h₀ N ((le_max_right _ _).trans hN) Q hQ ρ hcarry m q a₀ t₀ a d n v hq ha₀ ht hv
    S k hS hcard hK L hL L₀ hvh hLL hL₀ lam i hsp hspb A B hA hB
  have hc := sourceProductVertices_profile_count (Q 0) (Q 1) (hQ 0) (hQ 1) (ρ 0) (ρ 1)
    N B₀ δ lam m m (hd 0) (hd 1) A B a n hA hB hp
  have hcc : ((sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n).card:ℝ) ≤
      4096*((2:ℝ)^N)^(2*(m (a+n)-m a)+12*lam) := by
    convert hc using 1
    congr 2
    ring
  have hn := comparable_normalized_bound N hNp m a (a+n:ℕ) v lam
    (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n).card
    (ENNReal.ofReal H*binKernelConstant)
    ((D 0).separatedMaximum (D 1) (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n) (a+n))
    _ (by simpa only [Nat.cast_add] using hcc) (by simpa only [Nat.cast_add] using he)
  have hmax := PositiveDistanceData.separatedMaximum_ne_top (D 0) (D 1)
    (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n) (a+n)
  have hfin : C * ENNReal.ofReal (((2:ℝ)^N)^(-2*(m (a+n)-(a+n:ℕ)/N-(m a-(a:ℝ)/N))+12*lam)) *
      (D 0).separatedMaximum (D 1) (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B n) (a+n) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) hmax
  simp only [Nat.cast_add] at hfin hn
  have ht := ENNReal.toReal_mono hfin hn
  have hrpow : 0 ≤ ((2:ℝ)^N)^(-2*(m ((a:ℝ)+n)-((a:ℝ)+n)/N-(m a-(a:ℝ)/N))+12*lam) := by positivity
  simpa only [← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hrpow,C,D,Nat.cast_add] using ht
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualComparableDepthSum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open scoped Classical
theorem uniform_actual_comparable_depth_sum {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hsΨ : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {sig : ℝ} (hsig : 0 < sig) (K o : ℕ) {J : ℕ} (hJ : 0 < J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Q : Fin 2 → DyadicSquare), (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)],
    (∀ l, ρ l (Q l).carrierᶜ = 0) →
    ∀ (m : ℝ → ℝ) (q a₀ t₀ a d v : ℕ),
    0 < q → a₀ ≤ a → v ≤ t₀ → v ≤ N →
    ∀ (S : Fin 2 → Finset PolicyDescriptor) (k : Fin 2 → PolicyDescriptor → ℕ),
    (∀ l, remainingPolicyDescriptors (fun t => m t-(t:ℝ)/(N:ℝ)) N q a₀ t₀ a ⊆ S l) →
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L : ℕ, (∀ l t, t ∈ S l → descriptorLength t ≤ L) →
    ∀ L₀ : ℝ, (v:ℝ)-(a+d:ℕ) = 2*L₀ → (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    ∀ (B₀ : ℕ) (δ lam : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B₀ δ lam m) → a+d+5 ≤ N →
    ∀ (i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l, Measurable (hsp l)) → (∀ l x, ‖hsp l x‖ ≤ 1) →
    ∀ A B : CellPath, A.length = a → B.length = a →
    let β := fun l => inheritedCircleSymbol (S l) id (k l) (Q l) (ρ l) m N lam sig J (i l) (hsp l)
    let M := ((2:ℝ)^N)^(-m a)
    let D : ℕ → Fin 2 → PositiveDistanceData := fun b l =>
      ⟨Q l,ρ l,m,N,q,b,v,lam,sig,J,i l+1,[],[]⟩
    ‖angularComparableFarContribution (Q 0) (Q 1) (ρ 0) (ρ 1) A B a d v M M
      (angularStationarySpatialKernel (β 0) (β 1) o v Ψ)‖ ≤
    C * ∑ b ∈ Finset.Icc (a+9) (a+d+5),
      ((2:ℝ)^N)^(-2*(m b-(b:ℝ)/N-(m a-(a:ℝ)/N))+12*lam) *
        ((D b 0).separatedMaximum (D b 1)
          (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B (b-a)) b).toReal := by
  obtain ⟨C,hC,N₁,h₁⟩ := uniform_actual_comparable_shell_normalized hΨ hsΨ hsig K o hJ
  obtain ⟨N₂,h₂⟩ := uniform_actual_far_stationary_integrable hΨ hsΨ hsig K o
  refine ⟨C,hC,max N₁ N₂,?_⟩
  intro N hN Q hQ ρ inst hcarry m q a₀ t₀ a d v hq ha₀ ht hv S k hS hcard hK L hL
    L₀ hvh hLL hL₀ B₀ δ lam hd hp i hsp hm hb A B hA hB
  let β := fun l => inheritedCircleSymbol (S l) id (k l) (Q l) (ρ l) m N lam sig J (i l) (hsp l)
  let M := ((2:ℝ)^N)^(-m a)
  have hQp (l : Fin 2) : 0 < (Q l).side := by rw [hQ l]; exact zero_lt_one
  have hint (row : CellPath × CellPath) (hr : row ∈ sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B d)
      (col : CellPath × CellPath) (hc : col ∈ sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B d)
      (hf : ¬ angularNear (Q 0) (Q 1) (a+d) row col) :
      IntegrableOn (angularStationarySpatialKernel (β 0) (β 1) o v Ψ) angularLengthComparable
        (angularFourCellMeasure (Q 0) (Q 1) (ρ 0) (ρ 1) row col) := by
    exact h₂ N ((le_max_right _ _).trans hN) S (fun _ => id) k hcard hK L hL Q hQp ρ
      (fun _ => m) (fun _ => lam) (fun _ => J) i hsp hm hb v (a+d:ℕ) L₀ hvh hLL hL₀
      (angularFourCellMeasure (Q 0) (Q 1) (ρ 0) (ρ 1) row col) angularLengthComparable
      (angular_comparable_far_ae (Q 0) (Q 1) (hQ 0) (hQ 1) (ρ 0) (ρ 1) (a+d) row col
        (sourceProductVertices_subset _ _ _ _ _ _ a d hA hB hr)
        (sourceProductVertices_subset _ _ _ _ _ _ a d hA hB hc) hf)
  dsimp only
  rw [angular_comparable_contribution_partition (Q 0) (Q 1) (hQ 0) (hQ 1) (ρ 0) (ρ 1)
    A B a d hA hB v M M _ hint,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro b hbdepth
  have hba : a ≤ b := by have := (Finset.mem_Icc.mp hbdepth).1; omega
  have heq : a+(b-a) = b := Nat.add_sub_of_le hba
  have hbN : b ≤ N := (Finset.mem_Icc.mp hbdepth).2.trans hp
  have hs := h₁ N ((le_max_left _ _).trans hN) Q hQ ρ hcarry m q a₀ t₀ a d (b-a) v
    hq (by omega) ht hv S k hS hcard hK L hL L₀ hvh hLL hL₀ B₀ δ lam hd
    (by omega) i hsp hb A B hA hB
  have hpow : M^2*M^2 = M^4 := by rw [← pow_add]
  simpa only [← Nat.cast_add,heq,hpow,M,β,mul_assoc] using hs
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualFarEquation24
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open scoped Classical
theorem uniform_actual_far_equation24 {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hsΨ : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    {sig T lam : ℝ} (hsig : 0 < sig) (K : ℕ) {J : ℕ} (hJ : 0 < J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Q : Fin 2 → DyadicSquare), (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)],
    (∀ l, ρ l (Q l).carrierᶜ = 0) →
    ∀ (m : ℝ → ℝ) (q a₀ t₀ a d v : ℕ),
    0 < q → a₀ ≤ a → v ≤ t₀ → v ≤ N → a+d+5 < v →
    ∀ (S : Fin 2 → Finset PolicyDescriptor) (k : Fin 2 → PolicyDescriptor → ℕ),
    (∀ l, remainingPolicyDescriptors (fun t => m t-(t:ℝ)/(N:ℝ)) N q a₀ t₀ a ⊆ S l) →
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L ≤ N, (∀ l t, t ∈ S l → descriptorLength t ≤ L) →
    ∀ L₀ : ℝ, (v:ℝ)-(a+d:ℕ) = 2*L₀ → (L:ℝ) ≤ L₀ → 10*sig*(N:ℝ) ≤ L₀ →
    ∀ (B₀ : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B₀ δ lam m) →
    ∀ (i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l, Measurable (hsp l)) → (∀ l x, ‖hsp l x‖ ≤ 1) →
    ∀ A B : CellPath, A.length = a → B.length = a →
    let β := fun l => inheritedCircleSymbol (S l) id (k l) (Q l) (ρ l) m N lam sig J (i l) (hsp l)
    let M := fun p : ℝ => ((2:ℝ)^N)^(-m p)
    let D : ℕ → Fin 2 → PositiveDistanceData := fun b l =>
      ⟨Q l,ρ l,m,N,q,b,v,lam,sig,J,i l+1,[],[]⟩
    ‖angularCellContribution (Q 0) (Q 1) (ρ 0) (ρ 1) A B d a v Ψ
      (M a) (M a) (M (a+d)) (M (a+d)) (β 0) (β 1)
      (fun row col => ¬ angularNear (Q 0) (Q 1) (a+d) row col)‖ ≤
    C * ∑ b ∈ Finset.Icc (a+9) (a+d+5),
      ((2:ℝ)^N)^(-2*(m b-(b:ℝ)/N-(m a-(a:ℝ)/N))+12*lam) *
        ((D b 0).separatedMaximum (D b 1)
          (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B (b-a)) b).toReal +
      ((2:ℝ)^N)^(-T) := by
  obtain ⟨o,N₁,h₁⟩ := uniform_actual_far_stationary_reduction (T := T) (lam := lam)
    hsig K hΨ hpos hsΨ hW hΨW
  obtain ⟨C,hC,N₂,h₂⟩ := uniform_actual_comparable_depth_sum hΨ hsΨ hsig K o hJ
  refine ⟨C,hC,max N₁ N₂,?_⟩
  intro N hN Q hQ ρ inst hcarry m q a₀ t₀ a d v hq ha₀ ht hv hdepth S k hS hcard hK L hLN hL
    L₀ hvh hLL hL₀ B₀ δ hd i hsp hm hb A B hA hB
  let β := fun l => inheritedCircleSymbol (S l) id (k l) (Q l) (ρ l) m N lam sig J (i l) (hsp l)
  let M := fun p : ℝ => ((2:ℝ)^N)^(-m p)
  let original := angularCellContribution (Q 0) (Q 1) (ρ 0) (ρ 1) A B d a v Ψ
    (M a) (M a) (M (a+d)) (M (a+d)) (β 0) (β 1)
    (fun row col => ¬ angularNear (Q 0) (Q 1) (a+d) row col)
  let comparable := angularComparableFarContribution (Q 0) (Q 1) (ρ 0) (ρ 1) A B a d v (M a) (M a)
    (angularStationarySpatialKernel (β 0) (β 1) o v Ψ)
  have he := h₁ N ((le_max_left _ _).trans hN) S (fun _ => id) k hcard hK L hLN hL
    Q hQ ρ (fun _ => m) B₀ δ hd (fun _ => J) i hsp hm hb a (by omega)
    ![A,B] (by intro l; fin_cases l <;> assumption) d v L₀ (by exact_mod_cast hv) hvh hLL hL₀
  have he' : ‖original-comparable‖ ≤ ((2:ℝ)^N)^(-T) := by
    simpa only [original,comparable,β,M,Matrix.cons_val_zero,Matrix.cons_val_one,Nat.cast_add] using he
  have hc := h₂ N ((le_max_right _ _).trans hN) Q hQ ρ hcarry m q a₀ t₀ a d v hq ha₀ ht hv
    S k hS hcard hK L hL L₀ hvh hLL hL₀ B₀ δ lam hd (by omega) i hsp hm hb A B hA hB
  have hh := (norm_add_le (original-comparable) comparable).trans (add_le_add he' hc)
  rw [sub_add_cancel] at hh
  simpa only [original,β,M,add_comm] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualFarSourceBuffer
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open scoped Classical
theorem uniform_actual_far_equation24_source_buffer {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hsΨ : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    {sig T lam : ℝ} (hsig : 0 < sig) (K : ℕ) {J : ℕ} (hJ : 0 < J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Q : Fin 2 → DyadicSquare), (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)],
    (∀ l, ρ l (Q l).carrierᶜ = 0) →
    ∀ (m : ℝ → ℝ) (q a₀ t₀ a v : ℕ),
    0 < q → a₀ ≤ a → v ≤ t₀ → v ≤ N →
    ∀ (S : Fin 2 → Finset PolicyDescriptor) (k : Fin 2 → PolicyDescriptor → ℕ),
    (∀ l, remainingPolicyDescriptors (fun t => m t-(t:ℝ)/(N:ℝ)) N q a₀ t₀ a ⊆ S l) →
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L ≤ N, (∀ l t, t ∈ S l → descriptorLength t ≤ L) →
    a < v-2*sourceFarBuffer N L sig →
    ∀ (B₀ : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B₀ δ lam m) →
    ∀ (i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l, Measurable (hsp l)) → (∀ l x, ‖hsp l x‖ ≤ 1) →
    ∀ A B : CellPath, A.length = a → B.length = a →
    let d := v-2*sourceFarBuffer N L sig-a
    let β := fun l => inheritedCircleSymbol (S l) id (k l) (Q l) (ρ l) m N lam sig J (i l) (hsp l)
    let M := fun p : ℝ => ((2:ℝ)^N)^(-m p)
    let D : ℕ → Fin 2 → PositiveDistanceData := fun b l =>
      ⟨Q l,ρ l,m,N,q,b,v,lam,sig,J,i l+1,[],[]⟩
    ‖angularCellContribution (Q 0) (Q 1) (ρ 0) (ρ 1) A B d a v Ψ
      (M a) (M a) (M (a+d)) (M (a+d)) (β 0) (β 1)
      (fun row col => ¬ angularNear (Q 0) (Q 1) (a+d) row col)‖ ≤
    C * ∑ b ∈ Finset.Icc (a+9) (a+d+5),
      ((2:ℝ)^N)^(-2*(m b-(b:ℝ)/N-(m a-(a:ℝ)/N))+12*lam) *
        ((D b 0).separatedMaximum (D b 1)
          (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B (b-a)) b).toReal +
      ((2:ℝ)^N)^(-T) := by
  obtain ⟨C,hC,N₁,h₁⟩ := uniform_actual_far_equation24 (T := T) (lam := lam)
    hΨ hpos hsΨ hW hΨW hsig K hJ
  obtain ⟨N₂,h₂⟩ := uniform_source_far_buffer hsig
  refine ⟨C,hC,max N₁ N₂,?_⟩
  intro N hN Q hQ ρ inst hcarry m q a₀ t₀ a v hq ha₀ ht hv S k hS hcard hK L hLN hL
    hbranch B₀ δ hd i hsp hm hb A B hA hB
  have hbuf := h₂ N ((le_max_right _ _).trans hN) L v a hbranch
  exact h₁ N ((le_max_left _ _).trans hN) Q hQ ρ hcarry m q a₀ t₀ a
    (v-2*sourceFarBuffer N L sig-a) v hq ha₀ ht hv hbuf.2.1 S k hS hcard hK L hLN hL
    (sourceFarBuffer N L sig) hbuf.2.2.1 hbuf.2.2.2.1 hbuf.2.2.2.2 B₀ δ hd i hsp hm hb A B hA hB
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualFarPower
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open scoped Classical
theorem uniform_actual_far_equation24_power {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hsΨ : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    {sig T lam : ℝ} (hsig : 0 < sig) (K : ℕ) {J : ℕ} (hJ : 0 < J) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Q : Fin 2 → DyadicSquare), (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)],
    (∀ l, ρ l (Q l).carrierᶜ = 0) →
    ∀ (m : ℝ → ℝ) (q a₀ t₀ a v : ℕ),
    0 < q → a₀ ≤ a → v ≤ t₀ → v ≤ N →
    ∀ (S : Fin 2 → Finset PolicyDescriptor) (k : Fin 2 → PolicyDescriptor → ℕ),
    (∀ l, remainingPolicyDescriptors (fun t => m t-(t:ℝ)/(N:ℝ)) N q a₀ t₀ a ⊆ S l) →
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L ≤ N, (∀ l t, t ∈ S l → descriptorLength t ≤ L) →
    a < v-2*sourceFarBuffer N L sig →
    ∀ (B₀ : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B₀ δ lam m) →
    ∀ (i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l, Measurable (hsp l)) → (∀ l x, ‖hsp l x‖ ≤ 1) →
    ∀ A B : CellPath, A.length = a → B.length = a →
    let d := v-2*sourceFarBuffer N L sig-a
    let β := fun l => inheritedCircleSymbol (S l) id (k l) (Q l) (ρ l) m N lam sig J (i l) (hsp l)
    let M := fun p : ℝ => ((2:ℝ)^N)^(-m p)
    let D : ℕ → Fin 2 → PositiveDistanceData := fun b l =>
      ⟨Q l,ρ l,m,N,q,b,v,lam,sig,J,i l+1,[],[]⟩
    ‖angularCellContribution (Q 0) (Q 1) (ρ 0) (ρ 1) A B d a v Ψ
      (M a) (M a) (M (a+d)) (M (a+d)) (β 0) (β 1)
      (fun row col => ¬ angularNear (Q 0) (Q 1) (a+d) row col)‖ ≤
    ∑ b ∈ Finset.Icc (a+9) (a+d+5),
      ((2:ℝ)^N)^(-2*(m b-(b:ℝ)/N-(m a-(a:ℝ)/N))+12*lam+η) *
        ((D b 0).separatedMaximum (D b 1)
          (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B (b-a)) b).toReal +
      ((2:ℝ)^N)^(-T) := by
  obtain ⟨C,hC,N₁,h₁⟩ := uniform_actual_far_equation24_source_buffer (T := T) (lam := lam)
    hΨ hpos hsΨ hW hΨW hsig K hJ
  obtain ⟨N₂,h₂⟩ := fixed_constant_absorbed hη C
  refine ⟨max N₁ N₂,?_⟩
  intro N hN Q hQ ρ inst hcarry m q a₀ t₀ a v hq ha₀ ht hv S k hS hcard hK L hLN hL
    hbranch B₀ δ hd i hsp hm hb A B hA hB
  have he := h₁ N ((le_max_left _ _).trans hN) Q hQ ρ hcarry m q a₀ t₀ a v hq ha₀ ht hv
    S k hS hcard hK L hLN hL hbranch B₀ δ hd i hsp hm hb A B hA hB
  have hc := h₂ N ((le_max_right _ _).trans hN)
  let d := v-2*sourceFarBuffer N L sig-a
  let D : ℕ → Fin 2 → PositiveDistanceData := fun b l =>
    ⟨Q l,ρ l,m,N,q,b,v,lam,sig,J,i l+1,[],[]⟩
  let F : ℕ → ℝ := fun b => ((2:ℝ)^N)^(-2*(m b-(b:ℝ)/N-(m a-(a:ℝ)/N))+12*lam) *
    ((D b 0).separatedMaximum (D b 1)
      (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B (b-a)) b).toReal
  have hsum : 0 ≤ ∑ b ∈ Finset.Icc (a+9) (a+d+5), F b := by
    apply Finset.sum_nonneg
    intro b hb
    dsimp [F]
    positivity
  dsimp only at he ⊢
  apply he.trans
  calc
    _ ≤ ((2:ℝ)^N)^η * (∑ b ∈ Finset.Icc (a+9) (a+d+5), F b) + ((2:ℝ)^N)^(-T) :=
      add_le_add (mul_le_mul_of_nonneg_right hc hsum) le_rfl
    _ = _ := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      dsimp only [F,D]
      rw [← mul_assoc,← Real.rpow_add (by positivity : (0:ℝ) < (2:ℝ)^N)]
      congr 2
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualFarSourceEquation24
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
open scoped Classical
theorem uniform_actual_far_source_equation24 {Ψ : ℝ → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ t, 0 ≤ Ψ t)
    (hsΨ : ∀ t, Ψ t ≠ 0 → t ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ t, Ψ t ≤ W)
    {sig T lam : ℝ} (hsig : 0 < sig) (K : ℕ) {J : ℕ} (hJ : 0 < J) (hlam : 0 ≤ lam) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (Q : Fin 2 → DyadicSquare), (∀ l, (Q l).side = 1) →
    ∀ (ρ : Fin 2 → Measure Plane) [∀ l, IsFiniteMeasure (ρ l)],
    (∀ l, ρ l (Q l).carrierᶜ = 0) →
    ∀ (m : ℝ → ℝ) (q a₀ t₀ a v : ℕ),
    0 < q → a₀ ≤ a → v ≤ t₀ → v ≤ N →
    ∀ (S : Fin 2 → Finset PolicyDescriptor) (k : Fin 2 → PolicyDescriptor → ℕ),
    (∀ l, remainingPolicyDescriptors (fun t => m t-(t:ℝ)/(N:ℝ)) N q a₀ t₀ a ⊆ S l) →
    (∀ l, (S l).card ≤ (N+1)^3+1) → (∀ l, ∑ t ∈ S l, k l t ≤ K) →
    ∀ L ≤ N, (∀ l t, t ∈ S l → descriptorLength t ≤ L) →
    a < v-2*sourceFarBuffer N L sig →
    ∀ (B₀ : ℕ) (δ : ℝ),
    (∀ l, RegularizedProfileData (Q l) (ρ l) N B₀ δ lam m) →
    ∀ (i : Fin 2 → ℕ) (hsp : Fin 2 → Plane → ℂ),
    (∀ l, Measurable (hsp l)) → (∀ l x, ‖hsp l x‖ ≤ 1) →
    ∀ A B : CellPath, A.length = a → B.length = a →
    let d := v-2*sourceFarBuffer N L sig-a
    let β := fun l => inheritedCircleSymbol (S l) id (k l) (Q l) (ρ l) m N lam sig J (i l) (hsp l)
    let M := fun p : ℝ => ((2:ℝ)^N)^(-m p)
    let D : ℕ → Fin 2 → PositiveDistanceData := fun b l =>
      ⟨Q l,ρ l,m,N,q,b,v,lam,sig,J,i l+1,[],[]⟩
    ‖angularCellContribution (Q 0) (Q 1) (ρ 0) (ρ 1) A B d a v Ψ
      (M a) (M a) (M (a+d)) (M (a+d)) (β 0) (β 1)
      (fun row col => ¬ angularNear (Q 0) (Q 1) (a+d) row col)‖ ≤
    ∑ b ∈ Finset.Icc (a+9) (a+d+5),
      ((2:ℝ)^N)^(-2*(m b-(b:ℝ)/N-(m a-(a:ℝ)/N))+4000*(lam+sig)) *
        ((D b 0).separatedMaximum (D b 1)
          (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) A B (b-a)) b).toReal +
      ((2:ℝ)^N)^(-T) := by
  obtain ⟨N₀,h₀⟩ := uniform_actual_far_equation24_power (T := T) (lam := lam)
    hΨ hpos hsΨ hW hΨW hsig K hJ (η := sig) hsig
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ inst hcarry m q a₀ t₀ a v hq ha₀ ht hv S k hS hcard hK L hLN hL
    hbranch B₀ δ hd i hsp hm hb A B hA hB
  have he := h₀ N hN Q hQ ρ hcarry m q a₀ t₀ a v hq ha₀ ht hv
    S k hS hcard hK L hLN hL hbranch B₀ δ hd i hsp hm hb A B hA hB
  dsimp only at he ⊢
  apply he.trans
  apply add_le_add _ le_rfl
  apply Finset.sum_le_sum
  intro b hbdepth
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularStateContributions
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace AngularStateData
public noncomputable def contribution (d : AngularStateData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ) (p : ℕ) (Ψ : ℝ → ℝ)
    (rel : (CellPath × CellPath) → (CellPath × CellPath) → Prop) : ℂ :=
  angularCellContribution d.Q d.Q d.ρ d.ρ d.X d.Y (p-d.a) d.a d.v Ψ
    (((2:ℝ)^d.N)^(-d.mass d.a)) (((2:ℝ)^d.N)^(-d.mass d.a))
    (((2:ℝ)^d.N)^(-d.mass p)) (((2:ℝ)^d.N)^(-d.mass p))
    (inheritedCircleSymbol (d.retainedList d.a) id (k 0) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (h 0))
    (inheritedCircleSymbol (d.retainedList d.a) id (k 1) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (h 1)) rel
public noncomputable def nearContribution (d : AngularStateData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ) (p : ℕ) (Ψ : ℝ → ℝ) : ℂ :=
  d.contribution k h p Ψ (angularNear d.Q d.Q p)
public noncomputable def farContribution (d : AngularStateData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ) (p : ℕ) (Ψ : ℝ → ℝ) : ℂ :=
  d.contribution k h p Ψ (fun row col => ¬ angularNear d.Q d.Q p row col)
public def distanceSuccessor (d : AngularStateData) (b : ℕ) : PositiveDistanceData :=
  ⟨d.Q,d.ρ,d.mass,d.N,d.q,b,d.v,d.lam,d.sig,d.J,d.i+1,[],[]⟩
public noncomputable def farDistanceMaximum (d : AngularStateData) (b : ℕ) : ℝ≥0∞ :=
  (d.distanceSuccessor b).separatedMaximum (d.distanceSuccessor b) (d.children b) b
public noncomputable def farSum (d : AngularStateData) (p : ℕ) : ℝ :=
  ∑ b ∈ Finset.Icc (d.a+9) (p+5),
    ((2:ℝ)^d.N)^(-2*(d.profile b-d.profile d.a)+4000*(d.lam+d.sig)) *
      (d.farDistanceMaximum b).toReal
theorem farDistanceMaximum_finite (d : AngularStateData) [IsFiniteMeasure d.ρ] (b : ℕ) :
    d.farDistanceMaximum b ≠ ⊤ := by
  let : IsFiniteMeasure (d.distanceSuccessor b).ρ := show IsFiniteMeasure d.ρ from inferInstance
  exact PositiveDistanceData.separatedMaximum_ne_top _ _ _ _
theorem uniform_state_near (K : ℕ) {eps : ℝ} (heps : 0 < eps) :
    ∃ N₀ : ℕ, ∀ d : AngularStateData, N₀ ≤ d.N → d.Q.side = 1 →
      d.X.length = d.a → d.Y.length = d.a →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
      ∀ k : Fin 2 → PolicyDescriptor → ℕ, (∀ l, ∑ b ∈ d.retainedList d.a, k l b ≤ K) →
      ∀ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
      ∀ p : ℕ, d.a ≤ p → p ≤ d.N →
      ∀ {Ψ : ℝ → ℝ}, ContDiff ℝ ∞ Ψ → (∀ x, 0 ≤ Ψ x) →
      (∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) →
      d.energy k h Ψ ≠ ⊤ ∧ (∀ row, d.childEnergy k h p Ψ row ≠ ⊤) ∧
      ((d.energy k h Ψ).toReal : ℂ) = d.nearContribution k h p Ψ+d.farContribution k h p Ψ ∧
      ‖d.nearContribution k h p Ψ‖ ≤ ((2:ℝ)^d.N)^
        (-2*(d.profile p-d.profile d.a)+12*d.lam+eps)*d.childMaximum k h p Ψ := by
  obtain ⟨N₀,h₀⟩ := uniform_common_profile_angular_near_equation23 K heps
  refine ⟨N₀,?_⟩
  intro d hN hQ hX hY B δ hprof k hk h hh hhb p hap hpN Ψ hΨ hpos hs
  have heq : d.a+(p-d.a) = p := Nat.add_sub_of_le hap
  have heqR : (d.a:ℝ)+((p-d.a:ℕ):ℝ) = (p:ℝ) := by exact_mod_cast heq
  have hn := h₀ d.N hN (fun _ : Fin 2 => d.retainedList d.a) (fun _ => id) k hk
    (fun _ => d.Q) (fun _ => hQ) (fun _ => d.ρ) d.mass B δ d.lam d.sig (fun _ => hprof)
    d.J d.i h hh hhb d.X d.Y d.a (p-d.a) hX hY (by omega) d.v hΨ hpos hs
  dsimp only at hn
  simp only [heqR,heq] at hn
  let := hprof.probability
  have hQp : 0 < d.Q.side := by rw [hQ]; norm_num
  have hk' (l : Fin 2) := d.child_budget hap (k l) (hk l)
  refine ⟨hn.1,fun row => d.cellEnergy_finite hQp (d.retainedList p) k K hk' h hh hhb p hΨ hpos hs row,
    hn.2.2.2.1,?_⟩
  have he := d.remaining_maximum_eq_child hap hX hY k h Ψ
  rw [← he]
  exact hn.2.2.2.2
end AngularStateData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularStateNearFar
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace AngularStateData
theorem uniform_state_near_far {lam sig eps : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (heps : 0 < eps) (T : ℝ) (K J : ℕ) (hJ : 0 < J)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ d : AngularStateData,
      d.lam = lam → d.sig = sig → d.J = J → N₀ ≤ d.N →
      d.Q.side = 1 → d.ρ d.Q.carrierᶜ = 0 → 0 < d.q →
      d.a₀ ≤ d.a → d.v ≤ d.t₀ → d.t₀ ≤ d.N →
      d.X.length = d.a → d.Y.length = d.a →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
      ∀ k : Fin 2 → PolicyDescriptor → ℕ, (∀ l, ∑ b ∈ d.retainedList d.a, k l b ≤ K) →
      ∀ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
      let p := d.v-2*sourceFarBuffer d.N ((d.retainedList d.a).sup descriptorLength) d.sig
      d.a < p →
      p+5 < d.v ∧ d.energy k h Ψ ≠ ⊤ ∧
      (∀ row, d.childEnergy k h p Ψ row ≠ ⊤) ∧
      (∀ l, ∑ b ∈ d.retainedList p, k l b ≤ K) ∧
      (∀ b ∈ Finset.Icc (d.a+9) (p+5), d.a < b ∧ b < d.v ∧ d.farDistanceMaximum b ≠ ⊤) ∧
      (d.energy k h Ψ).toReal ≤ ((2:ℝ)^d.N)^
        (-2*(d.profile p-d.profile d.a)+12*lam+eps)*d.childMaximum k h p Ψ +
          d.farSum p + ((2:ℝ)^d.N)^(-T) := by
  obtain ⟨W,hW,hWb⟩ := continuous_supported_bump_bound hΨ.continuous hs
  obtain ⟨N₁,h₁⟩ := uniform_actual_far_source_equation24 (T := T) hΨ hpos hs hW
    (fun x => (le_abs_self _).trans (hWb x)) hsig K hJ hlam
  obtain ⟨N₂,h₂⟩ := uniform_state_near K heps
  obtain ⟨N₃,h₃⟩ := uniform_source_far_buffer hsig
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro d hdLam hdSig hdJ hN hQ hcarry hq ha₀ hvt htN hX hY B δ hprof k hk h hh hhb p hp
  subst lam
  subst sig
  subst J
  let := hprof.probability
  let : ∀ _l : Fin 2, IsFiniteMeasure d.ρ := fun _ => inferInstance
  have hap : d.a ≤ p := hp.le
  have hpv : p ≤ d.v := Nat.sub_le _ _
  have hpN : p ≤ d.N := hpv.trans (hvt.trans htN)
  have heq : d.a+(p-d.a) = p := Nat.add_sub_of_le hap
  have heqR : (d.a:ℝ)+((p-d.a:ℕ):ℝ) = (p:ℝ) := by exact_mod_cast heq
  have hbuf := h₃ d.N (by omega) ((d.retainedList d.a).sup descriptorLength) d.v d.a hp
  have hp5 : p+5 < d.v := by
    have hh : d.a+(p-d.a)+5 < d.v := hbuf.2.1
    omega
  have hn := h₂ d (by omega) hQ hX hY B δ hprof k hk h hh hhb p hap hpN hΨ hpos hs
  have hcard (_l : Fin 2) : (d.retainedList d.a).card ≤ (d.N+1)^3+1 :=
    (remainingPolicyDescriptors_card d.profile hq).trans (Nat.le_succ _)
  have hfar := h₁ d.N (by omega) (fun _ : Fin 2 => d.Q) (fun _ => hQ) (fun _ => d.ρ)
    (fun _ => hcarry) d.mass d.q d.a₀ d.t₀ d.a d.v hq ha₀ hvt (hvt.trans htN)
    (fun _ => d.retainedList d.a) k (fun _ => Finset.Subset.refl _) hcard hk
    ((d.retainedList d.a).sup descriptorLength) (d.retained_length_le_N hq htN d.a)
    (fun _ _ hb => Finset.le_sup hb) hp B δ (fun _ => hprof) (fun _ => d.i) h hh hhb
    d.X d.Y hX hY
  have hf : ‖d.farContribution k h p Ψ‖ ≤ d.farSum p+((2:ℝ)^d.N)^(-T) := by
    dsimp only at hfar
    dsimp only [p] at heq heqR
    simp only [heq,heqR] at hfar
    exact hfar
  have htotal : (d.energy k h Ψ).toReal ≤ ‖d.nearContribution k h p Ψ‖+‖d.farContribution k h p Ψ‖ := by
    calc
      _ = ‖((d.energy k h Ψ).toReal : ℂ)‖ := by
        simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      _ = ‖d.nearContribution k h p Ψ+d.farContribution k h p Ψ‖ := by rw [hn.2.2.1]
      _ ≤ _ := norm_add_le _ _
  refine ⟨hp5,hn.1,hn.2.1,fun l => d.child_budget hap (k l) (hk l),?_,?_⟩
  · intro b hb
    have hb' := Finset.mem_Icc.mp hb
    exact ⟨by omega,by omega,d.farDistanceMaximum_finite b⟩
  · exact htotal.trans (by linarith [hn.2.2.2,hf])
end AngularStateData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularStateDropping
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
namespace AngularStateData
theorem child_drop (d : AngularStateData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (p : ℕ) (hap : d.a ≤ p)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a)
    (row : CellPath × CellPath) (hr : row ∈ d.children p)
    (k : Fin 2 → PolicyDescriptor → ℕ) (K : ℕ)
    (hk : ∀ l, ∑ b ∈ d.retainedList d.a, k l b ≤ K)
    (h : Fin 2 → Plane → ℂ) (hh : ∀ l, Measurable (h l)) (hhb : ∀ l x, ‖h l x‖ ≤ 1)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) :
    d.childEnergy k h p Ψ row ≠ ⊤ ∧
    (d.cellEnergy (d.retainedList d.a) k h p Ψ row).toReal ≤
      (symbolDerivativeConstant K^K)^4*(d.childEnergy k h p Ψ row).toReal := by
  classical
  have hd := sourceProductVertices_subset d.Q d.Q d.ρ d.ρ d.X d.Y d.a (p-d.a) hX hY hr
  have hl := Finset.mem_product.mp hd
  have h1 : row.1.length = p := by
    simpa only [Nat.add_sub_of_le hap] using (mem_dyadicPaths _ _).mp hl.1
  have h2 : row.2.length = p := by
    simpa only [Nat.add_sub_of_le hap] using (mem_dyadicPaths _ _).mp hl.2
  let : ∀ _l : Fin 2, IsFiniteMeasure d.ρ := fun _ => inferInstance
  have hdrop := inherited_product_energy_drop_real (fun _ : Fin 2 => d.retainedList d.a)
    (fun _ => id) k K hk (fun _ => d.Q) (fun _ => hQ) (fun _ => d.ρ) (fun _ => d.mass)
    d.N d.lam d.sig d.J d.i h hh hhb row p d.v
    (by positivity : 0 < ((2:ℝ)^d.N)^(-d.mass p))
    (by positivity : 0 < ((2:ℝ)^d.N)^(-d.mass p)) hΨ hpos hs
  simpa only [remainingAngularEnergy,h1,h2,childEnergy,cellEnergy,retainedList,id_eq,
    remainingPolicyDescriptors_drop d.profile d.N d.q d.a₀ d.t₀ hap] using hdrop
theorem child_maximum_drop (d : AngularStateData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (p : ℕ) (hap : d.a ≤ p)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a)
    (k : Fin 2 → PolicyDescriptor → ℕ) (K : ℕ)
    (hk : ∀ l, ∑ b ∈ d.retainedList d.a, k l b ≤ K)
    (h : Fin 2 → Plane → ℂ) (hh : ∀ l, Measurable (h l)) (hhb : ∀ l x, ‖h l x‖ ≤ 1)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) :
    finiteEnergyMaximum (d.children p) (d.cellEnergy (d.retainedList d.a) k h p Ψ) ≤
      (symbolDerivativeConstant K^K)^4*d.childMaximum k h p Ψ := by
  apply finiteEnergyMaximum_le_mul _ _ _ (by positivity)
  intro row hr
  exact (d.child_drop hQ p hap hX hY row hr k K hk h hh hhb hΨ hpos hs).2
end AngularStateData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.ActualDirectGraph
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
namespace AngularStateData
theorem uniform_direct_graph {lam sig eps : ℝ} (hlam : 0 ≤ lam) (hsig : 0 < sig)
    (heps : 0 < eps) (T : ℝ) (K J : ℕ) (hJ : 0 < J)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ d : AngularStateData,
      d.lam = lam → d.sig = sig → d.J = J → N₀ ≤ d.N →
      d.Q.side = 1 → 0 < d.q → d.v ≤ d.N → d.i < d.J →
      d.X.length = d.a → d.Y.length = d.a →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
      ∀ k : Fin 2 → PolicyDescriptor → ℕ, (∀ l, ∑ b ∈ d.retainedList d.a, k l b ≤ K) →
      ∀ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
      ∀ e : PolicyDescriptor, DirectPolicyWitness d.profile d.N d.q d.a₀ d.t₀ d.a d.v d.sig e →
      let p := descriptorAnchor e
      d.energy k h Ψ ≠ ⊤ ∧ (∀ row, d.childEnergy k h p Ψ row ≠ ⊤) ∧
      (∀ l, ∑ b ∈ d.retainedList p, k l b ≤ K) ∧
      (d.energy k h Ψ).toReal ≤ ((2:ℝ)^d.N)^
        (-2*(d.profile p-d.profile d.a)+height d.profile d.a p+4000*(lam+sig)+eps) *
          d.childMaximum k h p Ψ + ((2:ℝ)^d.N)^(-T) := by
  obtain ⟨N₁,h₁⟩ := uniform_actual_product_equation13 hsig Real.pi_pos
    (by linarith [Real.pi_pos] : Real.pi ≤ 2*Real.pi)
    K lam T hlam (half_pos heps) hJ hΨ hpos hs
  obtain ⟨N₂,h₂⟩ := fixed_constant_absorbed (half_pos heps) ((symbolDerivativeConstant K^K)^4)
  refine ⟨max N₁ N₂,?_⟩
  intro d hdLam hdSig hdJ hN hQ hq hvN hi hX hY B δ hprof k hk h hh hhb e hw
  subst lam
  subst sig
  subst J
  let := hprof.probability
  have hQp : 0 < d.Q.side := by rw [hQ]; norm_num
  let p := descriptorAnchor e
  have hap : d.a ≤ p := hw.anchor_gt.le
  have hpN : p ≤ d.N := hw.anchor_lt.le.trans hvN
  have heq : d.a+(p-d.a) = p := Nat.add_sub_of_le hap
  have heqR : (d.a:ℝ)+((p-d.a:ℕ):ℝ) = (p:ℝ) := by exact_mod_cast heq
  have hcard (_l : Fin 2) : (d.retainedList d.a).card ≤ (d.N+1)^3+1 :=
    (remainingPolicyDescriptors_card d.profile hq).trans (Nat.le_succ _)
  have hL (_l : Fin 2) (b : PolicyDescriptor) (hb : b ∈ d.retainedList d.a) :
      descriptorLength (id b) ≤ descriptorLength e := by
    rw [hw.maximal]
    exact Finset.le_sup hb
  have hdepth : ((p-d.a:ℕ):ℝ) ≤ (d.v:ℝ)-((d.a:ℝ)+((p-d.a:ℕ):ℝ))+2*d.sig*d.N := by
    rw [heqR]
    exact hw.depth_scale
  have hlength : (descriptorLength e:ℝ) ≤ (d.v:ℝ)-((d.a:ℝ)+((p-d.a:ℕ):ℝ))+2*d.sig*d.N := by
    rw [heqR]
    exact hw.length_scale
  have hv : 0 ≤ (d.v:ℝ)-((d.a:ℝ)+((p-d.a:ℕ):ℝ)) := by
    rw [heqR]
    exact sub_nonneg.mpr (Nat.cast_le.mpr hw.anchor_lt.le)
  have hgap : ((max d.a (p-descriptorLength e):ℕ):ℝ)-d.a ≤ 2*d.sig*d.N := by
    have hg := hw.g_slack
    dsimp only [p] at *
    linarith [show 0 ≤ d.sig*(d.N:ℝ) by positivity]
  have hmain := h₁ d.N ((le_max_left _ _).trans hN)
    (fun _ : Fin 2 => d.retainedList d.a) (fun _ => id) k hcard hk
    (descriptorLength e) hL (fun _ => d.Q) (fun _ => hQ) (fun _ => d.ρ) d.mass B δ
    (fun _ => hprof) d.i h hi hh hhb d.a (p-d.a) d.v (by omega) hv hdepth hlength
    (by have htR : (d.v:ℝ) ≤ d.N := Nat.cast_le.mpr hvN; linarith [show (0:ℝ) ≤ (d.a:ℝ) from Nat.cast_nonneg _])
    (.parallel (max d.a (p-descriptorLength e)) p) hw.companion
    (max d.a (p-descriptorLength e)) (by simp only [id_eq,heq])
    (le_max_left _ _) (by rw [heq]; exact hw.g_lt.le) hgap d.X d.Y hX hY
  have hgraph : d.energy k h Ψ ≠ ⊤ ∧
      (d.energy k h Ψ).toReal ≤ ((2:ℝ)^d.N)^
        (-2*(d.profile p-d.profile d.a)+height d.profile d.a p+4000*(d.lam+d.sig)+eps/2) *
          finiteEnergyMaximum (d.children p) (d.cellEnergy (d.retainedList d.a) k h p Ψ)
            + ((2:ℝ)^d.N)^(-T) := by
    dsimp only at hmain
    simp only [heqR,heq] at hmain
    exact hmain
  have hk' (l : Fin 2) := d.child_budget hap (k l) (hk l)
  refine ⟨hgraph.1,fun row => d.cellEnergy_finite hQp (d.retainedList p) k K hk' h hh hhb p hΨ hpos hs row,
    hk',hgraph.2.trans ?_⟩
  have hdrop := d.child_maximum_drop hQp p hap hX hY k K hk h hh hhb hΨ hpos hs
  have hconst := h₂ d.N ((le_max_right _ _).trans hN)
  let E := -2*(d.profile p-d.profile d.a)+height d.profile d.a p+4000*(d.lam+d.sig)
  have habs : ((2:ℝ)^d.N)^(E+eps/2)*(symbolDerivativeConstant K^K)^4 ≤
      ((2:ℝ)^d.N)^(E+eps) := by
    calc
      _ ≤ ((2:ℝ)^d.N)^(E+eps/2)*((2:ℝ)^d.N)^(eps/2) := by gcongr
      _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  calc
    _ ≤ ((2:ℝ)^d.N)^(E+eps/2)*((symbolDerivativeConstant K^K)^4*d.childMaximum k h p Ψ)
        + ((2:ℝ)^d.N)^(-T) := by gcongr
    _ = (((2:ℝ)^d.N)^(E+eps/2)*(symbolDerivativeConstant K^K)^4)*d.childMaximum k h p Ψ
        + ((2:ℝ)^d.N)^(-T) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right habs (d.childMaximum_nonneg k h p Ψ)) le_rfl
end AngularStateData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SourceAngularDirect
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem source_angular_direct {lam sig kap eps : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap)
    (hgap : sig < kap/1000) (heps : 0 < eps) (T : ℝ) (K : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ d : AngularStateData,
      d.lam = lam → d.sig = sig → d.q = sourcePolicyBlock d.N kap →
      d.J = sourceSmoothingLevels sig kap → N₀ ≤ d.N → d.Q.side = 1 →
      d.a₀ ≤ d.a → d.a ≤ d.v → d.v ≤ d.t₀ → d.t₀ ≤ d.N →
      (d.t₀:ℝ) ≤ (d.v:ℝ)+sig*d.N → d.a+100*d.q < d.v → d.i+1 ≤ d.J →
      d.X.length = d.a → d.Y.length = d.a →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
      ∀ k : Fin 2 → PolicyDescriptor → ℕ, (∀ l, ∑ b ∈ d.retainedList d.a, k l b ≤ K) →
      ∀ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
      d.v-2*sourceFarBuffer d.N ((d.retainedList d.a).sup descriptorLength) d.sig ≤ d.a →
      ∃ e : PolicyDescriptor,
        DirectPolicyWitness d.profile d.N d.q d.a₀ d.t₀ d.a d.v d.sig e ∧
        let p := descriptorAnchor e
        d.energy k h Ψ ≠ ⊤ ∧ (∀ row, d.childEnergy k h p Ψ row ≠ ⊤) ∧
        (∀ l, ∑ b ∈ d.retainedList p, k l b ≤ K) ∧
        (d.energy k h Ψ).toReal ≤ ((2:ℝ)^d.N)^
          (-2*(d.profile p-d.profile d.a)+height d.profile d.a p+4000*(lam+sig)+eps) *
            d.childMaximum k h p Ψ + ((2:ℝ)^d.N)^(-T) := by
  obtain ⟨N₁,hN₁,h₁⟩ := uniform_source_ceiling_slack hsig hgap
  obtain ⟨N₂,h₂⟩ := AngularStateData.uniform_direct_graph hlam hsig heps T K
    (sourceSmoothingLevels sig kap) (sourceSmoothingLevels_pos hsig hkap) hΨ hpos hs
  refine ⟨max N₁ N₂,?_⟩
  intro d hdLam hdSig hdq hdJ hN hQ ha₀ hav hvt htN ht hw hi hX hY B δ hprof k hk h hh hhb hdir
  have hNpos : 0 < d.N := hN₁.trans_le ((le_max_left _ _).trans hN)
  have hq : 0 < d.q := by rw [hdq]; exact sourcePolicyBlock_pos hNpos hkap
  have hslack := h₁ d.N ((le_max_left _ _).trans hN)
  rw [← hdq,← hdSig] at hslack
  have hsig' : 0 < d.sig := hdSig ▸ hsig
  have ht' : (d.t₀:ℝ) ≤ (d.v:ℝ)+d.sig*d.N := by simpa only [hdSig] using ht
  obtain ⟨e,he⟩ := actual_direct_policy_witness d.profile hsig'.le hq hslack.1
    hslack.2.2 hslack.2.1 ht' hw hdir
  refine ⟨e,he,?_⟩
  exact h₂ d hdLam hdSig hdJ ((le_max_right _ _).trans hN) hQ hq (hvt.trans htN)
    (by omega) hX hY B δ hprof k hk h hh hhb e he
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SourceAngularReduction
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem source_angular_reduction {lam sig kap eps : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap)
    (hgap : sig < kap/1000) (heps : 0 < eps) (T : ℝ) (K : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ d : AngularStateData,
      d.lam = lam → d.sig = sig → d.q = sourcePolicyBlock d.N kap →
      d.J = sourceSmoothingLevels sig kap → N₀ ≤ d.N →
      d.Q.side = 1 → d.ρ d.Q.carrierᶜ = 0 →
      d.a₀ ≤ d.a → d.a ≤ d.v → d.v ≤ d.t₀ → d.t₀ ≤ d.N →
      (d.t₀:ℝ) ≤ (d.v:ℝ)+sig*d.N → d.a+100*d.q < d.v → d.i+1 ≤ d.J →
      d.X.length = d.a → d.Y.length = d.a →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
      ∀ k : Fin 2 → PolicyDescriptor → ℕ, (∀ l, ∑ b ∈ d.retainedList d.a, k l b ≤ K) →
      ∀ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
      d.energy k h Ψ ≠ ⊤ ∧ ∃ p : ℕ, d.a < p ∧ p < d.v ∧
        (∀ row, d.childEnergy k h p Ψ row ≠ ⊤) ∧
        (∀ l, ∑ b ∈ d.retainedList p, k l b ≤ K) ∧
        ((∃ e : PolicyDescriptor, p = descriptorAnchor e ∧
          DirectPolicyWitness d.profile d.N d.q d.a₀ d.t₀ d.a d.v d.sig e ∧
          (d.energy k h Ψ).toReal ≤ ((2:ℝ)^d.N)^
            (-2*(d.profile p-d.profile d.a)+height d.profile d.a p+4000*(lam+sig)+eps) *
              d.childMaximum k h p Ψ + ((2:ℝ)^d.N)^(-T)) ∨
        (p = d.v-2*sourceFarBuffer d.N ((d.retainedList d.a).sup descriptorLength) d.sig ∧
          p+5 < d.v ∧
          (∀ b ∈ Finset.Icc (d.a+9) (p+5), d.a < b ∧ b < d.v ∧ d.farDistanceMaximum b ≠ ⊤) ∧
          (d.energy k h Ψ).toReal ≤ ((2:ℝ)^d.N)^
            (-2*(d.profile p-d.profile d.a)+12*lam+eps)*d.childMaximum k h p Ψ +
              d.farSum p + ((2:ℝ)^d.N)^(-T))) := by
  obtain ⟨N₁,h₁⟩ := source_angular_direct hlam hsig hkap hgap heps T K hΨ hpos hs
  obtain ⟨N₂,h₂⟩ := AngularStateData.uniform_state_near_far hlam hsig heps T K
    (sourceSmoothingLevels sig kap) (sourceSmoothingLevels_pos hsig hkap) hΨ hpos hs
  refine ⟨max N₁ N₂,?_⟩
  intro d hdLam hdSig hdq hdJ hN hQ hcarry ha₀ hav hvt htN ht hw hi hX hY B δ hprof k hk h hh hhb
  let p := d.v-2*sourceFarBuffer d.N ((d.retainedList d.a).sup descriptorLength) d.sig
  by_cases hp : d.a < p
  · have hq : 0 < d.q := by
      rw [hdq]
      exact sourcePolicyBlock_pos (by omega : 0 < d.N) hkap
    have hn := h₂ d hdLam hdSig hdJ ((le_max_right _ _).trans hN) hQ hcarry hq ha₀ hvt htN
      hX hY B δ hprof k hk h hh hhb hp
    exact ⟨hn.2.1,p,hp,by omega,hn.2.2.1,hn.2.2.2.1,
      Or.inr ⟨rfl,hn.1,hn.2.2.2.2.1,hn.2.2.2.2.2⟩⟩
  · obtain ⟨e,he,hg⟩ := h₁ d hdLam hdSig hdq hdJ ((le_max_left _ _).trans hN) hQ ha₀ hav hvt
      htN ht hw hi hX hY B δ hprof k hk h hh hhb (by omega)
    exact ⟨hg.1,descriptorAnchor e,he.anchor_gt,he.anchor_lt,hg.2.1,hg.2.2.1,
      Or.inl ⟨e,rfl,he,hg.2.2.2⟩⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.FourierBandDecomposition
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem fourier_band_split (μ : Measure ℝ) [IsFiniteMeasure μ]
    {L H : ℝ} (hL : 0 ≤ L) (hLH : L ≤ H) :
    (∫ r in Icc (-H) H, ‖charFun μ r‖^2) =
      (∫ r in Icc (-L) L, ‖charFun μ r‖^2)+2*(∫ r in Icc L H, ‖charFun μ r‖^2) := by
  have hc : Continuous (fun r : ℝ => ‖charFun μ r‖^2) := continuous_charFun.norm.pow 2
  have hset (x y : ℝ) (hxy : x ≤ y) :
      (∫ r in Icc x y, ‖charFun μ r‖^2) = ∫ r in x..y, ‖charFun μ r‖^2 := by
    rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hxy]
  have heven (u : ℝ) :
      (∫ r in -u..0, ‖charFun μ r‖^2) = ∫ r in 0..u, ‖charFun μ r‖^2 := by
    have he := intervalIntegral.integral_comp_neg (f := fun r => ‖charFun μ r‖^2) (a := 0) (b := u)
    simpa only [fourier_energy_even,neg_zero] using he.symm
  have hband (u : ℝ) : (∫ r in -u..u, ‖charFun μ r‖^2) =
      2*(∫ r in 0..u, ‖charFun μ r‖^2) := by
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (a := -u) (b := 0)) (hc.intervalIntegrable (μ := volume) (a := 0) (b := u))
    rw [heven] at he
    linarith
  rw [hset _ _ (by linarith),hset _ _ (by linarith),hset _ _ hLH,hband,hband]
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (a := 0) (b := L)) (hc.intervalIntegrable (μ := volume) (a := L) (b := H))
  linarith
theorem fourier_dyadic_band_decomposition (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a t : ℕ} (hat : a ≤ t) :
    (∫ r in Icc (-((2:ℝ)^t)) ((2:ℝ)^t), ‖charFun μ r‖^2) =
      (∫ r in Icc (-((2:ℝ)^a)) ((2:ℝ)^a), ‖charFun μ r‖^2)+
      2*∑ v ∈ Finset.Ioc a t,
        ∫ r in Icc ((2:ℝ)^((v:ℝ)-1)) ((2:ℝ)^v), ‖charFun μ r‖^2 := by
  induction t,hat using Nat.le_induction with
  | base => simp
  | succ t hat ih =>
    rw [Finset.sum_Ioc_succ_top hat]
    have hs := fourier_band_split μ (L := (2:ℝ)^t) (H := (2:ℝ)^(t+1))
      (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ t))
    rw [ih] at hs
    have he : ((t+1:ℕ):ℝ)-1 = (t:ℝ) := by push_cast; ring
    rw [he,Real.rpow_natCast]
    linarith
theorem fourier_shell_le_band (μ : Measure ℝ) [IsFiniteMeasure μ] (v : ℕ) :
    (∫ r in Icc ((2:ℝ)^((v:ℝ)-1)) ((2:ℝ)^v), ‖charFun μ r‖^2) ≤
      ∫ r in Icc (-((2:ℝ)^v)) ((2:ℝ)^v), ‖charFun μ r‖^2 := by
  apply setIntegral_mono_set
    ((continuous_charFun.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    (Filter.Eventually.of_forall fun r => sq_nonneg ‖charFun μ r‖)
  exact Filter.Eventually.of_forall (fun r hr => ⟨by linarith [hr.1,Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) ((v:ℝ)-1),pow_pos (by norm_num : (0:ℝ)<2) v],hr.2⟩)
theorem fourier_shell_le_expanded (μ : Measure ℝ) [IsFiniteMeasure μ] (v : ℕ) :
    (∫ r in Icc ((2:ℝ)^((v:ℝ)-1)) ((2:ℝ)^v), ‖charFun μ r‖^2) ≤
      ∫ r in Icc ((2:ℝ)^((v:ℝ)-1)) ((2:ℝ)^((v:ℝ)+1)), ‖charFun μ r‖^2 := by
  apply setIntegral_mono_set
    ((continuous_charFun.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    (Filter.Eventually.of_forall fun r => sq_nonneg ‖charFun μ r‖)
  apply Filter.Eventually.of_forall
  intro r hr
  refine ⟨hr.1,hr.2.trans ?_⟩
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.FourierBandBound
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem finite_fourier_band_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {a t N : ℕ} (hat : a ≤ t) (htN : t ≤ N) {B : ℝ} (hB : 0 ≤ B)
    (hbase : (2:ℝ)^(-(a:ℝ))*(∫ r in Icc (-((2:ℝ)^a)) ((2:ℝ)^a), ‖charFun μ r‖^2) ≤ B)
    (hshell : ∀ v ∈ Finset.Ioc a t,
      (2:ℝ)^(-(a:ℝ))*(∫ r in Icc ((2:ℝ)^((v:ℝ)-1)) ((2:ℝ)^v), ‖charFun μ r‖^2) ≤ B) :
    (2:ℝ)^(-(a:ℝ))*(∫ r in Icc (-((2:ℝ)^t)) ((2:ℝ)^t), ‖charFun μ r‖^2) ≤
      (1+2*(N:ℝ))*B := by
  have hsum := Finset.sum_le_sum hshell
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  have hcard : ((Finset.Ioc a t).card:ℝ) ≤ (N:ℝ) := by
    rw [Nat.card_Ioc]
    exact_mod_cast (show t-a ≤ N by omega)
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_right hcard hB)
  rw [fourier_dyadic_band_decomposition μ hat]
  have he : (2:ℝ)^(-(a:ℝ))*(2*∑ v ∈ Finset.Ioc a t,
      ∫ r in Icc ((2:ℝ)^((v:ℝ)-1)) ((2:ℝ)^v), ‖charFun μ r‖^2) =
      2*∑ v ∈ Finset.Ioc a t, (2:ℝ)^(-(a:ℝ))*
        (∫ r in Icc ((2:ℝ)^((v:ℝ)-1)) ((2:ℝ)^v), ‖charFun μ r‖^2) := by
    rw [← Finset.mul_sum]
    ring
  rw [mul_add,he]
  nlinarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.DistanceFourierDifference
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory ComplexConjugate
public noncomputable def distanceDifferenceMeasure (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod μ).map (fun z : ℝ × ℝ => z.1-z.2)
public instance distanceDifferenceMeasure_finite (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (distanceDifferenceMeasure μ) := by
  unfold distanceDifferenceMeasure
  infer_instance
theorem integral_distanceDifferenceMeasure (μ : Measure ℝ) (F : ℝ → ℂ)
    (hF : StronglyMeasurable F) :
    (∫ s, F s ∂distanceDifferenceMeasure μ) = ∫ z, F (z.1-z.2) ∂μ.prod μ :=
  integral_map_of_stronglyMeasurable (by fun_prop) hF
theorem charFun_distanceDifferenceMeasure (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) :
    charFun (distanceDifferenceMeasure μ) r = (‖charFun μ r‖^2:ℂ) := by
  rw [charFun_apply_real,integral_distanceDifferenceMeasure μ _ (by fun_prop)]
  have he : (fun z : ℝ × ℝ => Complex.exp ((r*(z.1-z.2):ℝ)*Complex.I)) =
      fun z => Complex.exp ((r*z.1:ℝ)*Complex.I) *
        conj (Complex.exp ((r*z.2:ℝ)*Complex.I)) := by
    funext z
    rw [← Complex.exp_conj,← Complex.exp_add]
    congr 1
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  simp only [Complex.ofReal_mul] at he
  rw [he,integral_prod_mul (fun x : ℝ => Complex.exp ((r:ℂ)*x*Complex.I))
    (fun y : ℝ => conj (Complex.exp ((r:ℂ)*y*Complex.I))),integral_conj,← charFun_apply_real,Complex.mul_conj]
  exact_mod_cast Complex.normSq_eq_norm_sq (charFun μ r)
theorem integral_charFun_scale_swap (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (A : ℝ) :
    (∫ s, charFun μ (A*s) ∂ν) = ∫ r, charFun ν (A*r) ∂μ := by
  simp only [charFun_apply_real]
  rw [integral_integral_swap]
  · apply integral_congr_ae
    filter_upwards with r
    apply integral_congr_ae
    filter_upwards with s
    congr 2
    push_cast
    ring
  · exact (integrable_const (1:ℝ)).mono (by fun_prop)
      (by filter_upwards with z; simp [Function.uncurry,Complex.norm_exp])
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.DistanceSincKernel
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
public noncomputable def distanceSincKernel (u s : ℝ) : ℝ := (Real.sinc (u*s))^2
theorem distanceSincKernel_nonneg (u s : ℝ) : 0 ≤ distanceSincKernel u s := sq_nonneg _
theorem distanceSincKernel_le_one (u s : ℝ) : distanceSincKernel u s ≤ 1 := by
  have h := Real.abs_sinc_le_one (u*s)
  dsimp [distanceSincKernel]
  exact (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (by norm_num))
theorem continuous_distanceSincKernel (u : ℝ) : Continuous (distanceSincKernel u) :=
  (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
theorem exists_distanceSincKernel : ∃ u : ℝ, 0 < u ∧ 2*u ≤ 1 ∧
    ∀ s : ℝ, |s| ≤ 100 → (1/4:ℝ) ≤ distanceSincKernel u s := by
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp
    Real.continuous_sinc.continuousAt (1/2:ℝ) (by norm_num)
  let u := min (δ/201) (1/4:ℝ)
  have hu : 0 < u := lt_min (by positivity) (by norm_num)
  refine ⟨u,hu,by have := min_le_right (δ/201) (1/4:ℝ); dsimp [u]; linarith,?_⟩
  intro s hs
  have hb : |u*s| < δ := by
    rw [abs_mul,abs_of_pos hu]
    have h₁ := mul_le_mul_of_nonneg_left hs hu.le
    have h₂ := min_le_left (δ/201) (1/4:ℝ)
    dsimp [u] at h₁ ⊢
    nlinarith
  have hc := hclose (show dist (u*s) 0 < δ by simpa [Real.dist_eq] using hb)
  rw [Real.dist_eq,Real.sinc_zero] at hc
  have hp : 1/2 < Real.sinc (u*s) := by have := (abs_lt.mp hc).1; linarith
  dsimp [distanceSincKernel]
  nlinarith
theorem interval_exp_eq_sinc (u s : ℝ) :
    (∫ r in -u..u, Complex.exp ((r*s:ℝ)*Complex.I)) =
      ((2*u*Real.sinc (u*s):ℝ):ℂ) := by
  by_cases hs : s = 0
  · simp [hs]
    ring
  have h := intervalIntegral.integral_comp_mul_right
    (fun t : ℝ => Complex.exp (t*Complex.I)) (a := -u) (b := u) hs
  rw [neg_mul,integral_exp_mul_I_eq_sinc] at h
  rw [h]
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hs' : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  field_simp
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.DistanceFrequencyBox
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
public noncomputable def distanceFrequencyBox (u : ℝ) : Measure ℝ := volume.restrict (Ioc (-u) u)
public instance distanceFrequencyBox_finite (u : ℝ) : IsFiniteMeasure (distanceFrequencyBox u) := by
  unfold distanceFrequencyBox
  infer_instance
theorem distanceFrequencyBox_mass {u : ℝ} (hu : 0 ≤ u) :
    distanceFrequencyBox u univ = ENNReal.ofReal (2*u) := by
  simp only [distanceFrequencyBox,Measure.restrict_apply_univ,Real.volume_Ioc]
  apply (ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.mpr (neg_le_self hu))
    (mul_nonneg (by norm_num) hu)).2
  ring
theorem distanceFrequencyBox_charFun {u : ℝ} (hu : 0 ≤ u) (s : ℝ) :
    charFun (distanceFrequencyBox u) s = ((2*u*Real.sinc (u*s):ℝ):ℂ) := by
  rw [charFun_apply_real]
  change (∫ r in Ioc (-u) u, Complex.exp ((s:ℂ)*r*Complex.I)) = _
  rw [← intervalIntegral.integral_of_le (by linarith : -u ≤ u)]
  simpa only [Complex.ofReal_mul,mul_comm (s:ℂ)] using interval_exp_eq_sinc u s
theorem distanceFrequencyBox_difference_charFun {u : ℝ} (hu : 0 ≤ u) (s : ℝ) :
    charFun (distanceDifferenceMeasure (distanceFrequencyBox u)) s =
      (((2*u)^2 * distanceSincKernel u s:ℝ):ℂ) := by
  rw [charFun_distanceDifferenceMeasure,distanceFrequencyBox_charFun hu,
    Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_pow,sq_abs]
  congr 1
  dsimp [distanceSincKernel]
  ring
theorem distanceFrequencyBox_difference_le_volume {u : ℝ} (hu : 0 ≤ u) :
    distanceDifferenceMeasure (distanceFrequencyBox u) ≤ ENNReal.ofReal (2*u) • volume := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [distanceDifferenceMeasure,Measure.map_apply (by fun_prop) hS,
    Measure.prod_apply (hS.preimage (by fun_prop))]
  calc
    _ ≤ ∫⁻ x, volume S ∂distanceFrequencyBox u := by
      apply lintegral_mono
      intro x
      calc
        _ ≤ volume ((fun y : ℝ => x-y) ⁻¹' S) := Measure.restrict_apply_le _ _
        _ = volume S := (volume.measurePreserving_sub_left x).measure_preimage hS.nullMeasurableSet
    _ = _ := by
      rw [lintegral_const,distanceFrequencyBox_mass hu,Measure.smul_apply,smul_eq_mul,mul_comm]
theorem distanceFrequencyBox_difference_supported {u : ℝ} :
    ∀ᵐ s ∂distanceDifferenceMeasure (distanceFrequencyBox u), s ∈ Icc (-2*u) (2*u) := by
  rw [distanceDifferenceMeasure,ae_map_iff (by fun_prop) (by measurability)]
  have hm : ∀ᵐ x ∂distanceFrequencyBox u, x ∈ Ioc (-u) u := ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm,
    Measure.quasiMeasurePreserving_snd.ae hm] with z hz₁ hz₂
  exact ⟨by linarith [hz₁.1,hz₂.2],by linarith [hz₁.2,hz₂.1]⟩
theorem distanceFrequencyBox_difference_le_band {u : ℝ} (hu : 0 ≤ u) :
    distanceDifferenceMeasure (distanceFrequencyBox u) ≤
      ENNReal.ofReal (2*u) • volume.restrict (Icc (-2*u) (2*u)) := by
  calc
    _ = (distanceDifferenceMeasure (distanceFrequencyBox u)).restrict (Icc (-2*u) (2*u)) :=
      (Measure.restrict_eq_self_of_ae_mem distanceFrequencyBox_difference_supported).symm
    _ ≤ (ENNReal.ofReal (2*u) • volume).restrict (Icc (-2*u) (2*u)) :=
      Measure.restrict_mono (Subset.refl _) (distanceFrequencyBox_difference_le_volume hu)
    _ = _ := Measure.restrict_smul _ _ _
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.DistanceSincSpectralIdentity
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem distanceSincKernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (u A : ℝ) :
    Integrable (fun s => distanceSincKernel u (A*s)) μ := by
  apply (integrable_const (1:ℝ)).mono
  · exact ((continuous_distanceSincKernel u).comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable
  · filter_upwards with s
    rw [Real.norm_eq_abs,abs_of_nonneg (distanceSincKernel_nonneg _ _),norm_one]
    exact distanceSincKernel_le_one _ _
theorem charFun_sq_integrable_finite (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (A : ℝ) :
    Integrable (fun r => ‖charFun μ (A*r)‖^2) ν := by
  apply (integrable_const ((μ.real univ)^2)).mono
  · exact ((measurable_charFun.comp (measurable_const.mul measurable_id)).norm.pow_const 2).aestronglyMeasurable
  · filter_upwards with r
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le _) 2
theorem distanceSincKernel_spectral_identity (μ : Measure ℝ) [IsFiniteMeasure μ]
    {u : ℝ} (hu : 0 ≤ u) (A : ℝ) :
    (2*u)^2 * (∫ s, distanceSincKernel u (A*s) ∂distanceDifferenceMeasure μ) =
      ∫ r, ‖charFun μ (A*r)‖^2 ∂distanceDifferenceMeasure (distanceFrequencyBox u) := by
  have h := integral_charFun_scale_swap
    (distanceDifferenceMeasure (distanceFrequencyBox u)) (distanceDifferenceMeasure μ) A
  simp only [distanceFrequencyBox_difference_charFun hu,charFun_distanceDifferenceMeasure] at h
  have hr : (∫ s, (2*u)^2 * distanceSincKernel u (A*s) ∂distanceDifferenceMeasure μ) =
      ∫ r, ‖charFun μ (A*r)‖^2 ∂distanceDifferenceMeasure (distanceFrequencyBox u) := by
    apply Complex.ofReal_injective
    simpa only [← Complex.ofReal_pow,integral_complex_ofReal] using h
  rwa [integral_const_mul] at hr
theorem distanceSincKernel_frequency_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {u : ℝ} (hu : 0 < u) (A : ℝ) :
    (2*u) * (∫ s, distanceSincKernel u (A*s) ∂distanceDifferenceMeasure μ) ≤
      ∫ r in Icc (-2*u) (2*u), ‖charFun μ (A*r)‖^2 := by
  have hi := charFun_sq_integrable_finite μ (volume.restrict (Icc (-2*u) (2*u))) A
  have hb := integral_mono_measure (distanceFrequencyBox_difference_le_band hu.le)
    (Filter.Eventually.of_forall (fun r => sq_nonneg ‖charFun μ (A*r)‖))
    (hi.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*u),smul_eq_mul,
    ← distanceSincKernel_spectral_identity μ hu.le A] at hb
  nlinarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.DistanceSincCollision
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem distanceSincKernel_collision_bound (ν : Measure ℝ) [IsFiniteMeasure ν]
    {u A : ℝ} (hA : 0 < A)
    (hu : ∀ s : ℝ, |s| ≤ 100 → (1/4:ℝ) ≤ distanceSincKernel u s) :
    ν.real {s : ℝ | |s| ≤ 100/A} ≤ 4 * ∫ s, distanceSincKernel u (A*s) ∂ν := by
  let S : Set ℝ := {s | |s| ≤ 100/A}
  have hS : MeasurableSet S := by dsimp [S]; measurability
  have hb := integral_mono ((integrable_const (1/4:ℝ)).indicator hS)
    (distanceSincKernel_integrable ν u A) (show ∀ s, S.indicator (fun _ => (1/4:ℝ)) s ≤
      distanceSincKernel u (A*s) from by
      intro s
      by_cases hs : s ∈ S
      · rw [Set.indicator_of_mem hs]
        apply hu
        rw [abs_mul,abs_of_pos hA]
        have h := (le_div_iff₀ hA).mp hs
        nlinarith
      · rw [Set.indicator_of_notMem hs]
        exact distanceSincKernel_nonneg _ _)
  rw [integral_indicator_const _ hS,smul_eq_mul] at hb
  dsimp [S] at hb
  linarith
theorem integral_scale_Icc (f : ℝ → ℝ) {A u : ℝ} (hA : 0 < A) (hu : 0 ≤ u) :
    A * (∫ r in Icc (-u) u, f (A*r)) = ∫ r in Icc (-A*u) (A*u), f r := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -u ≤ u),
    ← intervalIntegral.integral_of_le (by nlinarith : -A*u ≤ A*u)]
  have h := intervalIntegral.smul_integral_comp_mul_left f (a := -u) (b := u) A
  simpa only [smul_eq_mul,mul_neg,neg_mul] using h
theorem distanceSincKernel_scaled_frequency_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {u A : ℝ} (hu : 0 < u) (hu₁ : 2*u ≤ 1) (hA : 0 < A) :
    A*(2*u) * (∫ s, distanceSincKernel u (A*s) ∂distanceDifferenceMeasure μ) ≤
      ∫ r in Icc (-A) A, ‖charFun μ r‖^2 := by
  have h := mul_le_mul_of_nonneg_left (distanceSincKernel_frequency_bound μ hu A) hA.le
  rw [show -2*u = -(2*u) by ring,integral_scale_Icc (fun r => ‖charFun μ r‖^2) hA (by positivity)] at h
  have hs : Icc (-A*(2*u)) (A*(2*u)) ⊆ Icc (-A) A := by
    intro r hr
    constructor <;> nlinarith [hr.1,hr.2]
  have hi : IntegrableOn (fun r => ‖charFun μ r‖^2) (Icc (-A) A) := by
    simpa only [one_mul,IntegrableOn] using charFun_sq_integrable_finite μ (volume.restrict (Icc (-A) A)) 1
  have hb := integral_mono_measure (Measure.restrict_mono hs le_rfl)
    (Filter.Eventually.of_forall (fun r => sq_nonneg ‖charFun μ r‖)) hi
  apply le_trans ?_ hb
  simpa only [mul_assoc] using h
theorem finite_measure_distance_collision_fourier : ∃ C : ℝ, 0 < C ∧
    ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (A : ℝ), 0 < A →
      A * (μ.prod μ).real {z : ℝ × ℝ | |z.1-z.2| ≤ 100/A} ≤
        C * ∫ r in Icc (-A) A, ‖charFun μ r‖^2 := by
  obtain ⟨u,hu,hu₁,hkernel⟩ := exists_distanceSincKernel
  refine ⟨2/u,by positivity,?_⟩
  intro μ _ A hA
  have hl := distanceSincKernel_collision_bound (distanceDifferenceMeasure μ) hA hkernel
  have hh := distanceSincKernel_scaled_frequency_bound μ hu hu₁ hA
  have he : (distanceDifferenceMeasure μ).real {s : ℝ | |s| ≤ 100/A} =
      (μ.prod μ).real {z : ℝ × ℝ | |z.1-z.2| ≤ 100/A} := by
    simp only [measureReal_def,distanceDifferenceMeasure]
    rw [Measure.map_apply (by fun_prop) (by measurability)]
    rfl
  rw [he] at hl
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hu).mpr
  have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ A*u by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)
  nlinarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.WeightedDistanceCoincidence
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
theorem weighted_lower_constant_sq (d : PositiveDistanceData) :
    (d.levelMass^(-2:ℤ) * (2004:ℝ)^(-(1/2:ℝ)))^2 =
      (d.levelMass^4 * 2004)⁻¹ := by
  have hr : ((2004:ℝ)^(-(1/2:ℝ)))^2 = (2004:ℝ)⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2004)]
    norm_num
  rw [mul_pow,hr]
  norm_num only [zpow_neg,zpow_ofNat]
  field_simp
theorem normalization_weighted_identity (d : PositiveDistanceData) :
    d.normalization.toReal = (2004*(2:ℝ)^((d.t:ℝ)-d.a)) *
      (d.levelMass^(-2:ℤ) * (2004:ℝ)^(-(1/2:ℝ)))^2 := by
  rw [normalization,ENNReal.toReal_ofReal (by positivity),d.weighted_lower_constant_sq]
  field_simp
theorem weightedDistance_collision_lower (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) (hcarry : d.ρ d.Q.carrierᶜ = 0)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    (d.levelMass^(-2:ℤ) * (2004:ℝ)^(-(1/2:ℝ)))^2 * (d.distance.prod d.distance).real S ≤
      (d.weightedDistance.prod d.weightedDistance).real S := by
  let := d.weightedDistance_isFinite hQ hs
  have hc : 0 ≤ d.levelMass^(-2:ℤ) * (2004:ℝ)^(-(1/2:ℝ)) := by positivity
  have hp := Measure.prod_mono (d.weightedDistance_lower hQ hs hcarry)
    (d.weightedDistance_lower hQ hs hcarry)
  have h := ENNReal.toReal_mono (measure_ne_top (d.weightedDistance.prod d.weightedDistance) S)
    (Measure.le_iff.mp hp S hS)
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,Measure.smul_apply,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at h
  simpa only [pow_two,measureReal_def] using h
theorem coincidence_le_weighted_collision (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) (hcarry : d.ρ d.Q.carrierᶜ = 0) :
    d.coincidence.toReal ≤ 2004*(2:ℝ)^((d.t:ℝ)-d.a) *
      (d.weightedDistance.prod d.weightedDistance).real
        {z : ℝ × ℝ | |z.1-z.2| ≤ 100*d.width} := by
  have h := d.weightedDistance_collision_lower hQ hs hcarry
    {z : ℝ × ℝ | |z.1-z.2| ≤ 100*d.width} (by measurability)
  have he : d.coincidence.toReal = d.normalization.toReal *
      (d.distance.prod d.distance).real {z : ℝ × ℝ | |z.1-z.2| ≤ 100*d.width} := by
    rw [coincidence,ENNReal.toReal_mul,measureReal_def,d.distance_collision]
  rw [he,d.normalization_weighted_identity,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualDistanceEquation20
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem actual_weighted_distance_equation20 : ∃ C : ℝ, 0 < C ∧
    ∀ (d : PositiveDistanceData) [IsFiniteMeasure d.ρ], 0 < d.Q.side →
      d.StronglySeparated → d.ρ d.Q.carrierᶜ = 0 →
      d.coincidence.toReal ≤ C*(2:ℝ)^(-(d.a:ℝ)) *
        ∫ r in Icc (-((2:ℝ)^d.t)) ((2:ℝ)^d.t), ‖charFun d.weightedDistance r‖^2 := by
  obtain ⟨C,hC,hfourier⟩ := finite_measure_distance_collision_fourier
  refine ⟨2004*C,by positivity,?_⟩
  intro d _ hQ hs hcarry
  let := d.weightedDistance_isFinite hQ hs
  have hf := hfourier d.weightedDistance ((2:ℝ)^d.t) (by positivity)
  have hd := d.coincidence_le_weighted_collision hQ hs hcarry
  have hw : 100*d.width = 100/(2:ℝ)^d.t := by
    simp only [PositiveDistanceData.width,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast,div_eq_mul_inv]
  have hp : (2:ℝ)^((d.t:ℝ)-d.a) = (2:ℝ)^(-(d.a:ℝ)) * (2:ℝ)^d.t := by
    rw [← Real.rpow_natCast,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  rw [hw,hp] at hd
  have h := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2004*(2:ℝ)^(-(d.a:ℝ)) by positivity)
  calc
    _ ≤ (2004*(2:ℝ)^(-(d.a:ℝ))) *
        (((2:ℝ)^d.t)*(d.weightedDistance.prod d.weightedDistance).real
          {z : ℝ × ℝ | |z.1-z.2| ≤ 100/(2:ℝ)^d.t}) := by
      simpa only [mul_assoc] using hd
    _ ≤ _ := h
    _ = _ := by ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.WeightedDistanceLowFrequency
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
theorem weightedDistance_mass_le (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) :
    d.weightedDistance.real univ ≤
      ((d.ρ (d.Q.descendant d.X).carrier).toReal / d.levelMass) *
      ((d.ρ (d.Q.descendant d.Y).carrier).toReal / d.levelMass) := by
  have hm := Measure.le_iff.mp (d.weightedPair_le hQ hs) univ MeasurableSet.univ
  have h := ENNReal.toReal_mono (by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hm
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at h
  have hp : d.cellPair univ =
      d.ρ (d.Q.descendant d.X).carrier * d.ρ (d.Q.descendant d.Y).carrier := by
    unfold cellPair
    rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ]
  rw [hp,ENNReal.toReal_mul] at h
  have hw : d.weightedDistance.real univ = (d.weightedPair univ).toReal := by
    rw [measureReal_def,weightedDistance,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ]
  rw [hw]
  convert h using 1
  norm_num only [zpow_neg,zpow_ofNat]
  field_simp
theorem weightedDistance_profile_mass (d : PositiveDistanceData) {B : ℕ} {δ : ℝ}
    (hd : RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass)
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) (ha : d.a ≤ d.N)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a) :
    d.weightedDistance.real univ ≤ ((2:ℝ)^d.N)^(6*d.lam) := by
  let := hd.probability
  have hx := hd.normalized_cell_mass_le ha hX
  have hy := hd.normalized_cell_mass_le ha hY
  have h := mul_le_mul hx hy (by positivity) (by positivity)
  rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^d.N),
    show 3*d.lam+3*d.lam = 6*d.lam by ring] at h
  exact (d.weightedDistance_mass_le hQ hs).trans h
theorem weightedDistance_low_frequency (d : PositiveDistanceData) {B : ℕ} {δ : ℝ}
    (hd : RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass)
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) (ha : d.a ≤ d.N)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a) :
    (2:ℝ)^(-(d.a:ℝ)) *
      (∫ r in Icc (-((2:ℝ)^d.a)) ((2:ℝ)^d.a), ‖charFun d.weightedDistance r‖^2) ≤
        2*((2:ℝ)^d.N)^(12*d.lam) := by
  let := hd.probability
  let := d.weightedDistance_isFinite hQ hs
  have hm := d.weightedDistance_profile_mass hd hQ hs ha hX hY
  have hb : ∀ r : ℝ, ‖charFun d.weightedDistance r‖^2 ≤ ((2:ℝ)^d.N)^(12*d.lam) := by
    intro r
    have h := pow_le_pow_left₀ (norm_nonneg _) ((norm_charFun_le r).trans hm) 2
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (2:ℝ)^d.N) (6*d.lam) 2] at h
    convert h using 1
    congr 1
    ring
  have hi : IntegrableOn (fun r => ‖charFun d.weightedDistance r‖^2)
      (Icc (-((2:ℝ)^d.a)) ((2:ℝ)^d.a)) := by
    simpa only [one_mul,IntegrableOn] using charFun_sq_integrable_finite d.weightedDistance
      (volume.restrict (Icc (-((2:ℝ)^d.a)) ((2:ℝ)^d.a))) 1
  have h := integral_mono hi (integrable_const (((2:ℝ)^d.N)^(12*d.lam))) hb
  rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (neg_le_self (by positivity)))] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^(-(d.a:ℝ)) by positivity)
  apply h'.trans_eq
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
  field_simp
  ring
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.DistanceFrequencyMajorant
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem distanceFrequencyBox_two_lower :
    (2:ℝ≥0∞) • volume.restrict (Icc (-1:ℝ) 1) ≤
      distanceDifferenceMeasure (distanceFrequencyBox 2) := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [distanceDifferenceMeasure,Measure.map_apply (by fun_prop) hS,
    Measure.prod_apply (hS.preimage (by fun_prop))]
  have hsub : distanceFrequencyBox 1 ≤ distanceFrequencyBox 2 :=
    Measure.restrict_mono (Ioc_subset_Ioc (by norm_num) (by norm_num)) le_rfl
  calc
    _ = ∫⁻ _x, volume (S ∩ Icc (-1:ℝ) 1) ∂distanceFrequencyBox 1 := by
      rw [lintegral_const,distanceFrequencyBox_mass (by norm_num),
        Measure.smul_apply,Measure.restrict_apply hS,smul_eq_mul]
      norm_num
      exact mul_comm _ _
    _ ≤ ∫⁻ x, distanceFrequencyBox 2 ((fun y : ℝ => x-y) ⁻¹' S) ∂distanceFrequencyBox 1 := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx
      rw [distanceFrequencyBox,Measure.restrict_apply (hS.preimage (by fun_prop))]
      rw [← (volume.measurePreserving_sub_left x).measure_preimage
        (hS.inter measurableSet_Icc).nullMeasurableSet]
      apply measure_mono
      intro y hy
      refine ⟨hy.1,?_,?_⟩ <;> dsimp at * <;> linarith [hy.2.1,hy.2.2,hx.1,hx.2]
    _ ≤ _ := lintegral_mono' hsub (fun _ => le_rfl)
theorem distanceSincKernel_two_decay (s : ℝ) :
    distanceSincKernel 2 s ≤ 4/(1+|s|)^2 := by
  have hden : 0 < (1+|s|)^2 := by positivity
  apply (le_div_iff₀ hden).mpr
  by_cases hs : |s| ≤ 1
  · have h := distanceSincKernel_le_one 2 s
    have hn := distanceSincKernel_nonneg 2 s
    nlinarith [abs_nonneg s,mul_le_mul_of_nonneg_right h (sq_nonneg (1+|s|))]
  · have hs' : 1 < |s| := lt_of_not_ge hs
    have hn : s ≠ 0 := by intro h; norm_num [h] at hs'
    have he : distanceSincKernel 2 s * (2*s)^2 = (Real.sin (2*s))^2 := by
      rw [distanceSincKernel,Real.sinc_of_ne_zero (mul_ne_zero (by norm_num) hn),div_pow]
      field_simp
    have hb : (Real.sin (2*s))^2 ≤ 1 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (2*s)) 2
      simpa only [sq_abs,one_pow] using h
    have hn' := distanceSincKernel_nonneg 2 s
    have hsq : (1+|s|)^2 ≤ 4*s^2 := by nlinarith [sq_abs s]
    have hm := mul_le_mul_of_nonneg_left hsq hn'
    nlinarith
theorem frequency_band_le_sinc (μ : Measure ℝ) [IsFiniteMeasure μ] (A : ℝ) :
    (∫ r in Icc (-1:ℝ) 1, ‖charFun μ (A*r)‖^2) ≤
      8 * ∫ s, distanceSincKernel 2 (A*s) ∂distanceDifferenceMeasure μ := by
  have hi := charFun_sq_integrable_finite μ (distanceDifferenceMeasure (distanceFrequencyBox 2)) A
  have h := integral_mono_measure distanceFrequencyBox_two_lower
    (Filter.Eventually.of_forall (fun r => sq_nonneg ‖charFun μ (A*r)‖)) hi
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofNat,
    ← distanceSincKernel_spectral_identity μ (by norm_num : (0:ℝ) ≤ 2) A] at h
  norm_num at h
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.DistanceBandKernelBound
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem distanceBandKernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ]
    {A : ℝ} (hA : 0 ≤ A) :
    Integrable (fun z : ℝ × ℝ => 1/(1+A*|z.1-z.2|)^2) (μ.prod μ) := by
  apply (integrable_const (1:ℝ)).mono (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_one]
  apply (div_le_one (by positivity : 0 < (1+A*|z.1-z.2|)^2)).mpr
  nlinarith [mul_nonneg hA (abs_nonneg (z.1-z.2))]
theorem distance_band_kernel_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    {A : ℝ} (hA : 0 < A) :
    (∫ r in Icc (-A) A, ‖charFun μ r‖^2) ≤
      32*A * ∫ z : ℝ × ℝ, 1/(1+A*|z.1-z.2|)^2 ∂μ.prod μ := by
  have h := mul_le_mul_of_nonneg_left (frequency_band_le_sinc μ A) hA.le
  rw [integral_scale_Icc (fun r => ‖charFun μ r‖^2) hA (by norm_num : (0:ℝ) ≤ 1)] at h
  simp only [mul_one] at h
  have he : (∫ s, distanceSincKernel 2 (A*s) ∂distanceDifferenceMeasure μ) =
      ∫ z : ℝ × ℝ, distanceSincKernel 2 (A*(z.1-z.2)) ∂μ.prod μ :=
    integral_map_of_stronglyMeasurable (by fun_prop)
      (((continuous_distanceSincKernel 2).comp (continuous_const.mul continuous_id)).stronglyMeasurable)
  rw [he] at h
  have hi : Integrable (fun z : ℝ × ℝ => distanceSincKernel 2 (A*(z.1-z.2))) (μ.prod μ) := by
    apply (integrable_const (1:ℝ)).mono (by
      exact ((continuous_distanceSincKernel 2).comp
        (continuous_const.mul (continuous_fst.sub continuous_snd))).aestronglyMeasurable)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (distanceSincKernel_nonneg _ _),norm_one]
    exact distanceSincKernel_le_one _ _
  have hk := integral_mono hi ((distanceBandKernel_integrable μ hA.le).const_mul 4)
    (show ∀ z : ℝ × ℝ, distanceSincKernel 2 (A*(z.1-z.2)) ≤
      4*(1/(1+A*|z.1-z.2|)^2) from by
      intro z
      simpa only [abs_mul,abs_of_pos hA,mul_one_div] using
        distanceSincKernel_two_decay (A*(z.1-z.2)))
  rw [integral_const_mul] at hk
  have hh := mul_le_mul_of_nonneg_left hk (show 0 ≤ A*8 by positivity)
  nlinarith
theorem distance_band_kernel_bound_ennreal (μ : Measure ℝ) [IsFiniteMeasure μ]
    {A : ℝ} (hA : 0 < A) :
    ENNReal.ofReal (∫ r in Icc (-A) A, ‖charFun μ r‖^2) ≤
      ENNReal.ofReal (32*A) *
        ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (1/(1+A*|z.1-z.2|)^2) ∂μ.prod μ := by
  have h := ENNReal.ofReal_le_ofReal (distance_band_kernel_bound μ hA)
  rw [ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal
    (distanceBandKernel_integrable μ hA.le) (Filter.Eventually.of_forall (fun _ => by positivity))] at h
  exact h
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.WeightedDistanceNestedSupport
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem uniform_weighted_distance_nested_support {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ (d : PositiveDistanceData) [IsFiniteMeasure d.ρ], N₀ ≤ d.N → d.sig = sig → d.J = J →
      d.Q.side = 1 → d.ρ d.Q.carrierᶜ = 0 → 0 < d.q → d.t ≤ d.N →
      ∀ v ≤ d.t, ∀ᵐ z ∂d.cellPair, d.spatialWeight z ≠ 0 →
        z ∈ ({d with t := v, i := d.i+1} : PositiveDistanceData).good := by
  obtain ⟨N₀,h₀⟩ := uniform_descriptorAngleMask_support hsig hJ
  refine ⟨N₀,?_⟩
  intro d _ hN hsig' hJ' hQ hcarry hq ht v hv
  have hQpos : 0 < d.Q.side := by rw [hQ]; norm_num
  have ha : ∀ᵐ z ∂d.cellPair, ∀ n : ℕ,
      (∃ P ∈ occupiedAnchorPaths d.Q d.ρ n, z.1 ∈ (d.Q.descendant P).carrier) ∧
      (∃ P ∈ occupiedAnchorPaths d.Q d.ρ n, z.2 ∈ (d.Q.descendant P).carrier) :=
    (ae_mono (Measure.prod_mono (μ' := d.ρ) (ν' := d.ρ)
      Measure.restrict_le_self Measure.restrict_le_self)) (ae_all_occupied_pair d.Q d.ρ hcarry)
  filter_upwards [ha] with z hz hn
  have hm : d.minimalMask z ≠ 0 := (mul_ne_zero_iff.mp hn).2
  have hm₁ := (mul_ne_zero_iff.mp hm).1
  have hm₂ := (mul_ne_zero_iff.mp hm).2
  intro b hb
  have hb' := policyDescriptorList_mono (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) (le_refl d.a) hv hb
  have hvalid := policyDescriptor_valid _ hq ht hb'
  have hmask (x : Plane)
      (hx : ∃ P ∈ occupiedAnchorPaths d.Q d.ρ (descriptorAnchor b), x ∈ (d.Q.descendant P).carrier)
      (hmx : descriptorSpatialMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i b x
        (sourceRadialUnit z.2 z.1) ≠ 0) :
      (x,sourceRadialUnit z.2 z.1) ∈ endpointDescriptorGood
        d.Q d.ρ d.mass d.N d.lam d.sig d.J (d.i+1) b := by
    obtain ⟨P,hP,hx⟩ := hx
    apply endpointDescriptorGood_of_occupied d.Q hQpos d.ρ d.mass d.N d.lam d.sig d.J
      (d.i+1) b x _ P hP hx
    have hh := h₀ d.N hN d.Q hQ d.ρ d.mass d.lam d.i b hvalid P hP x hx
    rw [← hsig',← hJ'] at hh
    have hmem : sourceAngle (sourceRadialUnit z.2 z.1) ∈
        tsupport (descriptorAngleMask d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i b x) := by
      apply subset_tsupport
      simpa only [Function.mem_support,descriptorAngleMask,sourceUnitDirection_sourceAngle] using hmx
    simpa only [mem_preimage,sourceUnitDirection_sourceAngle] using hh hmem
  exact ⟨hmask z.1 (hz _).1 (Finset.prod_ne_zero_iff.mp hm₁ b hb'),
    hmask z.2 (hz _).2 (Finset.prod_ne_zero_iff.mp hm₂ b hb')⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.WeightedDistanceNestedDomination
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
theorem weightedDistance_le_nested (d : PositiveDistanceData) [SFinite d.ρ]
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) (v : ℕ)
    (hgood : ∀ᵐ z ∂d.cellPair, d.spatialWeight z ≠ 0 →
      z ∈ ({d with t := v,i := d.i+1} : PositiveDistanceData).good) :
    d.weightedDistance ≤ ENNReal.ofReal (d.levelMass^(-2:ℤ)) •
      ({d with t := v,i := d.i+1} : PositiveDistanceData).distance := by
  let e : PositiveDistanceData := {d with t := v,i := d.i+1}
  have hp : d.weightedPair ≤ ENNReal.ofReal (d.levelMass^(-2:ℤ)) • e.pair := by
    change d.weightedPair ≤ ENNReal.ofReal (d.levelMass^(-2:ℤ)) • d.cellPair.restrict e.good
    rw [← withDensity_const,← withDensity_indicator e.measurable_good]
    apply withDensity_mono
    filter_upwards [d.ae_cellPair_mem,hgood] with z hz hg
    by_cases hw : d.spatialWeight z = 0
    · simp only [hw,mul_zero,ENNReal.ofReal_zero]
      exact zero_le
    · rw [Set.indicator_of_mem (hg hw)]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity)
        (d.spatialWeight_le_one hQ hs hz.1 hz.2))
  have h := Measure.map_mono hp (continuous_fst.dist continuous_snd).measurable
  simpa only [weightedDistance,distance,
    _oai_Measure_map_smul _ (continuous_fst.dist continuous_snd).measurable.aemeasurable] using h
end PositiveDistanceData
theorem uniform_weighted_distance_nested_domination {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ (d : PositiveDistanceData) [IsFiniteMeasure d.ρ],
      N₀ ≤ d.N → d.sig = sig → d.J = J → d.Q.side = 1 →
      d.StronglySeparated → d.ρ d.Q.carrierᶜ = 0 → 0 < d.q → d.t ≤ d.N →
      ∀ v ≤ d.t, d.weightedDistance ≤ ENNReal.ofReal (d.levelMass^(-2:ℤ)) •
        ({d with t := v,i := d.i+1} : PositiveDistanceData).distance := by
  obtain ⟨N₀,h₀⟩ := uniform_weighted_distance_nested_support hsig hJ
  refine ⟨N₀,?_⟩
  intro d _ hN hsig' hJ' hQ hs hcarry hq ht v hv
  exact d.weightedDistance_le_nested (hQ.symm ▸ zero_lt_one) hs v
    (h₀ d hN hsig' hJ' hQ hcarry hq ht v hv)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.WeightedDistancePositiveKernel
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
theorem normalized_weight_kernel_factor (d : PositiveDistanceData) :
    ENNReal.ofReal ((2:ℝ)^((d.t:ℝ)-d.a)) *
      ENNReal.ofReal (d.levelMass^(-2:ℤ)) * ENNReal.ofReal (d.levelMass^(-2:ℤ)) *
      ENNReal.ofReal (d.levelMass^4*(2:ℝ)^(-((d.t:ℝ)-d.a))) = 1 := by
  have he : (2:ℝ)^((d.t:ℝ)-d.a) * d.levelMass^(-2:ℤ) * d.levelMass^(-2:ℤ) *
      (d.levelMass^4*(2:ℝ)^(-((d.t:ℝ)-d.a))) = 1 := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    norm_num only [zpow_neg,zpow_ofNat]
    have hm := d.levelMass_pos.ne'
    have hp : (2:ℝ)^((d.t:ℝ)-d.a) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    field_simp
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),he,ENNReal.ofReal_one]
theorem normalized_dominated_distance_kernel (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ ≤ ENNReal.ofReal (d.levelMass^(-2:ℤ)) • d.distance) :
    ENNReal.ofReal ((2:ℝ)^((d.t:ℝ)-d.a)) *
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (1/(1+(2:ℝ)^d.t*|z.1-z.2|)^2) ∂μ.prod μ) ≤
        binKernelConstant * d.coincidence := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (1/(1+(2:ℝ)^d.t*|z.1-z.2|)^2)
  have hp := Measure.prod_mono hμ hμ
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul] at hp
  have h := lintegral_mono' hp (fun z => le_refl (F z))
  rw [lintegral_smul_measure] at h
  have hb := d.common_profile_distance_kernel_max d rfl rfl
  simp only [max_self] at hb
  simp_rw [d.width_kernel] at hb
  have h₁ := mul_le_mul_right h (ENNReal.ofReal ((2:ℝ)^((d.t:ℝ)-d.a)))
  have h₂ := mul_le_mul_right hb (ENNReal.ofReal ((2:ℝ)^((d.t:ℝ)-d.a)) *
    ENNReal.ofReal (d.levelMass^(-2:ℤ)) * ENNReal.ofReal (d.levelMass^(-2:ℤ)))
  have hh : ENNReal.ofReal ((2:ℝ)^((d.t:ℝ)-d.a)) * (∫⁻ z, F z ∂μ.prod μ) ≤
      (ENNReal.ofReal ((2:ℝ)^((d.t:ℝ)-d.a)) * ENNReal.ofReal (d.levelMass^(-2:ℤ)) *
        ENNReal.ofReal (d.levelMass^(-2:ℤ))) *
      (binKernelConstant * ENNReal.ofReal (d.levelMass^4*(2:ℝ)^(-((d.t:ℝ)-d.a))) * d.coincidence) := by
    apply le_trans ?_ h₂
    simpa only [smul_eq_mul,mul_assoc,F] using h₁
  have he (a b c k l D : ℝ≥0∞) : (a*b*c)*(k*l*D) = (a*b*c*l)*(k*D) := by ring
  rw [he,d.normalized_weight_kernel_factor,one_mul] at hh
  exact hh
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.ActualDistanceLowBand
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
theorem dominated_distance_band (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : μ ≤ ENNReal.ofReal (d.levelMass^(-2:ℤ)) • d.distance) :
    (2:ℝ)^(-(d.a:ℝ)) *
      (∫ r in Icc (-((2:ℝ)^d.t)) ((2:ℝ)^d.t), ‖charFun μ r‖^2) ≤
        (32*binKernelConstant.toReal) * d.coincidence.toReal := by
  have h := mul_le_mul_right (distance_band_kernel_bound_ennreal μ
    (by positivity : 0 < (2:ℝ)^d.t)) (ENNReal.ofReal ((2:ℝ)^(-(d.a:ℝ))))
  have hkernel := mul_le_mul_right (d.normalized_dominated_distance_kernel μ hμ) (32:ℝ≥0∞)
  have he : (2:ℝ)^(-(d.a:ℝ))*(32*(2:ℝ)^d.t) = 32*(2:ℝ)^((d.t:ℝ)-d.a) := by
    rw [mul_left_comm,← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 2
    ring
  have hc : ENNReal.ofReal ((2:ℝ)^(-(d.a:ℝ))) * ENNReal.ofReal (32*(2:ℝ)^d.t) =
      32*ENNReal.ofReal ((2:ℝ)^((d.t:ℝ)-d.a)) := by
    rw [← ENNReal.ofReal_mul (by positivity),he,ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [← mul_assoc,hc,mul_assoc] at h
  have hh := h.trans hkernel
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top binKernelConstant_ne_top d.coincidence_ne_top)) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (integral_nonneg (fun r => sq_nonneg ‖charFun μ r‖)),
    ENNReal.toReal_mul,ENNReal.toReal_mul] at hr
  norm_num only [ENNReal.toReal_ofNat] at hr
  simpa only [mul_assoc] using hr
end PositiveDistanceData
theorem uniform_actual_distance_low_band {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ (d : PositiveDistanceData) [IsFiniteMeasure d.ρ],
      N₀ ≤ d.N → d.sig = sig → d.J = J → d.Q.side = 1 →
      d.StronglySeparated → d.ρ d.Q.carrierᶜ = 0 → 0 < d.q → d.t ≤ d.N →
      ∀ v ≤ d.t, (2:ℝ)^(-(d.a:ℝ)) *
        (∫ r in Icc (-((2:ℝ)^v)) ((2:ℝ)^v), ‖charFun d.weightedDistance r‖^2) ≤
          (32*binKernelConstant.toReal) *
            ({d with t := v,i := d.i+1} : PositiveDistanceData).coincidence.toReal := by
  obtain ⟨N₀,h₀⟩ := uniform_weighted_distance_nested_domination hsig hJ
  refine ⟨N₀,?_⟩
  intro d _ hN hsig' hJ' hQ hs hcarry hq ht v hv
  let := d.weightedDistance_isFinite (by rw [hQ]; norm_num) hs
  exact ({d with t := v,i := d.i+1} : PositiveDistanceData).dominated_distance_band
    d.weightedDistance (h₀ d hN hsig' hJ' hQ hs hcarry hq ht v hv)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PrefixLowMaximum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
public noncomputable def prefixLowDepths (d : PositiveDistanceData) : Finset ℕ :=
  (Finset.Ioc d.a d.t).filter fun v => (v:ℝ) ≤ (d.t:ℝ)-d.sig*d.N
public noncomputable def prefixLowMaximum (d : PositiveDistanceData) : ℝ :=
  finiteEnergyMaximum d.prefixLowDepths
    (fun v => ({d with t := v,i := d.i+1} : PositiveDistanceData).coincidence)
theorem prefixLowMaximum_nonneg (d : PositiveDistanceData) : 0 ≤ d.prefixLowMaximum :=
  finiteEnergyMaximum_nonneg _ _
theorem prefixLowMaximum_majorizes (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    {v : ℕ} (hv : v ∈ Finset.Ioc d.a d.t) (hvl : (v:ℝ) ≤ (d.t:ℝ)-d.sig*d.N) :
    ({d with t := v,i := d.i+1} : PositiveDistanceData).coincidence ≠ ⊤ ∧
    ({d with t := v,i := d.i+1} : PositiveDistanceData).coincidence.toReal ≤ d.prefixLowMaximum :=
  ⟨({d with t := v,i := d.i+1} : PositiveDistanceData).coincidence_ne_top,
    le_finiteEnergyMaximum d.prefixLowDepths
      (fun w => ({d with t := w,i := d.i+1} : PositiveDistanceData).coincidence)
      (Finset.mem_filter.mpr ⟨hv,hvl⟩)⟩
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.PrefixSuccessorEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
public noncomputable def policyCellEnergy (d : PositiveDistanceData)
    (S : Finset PolicyDescriptor) (k : Fin 2 → PolicyDescriptor → ℕ)
    (h : Fin 2 → Plane → ℂ) (p : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    (row : CellPath × CellPath) : ℝ≥0∞ :=
  sourceAngularH p v Ψ
    (fun z => sourceAngularTransform d.ρ (d.Q.descendant row.1).carrier
      (((2:ℝ)^d.N)^(-d.mass p))
      (inheritedCircleSymbol S id (k 0) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (h 0)) z.1 z.2)
    (fun z => sourceAngularTransform d.ρ (d.Q.descendant row.2).carrier
      (((2:ℝ)^d.N)^(-d.mass p))
      (inheritedCircleSymbol S id (k 1) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (h 1)) z.1 z.2)
public noncomputable def prefixRemainingList (d : PositiveDistanceData) (p : ℕ) : Finset PolicyDescriptor :=
  remainingPolicyDescriptors (fun n => d.mass n-(n:ℝ)/d.N) d.N d.q d.a d.t p
public noncomputable def prefixEnergyBound (d : PositiveDistanceData) (K p : ℕ) (W : ℝ) : ℝ :=
  let C := (symbolDerivativeConstant K^K)*d.ρ.real univ/(((2:ℝ)^d.N)^(-d.mass p))
  (2:ℝ)^(2*((d.t:ℝ)-p))*((C^2*sourceArcLength.real univ)*(C^2*sourceArcLength.real univ))*(4*W)
theorem policyCellEnergy_finite_bound (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (S : Finset PolicyDescriptor)
    (k : Fin 2 → PolicyDescriptor → ℕ) (K : ℕ) (hK : ∀ l, ∑ b ∈ S, k l b ≤ K)
    (h : Fin 2 → Plane → ℂ) (hh : ∀ l, Measurable (h l)) (hhb : ∀ l x, ‖h l x‖ ≤ 1)
    (p : ℕ) (v : ℝ) (hv : v ≤ d.t) (Ψ : ℝ → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ x, Ψ x ≤ W) (hs : ∀ x, 4 < x → Ψ x = 0) (row : CellPath × CellPath) :
    d.policyCellEnergy S k h p v Ψ row ≠ ⊤ ∧
      (d.policyCellEnergy S k h p v Ψ row).toReal ≤ d.prefixEnergyBound K p W := by
  let β := fun l => inheritedCircleSymbol S id (k l) d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i (h l)
  let D := symbolDerivativeConstant K^K
  have hD : 0 ≤ D := pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le K)) K
  have hm (l : Fin 2) : Measurable (fun z : Plane × UnitCircle => β l z.1 z.2) :=
    measurable_inheritedCircleSymbol _ _ _ _ _ _ _ _ _ _ _ _ (hh l)
  have hb (l : Fin 2) (x : Plane) (u : UnitCircle) : ‖β l x u‖ ≤ D :=
    inheritedCircleSymbol_norm_le S id (k l) d.Q hQ d.ρ d.mass d.N d.lam d.sig d.J d.i (h l)
      K (hK l) x (hhb l x) u
  have he := sourceAngularH_uniform_bound p v Ψ hW hw hs _ _
    (measurable_sourceAngularTransform _ _ _ _ (hm 0))
    (measurable_sourceAngularTransform _ _ _ _ (hm 1))
    (show 0 ≤ D*d.ρ.real univ/(((2:ℝ)^d.N)^(-d.mass p)) by positivity)
    (show 0 ≤ D*d.ρ.real univ/(((2:ℝ)^d.N)^(-d.mass p)) by positivity)
    (fun z => sourceAngularTransform_global_bound d.ρ (d.Q.descendant row.1).carrier
      (by positivity) (β 0) hD (hb 0) z.1 z.2)
    (fun z => sourceAngularTransform_global_bound d.ρ (d.Q.descendant row.2).carrier
      (by positivity) (β 1) hD (hb 1) z.1 z.2)
  refine ⟨he.1,he.2.trans ?_⟩
  unfold prefixEnergyBound
  dsimp only [D] at *
  gcongr
  norm_num
public noncomputable def prefixSuccessorEnergies (d : PositiveDistanceData) (K p : ℕ)
    (Ψ : ℝ → ℝ) : Set ℝ :=
  insert 0 {E | ∃ v ∈ Finset.Ioc d.a d.t, (d.t:ℝ)-d.sig*d.N < (v:ℝ) ∧
    ∃ row ∈ sourceProductVertices d.Q d.Q d.ρ d.ρ d.X d.Y (p-d.a),
    ∃ k : Fin 2 → PolicyDescriptor → ℕ,
      (∀ l, ∑ b ∈ d.prefixRemainingList p, k l b ≤ K) ∧
    ∃ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) ∧
      (∀ l x, ‖h l x‖ ≤ 1) ∧
      E = (d.policyCellEnergy (d.prefixRemainingList p) k h p v Ψ row).toReal}
public noncomputable def prefixSuccessorSupremum (d : PositiveDistanceData) (K p : ℕ)
    (Ψ : ℝ → ℝ) : ℝ := sSup (d.prefixSuccessorEnergies K p Ψ)
theorem prefixSuccessorEnergies_bddAbove (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (K p : ℕ) (Ψ : ℝ → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ x, Ψ x ≤ W) (hs : ∀ x, 4 < x → Ψ x = 0) :
    BddAbove (d.prefixSuccessorEnergies K p Ψ) := by
  refine ⟨d.prefixEnergyBound K p W,?_⟩
  intro E hE
  rcases hE with rfl | ⟨v,hv,_,row,_,k,hk,h,hh,hhb,rfl⟩
  · unfold prefixEnergyBound
    positivity
  · exact (d.policyCellEnergy_finite_bound hQ _ k K hk h hh hhb p v
      (by exact_mod_cast (Finset.mem_Ioc.mp hv).2) Ψ hW hw hs row).2
theorem prefixSuccessorSupremum_majorizes (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (K p : ℕ) (Ψ : ℝ → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ x, Ψ x ≤ W) (hs : ∀ x, 4 < x → Ψ x = 0) :
    0 ≤ d.prefixSuccessorSupremum K p Ψ ∧
    ∀ v ∈ Finset.Ioc d.a d.t, (d.t:ℝ)-d.sig*d.N < (v:ℝ) →
    ∀ row ∈ sourceProductVertices d.Q d.Q d.ρ d.ρ d.X d.Y (p-d.a),
    ∀ k : Fin 2 → PolicyDescriptor → ℕ,
      (∀ l, ∑ b ∈ d.prefixRemainingList p, k l b ≤ K) →
    ∀ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
      d.policyCellEnergy (d.prefixRemainingList p) k h p v Ψ row ≠ ⊤ ∧
      (d.policyCellEnergy (d.prefixRemainingList p) k h p v Ψ row).toReal ≤
        d.prefixSuccessorSupremum K p Ψ := by
  have hb := d.prefixSuccessorEnergies_bddAbove hQ K p Ψ hW hw hs
  refine ⟨le_csSup hb (Or.inl rfl),?_⟩
  intro v hv hv' row hr k hk h hh hhb
  exact ⟨(d.policyCellEnergy_finite_bound hQ _ k K hk h hh hhb p v
    (by exact_mod_cast (Finset.mem_Ioc.mp hv).2) Ψ hW hw hs row).1,
    le_csSup hb (Or.inr ⟨v,hv,hv',row,hr,k,hk,h,hh,hhb,rfl⟩)⟩
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.PrefixGraphSpecialization
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace PositiveDistanceData
public noncomputable def policyParentEnergy (d : PositiveDistanceData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ)
    (v : ℝ) (Ψ : ℝ → ℝ) : ℝ≥0∞ :=
  sourceParentHF d.a v Ψ (d.Q.descendant d.X) (d.Q.descendant d.Y) d.ρ d.ρ
    d.levelMass d.levelMass
    (inheritedCircleSymbol d.inverseDescriptorList id (k 0) d.Q d.ρ d.mass
      d.N d.lam d.sig d.J d.i (h 0))
    (inheritedCircleSymbol d.inverseDescriptorList id (k 1) d.Q d.ρ d.mass
      d.N d.lam d.sig d.J d.i (h 1))
theorem uniform_prefix_graph {sig kap lam T eta : ℝ}
    (hsig : 0 < sig) (hgap : 10*sig < kap) (hlam : 0 ≤ lam)
    (hT : 0 ≤ T) (heta : 0 < eta) (K : ℕ) {J : ℕ} (hJ : 0 < J)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ d : PositiveDistanceData,
    d.sig = sig → d.lam = lam → d.J = J → N₀ ≤ d.N → d.Q.side = 1 →
    ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
    0 < d.q → kap*d.N ≤ (d.q:ℝ) → d.a+100*d.q < d.t → d.t ≤ d.N → d.i < d.J →
    d.X.length = d.a → d.Y.length = d.a →
    100*(2:ℝ)^(-(d.a:ℝ)) ≤ dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center →
    dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ≤ 2000*(2:ℝ)^(-(d.a:ℝ)) →
    let A := fun n : ℕ => d.mass n-(n:ℝ)/d.N
    let p := policyDepth A d.N d.q d.a d.t
    2*p ≤ d.a+d.t →
    ∀ v : ℝ, (d.t:ℝ)-sig*d.N ≤ v → v ≤ d.t →
    ∀ k : Fin 2 → PolicyDescriptor → ℕ,
      (∀ l, ∑ b ∈ d.inverseDescriptorList, k l b ≤ K) →
    ∀ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
    d.policyParentEnergy k h v Ψ ≠ ⊤ ∧
    (d.policyParentEnergy k h v Ψ).toReal ≤
      ((2:ℝ)^d.N)^(-2*(A p-A d.a)+height A d.a p+4000*(lam+sig)+eta) *
      finiteEnergyMaximum (sourceProductVertices d.Q d.Q d.ρ d.ρ d.X d.Y (p-d.a))
        (d.policyCellEnergy d.inverseDescriptorList k h p v Ψ) + ((2:ℝ)^d.N)^(-T) := by
  classical
  obtain ⟨N₀,h₀⟩ := uniform_actual_distance_equation12 hsig hgap (by norm_num : (0:ℝ)<1)
    (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ 2*Real.pi) K lam T hlam hT heta hJ hΨ hpos hs
  refine ⟨N₀,?_⟩
  intro d hdSig hdLam hdJ hN hQ B δ hprof hq hblock hw ht hi hX hY hlo hsep A p hpref v hv hvt k hk h hh hhb
  have hg := prefix_policy_geometry A hq ht hw hpref
  have hsc := prefix_policy_scales A hsig hgap hq hblock ht hw hpref hv hvt
  have he : d.a+(p-d.a) = p := hsc.1
  have hprof' : RegularizedProfileData d.Q d.ρ d.N B δ lam d.mass := by
    simpa only [hdLam] using hprof
  have hcard (_index : Fin 2) : d.inverseDescriptorList.card ≤ (d.N+1)^3+1 :=
    (policyDescriptorList_card A hq).trans (Nat.le_succ _)
  have hL (_index : Fin 2) (b : PolicyDescriptor) (hb : b ∈ d.inverseDescriptorList) :
      descriptorLength b ≤ (d.t-d.a)/2 := policyDescriptor_length_le_half A hq hb
  have hdistinguished : PolicyDescriptor.parallel d.a (d.a+(p-d.a)) ∈ d.inverseDescriptorList := by
    rw [he]
    exact hg.2.2.2.2
  have ht' := h₀ d.N hN (fun _ : Fin 2 => d.inverseDescriptorList) (fun _ => id) k hcard hk
    ((d.t-d.a)/2) hL (fun _ => d.Q) (fun _ => hQ) (fun _ => d.ρ) (fun _ => d.mass)
    B δ (fun _ => hprof') d.i h (by omega) hh hhb d.a (p-d.a) v
    hsc.2.1 hsc.2.2.1 hsc.2.2.2.1 hsc.2.2.2.2.1 hsc.2.2.2.2.2.1 hsc.2.2.2.2.2.2
    (fun _ => .parallel d.a (d.a+(p-d.a))) (fun _ => hdistinguished) (fun _ => rfl)
    d.X d.Y hX hY hlo hsep
  dsimp only at ht'
  rw [← hdLam,← hdSig,← hdJ] at ht'
  have heR : (d.a:ℝ)+((p-d.a:ℕ):ℝ) = (p:ℝ) := by exact_mod_cast he
  simp only [he,heR,min_self] at ht'
  have hexp : -(d.mass p-(p:ℝ)/d.N-(d.mass d.a-(d.a:ℝ)/d.N))
      -(d.mass p-(p:ℝ)/d.N-(d.mass d.a-(d.a:ℝ)/d.N))+
      height A d.a p+4000*(d.lam+d.sig)+eta =
      -2*(A p-A d.a)+height A d.a p+4000*(lam+sig)+eta := by
    dsimp [A]
    rw [hdLam,hdSig]
    ring
  rw [hexp] at ht'
  exact ht'
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PrefixChildDropping
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace PositiveDistanceData
theorem prefix_child_drop (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (p : ℕ) (hap : d.a ≤ p)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a)
    (row : CellPath × CellPath)
    (hr : row ∈ sourceProductVertices d.Q d.Q d.ρ d.ρ d.X d.Y (p-d.a))
    (k : Fin 2 → PolicyDescriptor → ℕ) (K : ℕ)
    (hk : ∀ l, ∑ b ∈ d.inverseDescriptorList, k l b ≤ K)
    (h : Fin 2 → Plane → ℂ) (hh : ∀ l, Measurable (h l)) (hhb : ∀ l x, ‖h l x‖ ≤ 1)
    (v : ℝ) {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) :
    d.policyCellEnergy (d.prefixRemainingList p) k h p v Ψ row ≠ ⊤ ∧
    (d.policyCellEnergy d.inverseDescriptorList k h p v Ψ row).toReal ≤
      (symbolDerivativeConstant K^K)^4 *
        (d.policyCellEnergy (d.prefixRemainingList p) k h p v Ψ row).toReal := by
  classical
  have hd := sourceProductVertices_subset d.Q d.Q d.ρ d.ρ d.X d.Y d.a (p-d.a) hX hY hr
  have hl := Finset.mem_product.mp hd
  have h1 : row.1.length = p := by
    simpa only [Nat.add_sub_of_le hap] using (mem_dyadicPaths _ _).mp hl.1
  have h2 : row.2.length = p := by
    simpa only [Nat.add_sub_of_le hap] using (mem_dyadicPaths _ _).mp hl.2
  let : ∀ _l : Fin 2, IsFiniteMeasure d.ρ := fun _ => inferInstance
  have hdrop := inherited_product_energy_drop_real (fun _ : Fin 2 => d.inverseDescriptorList)
    (fun _ => id) k K hk (fun _ => d.Q) (fun _ => hQ) (fun _ => d.ρ) (fun _ => d.mass)
    d.N d.lam d.sig d.J d.i h hh hhb row p v
    (by positivity : 0 < ((2:ℝ)^d.N)^(-d.mass p))
    (by positivity : 0 < ((2:ℝ)^d.N)^(-d.mass p)) hΨ hpos hs
  simpa only [remainingAngularEnergy,h1,h2,policyCellEnergy,prefixRemainingList,
    remainingPolicyDescriptors,inverseDescriptorList,id_eq] using hdrop
theorem prefix_child_maximum_le (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (K p : ℕ) (hap : d.a ≤ p)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a)
    (v : ℕ) (hv : v ∈ Finset.Ioc d.a d.t) (hvhigh : (d.t:ℝ)-d.sig*d.N < (v:ℝ))
    (k : Fin 2 → PolicyDescriptor → ℕ) (hk : ∀ l, ∑ b ∈ d.inverseDescriptorList, k l b ≤ K)
    (h : Fin 2 → Plane → ℂ) (hh : ∀ l, Measurable (h l)) (hhb : ∀ l x, ‖h l x‖ ≤ 1)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) :
    finiteEnergyMaximum (sourceProductVertices d.Q d.Q d.ρ d.ρ d.X d.Y (p-d.a))
      (d.policyCellEnergy d.inverseDescriptorList k h p v Ψ) ≤
      (symbolDerivativeConstant K^K)^4*d.prefixSuccessorSupremum K p Ψ := by
  classical
  obtain ⟨W,hW,hWb⟩ := continuous_supported_bump_bound hΨ.continuous hs
  have hsupport : ∀ x, 4 < x → Ψ x = 0 := by
    intro x hx
    by_contra hn
    exact (not_lt_of_ge hx.le) (hs x hn).2
  have hsup := d.prefixSuccessorSupremum_majorizes hQ K p Ψ hW
    (fun x => (le_abs_self _).trans (hWb x)) hsupport
  have hk' (l : Fin 2) : ∑ b ∈ d.prefixRemainingList p, k l b ≤ K :=
    remaining_symbol_budget d.inverseDescriptorList id (k l) p K (hk l)
  let S := sourceProductVertices d.Q d.Q d.ρ d.ρ d.X d.Y (p-d.a)
  by_cases hS : S.Nonempty
  · obtain ⟨row,hr,he⟩ := finiteEnergyMaximum_attained S hS
      (d.policyCellEnergy d.inverseDescriptorList k h p v Ψ)
    rw [he]
    exact (d.prefix_child_drop hQ p hap hX hY row hr k K hk h hh hhb v hΨ hpos hs).2.trans
      (mul_le_mul_of_nonneg_left (hsup.2 v hv hvhigh row hr k hk' h hh hhb).2 (by positivity))
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    change finiteEnergyMaximum S _ ≤ _
    rw [he,finiteEnergyMaximum_empty]
    exact mul_nonneg (by positivity) hsup.1
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SpatialLeibnizSubpower
section
namespace OAI
namespace PlanarFalconer
public noncomputable def spatialLeibnizCost (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    (j : ℕ) (A : ℕ → ℝ) (N q a t : ℕ) : ℝ :=
  spatialFourierCost δ L hδ hL j *
    (((inverseLeibnizTerms j (pairMaskIndices (policyDescriptorList A N q a t))).map
      (fun b => ‖b.1‖)).sum * (2:ℝ)^j)
theorem uniform_spatialLeibniz_subpower (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    {eps : ℝ} (heps : 0 < eps) (j : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (A : ℕ → ℝ) (q a t : ℕ), 0 < q →
      spatialLeibnizCost δ L hδ hL j A N q a t ≤ ((2:ℝ)^N)^eps := by
  obtain ⟨N₁,h₁⟩ := fixed_constant_absorbed (half_pos heps) (spatialFourierCost δ L hδ hL j)
  obtain ⟨N₂,h₂⟩ := uniform_minimal_inverseLeibniz_subpower (half_pos heps) j
  refine ⟨max N₁ N₂,?_⟩
  intro N hN A q a t hq
  unfold spatialLeibnizCost
  calc
    _ ≤ spatialFourierCost δ L hδ hL j * ((2:ℝ)^N)^(eps/2) :=
      mul_le_mul_of_nonneg_left (h₂ N ((le_max_right _ _).trans hN) A q a t hq)
        (spatialFourierCost_nonneg δ L hδ hL j)
    _ ≤ ((2:ℝ)^N)^(eps/2)*((2:ℝ)^N)^(eps/2) :=
      mul_le_mul_of_nonneg_right (h₁ N ((le_max_left _ _).trans hN)) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
theorem uniform_spatialLeibniz_sum_subpower (δ L : ℝ) (hδ : 0 < δ) (hL : 0 < L)
    {eps : ℝ} (heps : 0 < eps) (n : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (A : ℕ → ℝ) (q a t : ℕ), 0 < q →
      (∑ j ∈ Finset.range (n+1), spatialLeibnizCost δ L hδ hL j A N q a t) ≤
        ((2:ℝ)^N)^eps := by
  classical
  choose K hK using (fun j => uniform_spatialLeibniz_subpower δ L hδ hL (half_pos heps) j)
  obtain ⟨N₁,h₁⟩ := fixed_constant_absorbed (half_pos heps) ((n:ℝ)+1)
  refine ⟨max N₁ ((Finset.range (n+1)).sup K),?_⟩
  intro N hN A q a t hq
  have hb : ∀ j ∈ Finset.range (n+1), spatialLeibnizCost δ L hδ hL j A N q a t ≤
      ((2:ℝ)^N)^(eps/2) := by
    intro j hj
    exact hK j N ((Finset.le_sup hj).trans ((le_max_right _ _).trans hN)) A q a t hq
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), ((2:ℝ)^N)^(eps/2) := Finset.sum_le_sum hb
    _ = ((n:ℝ)+1)*((2:ℝ)^N)^(eps/2) := by simp
    _ ≤ ((2:ℝ)^N)^(eps/2)*((2:ℝ)^N)^(eps/2) :=
      mul_le_mul_of_nonneg_right (h₁ N ((le_max_left _ _).trans hN)) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellSeparatedTerms
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace PositiveDistanceData
public noncomputable def inverseDistanceEndpointKernel (d : PositiveDistanceData) (j : ℕ)
    (k : PairMaskIndex → ℕ) (r : ℝ) (z : Plane × Plane) : ℂ :=
  ((((dist z.1 z.2/(2:ℝ)^(-(d.a:ℝ)))⁻¹)^j:ℝ):ℂ) *
    sourceDistanceKernel
      (sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)))
      (d.inverseEndpointSymbol k 0) (d.inverseEndpointSymbol k 1) r z.1 z.2
 theorem inverseDistanceEndpointKernel_measurable (d : PositiveDistanceData) (j : ℕ)
    (k : PairMaskIndex → ℕ) (r : ℝ) : Measurable (d.inverseDistanceEndpointKernel j k r) := by
  unfold inverseDistanceEndpointKernel
  apply Measurable.mul
  · fun_prop
  · exact (measurable_sourceDistanceKernel _ _ _ (measurable_sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)))
      (d.inverseEndpointSymbol_measurable k 0) (d.inverseEndpointSymbol_measurable k 1)).comp
      (f := fun z : Plane × Plane => (r,z)) (measurable_const.prodMk measurable_id)
 theorem inverseDistanceEndpointKernel_integrable (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) (j : ℕ)
    {b : ℂ × (PairMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList))
    (r : ℝ) : Integrable (d.inverseDistanceEndpointKernel j b.2 r) d.cellPair := by
  let C := symbolDerivativeConstant (2*j)^(2*j)
  have hC : 0 ≤ C := pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  refine Integrable.of_bound (d.inverseDistanceEndpointKernel_measurable j b.2 r).aestronglyMeasurable
    (1*C*C*sourceArcLength.real univ) ?_
  filter_upwards [d.ae_cellPair_mem] with z hz
  have hd := (d.separated_distance_ratio hQ hs (z := z) hz.1 hz.2).1
  have hdist : 1 ≤ dist z.1 z.2/(2:ℝ)^(-(d.a:ℝ)) := by linarith
  have hinv : (dist z.1 z.2/(2:ℝ)^(-(d.a:ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdist
  have hn : ‖((((dist z.1 z.2/(2:ℝ)^(-(d.a:ℝ)))⁻¹)^j:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) hinv
  have hk := sourceDistanceKernel_norm_le _ _ _ (by norm_num : (0:ℝ) ≤ 1) hC hC
    (sourceConeCircle_norm_le (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y))) (d.inverseEndpointSymbol_norm hQ j hb 0)
    (d.inverseEndpointSymbol_norm hQ j hb 1) r z.1 z.2
  change ‖_ * _‖ ≤ _
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (by simpa only [one_mul] using hk)
 theorem inverseDistanceEndpointKernel_form (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) (j : ℕ)
    {b : ℂ × (PairMaskIndex → ℕ)} (hb : b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList))
    (r : ℝ) :
    (d.levelMass^(-2:ℤ):ℝ) • (∫ z, d.inverseDistanceEndpointKernel j b.2 r z ∂d.cellPair) =
      ∫ ξ, spatialFourierCoeff 96 2004 (by norm_num) (by norm_num) j ξ *
        sourceParentDistanceF (d.Q.descendant d.X) (d.Q.descendant d.Y)
          d.ρ d.ρ d.levelMass d.levelMass
          (spatialPhasedSymbol ((2:ℝ)^(-(d.a:ℝ))) ξ (d.inverseEndpointSymbol b.2 0))
          (spatialPhasedSymbol ((2:ℝ)^(-(d.a:ℝ))) ξ (d.inverseEndpointSymbol b.2 1)) r := by
  have hC : 0 ≤ symbolDerivativeConstant (2*j)^(2*j) :=
    pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  have he := separatedSpatialDistanceForm 96 2004 (by norm_num) (by norm_num) j
    (s := (2:ℝ)^(-(d.a:ℝ))) (by positivity) d.ρ d.ρ
    (d.Q.descendant d.X).carrier (d.Q.descendant d.Y).carrier
    (d.Q.descendant d.X).measurable (d.Q.descendant d.Y).measurable
    (fun x hx y hy => d.separated_distance_ratio hQ hs (z := (x,y)) hx hy)
    d.levelMass d.levelMass _ _ _ (measurable_sourceConeCircle (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)))
    (d.inverseEndpointSymbol_measurable b.2 0) (d.inverseEndpointSymbol_measurable b.2 1)
    (by norm_num : (0:ℝ) ≤ 1) hC hC (sourceConeCircle_norm_le (sourceParentAxis (d.Q.descendant d.X) (d.Q.descendant d.Y)))
    (d.inverseEndpointSymbol_norm hQ j hb 0) (d.inverseEndpointSymbol_norm hQ j hb 1) r
  simpa only [sourceParentDistanceF, inverseDistanceEndpointKernel, cellPair,
    zpow_neg,zpow_ofNat,pow_two,inv_pow,Complex.ofReal_inv,Complex.ofReal_pow] using he
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellFiniteSeparation
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
 theorem normalizedHighShellF_finite_separation (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) (n : ℕ) (v r : ℝ) :
    d.normalizedHighShellF n v r =
      (((r*(2:ℝ)^(-(d.a:ℝ)))^(1/2:ℝ):ℝ):ℂ) * ∑ j ∈ Finset.range (n+1),
        ((((r/(2:ℝ)^v)⁻¹)^j:ℝ):ℂ) *
          ((inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)).map (fun b =>
            d.absorbedInverseCoefficient j v b *
              ∫ ξ, spatialFourierCoeff 96 2004 (by norm_num) (by norm_num) j ξ *
                sourceParentDistanceF (d.Q.descendant d.X) (d.Q.descendant d.Y)
                  d.ρ d.ρ d.levelMass d.levelMass
                  (spatialPhasedSymbol ((2:ℝ)^(-(d.a:ℝ))) ξ (d.inverseEndpointSymbol b.2 0))
                  (spatialPhasedSymbol ((2:ℝ)^(-(d.a:ℝ))) ξ (d.inverseEndpointSymbol b.2 1)) r)).sum := by
  let L := fun j => inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)
  let R := fun j => ((((r/(2:ℝ)^v)⁻¹)^j:ℝ):ℂ)
  let A := (((r*(2:ℝ)^(-(d.a:ℝ)))^(1/2:ℝ):ℝ):ℂ)
  let K := fun j (b : ℂ × (PairMaskIndex → ℕ)) => d.inverseDistanceEndpointKernel j b.2 r
  let c := fun j b => d.absorbedInverseCoefficient j v b
  have hi (j : ℕ) (b : ℂ × (PairMaskIndex → ℕ)) (hb : b ∈ L j) :
      Integrable (fun z => c j b * K j b z) d.cellPair :=
    (d.inverseDistanceEndpointKernel_integrable hQ hs j hb r).const_mul (c j b)
  have hiJ (j : ℕ) : Integrable (fun z => R j * ((L j).map (fun b => c j b * K j b z)).sum) d.cellPair :=
    (integrable_list_sum d.cellPair (L j) (fun b z => c j b * K j b z) (hi j)).const_mul (R j)
  have heJ (j : ℕ) :
      (∫ z, R j * ((L j).map (fun b => c j b * K j b z)).sum ∂d.cellPair) =
        R j * ((L j).map (fun b => c j b * ∫ z, K j b z ∂d.cellPair)).sum := by
    rw [integral_const_mul, integral_list_sum d.cellPair (L j) _ (hi j)]
    simp_rw [integral_const_mul]
  change (d.levelMass^(-2:ℤ):ℝ) • (∫ z, A * ∑ j ∈ Finset.range (n+1),
    R j * ((L j).map (fun b => c j b * K j b z)).sum ∂d.cellPair) = _
  rw [integral_const_mul,integral_finsetSum (Finset.range (n+1)) (fun j _ => hiJ j)]
  simp_rw [heJ]
  calc
    _ = A * ∑ j ∈ Finset.range (n+1), R j * ((L j).map (fun b => c j b *
        ((d.levelMass^(-2:ℤ):ℝ) • ∫ z, K j b z ∂d.cellPair))).sum := by
      simp only [Complex.real_smul, Finset.mul_sum, ← List.sum_map_mul_left]
      apply Finset.sum_congr rfl
      intro j hj
      apply congrArg List.sum
      apply List.map_congr_left
      intro b hb
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      apply congrArg List.sum
      apply List.map_congr_left
      intro b hb
      rw [show (d.levelMass^(-2:ℤ):ℝ) • (∫ z, K j b z ∂d.cellPair) = _ from
        d.inverseDistanceEndpointKernel_form hQ hs j hb r]
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellMixture
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
public noncomputable def inversePhasedForm (d : PositiveDistanceData)
    (k : PairMaskIndex → ℕ) (ξ : Plane) : ℝ → ℂ :=
  sourceParentDistanceF (d.Q.descendant d.X) (d.Q.descendant d.Y)
    d.ρ d.ρ d.levelMass d.levelMass
    (spatialPhasedSymbol ((2:ℝ)^(-(d.a:ℝ))) ξ (d.inverseEndpointSymbol k 0))
    (spatialPhasedSymbol ((2:ℝ)^(-(d.a:ℝ))) ξ (d.inverseEndpointSymbol k 1))
public noncomputable def inverseSpatialMixture (d : PositiveDistanceData) (j : ℕ)
    (k : PairMaskIndex → ℕ) (r : ℝ) : ℂ :=
  ∫ ξ, spatialFourierCoeff 96 2004 (by norm_num) (by norm_num) j ξ * d.inversePhasedForm k ξ r
public noncomputable def inversePhasedBound (d : PositiveDistanceData) (j : ℕ) : ℝ :=
  (1*(symbolDerivativeConstant (2*j)^(2*j))*(symbolDerivativeConstant (2*j)^(2*j))*
    sourceArcLength.real univ) * ((d.ρ (d.Q.descendant d.X).carrier).toReal/d.levelMass)*
    ((d.ρ (d.Q.descendant d.Y).carrier).toReal/d.levelMass)
theorem inversePhasedBound_nonneg (d : PositiveDistanceData) (j : ℕ) :
    0 ≤ d.inversePhasedBound j := by
  have hC := zero_le_one.trans (symbolDerivativeConstant_one_le (2*j))
  unfold inversePhasedBound levelMass
  positivity
theorem inversePhasedForm_data (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (j : ℕ) {b : ℂ × (PairMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)) :
    Measurable (fun p : Plane × ℝ => d.inversePhasedForm b.2 p.1 p.2) ∧
      ∀ p : Plane × ℝ, ‖d.inversePhasedForm b.2 p.1 p.2‖ ≤ d.inversePhasedBound j := by
  have hC : 0 ≤ symbolDerivativeConstant (2*j)^(2*j) :=
    pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  constructor
  · exact spatialPhasedDistanceF_joint_measurable _ d.ρ d.ρ _ _ d.levelMass d.levelMass
      _ _ _ (measurable_sourceConeCircle _) (d.inverseEndpointSymbol_measurable b.2 0)
      (d.inverseEndpointSymbol_measurable b.2 1) (by norm_num) hC hC
      (sourceConeCircle_norm_le _) (d.inverseEndpointSymbol_norm hQ j hb 0)
      (d.inverseEndpointSymbol_norm hQ j hb 1)
  · intro p
    apply sourceDistanceF_norm_le d.ρ d.ρ _ _
      (show 0 < d.levelMass by unfold levelMass; positivity)
      (show 0 < d.levelMass by unfold levelMass; positivity)
      _ _ _ (by norm_num) hC hC (sourceConeCircle_norm_le _)
    · intro x hx ω
      rw [spatialPhasedSymbol_norm]
      exact d.inverseEndpointSymbol_norm hQ j hb 0 x ω
    · intro y hy ω
      rw [spatialPhasedSymbol_norm]
      exact d.inverseEndpointSymbol_norm hQ j hb 1 y ω
theorem inverseSpatialMixture_data (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (j : ℕ) {b : ℂ × (PairMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList))
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable (d.inverseSpatialMixture j b.2) ∧
    (∀ r, ‖d.inverseSpatialMixture j b.2 r‖ ≤
      spatialFourierCost 96 2004 (by norm_num) (by norm_num) j*d.inversePhasedBound j) ∧
    Integrable (fun r => ‖d.inverseSpatialMixture j b.2 r‖^2) μ := by
  have hd := d.inversePhasedForm_data hQ j hb
  exact continuous_shell_mixture_bound μ _
    (spatialFourierCoeff 96 2004 (by norm_num) (by norm_num) j).continuous.measurable
    (spatialFourierCoeff_integrable _ _ _ _ _) _ hd.1 (d.inversePhasedBound_nonneg j) hd.2
theorem inverseSpatialMixture_shell (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (j : ℕ) {b : ℂ × (PairMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList))
    (μ : Measure ℝ) [IsFiniteMeasure μ] {B : ℝ}
    (hB : ∀ ξ, (∫ r, ‖d.inversePhasedForm b.2 ξ r‖^2 ∂μ) ≤ B) :
    (∫ r, ‖d.inverseSpatialMixture j b.2 r‖^2 ∂μ) ≤
      (spatialFourierCost 96 2004 (by norm_num) (by norm_num) j)^2*B := by
  have hd := d.inversePhasedForm_data hQ j hb
  exact continuous_coefficient_shell_square μ _
    (spatialFourierCoeff 96 2004 (by norm_num) (by norm_num) j).continuous.measurable
    (spatialFourierCoeff_integrable _ _ _ _ _) _ hd.1 (d.inversePhasedBound_nonneg j) hd.2 hB
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellOrderForm
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace PositiveDistanceData
public noncomputable def inverseOrderForm (d : PositiveDistanceData) (j : ℕ) (v r : ℝ) : ℂ :=
  ((inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)).map (fun b =>
    d.absorbedInverseCoefficient j v b*d.inverseSpatialMixture j b.2 r)).sum
theorem inverseOrderForm_data (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (j : ℕ) (v : ℝ) :
    Measurable (d.inverseOrderForm j v) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r, ‖d.inverseOrderForm j v r‖ ≤ C := by
  apply list_sum_measurable_bounded
  intro b hb
  have hd := d.inverseSpatialMixture_data hQ j hb (Measure.dirac (0:ℝ))
  refine ⟨hd.1.const_mul _,
    ‖d.absorbedInverseCoefficient j v b‖*
      (spatialFourierCost 96 2004 (by norm_num) (by norm_num) j*d.inversePhasedBound j),?_,?_⟩
  · exact mul_nonneg (norm_nonneg _) (mul_nonneg (spatialFourierCost_nonneg ..) (d.inversePhasedBound_nonneg j))
  · intro r
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hd.2.1 r) (norm_nonneg _)
theorem inverseOrderForm_shell (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (hsig : 0 ≤ d.sig) (hq : 0 < d.q)
    (hqs : d.sig*d.N ≤ (d.q:ℝ)) (hw : d.a+100*d.q < d.t)
    {v : ℝ} (hv : (d.t:ℝ)-d.sig*d.N ≤ v) (j : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] {B : ℝ} (_hB0 : 0 ≤ B)
    (hB : ∀ b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList), ∀ ξ,
      (∫ r, ‖d.inversePhasedForm b.2 ξ r‖^2 ∂μ) ≤ B) :
    (∫ r, ‖d.inverseOrderForm j v r‖^2 ∂μ) ≤
      (spatialFourierCost 96 2004 (by norm_num) (by norm_num) j *
        ((inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)).map (fun b => ‖b.1‖)).sum)^2*B := by
  let C := spatialFourierCost 96 2004 (by norm_num) (by norm_num) j
  have hC : 0 ≤ C := spatialFourierCost_nonneg ..
  let L := inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList)
  let F := fun b : ℂ × (PairMaskIndex → ℕ) =>
    fun r => d.absorbedInverseCoefficient j v b*d.inverseSpatialMixture j b.2 r
  have ht (b : ℂ × (PairMaskIndex → ℕ)) (hb : b ∈ L) :
      Measurable (F b) ∧ Integrable (fun r => ‖F b r‖^2) μ ∧
        (∫ r, ‖F b r‖^2 ∂μ) ≤ (‖b.1‖*C)^2*B := by
    have hd := d.inverseSpatialMixture_data hQ j hb μ
    have hcoeff := d.absorbedInverseCoefficient_norm hsig hq hqs hw hv j hb
    have hm := shell_multiplier_square μ (fun _ => d.absorbedInverseCoefficient j v b)
      (d.inverseSpatialMixture j b.2) measurable_const hd.1 hd.2.2 (norm_nonneg b.1)
      (Eventually.of_forall (fun _ => hcoeff))
    refine ⟨hd.1.const_mul _,hm.1,?_⟩
    apply hm.2.trans
    apply (mul_le_mul_of_nonneg_left (d.inverseSpatialMixture_shell hQ j hb μ (hB b hb))
      (sq_nonneg ‖b.1‖)).trans_eq
    dsimp [C]
    ring
  have hh := list_weighted_shell_square L μ F (fun b => ‖b.1‖*C)
    (fun b _ => mul_nonneg (norm_nonneg _) hC)
    (fun b hb => (ht b hb).2.1) (fun b hb => (ht b hb).1.aestronglyMeasurable)
    (fun b hb => (ht b hb).2.2)
  have he : (L.map (fun b => ‖b.1‖*C)).sum = C*(L.map (fun b => ‖b.1‖)).sum := by
    rw [List.sum_map_mul_right]
    ring
  rw [he] at hh
  exact hh
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellMainEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace PositiveDistanceData
theorem normalizedHighShellF_shell (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) (hsig : 0 ≤ d.sig)
    (hq : 0 < d.q) (hqs : d.sig*d.N ≤ (d.q:ℝ)) (hw : d.a+100*d.q < d.t)
    {v : ℝ} (hv : (d.t:ℝ)-d.sig*d.N ≤ v) (n : ℕ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ j ∈ Finset.range (n+1),
      ∀ b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList), ∀ ξ,
      (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖d.inversePhasedForm b.2 ξ r‖^2) ≤ B) :
    (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖d.normalizedHighShellF n v r‖^2) ≤
      2*(2:ℝ)^(v-d.a) *
        (∑ j ∈ Finset.range (n+1), spatialLeibnizCost 96 2004 (by norm_num) (by norm_num) j
          (fun k => d.mass k-(k:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t)^2*B := by
  let μ := volume.restrict (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)))
  let u := fun j (r : ℝ) => ((((r/(2:ℝ)^v)⁻¹)^j:ℝ):ℂ)
  let F := fun j r => u j r*d.inverseOrderForm j v r
  let w := fun j => spatialLeibnizCost 96 2004 (by norm_num) (by norm_num) j
    (fun k => d.mass k-(k:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
  have hu (j : ℕ) : Measurable (u j) := by dsimp [u]; fun_prop
  have huw (j : ℕ) : ∀ᵐ r ∂μ, ‖u j r‖ ≤ (2:ℝ)^j := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact high_shell_radial_inverse hr.1 j
  have hwn (j : ℕ) : 0 ≤ w j := by
    apply mul_nonneg (spatialFourierCost_nonneg ..)
    apply mul_nonneg _ (by positivity)
    apply List.sum_nonneg
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    positivity
  have hm (j : ℕ) : Measurable (F j) := (hu j).mul (d.inverseOrderForm_data hQ j v).1
  have hi (j : ℕ) : Integrable (fun r => ‖F j r‖^2) μ := by
    obtain ⟨hm,C,hC,hCb⟩ := d.inverseOrderForm_data hQ j v
    exact (shell_multiplier_square μ (u j) _ (hu j) hm
      (integrable_norm_square_bounded μ _ hm hC (Eventually.of_forall hCb))
      (by positivity) (huw j)).1
  have hE (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      (∫ r, ‖F j r‖^2 ∂μ) ≤ (w j)^2*B := by
    obtain ⟨hm,C,hC,hCb⟩ := d.inverseOrderForm_data hQ j v
    have he := (shell_multiplier_square μ (u j) _ (hu j) hm
      (integrable_norm_square_bounded μ _ hm hC (Eventually.of_forall hCb))
      (by positivity) (huw j)).2
    apply he.trans
    apply (mul_le_mul_of_nonneg_left
      (d.inverseOrderForm_shell hQ hsig hq hqs hw hv j μ hB0 (hB j hj))
      (sq_nonneg ((2:ℝ)^j))).trans_eq
    dsimp [w,spatialLeibnizCost,inverseDescriptorList]
    ring
  let G := fun r => ∑ j ∈ Finset.range (n+1), F j r
  have hGm : Measurable G := Finset.measurable_sum _ (fun j _ => hm j)
  have hGi : Integrable (fun r => ‖G r‖^2) μ :=
    finite_sum_square_integrable _ μ F (fun j _ => hm j) (fun j _ => hi j)
  have hGE := finite_weighted_shell_square (Finset.range (n+1)) μ F w
    (fun j _ => hwn j) (fun j _ => hi j) (fun j _ => (hm j).aestronglyMeasurable) hE
  let p := fun r : ℝ => (((r*(2:ℝ)^(-(d.a:ℝ)))^(1/2:ℝ):ℝ):ℂ)
  have hpm : Measurable p := by dsimp [p]; fun_prop
  have hp : ∀ᵐ r ∂μ, ‖p r‖ ≤ Real.sqrt (2*(2:ℝ)^(v-d.a)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact high_shell_radial_sqrt hr
  have hE' := (shell_multiplier_square μ p G hpm hGm hGi (Real.sqrt_nonneg _) hp).2
  rw [Real.sq_sqrt (by positivity)] at hE'
  have he (r : ℝ) : d.normalizedHighShellF n v r = p r*G r :=
    d.normalizedHighShellF_finite_separation hQ hs n v r
  simp_rw [he]
  exact hE'.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hGE
      (show 0 ≤ 2*(2:ℝ)^(v-d.a) by positivity))
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellParentEnergy
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
public noncomputable def inversePhasedHF (d : PositiveDistanceData) (v : ℝ) (Ψ : ℝ → ℝ)
    (k : PairMaskIndex → ℕ) (ξ : Plane) : ℝ≥0∞ :=
  sourceParentHF d.a v Ψ (d.Q.descendant d.X) (d.Q.descendant d.Y)
    d.ρ d.ρ d.levelMass d.levelMass
    (spatialPhasedSymbol ((2:ℝ)^(-(d.a:ℝ))) ξ (d.inverseEndpointSymbol k 0))
    (spatialPhasedSymbol ((2:ℝ)^(-(d.a:ℝ))) ξ (d.inverseEndpointSymbol k 1))
theorem inversePhasedHF_finite_eq (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (j : ℕ) {b : ℂ × (PairMaskIndex → ℕ)}
    (hb : b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList))
    (v : ℝ) (Ψ : ℝ → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hΨW : ∀ x, Ψ x ≤ W) (hs : ∀ x, 4 < x → Ψ x = 0) (ξ : Plane) :
    d.inversePhasedHF v Ψ b.2 ξ ≠ ⊤ ∧
      (d.inversePhasedHF v Ψ b.2 ξ).toReal =
        sourceRadialSquareEnergy d.a v Ψ (d.inversePhasedForm b.2 ξ) := by
  have hC : 0 ≤ symbolDerivativeConstant (2*j)^(2*j) :=
    pow_nonneg (zero_le_one.trans (symbolDerivativeConstant_one_le _)) _
  apply sourceParentHF_finite_eq _ _ _ _ _ d.ρ d.ρ
    (show 0 < d.levelMass by unfold levelMass; positivity)
    (show 0 < d.levelMass by unfold levelMass; positivity) _ _
    (spatialPhasedSymbol_measurable _ _ _ (d.inverseEndpointSymbol_measurable b.2 0))
    (spatialPhasedSymbol_measurable _ _ _ (d.inverseEndpointSymbol_measurable b.2 1)) hC hC hW
    _ _ hΨW hs
  · intro x dir
    rw [spatialPhasedSymbol_norm]
    exact d.inverseEndpointSymbol_norm hQ j hb 0 x dir
  · intro x dir
    rw [spatialPhasedSymbol_norm]
    exact d.inverseEndpointSymbol_norm hQ j hb 1 x dir
theorem normalizedHighShellF_parent_energy (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (hsep : d.StronglySeparated) (hsig : 0 ≤ d.sig)
    (hq : 0 < d.q) (hqs : d.sig*d.N ≤ (d.q:ℝ)) (hw : d.a+100*d.q < d.t)
    {v : ℝ} (hv : (d.t:ℝ)-d.sig*d.N ≤ v) (n : ℕ)
    (Ψ : ℝ → ℝ) (hΨ : Measurable Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ x, Ψ x ≤ W)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) {H : ℝ} (hH0 : 0 ≤ H)
    (hH : ∀ j ∈ Finset.range (n+1),
      ∀ b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList), ∀ ξ,
        (d.inversePhasedHF v Ψ b.2 ξ).toReal ≤ H) :
    (2:ℝ)^(-(d.a:ℝ)) *
      (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖d.normalizedHighShellF n v r‖^2) ≤
      2*(∑ j ∈ Finset.range (n+1), spatialLeibnizCost 96 2004 (by norm_num) (by norm_num) j
        (fun k => d.mass k-(k:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t)^2*H := by
  have hsupport : ∀ x, 4 < x → Ψ x = 0 := by
    intro x hx
    by_contra hn
    exact (not_lt_of_ge hx.le) (hs x hn).2
  have hE := d.normalizedHighShellF_shell hQ hsep hsig hq hqs hw hv n
    (B := ((2:ℝ)^v/(2:ℝ)^(2*(v-d.a)))*H) (by positivity) (by
      intro j hj b hb ξ
      have hd := d.inversePhasedForm_data hQ j hb
      have hm : Measurable (d.inversePhasedForm b.2 ξ) :=
        hd.1.comp (f := fun r : ℝ => (ξ,r)) (measurable_const.prodMk measurable_id)
      apply dyadic_shell_le_radial_energy d.a v Ψ hΨ hpos hs hW hΨW hone _ hm
        (d.inversePhasedBound_nonneg j) (fun r => hd.2 (ξ,r))
      rw [← (d.inversePhasedHF_finite_eq hQ j hb v Ψ hW hΨW hsupport ξ).2]
      exact hH j hj b hb ξ)
  apply (mul_le_mul_of_nonneg_left hE (show 0 ≤ (2:ℝ)^(-(d.a:ℝ)) by positivity)).trans_eq
  let S := ∑ j ∈ Finset.range (n+1), spatialLeibnizCost 96 2004 (by norm_num) (by norm_num) j
    (fun k => d.mass k-(k:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
  change (2:ℝ)^(-(d.a:ℝ))*(2*(2:ℝ)^(v-d.a)*S^2*
    (((2:ℝ)^v/(2:ℝ)^(2*(v-d.a)))*H)) = 2*S^2*H
  calc
    _ = 2*S^2*H*((2:ℝ)^(-(d.a:ℝ))*(2:ℝ)^v*(2:ℝ)^(v-d.a)/(2:ℝ)^(2*(v-d.a))) := by ring
    _ = _ := by rw [high_shell_energy_prefactor,div_self (by positivity),mul_one]
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellSupremum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
public noncomputable def inverseShellEnergies (d : PositiveDistanceData) (n : ℕ)
    (v : ℝ) (Ψ : ℝ → ℝ) : Set ℝ :=
  insert 0 {h | ∃ j ∈ Finset.range (n+1),
    ∃ b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList),
    ∃ ξ, h = (d.inversePhasedHF v Ψ b.2 ξ).toReal}
public noncomputable def inverseShellSupremum (d : PositiveDistanceData) (n : ℕ)
    (v : ℝ) (Ψ : ℝ → ℝ) : ℝ := sSup (d.inverseShellEnergies n v Ψ)
theorem inverseShellEnergies_bddAbove (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (n : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ x, Ψ x ≤ W)
    (hs : ∀ x, 4 < x → Ψ x = 0) : BddAbove (d.inverseShellEnergies n v Ψ) := by
  let μ := sourceAngularShellMeasure v Ψ
  let : IsFiniteMeasure μ := sourceAngularShellMeasure_finite v Ψ hW hΨW hs
  let E : ℝ := (2:ℝ)^(2*(v-d.a))
  let C := ∑ j ∈ Finset.range (n+1), (d.inversePhasedBound j)^2
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨E*μ.real univ*C,?_⟩
  intro x hx
  rcases hx with rfl | ⟨j,hj,b,hb,ξ,rfl⟩
  · exact mul_nonneg (mul_nonneg (by dsimp [E]; positivity) measureReal_nonneg) hC
  · rw [(d.inversePhasedHF_finite_eq hQ j hb v Ψ hW hΨW hs ξ).2]
    have hd := d.inversePhasedForm_data hQ j hb
    have hm : Measurable (d.inversePhasedForm b.2 ξ) :=
      hd.1.comp (f := fun r : ℝ => (ξ,r)) (measurable_const.prodMk measurable_id)
    have hi := integrable_norm_square_bounded μ _ hm (d.inversePhasedBound_nonneg j)
      (Filter.Eventually.of_forall (fun r => hd.2 (ξ,r)))
    have hbnd := integral_mono hi (integrable_const ((d.inversePhasedBound j)^2))
      (fun r => pow_le_pow_left₀ (norm_nonneg _) (hd.2 (ξ,r)) 2)
    rw [integral_const,smul_eq_mul] at hbnd
    have hjC : (d.inversePhasedBound j)^2 ≤ C :=
      Finset.single_le_sum (fun i _ => sq_nonneg (d.inversePhasedBound i)) hj
    change E*(∫ r, ‖d.inversePhasedForm b.2 ξ r‖^2 ∂μ) ≤ _
    calc
      _ ≤ E*(μ.real univ*(d.inversePhasedBound j)^2) :=
        mul_le_mul_of_nonneg_left hbnd (by dsimp [E]; positivity)
      _ ≤ E*(μ.real univ*C) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hjC measureReal_nonneg) (by dsimp [E]; positivity)
      _ = _ := by ring
theorem inverseShellSupremum_majorizes (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (n : ℕ) (v : ℝ) (Ψ : ℝ → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hΨW : ∀ x, Ψ x ≤ W)
    (hs : ∀ x, 4 < x → Ψ x = 0) :
    0 ≤ d.inverseShellSupremum n v Ψ ∧
    ∀ j ∈ Finset.range (n+1),
      ∀ b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList), ∀ ξ,
        (d.inversePhasedHF v Ψ b.2 ξ).toReal ≤ d.inverseShellSupremum n v Ψ := by
  have hb := d.inverseShellEnergies_bddAbove hQ n v Ψ hW hΨW hs
  refine ⟨le_csSup hb (Or.inl rfl),?_⟩
  intro j hj b hb' ξ
  exact le_csSup hb (Or.inr ⟨j,hj,b,hb',ξ,rfl⟩)
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PrefixInverseSupremum
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace PositiveDistanceData
theorem inversePhasedHF_policyParent (d : PositiveDistanceData) (v : ℝ) (Ψ : ℝ → ℝ)
    (k : PairMaskIndex → ℕ) (ξ : Plane) :
    d.inversePhasedHF v Ψ k ξ =
      d.policyParentEnergy (fun l b => k (b,l))
        (fun _ => spatialFourierPhase ((2:ℝ)^(-(d.a:ℝ))) ξ) v Ψ := by
  unfold inversePhasedHF policyParentEnergy inverseEndpointSymbol
  congr 1 <;> funext x u <;> rw [spatialPhased_inherited] <;> simp only [mul_one]
theorem uniform_prefix_inverse_supremum {sig kap lam T eta : ℝ}
    (hsig : 0 < sig) (hgap : 10*sig < kap) (hlam : 0 ≤ lam)
    (hT : 0 ≤ T) (heta : 0 < eta) (n : ℕ) {J : ℕ} (hJ : 0 < J)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ d : PositiveDistanceData,
    d.sig = sig → d.lam = lam → d.J = J → N₀ ≤ d.N → d.Q.side = 1 →
    ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
    0 < d.q → kap*d.N ≤ (d.q:ℝ) → d.a+100*d.q < d.t → d.t ≤ d.N → d.i < d.J →
    d.X.length = d.a → d.Y.length = d.a →
    100*(2:ℝ)^(-(d.a:ℝ)) ≤ dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center →
    dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ≤ 2000*(2:ℝ)^(-(d.a:ℝ)) →
    let A := fun m : ℕ => d.mass m-(m:ℝ)/d.N
    let p := policyDepth A d.N d.q d.a d.t
    2*p ≤ d.a+d.t →
    ∀ v ∈ Finset.Ioc d.a d.t, (d.t:ℝ)-sig*d.N < (v:ℝ) →
    d.inverseShellSupremum n v Ψ ≤
      (symbolDerivativeConstant (2*n)^(2*n))^4 *
      ((2:ℝ)^d.N)^(-2*(A p-A d.a)+height A d.a p+4000*(lam+sig)+eta) *
        d.prefixSuccessorSupremum (2*n) p Ψ + ((2:ℝ)^d.N)^(-T) := by
  classical
  obtain ⟨N₀,hgraph⟩ := uniform_prefix_graph hsig hgap hlam hT heta (2*n) hJ hΨ hpos hs
  refine ⟨N₀,?_⟩
  intro d hdSig hdLam hdJ hN hQ B δ hprof hq hblock hw ht hi hX hY hlo hsep A p hpref v hv hvhigh
  let := hprof.probability
  have hQpos : 0 < d.Q.side := by rw [hQ]; norm_num
  have hgeom := prefix_policy_geometry A hq ht hw hpref
  obtain ⟨W,hW,hWb⟩ := continuous_supported_bump_bound hΨ.continuous hs
  have hsupport : ∀ x, 4 < x → Ψ x = 0 := by
    intro x hx
    by_contra hn
    exact (not_lt_of_ge hx.le) (hs x hn).2
  have hsup0 := (d.prefixSuccessorSupremum_majorizes hQpos (2*n) p Ψ hW
    (fun x => (le_abs_self _).trans (hWb x)) hsupport).1
  apply csSup_le (show (d.inverseShellEnergies n v Ψ).Nonempty from ⟨0,Or.inl rfl⟩)
  intro E hE
  rcases hE with rfl | ⟨j,hj,b,hb,ξ,rfl⟩
  · positivity
  · have hbudget (l : Fin 2) : ∑ c ∈ d.inverseDescriptorList, b.2 (c,l) ≤ 2*n :=
      (pair_assignment_endpoint_budget _ _ (2*j) (inverseLeibnizTerms_budget j _ hb) l).trans
        (by have := Finset.mem_range.mp hj; omega)
    let k := fun (l : Fin 2) (c : PolicyDescriptor) => b.2 (c,l)
    let h := fun _ : Fin 2 => spatialFourierPhase ((2:ℝ)^(-(d.a:ℝ))) ξ
    have hm (l : Fin 2) : Measurable (h l) := by
      dsimp [h]
      (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; fun_prop)
    have hnorm (l : Fin 2) (x : Plane) : ‖h l x‖ ≤ 1 := (spatialFourierPhase_norm _ _ _).le
    have hG := hgraph d hdSig hdLam hdJ hN hQ B δ hprof hq hblock hw ht hi hX hY hlo hsep
      hpref v hvhigh.le (by exact_mod_cast (Finset.mem_Ioc.mp hv).2) k hbudget h hm hnorm
    have hD := d.prefix_child_maximum_le hQpos (2*n) p hgeom.1.le hX hY v hv
      (by simpa only [hdSig] using hvhigh) k hbudget h hm hnorm hΨ hpos hs
    rw [inversePhasedHF_policyParent]
    apply hG.2.trans
    have hD' := mul_le_mul_of_nonneg_left hD
      (show 0 ≤ ((2:ℝ)^d.N)^(-2*(A p-A d.a)+height A d.a p+4000*(lam+sig)+eta) by positivity)
    nlinarith
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellErrorPower
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem high_shell_error_power (N a : ℕ) (hN : 1 ≤ N) {v : ℝ} (hv : v ≤ N) (T : ℝ) :
    (2:ℝ)^(-(a:ℝ)) * (2*(((2:ℝ)^N)^(-((T+3)/2)))^2 *
      (volume.restrict (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)))).real univ) ≤
        ((2:ℝ)^N)^(-T) := by
  let R : ℝ := (2:ℝ)^N
  have hR : 0 < R := by dsimp [R]; positivity
  have hR2 : 2 ≤ R := by
    dsimp [R]
    exact_mod_cast (show 2^1 ≤ 2^N from Nat.pow_le_pow_right (by omega) hN)
  have houter : (2:ℝ)^(-(a:ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show -(a:ℝ) ≤ 0 from neg_nonpos.mpr (Nat.cast_nonneg a))
  have hlength : (volume.restrict (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)))).real univ ≤ 2*R := by
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)))]
    have hp : (2:ℝ)^(v+1) ≤ 2*R := by
      rw [Real.rpow_add (by norm_num),Real.rpow_one,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hv
    linarith [Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (v-1)]
  have he : (R^(-((T+3)/2)))^2 = R^(-(T+3)) := by
    rw [← Real.rpow_mul_natCast hR.le]
    congr 1
    norm_num
  change (2:ℝ)^(-(a:ℝ))*(2*(R^(-((T+3)/2)))^2*_) ≤ R^(-T)
  rw [he]
  calc
    _ ≤ 1*(2*R^(-(T+3))*(2*R)) :=
      mul_le_mul houter (mul_le_mul_of_nonneg_left hlength (by positivity))
        (by positivity) (by norm_num)
    _ = 4*R*R^(-(T+3)) := by ring
    _ ≤ R^3*R^(-(T+3)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (R-2)]
    _ = R^(-T) := by
      rw [← Real.rpow_natCast R 3,← Real.rpow_add hR]
      congr 1
      norm_num
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellMeasurable
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
namespace PositiveDistanceData
theorem normalizedHighShellF_measurable (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) (hs : d.StronglySeparated) (n : ℕ) (v : ℝ) :
    Measurable (d.normalizedHighShellF n v) := by
  have he (r : ℝ) : d.normalizedHighShellF n v r =
      (((r*(2:ℝ)^(-(d.a:ℝ)))^(1/2:ℝ):ℝ):ℂ) *
        ∑ j ∈ Finset.range (n+1), ((((r/(2:ℝ)^v)⁻¹)^j:ℝ):ℂ)*d.inverseOrderForm j v r :=
    d.normalizedHighShellF_finite_separation hQ hs n v r
  simp_rw [show d.normalizedHighShellF n v = _ from funext he]
  apply Measurable.mul
  · fun_prop
  · apply Finset.measurable_sum
    intro j hj
    exact (by fun_prop : Measurable (fun r : ℝ => ((((r/(2:ℝ)^v)⁻¹)^j:ℝ):ℂ))).mul
      (d.inverseOrderForm_data hQ j v).1
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ShellApproximationError
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory Filter
theorem norm_square_of_error {z w : ℂ} {e : ℝ} (he : 0 ≤ e) (h : ‖z-w‖ ≤ e) :
    ‖z‖^2 ≤ 2*‖w‖^2+2*e^2 := by
  have hn : ‖z‖ ≤ ‖w‖+e := by
    calc
      _ = ‖(z-w)+w‖ := by rw [sub_add_cancel]
      _ ≤ ‖z-w‖+‖w‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  nlinarith [sq_nonneg (‖w‖-e),
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) he)).2 hn]
theorem shell_square_approximation (μ : Measure ℝ) [IsFiniteMeasure μ]
    (F G : ℝ → ℂ) (hG : Measurable G)
    (hiF : Integrable (fun r => ‖F r‖^2) μ) {e : ℝ} (he : 0 ≤ e)
    (herr : ∀ᵐ r ∂μ, ‖F r-G r‖ ≤ e) :
    Integrable (fun r => ‖G r‖^2) μ ∧
      (∫ r, ‖F r‖^2 ∂μ) ≤ 2*(∫ r, ‖G r‖^2 ∂μ)+2*e^2*μ.real Set.univ := by
  have hGi : Integrable (fun r => ‖G r‖^2) μ := by
    apply ((hiF.const_mul 2).add (integrable_const (2*e^2))).mono'
      (hG.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [herr] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact norm_square_of_error he (by simpa only [norm_sub_rev] using hr)
  refine ⟨hGi,?_⟩
  calc
    _ ≤ ∫ r, 2*‖G r‖^2+2*e^2 ∂μ :=
      integral_mono_ae hiF ((hGi.const_mul 2).add (integrable_const (2*e^2)))
        (herr.mono (fun r hr => norm_square_of_error he hr))
    _ = _ := by
      rw [integral_add (hGi.const_mul 2) (integrable_const (2*e^2)),integral_const_mul,integral_const]
      simp only [smul_eq_mul]
      ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.HighShellEquation21
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace PositiveDistanceData
theorem uniform_high_shell_parent_bound {sig lam eps T : ℝ}
    (hsig : 0 < sig) (heps : 0 < eps) :
    ∃ n N₀ : ℕ, ∀ d : PositiveDistanceData, ∀ (B : ℕ) (δ : ℝ),
    RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
    N₀ ≤ d.N → d.sig = sig → d.lam = lam →
    0 < d.Q.side → d.StronglySeparated → 0 < d.q →
    d.sig*d.N ≤ (d.q:ℝ) → d.a+100*d.q < d.t → d.t ≤ d.N →
    d.X.length = d.a → d.Y.length = d.a →
    ∀ v : ℝ, (d.t:ℝ)-d.sig*d.N ≤ v → v ≤ d.t →
    ∀ Ψ : ℝ → ℝ, Measurable Ψ → (∀ x, 0 ≤ Ψ x) →
    (∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) →
    ∀ W : ℝ, 0 ≤ W → (∀ x, Ψ x ≤ W) →
    (∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) →
    ∀ H : ℝ, 0 ≤ H →
    (∀ j ∈ Finset.range (n+1),
      ∀ b ∈ inverseLeibnizTerms j (pairMaskIndices d.inverseDescriptorList), ∀ ξ,
        (d.inversePhasedHF v Ψ b.2 ξ).toReal ≤ H) →
    (2:ℝ)^(-(d.a:ℝ)) *
      (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖charFun d.weightedDistance r‖^2) ≤
        ((2:ℝ)^d.N)^eps*H+((2:ℝ)^d.N)^(-T) := by
  obtain ⟨n,N₁,h₁⟩ := uniform_high_shell_profile_error (lam := lam) (T := (T+3)/2) hsig
  obtain ⟨N₂,h₂⟩ := uniform_spatialLeibniz_sum_subpower 96 2004 (by norm_num) (by norm_num)
    (show 0 < eps/4 by linarith) n
  obtain ⟨N₃,h₃⟩ := fixed_constant_absorbed (half_pos heps) 4
  refine ⟨n,max 1 (max N₁ (max N₂ N₃)),?_⟩
  intro d B δ hd hN hsig' hlam hQ hsep hq hqs hw ht hX hY v hv hvt Ψ hΨ hpos hs W hW hΨW hone H hH0 hH
  let := hd.probability
  let := d.weightedDistance_isFinite hQ hsep
  have hN1 : N₁ ≤ d.N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN2 : N₂ ≤ d.N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN3 : N₃ ≤ d.N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  let R : ℝ := (2:ℝ)^d.N
  let μ := volume.restrict (Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)))
  let e := R^(-((T+3)/2))
  have herr : ∀ᵐ r ∂μ, ‖charFun d.weightedDistance r-d.normalizedHighShellF n v r‖ ≤ e := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact h₁ d B δ hd hN1 hsig' hlam hQ hsep hq hqs hw ht hX hY v r hv hr.1
  have hi : Integrable (fun r => ‖charFun d.weightedDistance r‖^2) μ :=
    integrable_norm_square_bounded μ _ measurable_charFun measureReal_nonneg
      (Eventually.of_forall (fun r => norm_charFun_le r))
  have hsq := (shell_square_approximation μ _ _ (d.normalizedHighShellF_measurable hQ hsep n v)
    hi (show 0 ≤ e by dsimp [e]; positivity) herr).2
  have hmain := d.normalizedHighShellF_parent_energy hQ hsep (by rw [hsig']; exact hsig.le)
    hq hqs hw hv n Ψ hΨ hpos hs hW hΨW hone hH0 hH
  let S := ∑ j ∈ Finset.range (n+1), spatialLeibnizCost 96 2004 (by norm_num) (by norm_num) j
    (fun k => d.mass k-(k:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
  have hS : S ≤ R^(eps/4) := h₂ d.N hN2 _ d.q d.a d.t hq
  have hS0 : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro j hj
    apply mul_nonneg (spatialFourierCost_nonneg ..)
    apply mul_nonneg _ (by positivity)
    apply List.sum_nonneg
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    positivity
  have hcost : 4*S^2 ≤ R^eps := by
    calc
      _ ≤ R^(eps/2)*(R^(eps/4))^2 :=
        mul_le_mul (h₃ d.N hN3) (pow_le_pow_left₀ hS0 hS 2) (sq_nonneg _) (by positivity)
      _ = _ := by
        rw [← Real.rpow_mul_natCast (show 0 ≤ R by dsimp [R]; positivity),
          ← Real.rpow_add (show 0 < R by dsimp [R]; positivity)]
        congr 1
        ring
  have herror := high_shell_error_power d.N d.a ((le_max_left _ _).trans hN)
    (hvt.trans (Nat.cast_le.mpr ht)) T
  calc
    _ ≤ (2:ℝ)^(-(d.a:ℝ)) * (2*(∫ r, ‖d.normalizedHighShellF n v r‖^2 ∂μ)+2*e^2*μ.real univ) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2*((2:ℝ)^(-(d.a:ℝ))*(∫ r, ‖d.normalizedHighShellF n v r‖^2 ∂μ))+
        (2:ℝ)^(-(d.a:ℝ))*(2*e^2*μ.real univ) := by ring
    _ ≤ 2*(2*S^2*H)+R^(-T) :=
      add_le_add (mul_le_mul_of_nonneg_left hmain (by norm_num)) herror
    _ ≤ R^eps*H+R^(-T) := by nlinarith [mul_le_mul_of_nonneg_right hcost hH0]
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ActualHighShellEquation21
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
theorem uniform_high_shell_equation21 {sig lam eps T : ℝ}
    (hsig : 0 < sig) (heps : 0 < eps) :
    ∃ n N₀ : ℕ, ∀ d : PositiveDistanceData, ∀ (B : ℕ) (δ : ℝ),
    RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
    N₀ ≤ d.N → d.sig = sig → d.lam = lam →
    0 < d.Q.side → d.StronglySeparated → 0 < d.q →
    d.sig*d.N ≤ (d.q:ℝ) → d.a+100*d.q < d.t → d.t ≤ d.N →
    d.X.length = d.a → d.Y.length = d.a →
    ∀ v : ℝ, (d.t:ℝ)-d.sig*d.N ≤ v → v ≤ d.t →
    ∀ Ψ : ℝ → ℝ, Measurable Ψ → (∀ x, 0 ≤ Ψ x) →
    (∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) →
    ∀ W : ℝ, 0 ≤ W → (∀ x, Ψ x ≤ W) →
    (∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) →
    (2:ℝ)^(-(d.a:ℝ)) *
      (∫ r in Icc ((2:ℝ)^(v-1)) ((2:ℝ)^(v+1)), ‖charFun d.weightedDistance r‖^2) ≤
        ((2:ℝ)^d.N)^eps*d.inverseShellSupremum n v Ψ+((2:ℝ)^d.N)^(-T) := by
  obtain ⟨n,N₀,h₀⟩ := uniform_high_shell_parent_bound (lam := lam) (T := T) hsig heps
  refine ⟨n,N₀,?_⟩
  intro d B δ hd hN hdSig hdLam hQ hsep hq hqs hw ht hX hY v hv hvt Ψ hΨ hpos hs W hW hΨW hone
  let := hd.probability
  have hsupport : ∀ x, 4 < x → Ψ x = 0 := by
    intro x hx
    by_contra hn
    exact (not_lt_of_ge hx.le) (hs x hn).2
  have hsup := d.inverseShellSupremum_majorizes hQ n v Ψ hW hΨW hsupport
  exact h₀ d B δ hd hN hdSig hdLam hQ hsep hq hqs hw ht hX hY v hv hvt
    Ψ hΨ hpos hs W hW hΨW hone _ hsup.1 hsup.2
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.PrefixHighShell
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem prefix_shell_power_absorption {R eta E T C H : ℝ}
    (hR : 2 ≤ R) (heta : 0 < eta) (hC : C ≤ R^eta) (hH : 0 ≤ H) :
    R^eta*(C*R^(E+eta)*H+R^(-(T+eta+1)))+R^(-(T+eta+1)) ≤
      R^(E+3*eta)*H+R^(-T) := by
  have hRp : 0 < R := by linarith
  have hp : 1 ≤ R^eta := Real.one_le_rpow (by linarith) heta.le
  have herr : R^eta*R^(-(T+eta+1))+R^(-(T+eta+1)) ≤ R^(-T) := by
    have hsmall : R^(-(T+eta+1)) ≤ R^eta*R^(-(T+eta+1)) := by nlinarith [Real.rpow_pos_of_pos hRp (-(T+eta+1))]
    have he : R^eta*R^(-(T+eta+1)) = R^(-T)/R := by
      rw [← Real.rpow_add hRp]
      rw [show eta+ -(T+eta+1) = -T-1 by ring,Real.rpow_sub hRp,Real.rpow_one]
    rw [he] at hsmall ⊢
    have hdiv : 2*(R^(-T)/R) ≤ R^(-T) := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hRp).mpr
      nlinarith [Real.rpow_pos_of_pos hRp (-T)]
    linarith
  calc
    _ ≤ R^eta*(R^eta*R^(E+eta)*H+R^(-(T+eta+1)))+R^(-(T+eta+1)) := by gcongr
    _ = R^(E+3*eta)*H+(R^eta*R^(-(T+eta+1))+R^(-(T+eta+1))) := by
      have he : R^eta*(R^eta*R^(E+eta)) = R^(E+3*eta) := by
        rw [← mul_assoc,← Real.rpow_add hRp,← Real.rpow_add hRp]
        congr 1
        ring
      nlinarith [he]
    _ ≤ _ := add_le_add (le_refl _) herr
namespace PositiveDistanceData
theorem uniform_prefix_high_shell {sig kap lam T eps : ℝ}
    (hsig : 0 < sig) (hgap : 10*sig < kap) (hlam : 0 ≤ lam)
    (hT : 0 ≤ T) (heps : 0 < eps) {J : ℕ} (hJ : 0 < J)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ K N₀ : ℕ, ∀ d : PositiveDistanceData,
    d.sig = sig → d.lam = lam → d.J = J → N₀ ≤ d.N → d.Q.side = 1 →
    ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
    0 < d.q → kap*d.N ≤ (d.q:ℝ) → d.a+100*d.q < d.t → d.t ≤ d.N → d.i < d.J →
    d.X.length = d.a → d.Y.length = d.a →
    100*(2:ℝ)^(-(d.a:ℝ)) ≤ dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center →
    dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ≤ 2000*(2:ℝ)^(-(d.a:ℝ)) →
    let A := fun m : ℕ => d.mass m-(m:ℝ)/d.N
    let p := policyDepth A d.N d.q d.a d.t
    2*p ≤ d.a+d.t →
    ∀ v ∈ Finset.Ioc d.a d.t, (d.t:ℝ)-sig*d.N < (v:ℝ) →
    (2:ℝ)^(-(d.a:ℝ)) *
      (∫ r in Icc ((2:ℝ)^((v:ℝ)-1)) ((2:ℝ)^((v:ℝ)+1)), ‖charFun d.weightedDistance r‖^2) ≤
      ((2:ℝ)^d.N)^(-2*(A p-A d.a)+height A d.a p+4000*(lam+sig)+eps) *
        d.prefixSuccessorSupremum K p Ψ + ((2:ℝ)^d.N)^(-T) := by
  let eta := eps/3
  have heta : 0 < eta := by dsimp [eta]; positivity
  let U := T+eta+1
  obtain ⟨n,N₁,h₁⟩ := uniform_high_shell_equation21 (lam := lam) (T := U) hsig heta
  obtain ⟨N₂,h₂⟩ := uniform_prefix_inverse_supremum hsig hgap hlam
    (show 0 ≤ U by dsimp [U]; linarith) heta n hJ hΨ hpos hs
  obtain ⟨N₃,h₃⟩ := fixed_constant_absorbed heta ((symbolDerivativeConstant (2*n)^(2*n))^4)
  refine ⟨2*n,max 1 (max N₁ (max N₂ N₃)),?_⟩
  intro d hdSig hdLam hdJ hN hQ B δ hprof hq hblock hw ht hi hX hY hlo hsep A p hpref v hv hvhigh
  have hN1 : N₁ ≤ d.N := by omega
  have hN2 : N₂ ≤ d.N := by omega
  have hN3 : N₃ ≤ d.N := by omega
  let := hprof.probability
  have hQpos : 0 < d.Q.side := by rw [hQ]; norm_num
  have hsep' := d.stronglySeparated_of_unit hQ hX hY hlo hsep
  have hqs : d.sig*d.N ≤ (d.q:ℝ) := by
    rw [hdSig]
    exact (mul_le_mul_of_nonneg_right (by linarith : sig ≤ kap) (Nat.cast_nonneg _)).trans hblock
  obtain ⟨W,hW,hWb⟩ := continuous_supported_bump_bound hΨ.continuous hs
  have hsupport : ∀ x, 4 < x → Ψ x = 0 := by
    intro x hx
    by_contra hn
    exact (not_lt_of_ge hx.le) (hs x hn).2
  have hvt : (v:ℝ) ≤ d.t := by exact_mod_cast (Finset.mem_Ioc.mp hv).2
  have hlow := h₁ d B δ hprof hN1 hdSig hdLam hQpos hsep' hq hqs hw ht hX hY
    v (by simpa only [hdSig] using hvhigh.le) hvt Ψ hΨ.continuous.measurable hpos hs W hW
    (fun x => (le_abs_self _).trans (hWb x)) hone
  have hhigh := h₂ d hdSig hdLam hdJ hN2 hQ B δ hprof hq hblock hw ht hi hX hY hlo hsep hpref v hv hvhigh
  have hsup0 := (d.prefixSuccessorSupremum_majorizes hQpos (2*n) p Ψ hW
    (fun x => (le_abs_self _).trans (hWb x)) hsupport).1
  have hR : 2 ≤ (2:ℝ)^d.N := by
    calc
      (2:ℝ) = (2:ℝ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have habs := prefix_shell_power_absorption
    (E := -2*(A p-A d.a)+height A d.a p+4000*(lam+sig)) (T := T)
    hR heta (h₃ d.N hN3) hsup0
  have h := hlow.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hhigh (by positivity : 0 ≤ ((2:ℝ)^d.N)^eta)) (le_refl _)).trans habs)
  simpa only [show 3*eta = eps by dsimp [eta]; ring] using h
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.PrefixBandAssembly
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
namespace PositiveDistanceData
theorem uniform_prefix_band {sig kap lam T eps : ℝ}
    (hsig : 0 < sig) (hgap : 10*sig < kap) (hlam : 0 ≤ lam)
    (hT : 0 ≤ T) (heps : 0 < eps) {J : ℕ} (hJ : 0 < J)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ d : PositiveDistanceData,
    d.sig = sig → d.lam = lam → d.J = J → N₀ ≤ d.N → d.Q.side = 1 → d.ρ d.Q.carrierᶜ = 0 →
    ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
    0 < d.q → kap*d.N ≤ (d.q:ℝ) → d.a+100*d.q < d.t → d.t ≤ d.N → d.i < d.J →
    d.X.length = d.a → d.Y.length = d.a →
    100*(2:ℝ)^(-(d.a:ℝ)) ≤ dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center →
    dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ≤ 2000*(2:ℝ)^(-(d.a:ℝ)) →
    let A := fun m : ℕ => d.mass m-(m:ℝ)/d.N
    let p := policyDepth A d.N d.q d.a d.t
    2*p ≤ d.a+d.t →
    d.coincidence.toReal ≤ C*(1+2*(d.N:ℝ)) *
      (((2:ℝ)^d.N)^(12*lam)+d.prefixLowMaximum+
      ((2:ℝ)^d.N)^(-2*(A p-A d.a)+height A d.a p+4000*(lam+sig)+eps) *
        d.prefixSuccessorSupremum K p Ψ + ((2:ℝ)^d.N)^(-T)) := by
  classical
  obtain ⟨C₀,hC₀,hfourier⟩ := actual_weighted_distance_equation20
  obtain ⟨K,N₁,hhigh⟩ := uniform_prefix_high_shell hsig hgap hlam hT heps hJ hΨ hpos hs hone
  obtain ⟨N₂,hlow⟩ := uniform_actual_distance_low_band hsig hJ
  let c := 32*binKernelConstant.toReal
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨C₀*(2+c),by positivity,K,max N₁ N₂,?_⟩
  intro d hdSig hdLam hdJ hN hQ hcarry B δ hprof hq hblock hw ht hi hX hY hlo hsep A p hpref
  let := hprof.probability
  have hQpos : 0 < d.Q.side := by rw [hQ]; norm_num
  have hsep' := d.stronglySeparated_of_unit hQ hX hY hlo hsep
  let := d.weightedDistance_isFinite hQpos hsep'
  obtain ⟨W,hW,hWb⟩ := continuous_supported_bump_bound hΨ.continuous hs
  have hsupport : ∀ x, 4 < x → Ψ x = 0 := by
    intro x hx
    by_contra hn
    exact (not_lt_of_ge hx.le) (hs x hn).2
  have hsup0 := (d.prefixSuccessorSupremum_majorizes hQpos K p Ψ hW
    (fun x => (le_abs_self _).trans (hWb x)) hsupport).1
  let F := ((2:ℝ)^d.N)^(12*lam)
  let G := ((2:ℝ)^d.N)^(-2*(A p-A d.a)+height A d.a p+4000*(lam+sig)+eps)*d.prefixSuccessorSupremum K p Ψ
  let Z := ((2:ℝ)^d.N)^(-T)
  let S := F+d.prefixLowMaximum+G+Z
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hG : 0 ≤ G := mul_nonneg (by positivity) hsup0
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hD := d.prefixLowMaximum_nonneg
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hFS : F ≤ S := by dsimp [S]; linarith
  have hDS : d.prefixLowMaximum ≤ S := by dsimp [S]; linarith
  have hGS : G+Z ≤ S := by dsimp [S]; linarith
  have hseed := d.weightedDistance_low_frequency hprof hQpos hsep' (by omega) hX hY
  rw [hdLam] at hseed
  have hbase : (2:ℝ)^(-(d.a:ℝ))*(∫ r in Icc (-((2:ℝ)^d.a)) ((2:ℝ)^d.a),
      ‖charFun d.weightedDistance r‖^2) ≤ (2+c)*S :=
    hseed.trans (by change 2*F ≤ _; nlinarith [mul_nonneg hc hS])
  have hshell : ∀ v ∈ Finset.Ioc d.a d.t,
      (2:ℝ)^(-(d.a:ℝ))*(∫ r in Icc ((2:ℝ)^((v:ℝ)-1)) ((2:ℝ)^v),
        ‖charFun d.weightedDistance r‖^2) ≤ (2+c)*S := by
    intro v hv
    by_cases hvl : (v:ℝ) ≤ (d.t:ℝ)-d.sig*d.N
    · have hb := hlow d ((le_max_right _ _).trans hN) hdSig hdJ hQ hsep' hcarry hq ht v
        (Finset.mem_Ioc.mp hv).2
      have hm := (d.prefixLowMaximum_majorizes hv hvl).2
      have hsmall := mul_le_mul_of_nonneg_left (fourier_shell_le_band d.weightedDistance v)
        (by positivity : 0 ≤ (2:ℝ)^(-(d.a:ℝ)))
      exact (hsmall.trans hb).trans (by change c*_ ≤ _; nlinarith [mul_le_mul_of_nonneg_left hm hc,mul_le_mul_of_nonneg_left hDS hc])
    · have hb := hhigh d hdSig hdLam hdJ ((le_max_left _ _).trans hN) hQ B δ hprof hq hblock
        hw ht hi hX hY hlo hsep hpref v hv (by simpa only [hdSig] using lt_of_not_ge hvl)
      have hsmall := mul_le_mul_of_nonneg_left (fourier_shell_le_expanded d.weightedDistance v)
        (by positivity : 0 ≤ (2:ℝ)^(-(d.a:ℝ)))
      exact (hsmall.trans hb).trans (by change G+Z ≤ _; nlinarith [mul_nonneg hc hS])
  have hband := finite_fourier_band_bound d.weightedDistance (by omega : d.a ≤ d.t) ht
    (mul_nonneg (by positivity) hS) hbase hshell
  have hf := hfourier d hQpos hsep' hcarry
  have hb := mul_le_mul_of_nonneg_left hband hC₀.le
  apply hf.trans
  convert hb using 1 <;> (try dsimp only [S,F,G,Z]) <;> ring
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SourcePrefixReduction
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem prefix_band_power_absorption {R eps E T C F D H : ℝ}
    (hR : 1 ≤ R) (heps : 0 < eps) (hC : C ≤ R^(eps/2))
    (hF : 0 ≤ F) (hD : 0 ≤ D) (hH : 0 ≤ H) :
    C*(F+D+R^(E+eps/2)*H+R^(-T)) ≤
      R^eps*(F+D+R^E*H+R^(-T)) := by
  have hRp : 0 < R := by linarith
  have hhalf : 1 ≤ R^(eps/2) := Real.one_le_rpow hR (by positivity)
  have he : R^eps = R^(eps/2)*R^(eps/2) := by
    rw [← Real.rpow_add hRp]
    congr 1
    ring
  apply (mul_le_mul_of_nonneg_right hC (by positivity)).trans
  rw [Real.rpow_add hRp,he]
  nlinarith [mul_nonneg (show 0 ≤ R^(eps/2)-1 by linarith)
    (show 0 ≤ R^(eps/2)*(F+D+R^(-T)) by positivity)]
theorem source_positive_distance_prefix {lam sig kap eps T : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap)
    (hgap : sig < kap/1000) (heps : 0 < eps) (hT : 0 < T)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ K N₀ : ℕ, ∀ d : PositiveDistanceData,
    d.lam = lam → d.sig = sig → d.q = sourcePolicyBlock d.N kap →
    d.J = sourceSmoothingLevels sig kap → N₀ ≤ d.N → d.Q.side = 1 → d.ρ d.Q.carrierᶜ = 0 →
    d.X.length = d.a → d.Y.length = d.a →
    100*(2:ℝ)^(-(d.a:ℝ)) ≤ dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center →
    dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ≤ 2000*(2:ℝ)^(-(d.a:ℝ)) →
    ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
    d.a+100*d.q < d.t → d.t ≤ d.N → d.i+1 ≤ d.J →
    let A := fun m : ℕ => d.mass m-(m:ℝ)/d.N
    let p := policyDepth A d.N d.q d.a d.t
    2*p ≤ d.a+d.t →
    d.coincidence.toReal ≤ ((2:ℝ)^d.N)^eps *
      (((2:ℝ)^d.N)^(12*lam)+d.prefixLowMaximum+
      ((2:ℝ)^d.N)^(-2*(A p-A d.a)+height A d.a p+4000*(lam+sig)) *
        d.prefixSuccessorSupremum K p Ψ + ((2:ℝ)^d.N)^(-T)) := by
  obtain ⟨C,hC,K,N₁,h₁⟩ := PositiveDistanceData.uniform_prefix_band hsig
    (by linarith : 10*sig < kap) hlam hT.le (half_pos heps)
    (sourceSmoothingLevels_pos hsig hkap) hΨ hpos hs hone
  obtain ⟨N₂,h₂⟩ := fixed_linear_subpower C hC.le (half_pos heps)
  refine ⟨K,max N₁ N₂,?_⟩
  intro d hdLam hdSig hdq hdJ hN hQ hcarry hX hY hlo hsep B δ hprof hw ht hi A p hpref
  have hq : 0 < d.q := by
    rw [hdq]
    exact sourcePolicyBlock_pos (by omega : 0 < d.N) hkap
  have hblock : kap*d.N ≤ (d.q:ℝ) := by rw [hdq]; exact source_policy_block_lower _ _
  have hband := h₁ d hdSig hdLam hdJ ((le_max_left _ _).trans hN) hQ hcarry B δ hprof
    hq hblock hw ht (by omega) hX hY hlo hsep hpref
  let := hprof.probability
  obtain ⟨W,hW,hWb⟩ := continuous_supported_bump_bound hΨ.continuous hs
  have hsupport : ∀ x, 4 < x → Ψ x = 0 := by
    intro x hx
    by_contra hn
    exact (not_lt_of_ge hx.le) (hs x hn).2
  have hsup0 := (d.prefixSuccessorSupremum_majorizes (by rw [hQ]; norm_num) K p Ψ hW
    (fun x => (le_abs_self _).trans (hWb x)) hsupport).1
  exact hband.trans (prefix_band_power_absorption (one_le_pow₀ (by norm_num)) heps
    (h₂ d.N ((le_max_right _ _).trans hN)) (by positivity) d.prefixLowMaximum_nonneg hsup0)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.FiniteMeasureProducts
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem finite_measure_prod_sum {α β ι κ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (S : Finset ι) (T : Finset κ) (μ : ι → Measure α) (ν : κ → Measure β)
    [∀ i, IsFiniteMeasure (μ i)] [∀ j, IsFiniteMeasure (ν j)] :
    (∑ i ∈ S, μ i).prod (∑ j ∈ T, ν j) = ∑ i ∈ S, ∑ j ∈ T, (μ i).prod (ν j) := by
  apply Measure.ext_prod
  intro s t hs ht
  simp only [Measure.prod_prod,Measure.finsetSum_apply,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm
theorem finite_measure_restrict_sum {α ι : Type*} [MeasurableSpace α]
    (S : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ S, μ i).restrict A = ∑ i ∈ S, (μ i).restrict A := by
  ext s hs
  simp only [Measure.restrict_apply hs,Measure.finsetSum_apply]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Geometry.FiniteBinComparison
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem ennreal_sq_bound_sqrt {x y F : ℝ≥0∞} (h : x^2 ≤ F*y^2) :
    x ≤ F^(1/2:ℝ)*y := by
  have hh := ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 1/2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hh
  simp only [← ENNReal.rpow_two,← ENNReal.rpow_mul] at hh
  norm_num at hh
  exact hh
theorem bin_cross_from_squares (α β : Measure ℝ) (w : ℝ) {F a b : ℝ≥0∞}
    (ha : (binL2Norm α w)^2 ≤ F*a^2) (hb : (binL2Norm β w)^2 ≤ F*b^2) :
    (∑' k : ℤ, α (realBin w k)*β (realBin w k)) ≤ F*(a*b) := by
  have hcross := ennreal_offset_cauchy (fun k => α (realBin w k))
    (fun k => β (realBin w k)) 0
  simp only [sub_zero] at hcross
  have hh := hcross.trans (mul_le_mul' (ennreal_sq_bound_sqrt ha) (ennreal_sq_bound_sqrt hb))
  have hs : F^(1/2:ℝ)*F^(1/2:ℝ) = F := by
    rw [← ENNReal.rpow_add_of_nonneg (1/2) (1/2) (by norm_num) (by norm_num)]
    norm_num
  apply hh.trans_eq
  calc
    _ = (F^(1/2:ℝ)*F^(1/2:ℝ))*(a*b) := mul_mul_mul_comm _ _ _ _
    _ = _ := by rw [hs]
theorem finite_bin_collision_comparison {ι : Type*} (S : Finset ι)
    (α β : ι → Measure ℝ) [∀ i, IsFiniteMeasure (α i)] [∀ i, IsFiniteMeasure (β i)]
    (w : ℝ) (E : Set (ℝ × ℝ)) (F : ℝ≥0∞)
    (hnorm : ∀ i ∈ S, (binL2Norm (α i) w)^2 ≤ F*((β i) univ)^2)
    (hcoarse : ∀ i ∈ S, ∀ j ∈ S,
      (∃ k : ℤ, α i (realBin w k) ≠ 0 ∧ α j (realBin w k) ≠ 0) →
      ((β i).prod (β j)) E = (β i univ)*(β j univ)) :
    (binL2Norm (∑ i ∈ S, α i) w)^2 ≤
      F*((∑ i ∈ S, β i).prod (∑ i ∈ S, β i)) E := by
  classical
  have hpair (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      (∑' k : ℤ, α i (realBin w k)*α j (realBin w k)) ≤ F*((β i).prod (β j)) E := by
    by_cases hh : ∃ k : ℤ, α i (realBin w k) ≠ 0 ∧ α j (realBin w k) ≠ 0
    · rw [hcoarse i hi j hj hh]
      exact bin_cross_from_squares _ _ w (hnorm i hi) (hnorm j hj)
    · have hz (k : ℤ) : α i (realBin w k)*α j (realBin w k) = 0 := by
        by_cases hi0 : α i (realBin w k) = 0
        · simp [hi0]
        · have hj0 : α j (realBin w k) = 0 := by
            by_contra hj0
            exact hh ⟨k,hi0,hj0⟩
          simp [hj0]
      simp only [hz,tsum_zero,zero_le]
  rw [pow_two,binL2Norm_mul_self]
  simp only [Measure.finsetSum_apply,pow_two,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, F*((β i).prod (β j)) E :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpair i hi j hj
    _ = _ := by
      rw [finite_measure_prod_sum]
      simp only [Measure.finsetSum_apply,Finset.mul_sum]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.SuffixAngularRadius
section
namespace OAI
namespace PlanarFalconer
theorem dyadic_ratio_le_radius {a p l N : ℕ} {sig : ℝ}
    (hsig : 0 ≤ sig) (hl : a+l ≤ p) :
    (2:ℝ)^a/(2:ℝ)^p ≤ sourceAngularRadius N sig l := by
  have hpow : (2:ℝ)^a*(2:ℝ)^l ≤ (2:ℝ)^p := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hl
  have hsub : (2:ℝ)^a/(2:ℝ)^p ≤ 1/(2:ℝ)^l := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul] using hpow
  have hR : 1 ≤ ((2:ℝ)^N)^(50*sig) :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  apply le_min
  · exact (div_le_one (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · exact hsub.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 1/(2:ℝ)^l))
theorem suffix_direction_scale {a p u : ℕ} (hs : a+u ≤ 2*p) (hpu : p ≤ u) :
    (2:ℝ)^a/(2:ℝ)^p ≤ 1/(2:ℝ)^(u-p) := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ProjectionCellPartition
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem projectionTestCells_eq_image (Q : DyadicSquare) (ρ : Measure Plane)
    {p u : ℕ} (hpu : p ≤ u) {P : CellPath} (hP : P.length = p) :
    projectionTestCells Q ρ p u P =
      (occupiedAnchorPaths (Q.descendant P) ρ (u-p)).image (fun c => P++c) := by
  classical
  ext C
  constructor
  · intro hC
    obtain ⟨hC,hpos,htake⟩ := Finset.mem_filter.mp hC
    have hlen := (mem_dyadicPaths _ _).mp hC
    refine Finset.mem_image.mpr ⟨C.drop p,?_,?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨(mem_dyadicPaths _ _).mpr (by simp [hlen]),?_⟩
      simpa only [← Q.descendant_append,← htake,List.take_append_drop] using hpos
    · rw [← htake,List.take_append_drop]
  · intro hmem
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨hD,hpos⟩ := Finset.mem_filter.mp hD
    have hlen := (mem_dyadicPaths _ _).mp hD
    apply Finset.mem_filter.mpr
    refine ⟨(mem_dyadicPaths _ _).mpr (by simp [hP,hlen,Nat.add_sub_of_le hpu]),?_,?_⟩
    · simpa only [Q.descendant_append] using hpos
    · simpa only [← hP] using (List.take_left : (P++D).take P.length = P)
theorem projection_measure_split (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) {p u : ℕ} (hpu : p ≤ u)
    {P : CellPath} (hP : P.length = p) :
    ρ.restrict (Q.descendant P).carrier =
      ∑ C ∈ projectionTestCells Q ρ p u P, ρ.restrict (Q.descendant C).carrier := by
  rw [projectionTestCells_eq_image Q ρ hpu hP]
  exact (occupied_absolute_measure_sum Q hQ ρ P (u-p)).symm
theorem ae_projection_cell (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) {p u : ℕ} (hpu : p ≤ u)
    {P : CellPath} (hP : P.length = p) :
    ∀ᵐ x ∂ρ.restrict (Q.descendant P).carrier,
      ∃ C ∈ projectionTestCells Q ρ p u P, x ∈ (Q.descendant C).carrier := by
  rw [projection_measure_split Q hQ ρ hpu hP]
  apply ae_finsetSum_measure_iff.mpr
  intro C hC
  filter_upwards [ae_restrict_mem (Q.descendant C).measurable] with x hx
  exact ⟨C,hC,hx⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ProjectionCollisionCount
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem projection_center_replacement (Q : DyadicSquare) (hQ : 0 < Q.side)
    {u : ℕ} {C D : CellPath} (hC : C.length = u) (hD : D.length = u)
    {x y ω : Plane} (hx : x ∈ (Q.descendant C).carrier)
    (hy : y ∈ (Q.descendant D).carrier) (hω : ‖ω‖ ≤ 1) :
    |planeDot ((Q.descendant C).center-(Q.descendant D).center) ω| ≤
      |planeDot (x-y) ω|+4*Q.side/(2:ℝ)^u := by
  have he : planeDot ((Q.descendant C).center-(Q.descendant D).center) ω =
      planeDot (x-y) ω +
      planeDot (((Q.descendant C).center-x)-((Q.descendant D).center-y)) ω := by
    simp [planeDot]; ring
  have hc := (Q.descendant C).dist_le (Q.descendant_side_pos hQ C).le
    ((Q.descendant C).center_mem (Q.descendant_side_pos hQ C)) hx
  have hd := (Q.descendant D).dist_le (Q.descendant_side_pos hQ D).le
    ((Q.descendant D).center_mem (Q.descendant_side_pos hQ D)) hy
  rw [dist_eq_norm,Q.descendant_side,hC] at hc
  rw [dist_eq_norm,Q.descendant_side,hD] at hd
  have hnorm : ‖((Q.descendant C).center-x)-((Q.descendant D).center-y)‖ ≤
      4*Q.side/(2:ℝ)^u := by
    exact (norm_sub_le _ _).trans ((add_le_add hc hd).trans_eq (by ring))
  rw [he]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  exact (planeDot_abs_le _ _).trans
    ((mul_le_mul_of_nonneg_left hω (norm_nonneg _)).trans (by simpa using hnorm))
theorem projection_collision_le_count (Q : DyadicSquare) (hQ : 0 < Q.side)
    (ρ : Measure Plane) [IsFiniteMeasure ρ] {p u : ℕ} (hpu : p ≤ u)
    {P : CellPath} (hP : P.length = p) {ω : Plane} (hω : ‖ω‖ ≤ 1)
    (w : ℝ) {H : ℝ≥0∞}
    (hm : ∀ C ∈ projectionTestCells Q ρ p u P, ρ (Q.descendant C).carrier ≤ H) :
    ((ρ.restrict (Q.descendant P).carrier).prod (ρ.restrict (Q.descendant P).carrier))
      {z : Plane × Plane | |planeDot (z.1-z.2) ω| ≤ w} ≤
      (projectionTestCount Q ρ p u P (w+4*Q.side/(2:ℝ)^u) ω : ℝ≥0∞)*H^2 := by
  classical
  let S := projectionTestCells Q ρ p u P
  let T := (S.product S).filter fun cc =>
    |planeDot ((Q.descendant cc.1).center-(Q.descendant cc.2).center) ω| ≤
      w+4*Q.side/(2:ℝ)^u
  let μ := ρ.restrict (Q.descendant P).carrier
  have hcover : ∀ᵐ z ∂μ.prod μ,
      |planeDot (z.1-z.2) ω| ≤ w →
        z ∈ ⋃ cc ∈ T, (Q.descendant cc.1).carrier ×ˢ (Q.descendant cc.2).carrier := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_projection_cell Q hQ ρ hpu hP),
      Measure.quasiMeasurePreserving_snd.ae (ae_projection_cell Q hQ ρ hpu hP)] with z hx hy
    intro hz
    obtain ⟨C,hC,hx⟩ := hx
    obtain ⟨D,hD,hy⟩ := hy
    refine mem_iUnion₂.mpr ⟨(C,D),?_,hx,hy⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hC,hD⟩,?_⟩
    exact (projection_center_replacement Q hQ
      ((mem_dyadicPaths _ _).mp (Finset.mem_filter.mp hC).1)
      ((mem_dyadicPaths _ _).mp (Finset.mem_filter.mp hD).1) hx hy hω).trans
      (add_le_add hz le_rfl)
  calc
    _ ≤ (μ.prod μ) (⋃ cc ∈ T, (Q.descendant cc.1).carrier ×ˢ (Q.descendant cc.2).carrier) :=
      measure_mono_ae hcover
    _ ≤ ∑ cc ∈ T, (μ.prod μ) ((Q.descendant cc.1).carrier ×ˢ (Q.descendant cc.2).carrier) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _cc ∈ T, H^2 := by
      apply Finset.sum_le_sum
      intro cc hcc
      have hc := Finset.mem_product.mp (Finset.mem_filter.mp hcc).1
      rw [Measure.prod_prod]
      exact (mul_le_mul' (Measure.restrict_apply_le _ _) (Measure.restrict_apply_le _ _)).trans
        (by simpa only [pow_two] using mul_le_mul' (hm _ hc.1) (hm _ hc.2))
    _ = _ := by simp [projectionTestCount,stripCount,T,S]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ProfileProjectionCollision
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem profile_projection_collision (Q : DyadicSquare) (hQ : Q.side = 1)
    (ρ : Measure Plane) {N B p u J i : ℕ} {δ lam sig : ℝ} {m : ℝ → ℝ}
    (hprof : RegularizedProfileData Q ρ N B δ lam m)
    (hpu : p ≤ u) (hu : u ≤ N) {P : CellPath} (hP : P.length = p)
    {ω e : UnitCircle} {w d : ℝ} (hd : dist (ω:Plane) (e:Plane) ≤ d)
    (hgap : w+4/(2:ℝ)^u+(2/(2:ℝ)^p)*d ≤ sourceAngularWidth N sig J i u)
    (hgood : ω ∈ descriptorGoodSet Q ρ m N lam sig J i P (.projection p u)) :
    ((ρ.restrict (Q.descendant P).carrier).prod (ρ.restrict (Q.descendant P).carrier))
      {z : Plane × Plane | |planeDot (z.1-z.2) (e:Plane)| ≤ w} ≤
      (ρ (Q.descendant P).carrier)^2 * ENNReal.ofReal (((2:ℝ)^N)^
        (-(m u-m p)+height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p u+
          2000*(lam+sig)+12*lam)) := by
  have := hprof.probability
  have hside : 0 < Q.side := by rw [hQ]; norm_num
  by_cases hz : ρ (Q.descendant P).carrier = 0
  · simp [Measure.restrict_eq_zero.mpr hz,hz]
  have hpos : 0 < ρ (Q.descendant P).carrier := bot_lt_iff_ne_bot.mpr hz
  let R : ℝ := (2:ℝ)^N
  let k : ℝ := height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p u
  have hR : 0 < R := by dsimp [R]; positivity
  let H : ℝ := R^(3*lam)*R^(-m u)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hcount : (projectionTestCount Q ρ p u P (w+4*Q.side/(2:ℝ)^u) (e:Plane):ℝ) ≤
      R^(m u-m p+k+2000*(lam+sig)) := by
    apply le_trans (Nat.cast_le.mpr (projectionTestCount_transfer Q hside ρ p u hP hd ?_)) hgood
    simpa only [hQ,mul_one] using hgap
  have hbound := projection_collision_le_count Q hside ρ hpu hP (by simpa using e.property.le) w
    (H := ENNReal.ofReal H) (fun C hC => by
      have hc := hprof.cells u hu C ((mem_dyadicPaths _ _).mp (Finset.mem_filter.mp hC).1)
        (Finset.mem_filter.mp hC).2.1
      rw [← ENNReal.ofReal_toReal (measure_ne_top ρ _)]
      exact ENNReal.ofReal_le_ofReal hc.2)
  have hcoarse := (hprof.cells p (hpu.trans hu) P hP hpos).1
  have hsq : (R^(-3*lam)*R^(-m p))^2 ≤ (ρ (Q.descendant P).carrier).toReal^2 :=
    pow_le_pow_left₀ (by positivity) hcoarse 2
  have he : R^(m u-m p+k+2000*(lam+sig))*H^2 =
      (R^(-3*lam)*R^(-m p))^2 * R^(-(m u-m p)+k+2000*(lam+sig)+12*lam) := by
    dsimp [H]
    simp only [pow_two,← Real.rpow_add hR]
    congr 1
    ring
  calc
    _ ≤ _ := hbound
    _ ≤ ENNReal.ofReal (R^(m u-m p+k+2000*(lam+sig)))*ENNReal.ofReal H^2 := by
      apply mul_le_mul' _ le_rfl
      have hh := ENNReal.ofReal_le_ofReal hcount
      simpa only [ENNReal.ofReal_natCast] using hh
    _ = ENNReal.ofReal (R^(m u-m p+k+2000*(lam+sig))*H^2) := by
      rw [← ENNReal.ofReal_pow hH,← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    _ ≤ ENNReal.ofReal ((ρ (Q.descendant P).carrier).toReal^2 *
        R^(-(m u-m p)+k+2000*(lam+sig)+12*lam)) := by
      rw [he]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsq (by positivity))
    _ = _ := by
      rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (measure_ne_top ρ _)]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.SuffixProjectionWidths
section
namespace OAI
namespace PlanarFalconer
theorem sourceAngularWidth_lower (N : ℕ) (sig : ℝ) {J i : ℕ}
    (hJ : 0 < J) (hi : i ≤ J) (u : ℕ) :
    ((2:ℝ)^N)^(1000*sig)/(2:ℝ)^u ≤ sourceAngularWidth N sig J i u := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hir : (i:ℝ) ≤ (J:ℝ) := by exact_mod_cast hi
  have hcoeff : 1 ≤ 2-(i:ℝ)/(J:ℝ) := by
    have := (div_le_one hj).mpr hir
    linarith
  unfold sourceAngularWidth
  calc
    _ = (1/(2:ℝ)^u)*((2:ℝ)^N)^(1000*sig) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcoeff (by positivity)) (by positivity)
theorem uniform_suffix_projection_gap {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) (C K : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p u : ℕ, p ≤ u → ∀ i ≤ J,
      K/(2:ℝ)^u+4/(2:ℝ)^u+(2/(2:ℝ)^p)*(C/(2:ℝ)^(u-p)) ≤
        sourceAngularWidth N sig J i u := by
  obtain ⟨N₀,hN₀⟩ := fixed_constant_absorbed (by positivity : 0 < 1000*sig) (K+4+2*C)
  refine ⟨N₀,?_⟩
  intro N hN p u hpu i hi
  have hp : (2:ℝ)^p*(2:ℝ)^(u-p) = (2:ℝ)^u := by
    rw [← pow_add,Nat.add_sub_of_le hpu]
  calc
    _ = (K+4+2*C)/(2:ℝ)^u := by
      rw [div_mul_div_comm, hp]
      ring
    _ ≤ ((2:ℝ)^N)^(1000*sig)/(2:ℝ)^u :=
      div_le_div_of_nonneg_right (hN₀ N hN) (by positivity)
    _ ≤ _ := sourceAngularWidth_lower N sig hJ hi u
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.UniformProjectionCollision
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem uniform_profile_projection_collision {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) (C K : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare), Q.side = 1 →
      ∀ (ρ : Measure Plane) (B : ℕ) (δ lam : ℝ) (m : ℝ → ℝ),
      RegularizedProfileData Q ρ N B δ lam m →
      ∀ p u : ℕ, p ≤ u → u ≤ N → ∀ P : CellPath, P.length = p →
      ∀ i ≤ J, ∀ ω e : UnitCircle,
      dist (ω:Plane) (e:Plane) ≤ C/(2:ℝ)^(u-p) →
      ω ∈ descriptorGoodSet Q ρ m N lam sig J i P (.projection p u) →
      ((ρ.restrict (Q.descendant P).carrier).prod (ρ.restrict (Q.descendant P).carrier))
        {z : Plane × Plane | |planeDot (z.1-z.2) (e:Plane)| ≤ K/(2:ℝ)^u} ≤
        (ρ (Q.descendant P).carrier)^2 * ENNReal.ofReal (((2:ℝ)^N)^
          (-(m u-m p)+height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p u+
            2000*(lam+sig)+12*lam)) := by
  obtain ⟨N₀,hN₀⟩ := uniform_suffix_projection_gap hsig hJ C K
  refine ⟨N₀,?_⟩
  intro N hN Q hQ ρ B δ lam m hprof p u hpu hu P hP i hi ω e hd hg
  exact profile_projection_collision Q hQ ρ hprof hpu hu hP hd
    (hN₀ N hN p u hpu i hi) hg
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SuffixDescriptors
section
namespace OAI
namespace PlanarFalconer
open Set
theorem suffix_projection_mem (A : ℕ → ℝ) {N q a t : ℕ}
    (ht : t ≤ N) (hw : a+100*q < t)
    (hs : a+t < 2*policyDepth A N q a t) :
    PolicyDescriptor.projection (policyDepth A N q a t) t ∈
      policyDescriptorList A N q a t := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨(a,t),?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,
      le_rfl,le_rfl,hw⟩
  · apply Finset.mem_union_right
    simp [hs]
theorem policyDescriptor_anchor_le_end (A : ℕ → ℝ) {N q a t : ℕ}
    (hq : 0 < q) {b : PolicyDescriptor}
    (hb : b ∈ policyDescriptorList A N q a t) : descriptorAnchor b ≤ t := by
  obtain ⟨_,u,_,hut,_,_,_,_,hu⟩ := policyDescriptor_origin A hq hb
  omega
theorem DyadicSquare.eq_take_of_mem (Q : DyadicSquare) (hQ : 0 < Q.side)
    {P C : CellPath} {n : ℕ} (hP : P.length = n) (hn : n ≤ C.length)
    {x : Plane} (hxP : x ∈ (Q.descendant P).carrier)
    (hxC : x ∈ (Q.descendant C).carrier) : P = C.take n := by
  by_contra hne
  have hl : P.length = (C.take n).length := by simp [hP,List.length_take,hn]
  exact Set.disjoint_left.mp (Q.descendants_disjoint hQ hl hne) hxP
    (Q.descendant_subset_take hQ C n hxC)
theorem DyadicSquare.same_ancestor (Q : DyadicSquare) (hQ : 0 < Q.side)
    {P C : CellPath} {n : ℕ} (hP : P.length = n) (hn : n ≤ C.length)
    {x y : Plane} (hxP : x ∈ (Q.descendant P).carrier)
    (hxC : x ∈ (Q.descendant C).carrier) (hyC : y ∈ (Q.descendant C).carrier) :
    y ∈ (Q.descendant P).carrier := by
  rw [Q.eq_take_of_mem hQ hP hn hxP hxC]
  exact Q.descendant_subset_take hQ C n hyC
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SuffixDirectionGeometry
section
namespace OAI
namespace PlanarFalconer
open Set
theorem fine_cell_direction_dist (P Q : DyadicSquare)
    (hP : 0 < P.side) (hQ : 0 < Q.side) {a p : ℕ}
    (hp : P.side ≤ 1/(2:ℝ)^p) (hq : Q.side ≤ 1/(2:ℝ)^p)
    {x y x' y' : Plane} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier)
    (hx' : x' ∈ P.carrier) (hy' : y' ∈ Q.carrier)
    (hs : 96/(2:ℝ)^a ≤ dist x y) (hne : x' ≠ y') :
    dist (sourceRadialUnit y x) (sourceRadialUnit y' x') ≤ (2:ℝ)^a/(2:ℝ)^p := by
  have hdist : 0 < dist x y := (by positivity : 0 < 96/(2:ℝ)^a).trans_le hs
  have hxy : x ≠ y := dist_pos.mp hdist
  have hb := endpoint_direction_dist_le hxy hne
  rw [dist_comm y x] at hb
  have hxmove := P.dist_le hP.le hx hx'
  have hymove := Q.dist_le hQ.le hy hy'
  have hnum : 2*(dist y y'+dist x x') ≤ 8/(2:ℝ)^p := by
    calc
      _ ≤ 2*(2*Q.side+2*P.side) :=
        mul_le_mul_of_nonneg_left (add_le_add hymove hxmove) (by norm_num)
      _ ≤ 2*(2*(1/(2:ℝ)^p)+2*(1/(2:ℝ)^p)) := by gcongr
      _ = _ := by ring
  have hscale : 8/(2:ℝ)^p/(96/(2:ℝ)^a) ≤ (2:ℝ)^a/(2:ℝ)^p := by
    have hratio : 0 < (2:ℝ)^a/(2:ℝ)^p := by positivity
    have he : 8/(2:ℝ)^p/(96/(2:ℝ)^a) = ((2:ℝ)^a/(2:ℝ)^p)/12 := by field_simp; ring
    rw [he]
    linarith only [hratio]
  exact hb.trans ((div_le_div₀ (by positivity) hnum (by positivity) hs).trans hscale)
namespace PositiveDistanceData
theorem fine_endpoints_separated (d : PositiveDistanceData) (hQ : 0 < d.Q.side)
    (hs : d.StronglySeparated) {P C : CellPath}
    (hP : P.take d.a = d.X) (hC : C.take d.a = d.Y)
    {x y : Plane} (hx : x ∈ (d.Q.descendant P).carrier)
    (hy : y ∈ (d.Q.descendant C).carrier) :
    96/(2:ℝ)^d.a ≤ dist x y := by
  have hh := (d.separated_distance_ratio hQ hs (z := (x,y))
    (hP ▸ d.Q.descendant_subset_take hQ P d.a hx)
    (hC ▸ d.Q.descendant_subset_take hQ C d.a hy)).1
  have hh' := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^(-(d.a:ℝ)))).mp hh
  simpa only [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,div_eq_mul_inv] using hh'
theorem fine_directions (d : PositiveDistanceData) (hQ : d.Q.side = 1)
    (hs : d.StronglySeparated) {p : ℕ} {P C : CellPath}
    (hP : P.length = p) (hC : C.length = p)
    (hPX : P.take d.a = d.X) (hCY : C.take d.a = d.Y)
    {x y x' y' : Plane} (hx : x ∈ (d.Q.descendant P).carrier)
    (hy : y ∈ (d.Q.descendant C).carrier)
    (hx' : x' ∈ (d.Q.descendant P).carrier) (hy' : y' ∈ (d.Q.descendant C).carrier) :
    dist (sourceRadialUnit y x) (sourceRadialUnit y' x') ≤ (2:ℝ)^d.a/(2:ℝ)^p := by
  have hside : 0 < d.Q.side := by rw [hQ]; norm_num
  have hs' := d.fine_endpoints_separated hside hs hPX hCY hx' hy'
  exact fine_cell_direction_dist _ _ (d.Q.descendant_side_pos hside P)
    (d.Q.descendant_side_pos hside C)
    (by simp only [DyadicSquare.descendant_side,hQ,hP,le_refl])
    (by simp only [DyadicSquare.descendant_side,hQ,hC,le_refl]) hx hy hx' hy'
    (d.fine_endpoints_separated hside hs hPX hCY hx hy)
    (dist_pos.mp ((by positivity : 0 < 96/(2:ℝ)^d.a).trans_le hs'))
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ActualSuffixProjection
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem uniform_actual_suffix_projection {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) (K : ℝ) :
    ∃ N₀ : ℕ, ∀ d : PositiveDistanceData, d.sig = sig → d.J = J →
      N₀ ≤ d.N → d.Q.side = 1 → d.StronglySeparated → 0 < d.q →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
      d.a+100*d.q < d.t → d.t ≤ d.N → d.i ≤ J →
      let p := policyDepth (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
      d.a+d.t < 2*p → ∀ P C : CellPath, P.length = p → C.length = p →
      P.take d.a = d.X → C.take d.a = d.Y →
      ∀ x ∈ (d.Q.descendant P).carrier, ∀ y ∈ (d.Q.descendant C).carrier,
      (x,y) ∈ d.good →
      ((d.ρ.restrict (d.Q.descendant C).carrier).prod (d.ρ.restrict (d.Q.descendant C).carrier))
        {z : Plane × Plane | |planeDot (z.1-z.2)
          (sourceRadialUnit (d.Q.descendant C).center (d.Q.descendant P).center : Plane)| ≤
            K/(2:ℝ)^d.t} ≤
        (d.ρ (d.Q.descendant C).carrier)^2 * ENNReal.ofReal (((2:ℝ)^d.N)^
          (-(d.mass d.t-d.mass p)+height (fun n : ℕ => d.mass n-(n:ℝ)/(d.N:ℝ)) p d.t+
            2000*(d.lam+sig)+12*d.lam)) := by
  obtain ⟨N₀,hN₀⟩ := uniform_profile_projection_collision hsig hJ 1 K
  refine ⟨N₀,?_⟩
  intro d hsig' hJ' hN hQ hs hq B δ hprof hw htN hi p hsuffix P C hP hC hPX hCY x hx y hy hg
  have hside : 0 < d.Q.side := by rw [hQ]; norm_num
  have hp := policyDepth_interior (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) hq
    (policyBlocks_nonempty hq htN hw)
  have hpt : p ≤ d.t := by dsimp [p]; omega
  have hmem := suffix_projection_mem (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) htN hw hsuffix
  have hgC := (hg _ hmem).2 C ((mem_dyadicPaths _ _).mpr hC) hy
  have hdir := d.fine_directions hQ hs hP hC hPX hCY hx hy
    ((d.Q.descendant P).center_mem (d.Q.descendant_side_pos hside P))
    ((d.Q.descendant C).center_mem (d.Q.descendant_side_pos hside C))
  have hsmall := hdir.trans (suffix_direction_scale (by omega : d.a+d.t ≤ 2*p) hpt)
  rw [hsig',hJ'] at hgC
  exact hN₀ d.N hN d.Q hQ d.ρ B δ d.lam d.mass hprof p d.t hpt htN C hC
    d.i hi _ _ hsmall hgC
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.PairCollisionTonelli
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem four_pair_lintegral_regroup (μ ν : Measure Plane)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (F : (Plane × Plane) × (Plane × Plane) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z ∂(μ.prod ν).prod (μ.prod ν)) =
      ∫⁻ xx, ∫⁻ yy, F ((xx.1,yy.1),(xx.2,yy.2)) ∂ν.prod ν ∂μ.prod μ := by
  calc
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ x', ∫⁻ y', F ((x,y),(x',y')) ∂ν ∂μ ∂ν ∂μ := by
      rw [lintegral_prod _ hF.aemeasurable,
        lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
      apply lintegral_congr
      intro x
      apply lintegral_congr
      intro y
      exact lintegral_prod _ ((hF.comp (by fun_prop)).aemeasurable)
    _ = ∫⁻ x, ∫⁻ x', ∫⁻ y, ∫⁻ y', F ((x,y),(x',y')) ∂ν ∂ν ∂μ ∂μ := by
      apply lintegral_congr
      intro x
      apply lintegral_lintegral_swap
      have hm : Measurable (fun z : (Plane × Plane) × Plane => F ((x,z.1.1),(z.1.2,z.2))) :=
        hF.comp (by fun_prop)
      exact hm.lintegral_prod_right'.aemeasurable
    _ = _ := by
      have hm : Measurable (fun z : (Plane × Plane) × (Plane × Plane) =>
          F ((z.1.1,z.2.1),(z.1.2,z.2.2))) := hF.comp (by fun_prop)
      rw [lintegral_prod _ hm.lintegral_prod_right'.aemeasurable]
      apply lintegral_congr
      intro x
      apply lintegral_congr
      intro x'
      exact (lintegral_prod (fun yy : Plane × Plane => F ((x,yy.1),(x',yy.2)))
        ((hF.comp (by fun_prop)).aemeasurable)).symm
theorem pair_collision_fiber_bound (μ ν : Measure Plane)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S : Set ((Plane × Plane) × (Plane × Plane))) (hS : MeasurableSet S)
    (K : ℝ≥0∞)
    (hbound : ∀ᵐ xx ∂μ.prod μ,
      (ν.prod ν) {yy | ((xx.1,yy.1),(xx.2,yy.2)) ∈ S} ≤ K) :
    ((μ.prod ν).prod (μ.prod ν)) S ≤ (μ univ)^2*K := by
  have hm : Measurable (S.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hS
  have he := four_pair_lintegral_regroup μ ν _ hm
  rw [lintegral_indicator hS,lintegral_const] at he
  simp only [one_mul,Measure.restrict_apply_univ] at he
  have hinner (xx : Plane × Plane) :
      (∫⁻ yy, S.indicator (fun _ => (1:ℝ≥0∞)) ((xx.1,yy.1),(xx.2,yy.2)) ∂ν.prod ν) =
      (ν.prod ν) {yy | ((xx.1,yy.1),(xx.2,yy.2)) ∈ S} := by
    change (∫⁻ yy, {yy : Plane × Plane | ((xx.1,yy.1),(xx.2,yy.2)) ∈ S}.indicator
      (fun _ => (1:ℝ≥0∞)) yy ∂ν.prod ν) = _
    have hmeas : MeasurableSet {yy : Plane × Plane | ((xx.1,yy.1),(xx.2,yy.2)) ∈ S} :=
      hS.preimage (show Measurable (fun yy : Plane × Plane => ((xx.1,yy.1),(xx.2,yy.2))) by fun_prop)
    rw [lintegral_indicator hmeas]
    simp
  simp_rw [hinner] at he
  rw [he]
  calc
    _ ≤ ∫⁻ _xx, K ∂μ.prod μ := lintegral_mono_ae hbound
    _ = _ := by
      rw [lintegral_const,← univ_prod_univ,Measure.prod_prod]
      simp only [pow_two,mul_comm]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Radial.ProjectionShiftedBand
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem projection_shifted_band_bound (μ : Measure Plane) [IsFiniteMeasure μ]
    (e : Plane) {w : ℝ} (hw : 0 < w) (C s : ℝ) :
    (μ.prod μ) {z : Plane × Plane | |planeDot (z.1-z.2) e-s| ≤ C*w} ≤
      ((bandOffsets C).card : ℝ≥0∞) *
        (μ.prod μ) {z : Plane × Plane | |planeDot (z.1-z.2) e| ≤ w} := by
  let f : Plane → ℝ := fun y => planeDot y e
  have hf : Measurable f := by dsimp [f,planeDot]; fun_prop
  let ν := Measure.map f μ
  have he (v s : ℝ) :
      (ν.prod ν) {z : ℝ × ℝ | |z.1-z.2-s| ≤ v} =
      (μ.prod μ) {z : Plane × Plane | |planeDot (z.1-z.2) e-s| ≤ v} := by
    rw [show ν.prod ν = Measure.map (Prod.map f f) (μ.prod μ) from
      Measure.map_prod_map μ μ hf hf,Measure.map_apply (hf.prodMap hf) (by measurability)]
    congr 1
    ext z
    have hdot : f z.1-f z.2 = planeDot (z.1-z.2) e := by simp [f,planeDot]; ring
    change |f z.1-f z.2-s| ≤ v ↔ _
    rw [hdot]
    rfl
  have h := real_bin_shifted_self_band_bound ν hw C s
  rw [he] at h
  have hz := he w 0
  simp only [sub_zero] at hz
  rwa [hz] at h
theorem affine_distance_collision {x x' y y' e : Plane} {w : ℝ}
    (hx : |dist x y-planeDot (x-y) e| ≤ w)
    (hx' : |dist x' y'-planeDot (x'-y') e| ≤ w)
    (hc : |dist x y-dist x' y'| ≤ w) :
    |planeDot (y-y') e-planeDot (x-x') e| ≤ 3*w := by
  have he : planeDot (y-y') e-planeDot (x-x') e =
      -(planeDot (x-y) e-planeDot (x'-y') e) := by simp [planeDot]; ring
  rw [he,abs_neg]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hx'
  obtain ⟨h₅,h₆⟩ := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.LocalDistanceCollision
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem local_distance_collision_bound (ρ : Measure Plane) [IsFiniteMeasure ρ]
    (P Q : DyadicSquare) (e : Plane) {w : ℝ} (hw : 0 < w)
    (haff : ∀ x ∈ P.carrier, ∀ y ∈ Q.carrier, |dist x y-planeDot (x-y) e| ≤ w)
    {H : ℝ≥0∞}
    (hproj : ((ρ.restrict Q.carrier).prod (ρ.restrict Q.carrier))
      {z : Plane × Plane | |planeDot (z.1-z.2) e| ≤ w} ≤ H) :
    (((ρ.restrict P.carrier).prod (ρ.restrict Q.carrier)).prod
      ((ρ.restrict P.carrier).prod (ρ.restrict Q.carrier)))
        {z | |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ w} ≤
      (ρ P.carrier)^2 * (((bandOffsets 3).card : ℝ≥0∞)*H) := by
  apply (pair_collision_fiber_bound (ρ.restrict P.carrier) (ρ.restrict Q.carrier)
    _ (by measurability) (((bandOffsets 3).card : ℝ≥0∞)*H) ?_).trans_eq (by simp)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem P.measurable),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem P.measurable)] with xx hx hx'
  apply le_trans _ (mul_le_mul' le_rfl hproj)
  apply le_trans _ (projection_shifted_band_bound (ρ.restrict Q.carrier) e hw 3
    (planeDot (xx.1-xx.2) e))
  apply measure_mono_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem Q.measurable),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Q.measurable)] with yy hy hy'
  intro hc
  exact affine_distance_collision (haff xx.1 hx yy.1 hy) (haff xx.2 hx' yy.2 hy') hc
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.NormAffineRemainder
section
namespace OAI
namespace PlanarFalconer
theorem norm_affine_remainder (v u : Plane) (hu : u ≠ 0) :
    |‖v‖-planeDot v (‖u‖⁻¹ • u)| ≤ ‖v-u‖^2/(2*‖u‖) := by
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnonneg : 0 ≤ ‖v‖-planeDot v (‖u‖⁻¹ • u) := by
    have h := (le_abs_self (planeDot v (‖u‖⁻¹ • u))).trans (planeDot_abs_le _ _)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hupos),
      inv_mul_cancel₀ hupos.ne',mul_one] at h
    linarith
  have hdot : ‖u‖*planeDot v (‖u‖⁻¹ • u) = planeDot v u := by
    simp only [planeDot,PiLp.smul_apply,smul_eq_mul]
    field_simp
  have hi : inner ℝ v u = planeDot v u := by
    simp [planeDot,EuclideanSpace.inner_eq_star_dotProduct,Fin.sum_univ_two,dotProduct,mul_comm]
  have he := norm_sub_sq_real v u
  rw [hi] at he
  rw [abs_of_nonneg hnonneg]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg (‖v‖-‖u‖)]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SuffixDistanceTaylor
section
namespace OAI
namespace PlanarFalconer
open Set
theorem fine_distance_affine_error (P Q : DyadicSquare)
    (hP : 0 < P.side) (hQ : 0 < Q.side) {a p t : ℕ}
    (hp : P.side ≤ 1/(2:ℝ)^p) (hq : Q.side ≤ 1/(2:ℝ)^p)
    (hs : 96/(2:ℝ)^a ≤ dist P.center Q.center) (hst : a+t ≤ 2*p)
    {x y : Plane} (hx : x ∈ P.carrier) (hy : y ∈ Q.carrier) :
    |dist x y-planeDot (x-y) (sourceRadialUnit Q.center P.center : Plane)| ≤ 1/(2:ℝ)^t := by
  have hdist : 0 < dist P.center Q.center := (by positivity : 0 < 96/(2:ℝ)^a).trans_le hs
  have hc : P.center ≠ Q.center := dist_pos.mp hdist
  have hraw := norm_affine_remainder (x-y) (P.center-Q.center) (sub_ne_zero.mpr hc)
  have hmove : ‖(x-y)-(P.center-Q.center)‖ ≤ 4/(2:ℝ)^p := by
    have hh := dist_sub_sub_le x y P.center Q.center
    rw [dist_eq_norm] at hh
    have h₁ := P.dist_le hP.le hx (P.center_mem hP)
    have h₂ := Q.dist_le hQ.le hy (Q.center_mem hQ)
    have hsum : dist x P.center+dist y Q.center ≤ 4/(2:ℝ)^p := by
      calc
        _ ≤ 2*P.side+2*Q.side := add_le_add h₁ h₂
        _ ≤ 2*(1/(2:ℝ)^p)+2*(1/(2:ℝ)^p) := by gcongr
        _ = _ := by ring
    exact hh.trans hsum
  have hbound : ‖(x-y)-(P.center-Q.center)‖^2/(2*‖P.center-Q.center‖) ≤ 1/(2:ℝ)^t := by
    rw [← dist_eq_norm]
    calc
      _ ≤ (4/(2:ℝ)^p)^2/(2*(96/(2:ℝ)^a)) :=
        div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hmove 2)
          (by positivity) (mul_le_mul_of_nonneg_left hs (by norm_num))
      _ = ((2:ℝ)^a/((2:ℝ)^p)^2)/12 := by field_simp; ring
      _ ≤ (2:ℝ)^a/((2:ℝ)^p)^2 := by
        have hh : 0 ≤ (2:ℝ)^a/((2:ℝ)^p)^2 := by positivity
        linarith
      _ ≤ 1/(2:ℝ)^t := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        rw [one_mul,← pow_add,← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply le_trans _ hbound
  simpa only [sourceRadialUnit,sourceRadialVector,if_neg hc,dist_eq_norm] using hraw
namespace PositiveDistanceData
theorem suffix_distance_affine (d : PositiveDistanceData) (hQ : d.Q.side = 1)
    (hs : d.StronglySeparated) {p : ℕ} (hst : d.a+d.t ≤ 2*p)
    {P C : CellPath} (hP : P.length = p) (hC : C.length = p)
    (hPX : P.take d.a = d.X) (hCY : C.take d.a = d.Y)
    {x y : Plane} (hx : x ∈ (d.Q.descendant P).carrier)
    (hy : y ∈ (d.Q.descendant C).carrier) :
    |dist x y-planeDot (x-y)
      (sourceRadialUnit (d.Q.descendant C).center (d.Q.descendant P).center : Plane)| ≤
        1/(2:ℝ)^d.t := by
  have hside : 0 < d.Q.side := by rw [hQ]; norm_num
  exact fine_distance_affine_error _ _ (d.Q.descendant_side_pos hside P)
    (d.Q.descendant_side_pos hside C)
    (by simp only [DyadicSquare.descendant_side,hQ,hP,le_refl])
    (by simp only [DyadicSquare.descendant_side,hQ,hC,le_refl])
    (d.fine_endpoints_separated hside hs hPX hCY
      ((d.Q.descendant P).center_mem (d.Q.descendant_side_pos hside P))
      ((d.Q.descendant C).center_mem (d.Q.descendant_side_pos hside C))) hst hx hy
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SuffixLocalBins
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
theorem bin_sq_le_unrestricted_collision (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] :
    (binL2Norm d.distance d.width)^2 ≤
      (d.cellPair.prod d.cellPair) {z | |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ d.width} := by
  rw [pow_two,binL2Norm_mul_self]
  apply (real_bin_collision_bound d.distance d.width_pos).trans
  rw [d.distance_collision]
  exact Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self _
theorem suffix_local_bin_sq (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : d.Q.side = 1) (hs : d.StronglySeparated) {p : ℕ} (hst : d.a+d.t ≤ 2*p)
    {P C : CellPath} (hP : P.length = p) (hC : C.length = p)
    (hPX : P.take d.a = d.X) (hCY : C.take d.a = d.Y) {H : ℝ≥0∞}
    (hproj : ((d.ρ.restrict (d.Q.descendant C).carrier).prod (d.ρ.restrict (d.Q.descendant C).carrier))
      {z : Plane × Plane | |planeDot (z.1-z.2)
        (sourceRadialUnit (d.Q.descendant C).center (d.Q.descendant P).center : Plane)| ≤
          1/(2:ℝ)^d.t} ≤ H) :
    (binL2Norm ({d with X := P,Y := C} : PositiveDistanceData).distance d.width)^2 ≤
      (d.ρ (d.Q.descendant P).carrier)^2 * (((bandOffsets 3).card : ℝ≥0∞)*H) := by
  have hw : d.width = 1/(2:ℝ)^d.t := by
    simp only [width,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
  apply (bin_sq_le_unrestricted_collision ({d with X := P,Y := C} : PositiveDistanceData)).trans
  simpa only [cellPair,width,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
    using local_distance_collision_bound d.ρ (d.Q.descendant P) (d.Q.descendant C) _
      (by positivity : 0 < 1/(2:ℝ)^d.t)
      (fun x hx y hy => d.suffix_distance_affine hQ hs hst hP hC hPX hCY hx hy) hproj
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SuffixRetainedPairs
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
public noncomputable def suffixRectangles (d : PositiveDistanceData) (p : ℕ) : Finset (CellPath × CellPath) :=
  (projectionTestCells d.Q d.ρ d.a p d.X).product (projectionTestCells d.Q d.ρ d.a p d.Y)
public noncomputable def suffixRetained (d : PositiveDistanceData) (p : ℕ) : Finset (CellPath × CellPath) := by
  classical
  exact (d.suffixRectangles p).filter fun c =>
    ∃ x ∈ (d.Q.descendant c.1).carrier, ∃ y ∈ (d.Q.descendant c.2).carrier, (x,y) ∈ d.good
public abbrev suffixData (d : PositiveDistanceData) (c : CellPath × CellPath) : PositiveDistanceData :=
  {d with X := c.1,Y := c.2}
public noncomputable def suffixFullDistance (d : PositiveDistanceData) (c : CellPath × CellPath) : Measure ℝ :=
  Measure.map (fun z : Plane × Plane => dist z.1 z.2) (d.suffixData c).cellPair
public instance suffixFullDistance_finite (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (c : CellPath × CellPath) : IsFiniteMeasure (d.suffixFullDistance c) := by
  unfold suffixFullDistance
  infer_instance
theorem suffix_retained_spec (d : PositiveDistanceData) {p : ℕ} {c : CellPath × CellPath}
    (hc : c ∈ d.suffixRetained p) :
    c.1.length = p ∧ c.2.length = p ∧ c.1.take d.a = d.X ∧ c.2.take d.a = d.Y ∧
      ∃ x ∈ (d.Q.descendant c.1).carrier, ∃ y ∈ (d.Q.descendant c.2).carrier, (x,y) ∈ d.good := by
  classical
  obtain ⟨hc,hw⟩ := Finset.mem_filter.mp hc
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hc
  exact ⟨(mem_dyadicPaths _ _).mp (Finset.mem_filter.mp h₁).1,
    (mem_dyadicPaths _ _).mp (Finset.mem_filter.mp h₂).1,
    (Finset.mem_filter.mp h₁).2.2,(Finset.mem_filter.mp h₂).2.2,hw⟩
theorem cellPair_split_suffix (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) {p : ℕ} (hap : d.a ≤ p)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a) :
    d.cellPair = ∑ c ∈ d.suffixRectangles p, (d.suffixData c).cellPair := by
  change (d.ρ.restrict (d.Q.descendant d.X).carrier).prod
    (d.ρ.restrict (d.Q.descendant d.Y).carrier) = _
  rw [projection_measure_split d.Q hQ d.ρ hap hX,
    projection_measure_split d.Q hQ d.ρ hap hY,finite_measure_prod_sum]
  simp only [suffixRectangles,cellPair]
  exact (Finset.sum_product (projectionTestCells d.Q d.ρ d.a p d.X)
    (projectionTestCells d.Q d.ρ d.a p d.Y)
    (fun c : CellPath × CellPath => (d.ρ.restrict (d.Q.descendant c.1).carrier).prod
      (d.ρ.restrict (d.Q.descendant c.2).carrier))).symm
theorem pair_zero_of_no_witness (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] (c : CellPath × CellPath)
    (hw : ¬ ∃ x ∈ (d.Q.descendant c.1).carrier,
      ∃ y ∈ (d.Q.descendant c.2).carrier, (x,y) ∈ d.good) : (d.suffixData c).pair = 0 := by
  apply Measure.restrict_eq_zero.mpr
  change ((d.ρ.restrict (d.Q.descendant c.1).carrier).prod
    (d.ρ.restrict (d.Q.descendant c.2).carrier)) d.good = 0
  rw [Measure.prod_restrict,Measure.restrict_apply d.measurable_good]
  have he : d.good ∩ ((d.Q.descendant c.1).carrier ×ˢ (d.Q.descendant c.2).carrier) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hw ⟨z.1,hz.2.1,z.2,hz.2.2,hz.1⟩
  rw [he,measure_empty]
theorem pair_split_retained (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) {p : ℕ} (hap : d.a ≤ p)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a) :
    d.pair = ∑ c ∈ d.suffixRetained p, (d.suffixData c).pair := by
  classical
  rw [pair,d.cellPair_split_suffix hQ hap hX hY,finite_measure_restrict_sum]
  change (∑ c ∈ d.suffixRectangles p, (d.suffixData c).pair) = _
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro c hc hn
  apply d.pair_zero_of_no_witness c
  intro hw
  exact hn (Finset.mem_filter.mpr ⟨hc,hw⟩)
theorem distance_split_retained (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) {p : ℕ} (hap : d.a ≤ p)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a) :
    d.distance = ∑ c ∈ d.suffixRetained p, (d.suffixData c).distance := by
  rw [distance,d.pair_split_retained hQ hap hX hY,Measure.map_finset_sum (by fun_prop)]
  rfl
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ActualSuffixLocalBins
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem uniform_actual_suffix_local_bins {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ d : PositiveDistanceData, d.sig = sig → d.J = J →
      N₀ ≤ d.N → d.Q.side = 1 → d.StronglySeparated → 0 < d.q →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
      d.a+100*d.q < d.t → d.t ≤ d.N → d.i ≤ J →
      let p := policyDepth (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
      d.a+d.t < 2*p → ∀ c ∈ d.suffixRetained p,
      (binL2Norm (d.suffixData c).distance d.width)^2 ≤
        (((bandOffsets 3).card : ℝ≥0∞)*ENNReal.ofReal (((2:ℝ)^d.N)^
          (-(d.mass d.t-d.mass p)+height (fun n : ℕ => d.mass n-(n:ℝ)/(d.N:ℝ)) p d.t+
            2000*(d.lam+sig)+12*d.lam))) * (d.suffixFullDistance c univ)^2 := by
  obtain ⟨N₀,hN₀⟩ := uniform_actual_suffix_projection hsig hJ 1
  refine ⟨N₀,?_⟩
  intro d hsig' hJ' hN hQ hs hq B δ hprof hw htN hi p hsuffix c hc
  let := hprof.probability
  obtain ⟨hP,hC,hPX,hCY,x,hx,y,hy,hg⟩ := d.suffix_retained_spec hc
  have hproj := hN₀ d hsig' hJ' hN hQ hs hq B δ hprof hw htN hi hsuffix
    c.1 c.2 hP hC hPX hCY x hx y hy hg
  have hh := d.suffix_local_bin_sq hQ hs (by omega : d.a+d.t ≤ 2*p) hP hC hPX hCY hproj
  apply hh.trans_eq
  rw [PositiveDistanceData.suffixFullDistance,Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp only [preimage_univ,PositiveDistanceData.cellPair]
  rw [← univ_prod_univ,Measure.prod_prod]
  simp only [Measure.restrict_apply_univ]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SuffixBinGeometry
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
theorem suffix_distance_variation (d : PositiveDistanceData) (hQ : d.Q.side = 1)
    {p : ℕ} {c : CellPath × CellPath} (hP : c.1.length = p) (hC : c.2.length = p)
    {z z' : Plane × Plane}
    (hz : z.1 ∈ (d.Q.descendant c.1).carrier ∧ z.2 ∈ (d.Q.descendant c.2).carrier)
    (hz' : z'.1 ∈ (d.Q.descendant c.1).carrier ∧ z'.2 ∈ (d.Q.descendant c.2).carrier) :
    |dist z.1 z.2-dist z'.1 z'.2| ≤ 4/(2:ℝ)^p := by
  have hside : 0 < d.Q.side := by rw [hQ]; norm_num
  have h₁ := (d.Q.descendant c.1).dist_le (d.Q.descendant_side_pos hside _).le hz.1 hz'.1
  have h₂ := (d.Q.descendant c.2).dist_le (d.Q.descendant_side_pos hside _).le hz.2 hz'.2
  rw [DyadicSquare.descendant_side,hP,hQ] at h₁
  rw [DyadicSquare.descendant_side,hC,hQ] at h₂
  have hh := dist_dist_dist_le z.1 z.2 z'.1 z'.2
  rw [Real.dist_eq] at hh
  exact hh.trans ((add_le_add h₁ h₂).trans_eq (by ring))
theorem distance_bin_witness (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (w : ℝ) (k : ℤ) (hm : d.distance (realBin w k) ≠ 0) :
    ∃ z : Plane × Plane, dist z.1 z.2 ∈ realBin w k ∧
      z.1 ∈ (d.Q.descendant d.X).carrier ∧ z.2 ∈ (d.Q.descendant d.Y).carrier := by
  rw [d.distance_apply (realBin_measurable w k)] at hm
  obtain ⟨z,hz,hcells⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm
    (d.ae_cellPair_mem.filter_mono (ae_mono Measure.restrict_le_self))
  exact ⟨z,hz.1,hcells⟩
theorem shared_bin_full_coarse_collision (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : d.Q.side = 1) {p : ℕ} (hpt : p ≤ d.t)
    {c b : CellPath × CellPath} (hc : c ∈ d.suffixRetained p) (hb : b ∈ d.suffixRetained p)
    (hbin : ∃ k : ℤ, (d.suffixData c).distance (realBin d.width k) ≠ 0 ∧
      (d.suffixData b).distance (realBin d.width k) ≠ 0) :
    ((d.suffixFullDistance c).prod (d.suffixFullDistance b))
      {z : ℝ × ℝ | |z.1-z.2| ≤ 100/(2:ℝ)^p} =
        (d.suffixFullDistance c univ)*(d.suffixFullDistance b univ) := by
  obtain ⟨hC₁,hC₂,_⟩ := d.suffix_retained_spec hc
  obtain ⟨hB₁,hB₂,_⟩ := d.suffix_retained_spec hb
  obtain ⟨k,hkc,hkb⟩ := hbin
  obtain ⟨x,hxbin,hx⟩ := (d.suffixData c).distance_bin_witness d.width k hkc
  obtain ⟨y,hybin,hy⟩ := (d.suffixData b).distance_bin_witness d.width k hkb
  have hxy := realBin_diameter d.width k hxbin hybin
  have hw : d.width ≤ 1/(2:ℝ)^p := by
    simp only [width,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast,one_div]
    exact inv_le_inv₀ (by positivity) (by positivity) |>.mpr
      (pow_le_pow_right₀ (by norm_num) hpt)
  have hgood : ∀ᵐ z ∂(d.suffixData c).cellPair.prod (d.suffixData b).cellPair,
      |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ 100/(2:ℝ)^p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (d.suffixData c).ae_cellPair_mem,
      Measure.quasiMeasurePreserving_snd.ae (d.suffixData b).ae_cellPair_mem] with z hz hz'
    have h₁ := d.suffix_distance_variation hQ hC₁ hC₂ hz hx
    have h₂ := d.suffix_distance_variation hQ hB₁ hB₂ hz' hy
    obtain ⟨ha,hb⟩ := abs_le.mp h₁
    obtain ⟨hc,hd⟩ := abs_le.mp h₂
    obtain ⟨he,hf⟩ := abs_le.mp hxy
    apply abs_le.mpr
    simp only [div_eq_mul_inv,one_mul] at ha hb hc hd hw ⊢
    constructor <;> linarith [show 0 < ((2:ℝ)^p)⁻¹ by positivity]
  rw [suffixFullDistance,suffixFullDistance,Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) (by measurability)]
  change ((d.suffixData c).cellPair.prod (d.suffixData b).cellPair)
    {z | |dist z.1.1 z.1.2-dist z.2.1 z.2.2| ≤ 100/(2:ℝ)^p} = _
  rw [measure_congr (ae_eq_univ.mpr hgood),← univ_prod_univ,Measure.prod_prod]
  simp only [Measure.map_apply (continuous_fst.dist continuous_snd).measurable MeasurableSet.univ,preimage_univ]
end PositiveDistanceData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.DescriptorGoodTransfer
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem uniform_descriptor_good_transfer {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (Q : DyadicSquare), Q.side = 1 →
      ∀ (ρ : Measure Plane) (m : ℝ → ℝ) (lam : ℝ) (i : ℕ)
        (b : PolicyDescriptor), ValidDescriptor N b →
      ∀ P : CellPath, P.length = descriptorAnchor b → ∀ ω ω' : UnitCircle,
      dist ω ω' ≤ sourceAngularRadius N sig (descriptorLength b) →
      ω ∈ descriptorGoodSet Q ρ m N lam sig J i P b →
      ω' ∈ descriptorGoodSet Q ρ m N lam sig J (i+1) P b := by
  obtain ⟨N₁,h₁⟩ := uniform_parallel_width_transfer hsig hJ (C₀ := 1) zero_le_one
  obtain ⟨N₂,h₂⟩ := uniform_projection_width_transfer hsig hJ (C₀ := 1) zero_le_one
  refine ⟨max N₁ N₂,?_⟩
  intro N hN Q hQ ρ m lam i b hb P hP ω ω' hd hg
  obtain ⟨hN₁, hN₂⟩ := max_le_iff.mp hN
  change dist (ω:Plane) (ω':Plane) ≤ _ at hd
  cases b with
  | parallel g p =>
    dsimp only [descriptorGoodSet,parallelGoodSet,Set.mem_ofPred_eq] at hg ⊢
    change (_ : ℝ) ≤ _ at hg ⊢
    apply le_trans (Nat.cast_le.mpr (h₁ N hN₁
      Q ρ g p hb.1 P i ω ω' (by simpa only [descriptorLength,one_mul] using hd))) hg
  | projection p u =>
    dsimp only [descriptorGoodSet,projectionGoodSet,Set.mem_ofPred_eq] at hg ⊢
    change (_ : ℝ) ≤ _ at hg ⊢
    apply le_trans (Nat.cast_le.mpr (h₂ N hN₂
      Q hQ ρ p u hb.1 P hP i ω ω' (by simpa only [descriptorLength,one_mul] using hd))) hg
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SuffixGoodTransport
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem uniform_suffix_good_transport {sig : ℝ} (hsig : 0 < sig)
    {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ d : PositiveDistanceData, d.sig = sig → d.J = J →
      N₀ ≤ d.N → d.Q.side = 1 → d.StronglySeparated → 0 < d.q →
      ∀ p : ℕ, d.a ≤ p → p ≤ d.t → d.t ≤ d.N →
      ∀ P C : CellPath, P.length = p → C.length = p →
      P.take d.a = d.X → C.take d.a = d.Y →
      ∀ x ∈ (d.Q.descendant P).carrier, ∀ y ∈ (d.Q.descendant C).carrier,
      (x,y) ∈ d.good → ∀ x' ∈ (d.Q.descendant P).carrier,
      ∀ y' ∈ (d.Q.descendant C).carrier,
      (x',y') ∈ ({d with t := p, i := d.i+1} : PositiveDistanceData).good := by
  obtain ⟨N₀,hN₀⟩ := uniform_descriptor_good_transfer hsig hJ
  refine ⟨N₀,?_⟩
  intro d hsig' hJ' hN hQ hs hq p hap hpt htN P C hP hC hPX hCY x hx y hy hg x' hx' y' hy'
  have hside : 0 < d.Q.side := by rw [hQ]; norm_num
  have hmove := d.fine_directions hQ hs hP hC hPX hCY hx hy hx' hy'
  intro b hb
  have hb' := policyDescriptorList_mono (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) le_rfl hpt hb
  have hbg := hg b hb'
  have hanchor : descriptorAnchor b ≤ p :=
    policyDescriptor_anchor_le_end _ hq hb
  have hl := policyDescriptor_twice_length (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) hq hb
  dsimp only at hl
  have hrad : dist (sourceRadialUnit y x) (sourceRadialUnit y' x') ≤
      sourceAngularRadius d.N sig (descriptorLength b) :=
    hmove.trans (dyadic_ratio_le_radius hsig.le (by omega))
  have hvalid := policyDescriptor_valid (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) hq
    (hpt.trans htN) hb
  have htransfer (A : CellPath) (hA : A.length = descriptorAnchor b)
      (hAω : sourceRadialUnit y x ∈ descriptorGoodSet d.Q d.ρ d.mass d.N d.lam d.sig d.J d.i A b) :
      sourceRadialUnit y' x' ∈ descriptorGoodSet d.Q d.ρ d.mass d.N d.lam d.sig d.J (d.i+1) A b := by
    rw [hsig',hJ'] at hAω ⊢
    exact hN₀ d.N hN d.Q hQ d.ρ d.mass d.lam d.i b hvalid A hA _ _ hrad hAω
  constructor
  · intro A hA hxA
    have hlen := (mem_dyadicPaths _ _).mp hA
    apply htransfer A hlen
    apply hbg.1 A hA
    exact d.Q.same_ancestor hside hlen (by omega) hxA hx' hx
  · intro A hA hyA
    have hlen := (mem_dyadicPaths _ _).mp hA
    apply htransfer A hlen
    apply hbg.2 A hA
    exact d.Q.same_ancestor hside hlen (by omega) hyA hy' hy
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SuffixCoarseDomination
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
namespace PositiveDistanceData
theorem suffix_full_pair_le_coarse (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) {p : ℕ} (hap : d.a ≤ p)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a)
    (hgood : ∀ c ∈ d.suffixRetained p, ∀ x ∈ (d.Q.descendant c.1).carrier,
      ∀ y ∈ (d.Q.descendant c.2).carrier,
      (x,y) ∈ ({d with t := p,i := d.i+1} : PositiveDistanceData).good) :
    (∑ c ∈ d.suffixRetained p, (d.suffixData c).cellPair) ≤
      ({d with t := p,i := d.i+1} : PositiveDistanceData).pair := by
  classical
  let e : PositiveDistanceData := {d with t := p,i := d.i+1}
  have hle : (∑ c ∈ d.suffixRetained p, (d.suffixData c).cellPair) ≤ d.cellPair := by
    rw [d.cellPair_split_suffix hQ hap hX hY]
    intro s
    simp only [Measure.finsetSum_apply]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have he : (∑ c ∈ d.suffixRetained p, (d.suffixData c).cellPair).restrict e.good =
      ∑ c ∈ d.suffixRetained p, (d.suffixData c).cellPair := by
    rw [finite_measure_restrict_sum]
    apply Finset.sum_congr rfl
    intro c hc
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [(d.suffixData c).ae_cellPair_mem] with z hz
    exact hgood c hc z.1 hz.1 z.2 hz.2
  rw [← he]
  exact Measure.restrict_mono_measure hle e.good
theorem suffix_full_distance_le_coarse (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (hQ : 0 < d.Q.side) {p : ℕ} (hap : d.a ≤ p)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a)
    (hgood : ∀ c ∈ d.suffixRetained p, ∀ x ∈ (d.Q.descendant c.1).carrier,
      ∀ y ∈ (d.Q.descendant c.2).carrier,
      (x,y) ∈ ({d with t := p,i := d.i+1} : PositiveDistanceData).good) :
    (∑ c ∈ d.suffixRetained p, d.suffixFullDistance c) ≤
      ({d with t := p,i := d.i+1} : PositiveDistanceData).distance := by
  have hh := Measure.map_mono (d.suffix_full_pair_le_coarse hQ hap hX hY hgood)
    (continuous_fst.dist continuous_snd).measurable
  rw [Measure.map_finset_sum (by fun_prop)] at hh
  exact hh
end PositiveDistanceData
theorem uniform_suffix_coarse_domination {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ (d : PositiveDistanceData) [IsFiniteMeasure d.ρ],
      d.sig = sig → d.J = J → N₀ ≤ d.N → d.Q.side = 1 → d.StronglySeparated →
      0 < d.q → d.X.length = d.a → d.Y.length = d.a →
      ∀ p : ℕ, d.a ≤ p → p ≤ d.t → d.t ≤ d.N →
      (∑ c ∈ d.suffixRetained p, d.suffixFullDistance c) ≤
        ({d with t := p,i := d.i+1} : PositiveDistanceData).distance := by
  obtain ⟨N₀,hN₀⟩ := uniform_suffix_good_transport hsig hJ
  refine ⟨N₀,?_⟩
  intro d _ hsig' hJ' hN hQ hs hq hX hY p hap hpt htN
  apply d.suffix_full_distance_le_coarse (by rw [hQ]; norm_num) hap hX hY
  intro c hc x' hx' y' hy'
  obtain ⟨hP,hC,hPX,hCY,x,hx,y,hy,hg⟩ := d.suffix_retained_spec hc
  exact hN₀ d hsig' hJ' hN hQ hs hq p hap hpt htN c.1 c.2 hP hC hPX hCY x hx y hy hg x' hx' y' hy'
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SuffixBinAssembly
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem uniform_suffix_bin_assembly {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ d : PositiveDistanceData, d.sig = sig → d.J = J →
      N₀ ≤ d.N → d.Q.side = 1 → d.StronglySeparated → 0 < d.q →
      d.X.length = d.a → d.Y.length = d.a →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
      d.a+100*d.q < d.t → d.t ≤ d.N → d.i ≤ J →
      let p := policyDepth (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) d.N d.q d.a d.t
      d.a+d.t < 2*p →
      (binL2Norm d.distance d.width)^2 ≤
        (((bandOffsets 3).card : ℝ≥0∞)*ENNReal.ofReal (((2:ℝ)^d.N)^
          (-(d.mass d.t-d.mass p)+height (fun n : ℕ => d.mass n-(n:ℝ)/(d.N:ℝ)) p d.t+
            2000*(d.lam+sig)+12*d.lam))) *
          ({d with t := p,i := d.i+1} : PositiveDistanceData).normalization⁻¹ *
          ({d with t := p,i := d.i+1} : PositiveDistanceData).coincidence := by
  obtain ⟨N₁,h₁⟩ := uniform_actual_suffix_local_bins hsig hJ
  obtain ⟨N₂,h₂⟩ := uniform_suffix_coarse_domination hsig hJ
  refine ⟨max N₁ N₂,?_⟩
  intro d hsig' hJ' hN hQ hs hq hX hY B δ hprof hw htN hi p hsuffix
  have := hprof.probability
  have hside : 0 < d.Q.side := by rw [hQ]; norm_num
  have hp := policyDepth_interior (fun n => d.mass n-(n:ℝ)/(d.N:ℝ)) hq
    (policyBlocks_nonempty hq htN hw)
  have hap : d.a ≤ p := by dsimp [p]; omega
  have hpt : p ≤ d.t := by dsimp [p]; omega
  let e : PositiveDistanceData := {d with t := p,i := d.i+1}
  let E : Set (ℝ × ℝ) := {z | |z.1-z.2| ≤ 100/(2:ℝ)^p}
  let F : ℝ≥0∞ := ((bandOffsets 3).card : ℝ≥0∞)*ENNReal.ofReal (((2:ℝ)^d.N)^
    (-(d.mass d.t-d.mass p)+height (fun n : ℕ => d.mass n-(n:ℝ)/(d.N:ℝ)) p d.t+
      2000*(d.lam+sig)+12*d.lam))
  have hnorm := h₁ d hsig' hJ' ((le_max_left _ _).trans hN) hQ hs hq B δ hprof hw htN hi hsuffix
  have hdom := h₂ d hsig' hJ' ((le_max_right _ _).trans hN) hQ hs hq hX hY p hap hpt htN
  have hbin := finite_bin_collision_comparison (d.suffixRetained p)
    (fun c => (d.suffixData c).distance) d.suffixFullDistance d.width E F hnorm
    (fun c hc b hb hcommon => d.shared_bin_full_coarse_collision hQ hpt hc hb hcommon)
  rw [← d.distance_split_retained hside hap hX hY] at hbin
  have he : (e.distance.prod e.distance) E = e.normalization⁻¹*e.coincidence := by
    have hwidth : 100/(2:ℝ)^p = 100*e.width := by
      simp only [e,PositiveDistanceData.width,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_natCast,div_eq_mul_inv]
    change (e.distance.prod e.distance) {z | |z.1-z.2| ≤ 100/(2:ℝ)^p} = _
    rw [hwidth,e.distance_collision,e.unnormalized_coincidence]
  calc
    _ ≤ F*((∑ c ∈ d.suffixRetained p, d.suffixFullDistance c).prod
        (∑ c ∈ d.suffixRetained p, d.suffixFullDistance c)) E := hbin
    _ ≤ F*(e.distance.prod e.distance) E := mul_le_mul' le_rfl (Measure.prod_mono hdom hdom E)
    _ = _ := by rw [he]; dsimp only [F,e]; ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SuffixNormalization
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
namespace PositiveDistanceData
theorem coincidence_le_bin_sq (d : PositiveDistanceData) [IsFiniteMeasure d.ρ] :
    d.coincidence ≤ d.normalization * (((bandOffsets 100).card : ℝ≥0∞)*
      (binL2Norm d.distance d.width)^2) := by
  have hh := real_bin_shifted_band_bound d.distance d.distance d.width_pos 100 0
  simp only [sub_zero,← pow_two] at hh
  rw [d.distance_collision] at hh
  exact mul_le_mul' le_rfl hh
theorem suffix_normalization_ratio (d : PositiveDistanceData) (p : ℕ) :
    d.normalization * ({d with t := p,i := d.i+1} : PositiveDistanceData).normalization⁻¹ =
      ENNReal.ofReal ((2:ℝ)^((d.t:ℝ)-p)) := by
  rw [normalization_inv]
  change ENNReal.ofReal ((2:ℝ)^((d.t:ℝ)-d.a)/d.levelMass^4) *
    ENNReal.ofReal (d.levelMass^4*(2:ℝ)^(-((p:ℝ)-d.a))) = _
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hm : d.levelMass^4 ≠ 0 := pow_ne_zero _ d.levelMass_pos.ne'
  calc
    _ = (2:ℝ)^((d.t:ℝ)-d.a)*(2:ℝ)^(-((p:ℝ)-d.a)) := by field_simp [d.levelMass_pos.ne']
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring
theorem suffix_normalized_from_bins (d : PositiveDistanceData) [IsFiniteMeasure d.ρ]
    (p : ℕ) (F : ℝ≥0∞)
    (hbin : (binL2Norm d.distance d.width)^2 ≤
      F*({d with t := p,i := d.i+1} : PositiveDistanceData).normalization⁻¹ *
        ({d with t := p,i := d.i+1} : PositiveDistanceData).coincidence) :
    d.coincidence ≤ ((bandOffsets 100).card : ℝ≥0∞)*F*
      ENNReal.ofReal ((2:ℝ)^((d.t:ℝ)-p))*
        ({d with t := p,i := d.i+1} : PositiveDistanceData).coincidence := by
  have hh := d.coincidence_le_bin_sq.trans
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl hbin))
  apply hh.trans_eq
  calc
    _ = ((bandOffsets 100).card : ℝ≥0∞)*F*
        (d.normalization*({d with t := p,i := d.i+1} : PositiveDistanceData).normalization⁻¹)*
        ({d with t := p,i := d.i+1} : PositiveDistanceData).coincidence := by ring
    _ = _ := by rw [d.suffix_normalization_ratio]
end PositiveDistanceData
theorem suffix_profile_power_identity (m : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (p t : ℕ) (loss : ℝ) :
    ((2:ℝ)^N)^(-(m t-m p)+height (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p t+loss)*
      (2:ℝ)^((t:ℝ)-p) =
      ((2:ℝ)^N)^((m p-(p:ℝ)/(N:ℝ))-intervalMin (fun n : ℕ => m n-(n:ℝ)/(N:ℝ)) p t+loss) := by
  have hnr : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hscale : (2:ℝ)^((t:ℝ)-p) = ((2:ℝ)^N)^(((t:ℝ)-p)/(N:ℝ)) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    field_simp
  rw [hscale,← Real.rpow_add (by positivity : 0 < (2:ℝ)^N)]
  congr 1
  unfold height
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ActualSuffixReduction
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem uniform_suffix_reduction_explicit {sig : ℝ} (hsig : 0 < sig) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ d : PositiveDistanceData, d.sig = sig → d.J = J →
      N₀ ≤ d.N → d.Q.side = 1 → d.StronglySeparated → 0 < d.q →
      d.X.length = d.a → d.Y.length = d.a →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
      d.a+100*d.q < d.t → d.t ≤ d.N → d.i ≤ J →
      let A := fun n : ℕ => d.mass n-(n:ℝ)/(d.N:ℝ)
      let p := policyDepth A d.N d.q d.a d.t
      d.a+d.t < 2*p →
      d.coincidence ≤ 2255*ENNReal.ofReal (((2:ℝ)^d.N)^
        (A p-intervalMin A p d.t+2000*(d.lam+sig)+12*d.lam)) *
          ({d with t := p,i := d.i+1} : PositiveDistanceData).coincidence := by
  obtain ⟨N₀,hN₀⟩ := uniform_suffix_bin_assembly hsig hJ
  refine ⟨N₀,?_⟩
  intro d hsig' hJ' hN hQ hs hq hX hY B δ hprof hw htN hi A p hsuffix
  have := hprof.probability
  have hb := hN₀ d hsig' hJ' hN hQ hs hq hX hY B δ hprof hw htN hi hsuffix
  have hn := d.suffix_normalized_from_bins p _ hb
  have hpow : ((2:ℝ)^d.N)^(-(d.mass d.t-d.mass p)+height A p d.t+2000*(d.lam+sig)+12*d.lam)*
      (2:ℝ)^((d.t:ℝ)-p) =
      ((2:ℝ)^d.N)^(A p-intervalMin A p d.t+2000*(d.lam+sig)+12*d.lam) := by
    simpa only [A,add_assoc] using suffix_profile_power_identity d.mass
      (by omega : 0 < d.N) p d.t (2000*(d.lam+sig)+12*d.lam)
  have hc : ((bandOffsets 100).card : ℝ≥0∞)*((bandOffsets 3).card : ℝ≥0∞) = 2255 := by
    simp only [bandOffsets, show ⌈(100 : ℝ)⌉₊ = 100 from Nat.ceil_natCast 100, show ⌈(3 : ℝ)⌉₊ = 3 from Nat.ceil_natCast 3, Int.card_Icc]; rw [show ((100 : ℕ) : ℤ) + 2 + 1 - (-((100 : ℕ) : ℤ) - 2) = (205 : ℕ) by norm_num, show ((3 : ℕ) : ℤ) + 2 + 1 - (-((3 : ℕ) : ℤ) - 2) = (11 : ℕ) by norm_num, Int.toNat_natCast, Int.toNat_natCast]; norm_num
  apply hn.trans_eq
  congr 1
  calc
    _ = (((bandOffsets 100).card : ℝ≥0∞)*((bandOffsets 3).card : ℝ≥0∞))*
        (ENNReal.ofReal (((2:ℝ)^d.N)^(-(d.mass d.t-d.mass p)+height A p d.t+2000*(d.lam+sig)+12*d.lam))*
          ENNReal.ofReal ((2:ℝ)^((d.t:ℝ)-p))) := by ring
    _ = 2255*ENNReal.ofReal
        (((2:ℝ)^d.N)^(-(d.mass d.t-d.mass p)+height A p d.t+2000*(d.lam+sig)+12*d.lam)*
          (2:ℝ)^((d.t:ℝ)-p)) := by
      rw [hc,← ENNReal.ofReal_mul (by positivity)]
    _ = _ := by rw [hpow]
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SuffixPowerLoss
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem uniform_suffix_coefficient_absorption {sig eps : ℝ}
    (hsig : 0 ≤ sig) (heps : 0 < eps) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a lam : ℝ, 0 ≤ lam →
      2255*((2:ℝ)^N)^(a+2000*(lam+sig)+12*lam) ≤
        ((2:ℝ)^N)^(a+4000*(lam+sig)+eps) := by
  obtain ⟨N₀,hN₀⟩ := fixed_constant_absorbed heps 2255
  refine ⟨N₀,?_⟩
  intro N hN a lam hlam
  calc
    _ ≤ ((2:ℝ)^N)^eps*((2:ℝ)^N)^(a+2000*(lam+sig)+12*lam) :=
      mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
    _ = ((2:ℝ)^N)^(eps+(a+2000*(lam+sig)+12*lam)) := by
      rw [← Real.rpow_add (by positivity : 0 < (2:ℝ)^N)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
theorem uniform_actual_suffix_reduction {sig eps : ℝ} (hsig : 0 < sig)
    (heps : 0 < eps) {J : ℕ} (hJ : 0 < J) :
    ∃ N₀ : ℕ, ∀ d : PositiveDistanceData, d.sig = sig → d.J = J →
      N₀ ≤ d.N → d.Q.side = 1 → d.StronglySeparated → 0 < d.q → 0 ≤ d.lam →
      d.X.length = d.a → d.Y.length = d.a →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
      d.a+100*d.q < d.t → d.t ≤ d.N → d.i ≤ J →
      let A := fun n : ℕ => d.mass n-(n:ℝ)/(d.N:ℝ)
      let p := policyDepth A d.N d.q d.a d.t
      d.a+d.t < 2*p →
      d.coincidence ≤ ENNReal.ofReal (((2:ℝ)^d.N)^
        (A p-intervalMin A p d.t+4000*(d.lam+sig)+eps)) *
          ({d with t := p,i := d.i+1} : PositiveDistanceData).coincidence := by
  obtain ⟨N₁,h₁⟩ := uniform_suffix_reduction_explicit hsig hJ
  obtain ⟨N₂,h₂⟩ := uniform_suffix_coefficient_absorption hsig.le heps
  refine ⟨max N₁ N₂,?_⟩
  intro d hsig' hJ' hN hQ hs hq hlam hX hY B δ hprof hw htN hi A p hsuffix
  apply (h₁ d hsig' hJ' ((le_max_left _ _).trans hN) hQ hs hq hX hY B δ hprof hw htN hi hsuffix).trans
  apply mul_le_mul' _ le_rfl
  have hh := ENNReal.ofReal_le_ofReal (h₂ d.N ((le_max_right _ _).trans hN)
    (A p-intervalMin A p d.t) d.lam hlam)
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2255),ENNReal.ofReal_ofNat] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.SourceSuffixReduction
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal
theorem source_positive_distance_suffix {lam sig kap eps : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (heps : 0 < eps) :
    ∃ N₀ : ℕ, ∀ d : PositiveDistanceData,
      d.lam = lam → d.sig = sig → d.q = sourcePolicyBlock d.N kap →
      d.J = sourceSmoothingLevels sig kap → N₀ ≤ d.N → d.Q.side = 1 →
      d.StronglySeparated → d.X.length = d.a → d.Y.length = d.a →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
      d.a+100*d.q < d.t → d.t ≤ d.N → d.i+1 ≤ d.J →
      let A := fun n : ℕ => d.mass n-(n:ℝ)/(d.N:ℝ)
      let p := policyDepth A d.N d.q d.a d.t
      d.a+d.t < 2*p →
      d.coincidence ≤ ENNReal.ofReal (((2:ℝ)^d.N)^
        (A p-intervalMin A p d.t+4000*(lam+sig)+eps)) *
          ({d with t := p,i := d.i+1} : PositiveDistanceData).coincidence := by
  obtain ⟨N₀,hN₀⟩ := uniform_actual_suffix_reduction hsig heps
    (sourceSmoothingLevels_pos hsig hkap)
  refine ⟨N₀,?_⟩
  intro d hlam' hsig' hq' hJ' hN hQ hs hX hY B δ hprof hw htN hi A p hsuffix
  have hq : 0 < d.q := by
    rw [hq']
    exact sourcePolicyBlock_pos (by omega : 0 < d.N) hkap
  have hh := hN₀ d hsig' hJ' hN hQ hs hq (hlam' ▸ hlam) hX hY B δ hprof hw htN
    (by omega : d.i ≤ sourceSmoothingLevels sig kap) hsuffix
  simpa only [hlam'] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.BranchAnalyticSuccessors
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
namespace AngularStateData
public def branchState (d : AngularStateData) : BranchState := .H d.a₀ d.t₀ d.a d.v d.i
end AngularStateData
namespace PositiveDistanceData
public def branchState (d : PositiveDistanceData) : BranchState := .D d.a d.t d.i
public noncomputable def branchProfile (d : PositiveDistanceData) (n : ℕ) : ℝ := d.mass n-(n:ℝ)/d.N
public def angularSuccessor (d : PositiveDistanceData) (p v : ℕ) (row : CellPath × CellPath) : AngularStateData :=
  ⟨d.Q,d.ρ,d.mass,d.N,d.q,d.a,d.t,p,v,d.J,d.i,d.lam,d.sig,row.1,row.2⟩
theorem low_branch_transition (d : PositiveDistanceData) (hw : d.a+100*d.q < d.t)
    {v : ℕ} (hv : v ∈ d.prefixLowDepths) :
    BranchStep d.branchProfile d.N d.q d.sig d.branchState .low
      (({d with t := v,i := d.i+1} : PositiveDistanceData).branchState) := by
  obtain ⟨hm,hg⟩ := Finset.mem_filter.mp hv
  exact BranchStep.low hw hm (by linarith)
theorem high_branch_transition (d : PositiveDistanceData) (hw : d.a+100*d.q < d.t)
    (hs : 2*policyDepth d.branchProfile d.N d.q d.a d.t ≤ d.a+d.t)
    {v : ℕ} (hv : v ∈ Finset.Ioc d.a d.t) (hg : (d.t:ℝ)-d.sig*d.N < (v:ℝ))
    (row : CellPath × CellPath) :
    BranchStep d.branchProfile d.N d.q d.sig d.branchState .high
      ((d.angularSuccessor (policyDepth d.branchProfile d.N d.q d.a d.t) v row).branchState) :=
  BranchStep.high hw hs hv (by change (d.t:ℝ)-v < d.sig*d.N; linarith)
end PositiveDistanceData
namespace AngularStateData
end AngularStateData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualSuccessorUpperBounds
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem finiteEnergyMaximum_le {ι : Type*} (S : Finset ι) (E : ι → ℝ≥0∞)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ S, (E i).toReal ≤ B) :
    finiteEnergyMaximum S E ≤ B := by
  change ((S.sup (fun i => (E i).toNNReal) : ℝ≥0) : ℝ) ≤ B
  lift B to ℝ≥0 using hB
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i hi
  exact NNReal.coe_le_coe.mp (h i hi)
namespace PositiveDistanceData
theorem prefixLowMaximum_le (d : PositiveDistanceData) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v ∈ d.prefixLowDepths,
      ({d with t := v,i := d.i+1} : PositiveDistanceData).coincidence.toReal ≤ B) :
    d.prefixLowMaximum ≤ B := finiteEnergyMaximum_le _ _ hB h
theorem prefixSuccessorSupremum_le (d : PositiveDistanceData) (K p : ℕ) (Ψ : ℝ → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v ∈ Finset.Ioc d.a d.t, (d.t:ℝ)-d.sig*d.N < (v:ℝ) →
      ∀ row ∈ sourceProductVertices d.Q d.Q d.ρ d.ρ d.X d.Y (p-d.a),
      ∀ k : Fin 2 → PolicyDescriptor → ℕ,
        (∀ l, ∑ e ∈ d.prefixRemainingList p, k l e ≤ K) →
      ∀ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) →
        (∀ l x, ‖h l x‖ ≤ 1) →
        ((d.angularSuccessor p v row).energy k h Ψ).toReal ≤ B) :
    d.prefixSuccessorSupremum K p Ψ ≤ B := by
  apply csSup_le (show (d.prefixSuccessorEnergies K p Ψ).Nonempty from ⟨0,Or.inl rfl⟩)
  intro E hE
  rcases hE with rfl | ⟨v,hv,hg,row,hr,k,hk,h',hh,hhb,rfl⟩
  · exact hB
  · exact h v hv hg row hr k hk h' hh hhb
theorem separatedMaximum_le_ofReal (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (C : Finset (CellPath × CellPath)) (b : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ row ∈ C, ∀ col ∈ C, angularSeparated d.Q e.Q b row col →
      (d.atCells row.1 col.1).coincidence.toReal ≤ B ∧
      (e.atCells row.2 col.2).coincidence.toReal ≤ B) :
    d.separatedMaximum e C b ≤ ENNReal.ofReal B := by
  classical
  apply Finset.sup_le
  intro z hz
  obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hz
  obtain ⟨hr,hc⟩ := Finset.mem_product.mp hm
  have hh := h z.1 hr z.2 hc hs
  apply max_le
  · exact (ENNReal.toReal_le_toReal (coincidence_ne_top _) ENNReal.ofReal_ne_top).mp
      (by simpa only [ENNReal.toReal_ofReal hB] using hh.1)
  · exact (ENNReal.toReal_le_toReal (coincidence_ne_top _) ENNReal.ofReal_ne_top).mp
      (by simpa only [ENNReal.toReal_ofReal hB] using hh.2)
theorem separatedMaximum_toReal_le (d e : PositiveDistanceData)
    [IsFiniteMeasure d.ρ] [IsFiniteMeasure e.ρ]
    (C : Finset (CellPath × CellPath)) (b : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ row ∈ C, ∀ col ∈ C, angularSeparated d.Q e.Q b row col →
      (d.atCells row.1 col.1).coincidence.toReal ≤ B ∧
      (e.atCells row.2 col.2).coincidence.toReal ≤ B) :
    (d.separatedMaximum e C b).toReal ≤ B := by
  simpa only [ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top (d.separatedMaximum_le_ofReal e C b hB h)
end PositiveDistanceData
namespace AngularStateData
theorem childMaximum_le (d : AngularStateData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ)
    (p : ℕ) (Ψ : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ row ∈ d.children p, ((d.successor p row).energy k h Ψ).toReal ≤ B) :
    d.childMaximum k h p Ψ ≤ B := finiteEnergyMaximum_le _ _ hB hb
theorem farDistanceMaximum_le (d : AngularStateData) [IsFiniteMeasure d.ρ]
    (b : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ row ∈ d.children b, ∀ col ∈ d.children b,
      angularSeparated d.Q d.Q b row col →
      ((d.distanceSuccessor b).atCells row.1 col.1).coincidence.toReal ≤ B ∧
      ((d.distanceSuccessor b).atCells row.2 col.2).coincidence.toReal ≤ B) :
    (d.farDistanceMaximum b).toReal ≤ B := by
  let : IsFiniteMeasure (d.distanceSuccessor b).ρ := inferInstanceAs (IsFiniteMeasure d.ρ)
  exact (d.distanceSuccessor b).separatedMaximum_toReal_le _ _ _ hB h
theorem farSum_le_card (d : AngularStateData) (p : ℕ) {B : ℝ}
    (h : ∀ b ∈ Finset.Icc (d.a+9) (p+5),
      ((2:ℝ)^d.N)^(-2*(d.profile b-d.profile d.a)+4000*(d.lam+d.sig)) *
        (d.farDistanceMaximum b).toReal ≤ B) :
    d.farSum p ≤ ((Finset.Icc (d.a+9) (p+5)).card:ℝ)*B := by
  exact (Finset.sum_le_sum h).trans_eq (by simp)
theorem farSum_le_depth_factor (d : AngularStateData) (p : ℕ) {B : ℝ}
    (hp : p+5 < d.v) (hv : d.v ≤ d.N) (hB : 0 ≤ B)
    (h : ∀ b ∈ Finset.Icc (d.a+9) (p+5),
      ((2:ℝ)^d.N)^(-2*(d.profile b-d.profile d.a)+4000*(d.lam+d.sig)) *
        (d.farDistanceMaximum b).toReal ≤ B) :
    d.farSum p ≤ (d.N:ℝ)*B := by
  apply (d.farSum_le_card p h).trans
  apply mul_le_mul_of_nonneg_right _ hB
  exact_mod_cast (show (Finset.Icc (d.a+9) (p+5)).card ≤ d.N by
    rw [Nat.card_Icc]; omega)
end AngularStateData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.BranchRecursionOrder
section
namespace OAI
namespace PlanarFalconer
theorem BranchStep.width_decreases {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ}
    (hN : 0 < N) (hq : 0 < q) (hsig : 0 < sig)
    {s u : BranchState} {label : BranchLabel} (h : BranchStep A N q sig s label u)
    (hs : s.Valid N sig) (hu : u.Valid N sig) :
    u.finish-u.start < s.finish-s.start := by
  have hn := h.nested hq hs
  have hsd := BranchState.valid_depths hs
  have hud := BranchState.valid_depths hu
  have hstrict : s.start < u.start ∨ u.finish < s.finish := by
    cases h with
    | suffix hw _ =>
      have hp := policyDepth_interior A hq (policyBlocks_nonempty hq hs.2 hw)
      exact Or.inr (by dsimp only [BranchState.finish]; omega)
    | low _ _ hg =>
      have hpos : 0 < sig*(N:ℝ) := mul_pos hsig (Nat.cast_pos.mpr hN)
      apply Or.inr
      apply (Nat.cast_lt (α := ℝ)).mp
      dsimp only [BranchState.finish]
      linarith
    | high hw _ _ _ =>
      have hp := policyDepth_interior A hq (policyBlocks_nonempty hq hs.2 hw)
      exact Or.inl (by dsimp only [BranchState.start]; omega)
    | near _ hp => exact Or.inl hp
    | far _ _ hm =>
      have hm := Finset.mem_Icc.mp hm
      exact Or.inl (by dsimp only [BranchState.start]; omega)
    | direct _ he => exact Or.inl he.anchor_gt
  omega
public def branchPredecessor (A : ℕ → ℝ) (N q : ℕ) (sig : ℝ) (u s : BranchState) : Prop :=
  s.Valid N sig ∧ u.Valid N sig ∧ ∃ label, BranchStep A N q sig s label u
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ReachedStateRecursion
section
namespace OAI
namespace PlanarFalconer
namespace PolicyBranch
variable {A : ℕ → ℝ} {N q n : ℕ} {sig : ℝ}
public def extend (b : PolicyBranch A N q sig n) {u : BranchState} {l : BranchLabel}
    (hu : u.Valid N sig) (hstep : BranchStep A N q sig (b.state n) l u) :
    PolicyBranch A N q sig (n+1) where
  state j := if j ≤ n then b.state j else u
  label j := if j < n then b.label j else l
  valid j hj := by
    split_ifs with h
    · exact b.valid j h
    · exact hu
  step j hj := by
    by_cases h : j < n
    · simpa only [if_pos h, if_pos (show j ≤ n by omega),
        if_pos (show j+1 ≤ n by omega)] using b.step j h
    · have he : j = n := by omega
      subst j
      simpa using hstep
@[simp] theorem extend_state_le (b : PolicyBranch A N q sig n)
    {u : BranchState} {l : BranchLabel} (hu : u.Valid N sig)
    (hstep : BranchStep A N q sig (b.state n) l u) {j : ℕ} (hj : j ≤ n) :
    (b.extend hu hstep).state j = b.state j := if_pos hj
@[simp] theorem extend_label_lt (b : PolicyBranch A N q sig n)
    {u : BranchState} {l : BranchLabel} (hu : u.Valid N sig)
    (hstep : BranchStep A N q sig (b.state n) l u) {j : ℕ} (hj : j < n) :
    (b.extend hu hstep).label j = b.label j := if_pos hj
@[simp] theorem extend_last_state (b : PolicyBranch A N q sig n)
    {u : BranchState} {l : BranchLabel} (hu : u.Valid N sig)
    (hstep : BranchStep A N q sig (b.state n) l u) :
    (b.extend hu hstep).state (n+1) = u := if_neg (by omega)
@[simp] theorem extend_last_label (b : PolicyBranch A N q sig n)
    {u : BranchState} {l : BranchLabel} (hu : u.Valid N sig)
    (hstep : BranchStep A N q sig (b.state n) l u) :
    (b.extend hu hstep).label n = l := if_neg (Nat.lt_irrefl n)
end PolicyBranch
public def SourceReached (A : ℕ → ℝ) (N : ℕ) (sig kap : ℝ)
    (root s : BranchState) : Prop :=
  ∃ n, ∃ b : PolicyBranch A N (sourcePolicyBlock N kap) sig n,
    b.state 0 = root ∧ b.state n = s
theorem SourceReached.valid {A : ℕ → ℝ} {N : ℕ} {sig kap : ℝ}
    {root s : BranchState} (h : SourceReached A N sig kap root s) : s.Valid N sig := by
  obtain ⟨n,b,_,hs⟩ := h
  rw [← hs]
  exact b.valid n le_rfl
theorem SourceReached.root {A : ℕ → ℝ} {N : ℕ} {sig kap : ℝ}
    {s : BranchState} (hs : s.Valid N sig) : SourceReached A N sig kap s s := by
  exact ⟨0,⟨fun _ => s,fun _ => .low,fun _ _ => hs,by omega⟩,rfl,rfl⟩
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.RecursiveCellInvariants
section
namespace OAI
namespace PlanarFalconer
open MeasureTheory
namespace PositiveDistanceData
public def RecursiveCells (d : PositiveDistanceData) : Prop :=
  d.X.length = d.a ∧ d.Y.length = d.a ∧
  100*(2:ℝ)^(-(d.a:ℝ)) ≤ dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ∧
  dist (d.Q.descendant d.X).center (d.Q.descendant d.Y).center ≤ 2000*(2:ℝ)^(-(d.a:ℝ))
theorem RecursiveCells.stronglySeparated {d : PositiveDistanceData}
    (h : d.RecursiveCells) (hQ : d.Q.side = 1) : d.StronglySeparated :=
  d.stronglySeparated_of_unit hQ h.1 h.2.1 h.2.2.1 h.2.2.2
theorem RecursiveCells.update {d : PositiveDistanceData} (h : d.RecursiveCells) (t i : ℕ) :
    ({d with t := t,i := i} : PositiveDistanceData).RecursiveCells := h
theorem angularSuccessor_lengths (d : PositiveDistanceData) {p : ℕ} (hap : d.a ≤ p)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a) (v : ℕ)
    {row : CellPath × CellPath}
    (hr : row ∈ sourceProductVertices d.Q d.Q d.ρ d.ρ d.X d.Y (p-d.a)) :
    (d.angularSuccessor p v row).X.length = p ∧
      (d.angularSuccessor p v row).Y.length = p := by
  change row.1.length = p ∧ row.2.length = p
  have hm := sourceProductVertices_subset d.Q d.Q d.ρ d.ρ d.X d.Y d.a (p-d.a) hX hY hr
  have hm := Finset.mem_product.mp hm
  exact ⟨by simpa only [Nat.add_sub_of_le hap] using (mem_dyadicPaths _ _).mp hm.1,
    by simpa only [Nat.add_sub_of_le hap] using (mem_dyadicPaths _ _).mp hm.2⟩
end PositiveDistanceData
namespace AngularStateData
theorem successor_budget (d : AngularStateData) {p K : ℕ} (hap : d.a ≤ p)
    (row : CellPath × CellPath) (k : Fin 2 → PolicyDescriptor → ℕ)
    (hk : ∀ l, ∑ e ∈ d.retainedList d.a, k l e ≤ K) :
    ∀ l, ∑ e ∈ (d.successor p row).retainedList p, k l e ≤ K :=
  fun l => d.child_budget hap (k l) (hk l)
theorem far_recursive_cells (d : AngularStateData) {b : ℕ} (hab : d.a ≤ b)
    (hX : d.X.length = d.a) (hY : d.Y.length = d.a)
    {row col : CellPath × CellPath} (hr : row ∈ d.children b) (hc : col ∈ d.children b)
    (hs : angularSeparated d.Q d.Q b row col) :
    ((d.distanceSuccessor b).atCells row.1 col.1).RecursiveCells ∧
      ((d.distanceSuccessor b).atCells row.2 col.2).RecursiveCells := by
  have hr' := d.children_lengths hab hX hY hr
  have hc' := d.children_lengths hab hX hY hc
  exact ⟨⟨hr'.1,hc'.1,hs.1⟩,⟨hr'.2,hc'.2,hs.2⟩⟩
end AngularStateData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.ActualAngularRecursionBound
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem AngularStateData.mul_childMaximum_le (d : AngularStateData)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ)
    (p : ℕ) (Ψ : ℝ → ℝ) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hb : ∀ row ∈ d.children p, c*((d.successor p row).energy k h Ψ).toReal ≤ M) :
    c*d.childMaximum k h p Ψ ≤ M := by
  have hh := d.childMaximum_le k h p Ψ (div_nonneg hM hc.le)
    (fun row hr => (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hb row hr))
  exact (mul_le_mul_of_nonneg_left hh hc.le).trans_eq (by field_simp)
theorem AngularStateData.mul_farDistanceMaximum_le (d : AngularStateData)
    [IsFiniteMeasure d.ρ] (b : ℕ) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hb : ∀ row ∈ d.children b, ∀ col ∈ d.children b,
      angularSeparated d.Q d.Q b row col →
      c*((d.distanceSuccessor b).atCells row.1 col.1).coincidence.toReal ≤ M ∧
      c*((d.distanceSuccessor b).atCells row.2 col.2).coincidence.toReal ≤ M) :
    c*(d.farDistanceMaximum b).toReal ≤ M := by
  have hh := d.farDistanceMaximum_le b (div_nonneg hM hc.le) (by
    intro row hr col hcol hs
    have hh := hb row hr col hcol hs
    exact ⟨(le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hh.1),
      (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hh.2)⟩)
  exact (mul_le_mul_of_nonneg_left hh hc.le).trans_eq (by field_simp)
theorem uniform_actual_angular_recursion_bound {lam sig kap eps : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap)
    (hgap : sig < kap/1000) (heps : 0 < eps) (T : ℝ) (K : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) :
    ∃ N₀ : ℕ, ∀ d : AngularStateData,
      d.lam = lam → d.sig = sig → d.q = sourcePolicyBlock d.N kap →
      d.J = sourceSmoothingLevels sig kap → N₀ ≤ d.N →
      d.Q.side = 1 → d.ρ d.Q.carrierᶜ = 0 →
      d.branchState.Valid d.N d.sig → d.a+100*d.q < d.v → d.i+1 ≤ d.J →
      d.X.length = d.a → d.Y.length = d.a →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
      ∀ k : Fin 2 → PolicyDescriptor → ℕ, (∀ l, ∑ e ∈ d.retainedList d.a, k l e ≤ K) →
      ∀ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ p l, BranchStep d.profile d.N d.q d.sig d.branchState l (.H d.a₀ d.t₀ p d.v d.i) →
        ∀ row ∈ d.children p,
        ((2:ℝ)^d.N)^(branchExponent d.profile lam sig eps d.branchState l (.H d.a₀ d.t₀ p d.v d.i)) *
          ((d.successor p row).energy k h Ψ).toReal ≤ M) →
      (∀ b, BranchStep d.profile d.N d.q d.sig d.branchState .far (.D b d.v (d.i+1)) →
        ∀ row ∈ d.children b, ∀ col ∈ d.children b, angularSeparated d.Q d.Q b row col →
        ((2:ℝ)^d.N)^(branchExponent d.profile lam sig eps d.branchState .far (.D b d.v (d.i+1))) *
          ((d.distanceSuccessor b).atCells row.1 col.1).coincidence.toReal ≤ M ∧
        ((2:ℝ)^d.N)^(branchExponent d.profile lam sig eps d.branchState .far (.D b d.v (d.i+1))) *
          ((d.distanceSuccessor b).atCells row.2 col.2).coincidence.toReal ≤ M) →
      d.energy k h Ψ ≠ ⊤ ∧
        (d.energy k h Ψ).toReal ≤ ((d.N:ℝ)+1)*M+((2:ℝ)^d.N)^(-T) := by
  obtain ⟨N₀,h₀⟩ := source_angular_reduction hlam hsig hkap hgap heps T K hΨ hpos hs
  refine ⟨N₀,?_⟩
  intro d hdlam hdsig hdq hdJ hN hQ hcarry hv hw hi hX hY B δ hprof k hk h hh hhb M hM hH hD
  change d.a₀ ≤ d.a ∧ d.a ≤ d.v ∧ d.v ≤ d.t₀ ∧ d.t₀ ≤ d.N ∧
    (d.t₀:ℝ) ≤ d.v+d.sig*d.N at hv
  have ht : (d.t₀:ℝ) ≤ d.v+sig*d.N := by simpa only [hdsig] using hv.2.2.2.2
  obtain ⟨hfinite,p,hap,hpv,_,_,hd | hn⟩ := h₀ d hdlam hdsig hdq hdJ hN hQ hcarry
    hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 ht hw hi hX hY B δ hprof k hk h hh hhb
  · obtain ⟨e,rfl,he,hbound⟩ := hd
    have hstep : BranchStep d.profile d.N d.q d.sig d.branchState .direct
        (.H d.a₀ d.t₀ (descriptorAnchor e) d.v d.i) := BranchStep.direct hw he
    have hm := d.mul_childMaximum_le k h (descriptorAnchor e) Ψ
      (by positivity : 0 < ((2:ℝ)^d.N)^(branchExponent d.profile lam sig eps d.branchState .direct
        (.H d.a₀ d.t₀ (descriptorAnchor e) d.v d.i))) hM (hH _ _ hstep)
    simp only [branchExponent,branchCost,BranchState.start,AngularStateData.branchState,
      reduceCtorEq,ite_false] at hm
    refine ⟨hfinite,hbound.trans ?_⟩
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d.N) hM]
  · obtain ⟨rfl,hp5,_,hbound⟩ := hn
    let p := d.v-2*sourceFarBuffer d.N ((d.retainedList d.a).sup descriptorLength) d.sig
    have hstep : BranchStep d.profile d.N d.q d.sig d.branchState .near
        (.H d.a₀ d.t₀ p d.v d.i) := BranchStep.near hw hap
    have hm := d.mul_childMaximum_le k h p Ψ
      (by positivity : 0 < ((2:ℝ)^d.N)^(branchExponent d.profile lam sig eps d.branchState .near
        (.H d.a₀ d.t₀ p d.v d.i))) hM (hH _ _ hstep)
    simp only [branchExponent,branchCost,BranchState.start,AngularStateData.branchState,
      reduceCtorEq,ite_false,add_zero] at hm
    have hnear : ((2:ℝ)^d.N)^(-2*(d.profile p-d.profile d.a)+12*lam+eps)*
        d.childMaximum k h p Ψ ≤ M := by
      apply le_trans _ hm
      apply mul_le_mul_of_nonneg_right _ (d.childMaximum_nonneg k h p Ψ)
      exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
    let := hprof.probability
    have hfar : d.farSum p ≤ (d.N:ℝ)*M := by
      apply d.farSum_le_depth_factor p hp5 (hv.2.2.1.trans hv.2.2.2.1) hM
      intro b hb
      have hb' : b ∈ Finset.Icc (d.a+9) (p+6) := Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hb).1, by have := (Finset.mem_Icc.mp hb).2; omega⟩
      have hstep : BranchStep d.profile d.N d.q d.sig d.branchState .far (.D b d.v (d.i+1)) :=
        BranchStep.far hw hap hb'
      have hm := d.mul_farDistanceMaximum_le b
        (by positivity : 0 < ((2:ℝ)^d.N)^(branchExponent d.profile lam sig eps d.branchState .far
          (.D b d.v (d.i+1)))) hM (hD b hstep)
      simp only [branchExponent,branchCost,BranchState.start,AngularStateData.branchState,
        reduceCtorEq,ite_false,add_zero] at hm
      apply le_trans _ hm
      apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
      apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
      simp only [hdlam,hdsig]
      linarith
    refine ⟨hfinite,hbound.trans ?_⟩
    change _ ≤ ((d.N:ℝ)+1)*M+_
    dsimp only [p] at hnear hfar
    nlinarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ActualDistanceRecursionBound
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem PositiveDistanceData.mul_prefixLowMaximum_le (d : PositiveDistanceData)
    {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hb : ∀ v ∈ d.prefixLowDepths,
      c*({d with t := v,i := d.i+1} : PositiveDistanceData).coincidence.toReal ≤ M) :
    c*d.prefixLowMaximum ≤ M := by
  have hh := d.prefixLowMaximum_le (div_nonneg hM hc.le)
    (fun v hv => (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hb v hv))
  exact (mul_le_mul_of_nonneg_left hh hc.le).trans_eq (by field_simp)
theorem uniform_actual_distance_recursion_bound {lam sig kap eps T : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap)
    (hgap : sig < kap/1000) (heps : 0 < eps) (hT : 0 < T)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ Kinv N₀ : ℕ, ∀ K ≥ Kinv, ∀ d : PositiveDistanceData,
      d.lam = lam → d.sig = sig → d.q = sourcePolicyBlock d.N kap →
      d.J = sourceSmoothingLevels sig kap → N₀ ≤ d.N →
      d.Q.side = 1 → d.ρ d.Q.carrierᶜ = 0 → d.RecursiveCells →
      d.branchState.Valid d.N d.sig → d.a+100*d.q < d.t → d.i+1 ≤ d.J →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
      ∀ M : ℝ, 0 ≤ M → ((2:ℝ)^d.N)^(12*lam+eps) ≤ M →
      (∀ t i l, BranchStep d.branchProfile d.N d.q d.sig d.branchState l (.D d.a t i) →
        ((2:ℝ)^d.N)^(branchExponent d.branchProfile lam sig eps d.branchState l (.D d.a t i)) *
          ({d with t := t,i := i} : PositiveDistanceData).coincidence.toReal ≤ M) →
      (∀ p v, ∀ row ∈ sourceProductVertices d.Q d.Q d.ρ d.ρ d.X d.Y (p-d.a),
        BranchStep d.branchProfile d.N d.q d.sig d.branchState .high (.H d.a d.t p v d.i) →
        ∀ k : Fin 2 → PolicyDescriptor → ℕ, (∀ l, ∑ e ∈ d.prefixRemainingList p, k l e ≤ K) →
        ∀ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
        ((2:ℝ)^d.N)^(branchExponent d.branchProfile lam sig eps d.branchState .high (.H d.a d.t p v d.i)) *
          ((d.angularSuccessor p v row).energy k h Ψ).toReal ≤ M) →
      d.coincidence ≠ ⊤ ∧ d.coincidence.toReal ≤ 3*M+((2:ℝ)^d.N)^(eps-T) := by
  obtain ⟨N₁,h₁⟩ := source_positive_distance_suffix hlam hsig hkap heps
  obtain ⟨Kinv,N₂,h₂⟩ := source_positive_distance_prefix hlam hsig hkap hgap heps hT hΨ hpos hs hone
  refine ⟨Kinv,max N₁ N₂,?_⟩
  intro K hK d hdlam hdsig hdq hdJ hN hQ hcarry hcells hv hw hi B δ hprof M hM hfloor hD hH
  let := hprof.probability
  have hfinite := d.coincidence_ne_top
  change d.a ≤ d.t ∧ d.t ≤ d.N at hv
  let p := policyDepth d.branchProfile d.N d.q d.a d.t
  have hRp : 0 < (2:ℝ)^d.N := by positivity
  by_cases hp : d.a+d.t < 2*p
  · have hbound := h₁ d hdlam hdsig hdq hdJ (by omega) hQ
      (hcells.stronglySeparated hQ) hcells.1 hcells.2.1 B δ hprof hw hv.2 hi hp
    have hstep : BranchStep d.branchProfile d.N d.q d.sig d.branchState .suffix (.D d.a p (d.i+1)) :=
      BranchStep.suffix hw hp
    have hm := hD p (d.i+1) .suffix hstep
    have hboundR := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ({d with t := p,i := d.i+1} : PositiveDistanceData).coincidence_ne_top) hbound
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hboundR
    simp only [branchExponent,branchCost,PositiveDistanceData.branchState,BranchState.start,BranchState.finish,
      sub_self,mul_zero,zero_add,reduceCtorEq,ite_false] at hm
    have hboundM : d.coincidence.toReal ≤ M := hboundR.trans hm
    refine ⟨hfinite,hboundM.trans ?_⟩
    linarith [Real.rpow_pos_of_pos hRp (eps-T)]
  · have hp' : 2*p ≤ d.a+d.t := by omega
    have hbound := h₂ d hdlam hdsig hdq hdJ (by omega) hQ hcarry hcells.1 hcells.2.1
      hcells.2.2.1 hcells.2.2.2 B δ hprof hw hv.2 hi hp'
    have hlow : ((2:ℝ)^d.N)^eps*d.prefixLowMaximum ≤ M := by
      apply d.mul_prefixLowMaximum_le (by positivity) hM
      intro v hv
      have hm := hD v (d.i+1) .low (d.low_branch_transition hw hv)
      simpa only [branchExponent,branchCost,PositiveDistanceData.branchState,BranchState.start,sub_self,mul_zero,
        neg_zero,zero_add,ite_true] using hm
    let E := -2*(d.branchProfile p-d.branchProfile d.a)+height d.branchProfile d.a p+4000*(lam+sig)
    have hhigh : ((2:ℝ)^d.N)^(E+eps)*d.prefixSuccessorSupremum Kinv p Ψ ≤ M := by
      have hsup := d.prefixSuccessorSupremum_le Kinv p Ψ
        (div_nonneg hM (by positivity : 0 ≤ ((2:ℝ)^d.N)^(E+eps))) (by
          intro v hv hg row hr k hk h hh hhb
          have hm := hH p v row hr (d.high_branch_transition hw hp' hv hg row) k
            (fun l => (hk l).trans hK) h hh hhb
          apply (le_div_iff₀ (by positivity : 0 < ((2:ℝ)^d.N)^(E+eps))).mpr
          simpa only [branchExponent,branchCost,PositiveDistanceData.branchState,BranchState.start,
            reduceCtorEq,ite_false,E,mul_comm] using hm)
      exact (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq (by field_simp)
    have hfloor' : ((2:ℝ)^d.N)^eps*((2:ℝ)^d.N)^(12*lam) ≤ M := by
      rw [← Real.rpow_add hRp,add_comm eps]
      exact hfloor
    have hhigh' : ((2:ℝ)^d.N)^eps*(((2:ℝ)^d.N)^E*d.prefixSuccessorSupremum Kinv p Ψ) ≤ M := by
      rw [← mul_assoc,← Real.rpow_add hRp,add_comm eps]
      exact hhigh
    have herr : ((2:ℝ)^d.N)^eps*((2:ℝ)^d.N)^(-T) = ((2:ℝ)^d.N)^(eps-T) := by
      rw [← Real.rpow_add hRp,sub_eq_add_neg]
    refine ⟨hfinite,hbound.trans ?_⟩
    change ((2:ℝ)^d.N)^eps * (((2:ℝ)^d.N)^(12*lam)+d.prefixLowMaximum+
      ((2:ℝ)^d.N)^E*d.prefixSuccessorSupremum Kinv p Ψ+((2:ℝ)^d.N)^(-T)) ≤ _
    simp only [mul_add]
    rw [herr]
    linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.RecursiveEnergyFamily
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
public structure RecursiveEnvironment where
  Q : DyadicSquare
  ρ : Measure Plane
  mass : ℝ → ℝ
  N : ℕ
  q : ℕ
  J : ℕ
  lam : ℝ
  sig : ℝ
namespace RecursiveEnvironment
public noncomputable def profile (e : RecursiveEnvironment) (n : ℕ) : ℝ := e.mass n-(n:ℝ)/e.N
public def distanceData (e : RecursiveEnvironment) (a t i : ℕ) (X Y : CellPath) : PositiveDistanceData :=
  ⟨e.Q,e.ρ,e.mass,e.N,e.q,a,t,e.lam,e.sig,e.J,i,X,Y⟩
public def angularData (e : RecursiveEnvironment) (a₀ t₀ a v i : ℕ) (X Y : CellPath) : AngularStateData :=
  ⟨e.Q,e.ρ,e.mass,e.N,e.q,a₀,t₀,a,v,e.J,i,e.lam,e.sig,X,Y⟩
public def energies (e : RecursiveEnvironment) (K : ℕ) (Ψ : ℝ → ℝ) : BranchState → ℝ → Prop
  | .D a t i, x => ∃ X Y : CellPath,
      (e.distanceData a t i X Y).RecursiveCells ∧
      x = (e.distanceData a t i X Y).coincidence.toReal
  | .H a₀ t₀ a v i, x => ∃ X Y : CellPath, X.length = a ∧ Y.length = a ∧
      ∃ k : Fin 2 → PolicyDescriptor → ℕ,
        (∀ l, ∑ b ∈ (e.angularData a₀ t₀ a v i X Y).retainedList a, k l b ≤ K) ∧
      ∃ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) ∧
        (∀ l y, ‖h l y‖ ≤ 1) ∧ x = ((e.angularData a₀ t₀ a v i X Y).energy k h Ψ).toReal
end RecursiveEnvironment
theorem uniform_recursive_energy_rules {lam sig kap eps tau T : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap)
    (hgap : sig < kap/1000) (heps : 0 < eps) (htau : 0 < tau) (hT : 0 < T) (K₀ : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ K : ℕ, K₀ ≤ K ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ e : RecursiveEnvironment,
      e.lam = lam → e.sig = sig → e.q = sourcePolicyBlock e.N kap →
      e.J = sourceSmoothingLevels sig kap → N₀ ≤ e.N → e.Q.side = 1 → e.ρ e.Q.carrierᶜ = 0 →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData e.Q e.ρ e.N B δ e.lam e.mass →
      (∀ s : BranchState, s.Valid e.N e.sig → s.finish ≤ s.start+100*e.q → ∀ x, e.energies K Ψ s x →
        x ≤ ((2:ℝ)^e.N)^(200*(e.q:ℝ)/e.N+12*lam+tau)) ∧
      (∀ s : BranchState, s.Valid e.N e.sig → s.index+1 ≤ e.J → s.start+100*e.q < s.finish →
        ∀ M : ℝ, 0 ≤ M → ((2:ℝ)^e.N)^(12*lam+eps) ≤ M →
        (∀ u l, BranchStep e.profile e.N e.q e.sig s l u → ∀ x, e.energies K Ψ u x →
          ((2:ℝ)^e.N)^(branchExponent e.profile lam sig eps s l u)*x ≤ M) →
        ∀ x, e.energies K Ψ s x → x ≤ ((e.N:ℝ)+3)*M+((2:ℝ)^e.N)^(-T)) := by
  obtain ⟨Kinv,N₁,h₁⟩ := uniform_actual_distance_recursion_bound hlam hsig hkap hgap heps
    (add_pos hT heps) hΨ hpos hs hone
  let K := max K₀ Kinv
  obtain ⟨N₂,h₂⟩ := uniform_actual_angular_recursion_bound hlam hsig hkap hgap heps T K hΨ hpos hs
  obtain ⟨W,hW,hWb⟩ := continuous_supported_bump_bound hΨ.continuous hs
  have hWupper : ∀ x, Ψ x ≤ W := fun x => (le_abs_self _).trans (hWb x)
  have hsupport : ∀ x, 4 < x → Ψ x = 0 := by
    intro x hx
    by_contra hn
    exact (not_lt_of_ge hx.le) (hs x hn).2
  obtain ⟨N₃,hN₃,h₃⟩ := uniform_angular_state_terminal K htau hW Ψ hWupper hsupport
  refine ⟨K,le_max_left _ _,max N₁ (max N₂ N₃),by omega,?_⟩
  intro e hdlam hdsig hdq hdJ hN hQ hcarry B δ hprof
  have hNp : 0 < e.N := by omega
  have hQp : 0 < e.Q.side := by rw [hQ]; norm_num
  have heqp : 0 < e.q := by rw [hdq]; exact sourcePolicyBlock_pos hNp hkap
  constructor
  · intro s hv ht x hx
    cases s with
    | D a t i =>
      obtain ⟨X,Y,hcells,rfl⟩ := hx
      let d := e.distanceData a t i X Y
      have hb := d.terminal_power hprof hNp (hv.1.trans hv.2) hcells.1 hcells.2.1 ht htau.le
      simpa only [d,RecursiveEnvironment.distanceData,hdlam] using hb.2
    | H a₀ t₀ a v i =>
      obtain ⟨X,Y,hX,hY,k,hk,h,hh,hhb,rfl⟩ := hx
      have hb := h₃ (e.angularData a₀ t₀ a v i X Y) (show N₃ ≤ e.N by omega)
        hQp (hv.2.1.trans (hv.2.2.1.trans hv.2.2.2.1)) hX hY ht B δ hprof k hk h hh hhb
      simpa only [RecursiveEnvironment.angularData,hdlam] using hb.2
  · intro s hv hi hw M hM hfloor hchildren x hx
    cases s with
    | D a t i =>
      obtain ⟨X,Y,hcells,rfl⟩ := hx
      let d := e.distanceData a t i X Y
      have hb := h₁ K (le_max_right _ _) d hdlam hdsig hdq hdJ (show N₁ ≤ e.N by omega)
        hQ hcarry hcells hv hw hi B δ hprof M hM hfloor
      have hDc : ∀ t' i' l, BranchStep d.branchProfile d.N d.q d.sig d.branchState l (.D d.a t' i') →
          ((2:ℝ)^d.N)^(branchExponent d.branchProfile lam sig eps d.branchState l (.D d.a t' i')) *
            ({d with t := t',i := i'} : PositiveDistanceData).coincidence.toReal ≤ M := by
        intro t' i' l hstep
        exact hchildren _ l hstep _ ⟨X,Y,hcells.update t' i',rfl⟩
      have hHc : ∀ p v, ∀ row ∈ sourceProductVertices d.Q d.Q d.ρ d.ρ d.X d.Y (p-d.a),
          BranchStep d.branchProfile d.N d.q d.sig d.branchState .high (.H d.a d.t p v d.i) →
          ∀ k : Fin 2 → PolicyDescriptor → ℕ, (∀ l, ∑ b ∈ d.prefixRemainingList p, k l b ≤ K) →
          ∀ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) → (∀ l y, ‖h l y‖ ≤ 1) →
          ((2:ℝ)^d.N)^(branchExponent d.branchProfile lam sig eps d.branchState .high (.H d.a d.t p v d.i)) *
            ((d.angularSuccessor p v row).energy k h Ψ).toReal ≤ M := by
        intro p v row hr hstep k hk h hh hhb
        have hap := (hstep.nested heqp hv).1
        have hl := d.angularSuccessor_lengths hap hcells.1 hcells.2.1 v hr
        exact hchildren _ .high hstep _ ⟨row.1,row.2,hl.1,hl.2,k,hk,h,hh,hhb,rfl⟩
      have hb := (hb hDc hHc).2
      have he : eps-(T+eps) = -T := by ring
      rw [he] at hb
      change _ ≤ ((e.N:ℝ)+3)*M+_
      exact hb.trans (by dsimp only [d,RecursiveEnvironment.distanceData]; nlinarith [Nat.cast_nonneg (α := ℝ) e.N])
    | H a₀ t₀ a v i =>
      obtain ⟨X,Y,hX,hY,k,hk,h,hh,hhb,rfl⟩ := hx
      let d := e.angularData a₀ t₀ a v i X Y
      have hb := h₂ d hdlam hdsig hdq hdJ (show N₂ ≤ e.N by omega) hQ hcarry hv hw hi
        hX hY B δ hprof k hk h hh hhb M hM
      have hHc : ∀ p l, BranchStep d.profile d.N d.q d.sig d.branchState l (.H d.a₀ d.t₀ p d.v d.i) →
          ∀ row ∈ d.children p,
          ((2:ℝ)^d.N)^(branchExponent d.profile lam sig eps d.branchState l (.H d.a₀ d.t₀ p d.v d.i)) *
            ((d.successor p row).energy k h Ψ).toReal ≤ M := by
        intro p l hstep row hr
        have hap := (hstep.nested heqp hv).1
        have hl := d.children_lengths hap hX hY hr
        exact hchildren _ l hstep _ ⟨row.1,row.2,hl.1,hl.2,k,d.successor_budget hap row k hk,h,hh,hhb,rfl⟩
      have hDc : ∀ b, BranchStep d.profile d.N d.q d.sig d.branchState .far (.D b d.v (d.i+1)) →
          ∀ row ∈ d.children b, ∀ col ∈ d.children b, angularSeparated d.Q d.Q b row col →
          ((2:ℝ)^d.N)^(branchExponent d.profile lam sig eps d.branchState .far (.D b d.v (d.i+1))) *
            ((d.distanceSuccessor b).atCells row.1 col.1).coincidence.toReal ≤ M ∧
          ((2:ℝ)^d.N)^(branchExponent d.profile lam sig eps d.branchState .far (.D b d.v (d.i+1))) *
            ((d.distanceSuccessor b).atCells row.2 col.2).coincidence.toReal ≤ M := by
        intro b hstep row hr col hc hs
        have hab := (hstep.nested heqp hv).1
        have hcells := d.far_recursive_cells hab hX hY hr hc hs
        exact ⟨hchildren _ .far hstep _ ⟨row.1,col.1,hcells.1,rfl⟩,
          hchildren _ .far hstep _ ⟨row.2,col.2,hcells.2,rfl⟩⟩
      have hb := (hb hHc hDc).2
      exact hb.trans (by dsimp only [d,RecursiveEnvironment.angularData]; nlinarith)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.BranchErrorBounds
section
namespace OAI
namespace PlanarFalconer
theorem DiscreteProfileLipschitz.increment_le_one {A : ℕ → ℝ} {N i j : ℕ}
    (hA : DiscreteProfileLipschitz A N) (hN : 0 < N) (hi : i ≤ N) (hj : j ≤ N) :
    |A i-A j| ≤ 1 := by
  apply (hA i hi j hj).trans
  apply (div_le_one (Nat.cast_pos.mpr hN)).mpr
  apply abs_le.mpr
  have hi' : (i:ℝ) ≤ N := Nat.cast_le.mpr hi
  have hj' : (j:ℝ) ≤ N := Nat.cast_le.mpr hj
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
theorem DiscreteProfileLipschitz.abs_le_one {A : ℕ → ℝ} {N i : ℕ}
    (hA : DiscreteProfileLipschitz A N) (hN : 0 < N) (hzero : A 0 = 0) (hi : i ≤ N) :
    |A i| ≤ 1 := by
  simpa only [hzero,sub_zero] using hA.increment_le_one hN hi (Nat.zero_le N)
theorem DiscreteProfileLipschitz.minimum_cost_le_one {A : ℕ → ℝ} {N a t i : ℕ}
    (hA : DiscreteProfileLipschitz A N) (hN : 0 < N)
    (hat : a ≤ t) (ht : t ≤ N) (hi : i ≤ N) :
    A i-intervalMin A a t ≤ 1 := by
  obtain ⟨j,_,hjt,hmin⟩ := intervalMin_attained A hat
  rw [hmin]
  exact (le_abs_self _).trans (hA.increment_le_one hN hi (hjt.trans ht))
theorem BranchStep.cost_le_one {A : ℕ → ℝ} {N q : ℕ} {sig : ℝ}
    (hA : DiscreteProfileLipschitz A N) (hN : 0 < N) (hq : 0 < q)
    {s u : BranchState} {l : BranchLabel} (h : BranchStep A N q sig s l u)
    (hs : s.Valid N sig) (hu : u.Valid N sig) : branchCost A s l u ≤ 1 := by
  have hn := h.nested hq hs
  have hsd := BranchState.valid_depths hs
  have hud := BranchState.valid_depths hu
  cases h <;> simp only [branchCost]
  · exact hA.minimum_cost_le_one hN hn.2 hsd.2 (hud.2.trans (le_refl _))
  · norm_num
  · exact hA.minimum_cost_le_one hN hn.1 (hud.1.trans hud.2) (hud.1.trans hud.2)
  · norm_num
  · norm_num
  · exact hA.minimum_cost_le_one hN hn.1 (hud.1.trans hud.2) (hud.1.trans hud.2)
theorem BranchStep.exponent_le_four {A : ℕ → ℝ} {N q : ℕ} {lam sig eps : ℝ}
    (hA : DiscreteProfileLipschitz A N) (hN : 0 < N) (hq : 0 < q)
    (hloss : 4000*(lam+sig) ≤ 1)
    {s u : BranchState} {l : BranchLabel} (h : BranchStep A N q sig s l u)
    (hs : s.Valid N sig) (hu : u.Valid N sig) :
    branchExponent A lam sig eps s l u ≤ 4+eps := by
  have hc := h.cost_le_one hA hN hq hs hu
  have hsd := BranchState.valid_depths hs
  have hud := BranchState.valid_depths hu
  have hi := abs_le.mp (hA.increment_le_one hN (hud.1.trans hud.2) (hsd.1.trans hsd.2))
  unfold branchExponent
  split_ifs <;> linarith
theorem PolicyBranch.ancestor_exponent_bound {A : ℕ → ℝ} {N q n : ℕ} {lam sig eps : ℝ}
    (b : PolicyBranch A N q sig n) (hA : DiscreteProfileLipschitz A N)
    (hN : 0 < N) (hq : 0 < q) (hloss : 4000*(lam+sig) ≤ 1) :
    (∑ j ∈ Finset.range n, branchExponent A lam sig eps (b.state j) (b.label j) (b.state (j+1))) ≤
      (n:ℝ)*(4+eps) := by
  calc
    _ ≤ ∑ _j ∈ Finset.range n, (4+eps) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj := Finset.mem_range.mp hj
      exact (b.step j hj).exponent_le_four hA hN hq hloss (b.valid j hj.le)
        (b.valid (j+1) (by omega))
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
theorem source_error_exponent {sig kap T eps n : ℝ}
    (hsig : 0 < sig) (hkap : 0 < kap) (hn : 0 ≤ n)
    (hdepth : n ≤ 20/kap+1/sig) (heps : eps ≤ 1)
    (hT : 1000*(1/sig+1/kap)+1000 < T) : -T+n*(4+eps) < -10 := by
  have hstep : n*(4+eps) ≤ 5*n := by nlinarith
  have hk : 0 < 1/kap := by positivity
  have hs : 0 < 1/sig := by positivity
  have he : 20/kap = 20*(1/kap) := by ring
  rw [he] at hdepth
  linarith
theorem uniform_source_error_branch {lam sig kap T eps : ℝ}
    (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1) (hgap : sig < kap/1000)
    (hloss : 4000*(lam+sig) ≤ 1) (heps : eps ≤ 1)
    (hT : 1000*(1/sig+1/kap)+1000 < T) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ A : ℕ → ℝ,
      DiscreteProfileLipschitz A N → ∀ n : ℕ,
      ∀ b : PolicyBranch A N (sourcePolicyBlock N kap) sig n,
      (b.state 0).index = 0 →
      ((2:ℝ)^N)^(-T+(∑ j ∈ Finset.range n,
        branchExponent A lam sig eps (b.state j) (b.label j) (b.state (j+1)))) ≤
      ((2:ℝ)^N)^(-10:ℝ) := by
  obtain ⟨N₀,hN₀,h₀⟩ := uniform_source_branch_depth hsig hkap hkap1 hgap
  refine ⟨N₀,hN₀,?_⟩
  intro N hN A hA n b hi
  have hNp : 0 < N := hN₀.trans_le hN
  have hc := b.ancestor_exponent_bound (eps := eps) hA hNp (sourcePolicyBlock_pos hNp hkap) hloss
  have hd := (h₀ N hN A n b hi).2.2.1
  have he := source_error_exponent hsig hkap (Nat.cast_nonneg n) hd heps hT
  apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
  linarith
theorem source_profile_exponent_lower {A : ℕ → ℝ} {N a t Q : ℕ}
    (hA : DiscreteProfileLipschitz A N) (hN : 0 < N) (hzero : A 0 = 0)
    (hQ : 0 < Q) (hw : a+Q ≤ t) (ht : t ≤ N) :
    -4 ≤ 2*A a-potential A a t Q := by
  have ha := abs_le.mp (hA.abs_le_one hN hzero (show a ≤ N by omega))
  have hb := abs_le.mp (hA.abs_le_one hN hzero (show a+Q ≤ N by omega))
  have hp := potential_le A (Q := Q) (le_refl a) (by omega : a < a+Q) hw (le_refl _)
  linarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ReachedBranchWeights
section
namespace OAI
namespace PlanarFalconer
namespace PolicyBranch
variable {A : ℕ → ℝ} {N q n : ℕ} {sig : ℝ}
public noncomputable def exponentSum (b : PolicyBranch A N q sig n) (lam eps : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, branchExponent A lam sig eps (b.state j) (b.label j) (b.state (j+1))
public noncomputable def weight (b : PolicyBranch A N q sig n) (lam eps : ℝ) : ℝ :=
  ((2:ℝ)^N)^(b.exponentSum lam eps)
theorem weight_pos (b : PolicyBranch A N q sig n) (lam eps : ℝ) : 0 < b.weight lam eps := by
  unfold weight
  positivity
theorem exponentSum_extend (b : PolicyBranch A N q sig n) (lam eps : ℝ)
    {u : BranchState} {l : BranchLabel} (hu : u.Valid N sig)
    (hstep : BranchStep A N q sig (b.state n) l u) :
    (b.extend hu hstep).exponentSum lam eps = b.exponentSum lam eps+
      branchExponent A lam sig eps (b.state n) l u := by
  unfold exponentSum
  rw [Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hj := Finset.mem_range.mp hj
    rw [b.extend_state_le hu hstep hj.le,b.extend_label_lt hu hstep hj,
      b.extend_state_le hu hstep (by omega : j+1 ≤ n)]
  · rw [b.extend_state_le hu hstep le_rfl,b.extend_last_label,b.extend_last_state]
theorem weight_extend (b : PolicyBranch A N q sig n) (lam eps : ℝ)
    {u : BranchState} {l : BranchLabel} (hu : u.Valid N sig)
    (hstep : BranchStep A N q sig (b.state n) l u) :
    (b.extend hu hstep).weight lam eps = b.weight lam eps*
      ((2:ℝ)^N)^(branchExponent A lam sig eps (b.state n) l u) := by
  unfold weight
  rw [exponentSum_extend,Real.rpow_add (by positivity)]
theorem weight_zero (b : PolicyBranch A N q sig 0) (lam eps : ℝ) : b.weight lam eps = 1 := by
  simp [weight,exponentSum]
end PolicyBranch
theorem uniform_source_weighted_terminal {lam sig kap eta : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (hgap : sig < kap/1000) (heta : 0 < eta) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ A : ℕ → ℝ,
      DiscreteProfileLipschitz A N → ∀ n : ℕ,
      ∀ b : PolicyBranch A N (sourcePolicyBlock N kap) sig n,
      (b.state 0).start+10*sourcePolicyBlock N kap ≤ (b.state 0).finish →
      b.weight lam (eta/(2*(1+20/kap+1/sig))) *
        ((2:ℝ)^N)^(200*(sourcePolicyBlock N kap:ℝ)/N+12*lam+eta/2) ≤
      ((2:ℝ)^N)^(2*A (b.state 0).start-potential A (b.state 0).start (b.state 0).finish
        (10*sourcePolicyBlock N kap)+500*kap+10^6*(lam+sig)/kap+eta) := by
  obtain ⟨N₀,hN₀,h₀⟩ := uniform_source_branch_exponent hlam hsig hkap hkap1 hgap heta
  refine ⟨N₀,hN₀,?_⟩
  intro N hN A hA n b hi
  rw [PolicyBranch.weight,← Real.rpow_add (by positivity : 0 < (2:ℝ)^N)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (h₀ N hN A hA n b hi)
theorem uniform_source_weighted_error {lam sig kap T eps : ℝ}
    (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1) (hgap : sig < kap/1000)
    (hloss : 4000*(lam+sig) ≤ 1) (heps : eps ≤ 1)
    (hT : 1000*(1/sig+1/kap)+1000 < T) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ A : ℕ → ℝ,
      DiscreteProfileLipschitz A N → ∀ n : ℕ,
      ∀ b : PolicyBranch A N (sourcePolicyBlock N kap) sig n,
      (b.state 0).index = 0 →
      b.weight lam eps*((2:ℝ)^N)^(-T) ≤ ((2:ℝ)^N)^(-10:ℝ) := by
  obtain ⟨N₀,hN₀,h₀⟩ := uniform_source_error_branch hsig hkap hkap1 hgap hloss heps hT
  refine ⟨N₀,hN₀,?_⟩
  intro N hN A hA n b hi
  rw [PolicyBranch.weight,← Real.rpow_add (by positivity : 0 < (2:ℝ)^N),add_comm]
  exact h₀ N hN A hA n b hi
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.WeightedBranchInduction
section
namespace OAI
namespace PlanarFalconer
theorem weighted_branch_energy_induction (A : ℕ → ℝ) (N q D : ℕ)
    (sig lam eps C terminal floor error L E : ℝ) (root : BranchState)
    (energies : BranchState → ℝ → Prop)
    (hN : 0 < N) (hq : 0 < q) (hsig : 0 < sig)
    (hC : 1 ≤ C) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hvalid : ∀ s u l, s.Valid N sig → BranchStep A N q sig s l u → u.Valid N sig)
    (hdepth : ∀ n, ∀ b : PolicyBranch A N q sig n, b.state 0 = root → n ≤ D)
    (hterminal : ∀ s, s.Valid N sig → s.finish ≤ s.start+100*q →
      ∀ x, energies s x → x ≤ terminal)
    (hreduction : ∀ s, s.Valid N sig →
      (∃ n, ∃ b : PolicyBranch A N q sig n, b.state 0 = root ∧ b.state n = s) →
      s.start+100*q < s.finish →
      ∀ M : ℝ, 0 ≤ M → floor ≤ M →
      (∀ u l, BranchStep A N q sig s l u → ∀ x, energies u x →
        ((2:ℝ)^N)^(branchExponent A lam sig eps s l u)*x ≤ M) →
      ∀ x, energies s x → x ≤ C*M+error)
    (htermWeight : ∀ n, ∀ b : PolicyBranch A N q sig n, b.state 0 = root →
      b.weight lam eps*terminal ≤ L)
    (hfloorWeight : ∀ n, ∀ b : PolicyBranch A N q sig n, b.state 0 = root →
      b.weight lam eps*floor ≤ L)
    (herrorWeight : ∀ n, ∀ b : PolicyBranch A N q sig n, b.state 0 = root →
      b.weight lam eps*error ≤ E) :
    ∀ n, ∀ b : PolicyBranch A N q sig n, b.state 0 = root →
      ∀ x, energies (b.state n) x →
      b.weight lam eps*x ≤ (C+1)^(D-n+1)*(L+E) := by
  have haux : ∀ s : BranchState, ∀ n, ∀ b : PolicyBranch A N q sig n,
      b.state 0 = root → b.state n = s → ∀ x, energies s x →
      b.weight lam eps*x ≤ (C+1)^(D-n+1)*(L+E) := by
    intro s
    induction s using (measure (fun s : BranchState => s.finish-s.start)).wf.induction with
    | h s ih =>
      intro n b hroot hlast x hx
      have hs : s.Valid N sig := hlast ▸ b.valid n le_rfl
      have hW := b.weight_pos lam eps
      have hsum : 0 ≤ L+E := add_nonneg hL hE
      have hpow : 1 ≤ (C+1)^(D-n) := one_le_pow₀ (by linarith)
      let H := (C+1)^(D-n)*(L+E)
      have hLH : L ≤ H := by dsimp only [H]; nlinarith
      have hEH : E ≤ H := by dsimp only [H]; nlinarith
      have hH : 0 ≤ H := hL.trans hLH
      have hHlast : H ≤ (C+1)^(D-n+1)*(L+E) := by
        rw [pow_succ]
        change H ≤ (C+1)^(D-n)*(C+1)*(L+E)
        nlinarith
      by_cases hw : s.finish ≤ s.start+100*q
      · have ht := hterminal s hs hw x hx
        exact ((mul_le_mul_of_nonneg_left ht hW.le).trans (htermWeight n b hroot)).trans
          (hLH.trans hHlast)
      · have hfloor : floor ≤ H/b.weight lam eps := by
          apply (le_div_iff₀ hW).mpr
          simpa only [mul_comm] using (hfloorWeight n b hroot).trans hLH
        have hchildren : ∀ u l, BranchStep A N q sig s l u → ∀ y, energies u y →
            ((2:ℝ)^N)^(branchExponent A lam sig eps s l u)*y ≤ H/b.weight lam eps := by
          intro u l hstep y hy
          have hu := hvalid s u l hs hstep
          have hstep' : BranchStep A N q sig (b.state n) l u := hlast ▸ hstep
          let b' := b.extend hu hstep'
          have hroot' : b'.state 0 = root := by
            change (b.extend hu hstep').state 0 = root
            rw [b.extend_state_le hu hstep' (Nat.zero_le n),hroot]
          have hlast' : b'.state (n+1) = u := b.extend_last_state hu hstep'
          have hnd := hdepth (n+1) b' hroot'
          have hi := ih u (hstep.width_decreases hN hq hsig hs hu) (n+1) b' hroot' hlast' y hy
          have harith : D-(n+1)+1 = D-n := by omega
          rw [harith] at hi
          change b'.weight lam eps*y ≤ H at hi
          dsimp only [b'] at hi
          rw [b.weight_extend,hlast] at hi
          apply (le_div_iff₀ hW).mpr
          nlinarith only [hi]
        have hred := hreduction s hs ⟨n,b,hroot,hlast⟩ (by omega) (H/b.weight lam eps)
          (div_nonneg hH hW.le) hfloor hchildren x hx
        have hh := mul_le_mul_of_nonneg_left hred hW.le
        have herr := herrorWeight n b hroot
        have hid : b.weight lam eps*(C*(H/b.weight lam eps)+error) =
            C*H+b.weight lam eps*error := by field_simp
        rw [hid] at hh
        calc
          b.weight lam eps*x ≤ C*H+E := by linarith
          _ ≤ (C+1)*H := by linarith
          _ = (C+1)^(D-n+1)*(L+E) := by dsimp only [H]; rw [pow_succ]; ring
  intro n b hr x hx
  exact haux (b.state n) n b hr rfl x hx
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.ActualRecursiveProfile
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem RecursiveEnvironment.energies_mono (e : RecursiveEnvironment) {K L : ℕ}
    (hKL : K ≤ L) (Ψ : ℝ → ℝ) {s : BranchState} {x : ℝ}
    (hx : e.energies K Ψ s x) : e.energies L Ψ s x := by
  cases s with
  | D a t i => exact hx
  | H a₀ t₀ a v i =>
    obtain ⟨X,Y,hX,hY,k,hk,h,hh,hhb,hx⟩ := hx
    exact ⟨X,Y,hX,hY,k,fun l => (hk l).trans hKL,h,hh,hhb,hx⟩
theorem uniform_actual_profile_with_overhead {lam sig kap theta : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (hgap : sig < kap/1000) (hloss : 4000*(lam+sig) ≤ 1)
    (htheta : 0 < theta) (htheta1 : theta ≤ 1) (K₀ : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ e : RecursiveEnvironment,
      e.lam = lam → e.sig = sig → e.q = sourcePolicyBlock e.N kap →
      e.J = sourceSmoothingLevels sig kap → N₀ ≤ e.N → e.Q.side = 1 → e.ρ e.Q.carrierᶜ = 0 →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData e.Q e.ρ e.N B δ e.lam e.mass →
      ∀ root : BranchState, root.Valid e.N e.sig → root.index = 0 →
      root.start+10*e.q ≤ root.finish → ∀ x, e.energies K₀ Ψ root x →
      x ≤ ((e.N:ℝ)+4)^(⌈20/kap+1/sig⌉₊+1) *
        (((2:ℝ)^e.N)^(2*e.profile root.start-potential e.profile root.start root.finish (10*e.q)
          +500*kap+10^6*(lam+sig)/kap+theta)+((2:ℝ)^e.N)^(-10:ℝ)) := by
  let Dstar : ℝ := 1+20/kap+1/sig
  have hDstar : 1 ≤ Dstar := by
    have hk : 0 ≤ 20/kap := by positivity
    have hs : 0 ≤ 1/sig := by positivity
    dsimp only [Dstar]
    linarith
  have hDpos : 0 < Dstar := by linarith
  let eps := theta/(2*Dstar)
  have heps : 0 < eps := div_pos htheta (by positivity)
  have hepstau : eps ≤ theta/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*Dstar)).mpr
    nlinarith
  have heps1 : eps ≤ 1 := by linarith
  let T : ℝ := 1000*(1/sig+1/kap)+1001
  have hT : 0 < T := by dsimp [T]; positivity
  have hTlarge : 1000*(1/sig+1/kap)+1000 < T := by dsimp [T]; linarith
  obtain ⟨K,hK,N₁,hN₁,h₁⟩ := uniform_recursive_energy_rules hlam hsig hkap hgap heps
    (half_pos htheta) hT K₀ hΨ hpos hs hone
  obtain ⟨N₂,_,h₂⟩ := uniform_branch_successor_validity hsig hkap hgap
  obtain ⟨N₃,_,h₃⟩ := uniform_source_branch_depth hsig hkap hkap1 hgap
  obtain ⟨N₄,_,h₄⟩ := uniform_source_weighted_terminal hlam hsig hkap hkap1 hgap htheta
  obtain ⟨N₅,_,h₅⟩ := uniform_source_weighted_error hsig hkap hkap1 hgap hloss heps1 hTlarge
  refine ⟨max N₁ (max N₂ (max N₃ (max N₄ N₅))),by omega,?_⟩
  intro e hdlam hdsig hdq hdJ hN hQ hcarry B δ hprof root hroot hi hwide x hx
  have hNp : 0 < e.N := by omega
  have hqp := sourcePolicyBlock_pos hNp hkap
  have hA := hprof.discrete_lipschitz
  have hrules := h₁ e hdlam hdsig hdq hdJ (by omega) hQ hcarry B δ hprof
  let D : ℕ := ⌈20/kap+1/sig⌉₊
  let L := ((2:ℝ)^e.N)^(2*e.profile root.start-potential e.profile root.start root.finish (10*e.q)
    +500*kap+10^6*(lam+sig)/kap+theta)
  let terminal := ((2:ℝ)^e.N)^(200*(e.q:ℝ)/e.N+12*lam+theta/2)
  let floor := ((2:ℝ)^e.N)^(12*lam+eps)
  have hfloor : floor ≤ terminal := by
    apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    have hnonneg : 0 ≤ 200*(e.q:ℝ)/e.N := by positivity
    linarith
  have hdepth : ∀ n, ∀ b : PolicyBranch e.profile e.N (sourcePolicyBlock e.N kap) sig n,
      b.state 0 = root → n ≤ D := by
    intro n b hb
    have hidx : (b.state 0).index = 0 := by rw [hb]; exact hi
    have hn := (h₃ e.N (by omega) e.profile n b hidx).2.2.1
    exact Nat.cast_le.mp (hn.trans (Nat.le_ceil _))
  have htermWeight : ∀ n, ∀ b : PolicyBranch e.profile e.N (sourcePolicyBlock e.N kap) sig n,
      b.state 0 = root → b.weight lam eps*terminal ≤ L := by
    intro n b hb
    have hw : (b.state 0).start+10*sourcePolicyBlock e.N kap ≤ (b.state 0).finish := by
      simpa only [hb,hdq] using hwide
    have hh := h₄ e.N (by omega) e.profile hA n b hw
    simpa only [hb,← hdq] using hh
  have hind := weighted_branch_energy_induction e.profile e.N (sourcePolicyBlock e.N kap) D
    sig lam eps ((e.N:ℝ)+3) terminal floor (((2:ℝ)^e.N)^(-T)) L (((2:ℝ)^e.N)^(-10:ℝ))
    root (e.energies K Ψ) hNp hqp hsig
    (by linarith [Nat.cast_nonneg (α := ℝ) e.N]) (by positivity) (by positivity)
    (fun s u l hv hstep => (h₂ e.N (by omega) e.profile s u l hv hstep).1)
    hdepth
    (by
      intro s hv ht y hy
      exact hrules.1 s (by simpa only [hdsig] using hv) (by simpa only [hdq] using ht) y hy)
    (by
      intro s hv hr hw M hM hfloorM hchildren y hy
      obtain ⟨n,b,hb,hbs⟩ := hr
      have hidx : (b.state 0).index = 0 := by rw [hb]; exact hi
      have hindex := ((h₃ e.N (by omega) e.profile n b hidx).2.2.2 n le_rfl).2
      rw [hbs,← hdJ] at hindex
      apply hrules.2 s (by simpa only [hdsig] using hv) hindex.le
        (by simpa only [hdq] using hw) M hM hfloorM _ y hy
      intro u l hstep z hz
      exact hchildren u l (by simpa only [hdq,hdsig] using hstep) z hz)
    htermWeight
    (fun n b hb => (mul_le_mul_of_nonneg_left hfloor (b.weight_pos lam eps).le).trans (htermWeight n b hb))
    (by
      intro n b hb
      have hidx : (b.state 0).index = 0 := by rw [hb]; exact hi
      exact h₅ e.N (by omega) e.profile hA n b hidx)
  let b : PolicyBranch e.profile e.N (sourcePolicyBlock e.N kap) sig 0 :=
    ⟨fun _ => root,fun _ => .low,fun _ _ => by simpa only [hdsig] using hroot,by omega⟩
  have hh := hind 0 b rfl x (e.energies_mono hK Ψ hx)
  simpa only [PolicyBranch.weight_zero,one_mul,Nat.sub_zero,show (e.N:ℝ)+3+1 = (e.N:ℝ)+4 by ring] using hh
theorem recursion_overhead_absorption (D : ℕ) {eta theta : ℝ}
    (heta : 0 < eta) (htheta : theta ≤ eta/4) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ g : ℝ, -4 ≤ g →
      ((N:ℝ)+4)^(D+1)*(((2:ℝ)^N)^g+((2:ℝ)^N)^(-10:ℝ)) ≤
        ((2:ℝ)^N)^(g+eta-theta) := by
  have he : 0 < eta-theta := by linarith
  obtain ⟨N₁,h₁⟩ := fixed_polynomial_subpower (D+2) he
  refine ⟨max 2 N₁,?_⟩
  intro N hN g hg
  have hNR : 2 ≤ (N:ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hRp : 0 < (2:ℝ)^N := by positivity
  have herr : ((2:ℝ)^N)^(-10:ℝ) ≤ ((2:ℝ)^N)^g :=
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
  have hpol : 2*((N:ℝ)+4)^(D+1) ≤ (4*(N:ℝ)+1)^(D+2) := by
    calc
      _ ≤ 2*(4*(N:ℝ)+1)^(D+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) (D+1)) (by norm_num)
      _ ≤ (4*(N:ℝ)+1)^(D+1)*(4*(N:ℝ)+1) := by nlinarith [pow_nonneg (by linarith : 0 ≤ 4*(N:ℝ)+1) (D+1)]
      _ = _ := (pow_succ _ (D+1)).symm
  calc
    _ ≤ (2*((N:ℝ)+4)^(D+1))*((2:ℝ)^N)^g := by nlinarith [pow_nonneg (by linarith : 0 ≤ (N:ℝ)+4) (D+1)]
    _ ≤ ((2:ℝ)^N)^(eta-theta)*((2:ℝ)^N)^g :=
      mul_le_mul_of_nonneg_right (hpol.trans (h₁ N (by omega))) (by positivity)
    _ = _ := by rw [← Real.rpow_add hRp]; congr 1; ring
theorem uniform_actual_recursive_profile {lam sig kap eta : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (hgap : sig < kap/1000) (hloss : 4000*(lam+sig) ≤ 1) (heta : 0 < eta) (K₀ : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ e : RecursiveEnvironment,
      e.lam = lam → e.sig = sig → e.q = sourcePolicyBlock e.N kap →
      e.J = sourceSmoothingLevels sig kap → N₀ ≤ e.N → e.Q.side = 1 → e.ρ e.Q.carrierᶜ = 0 →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData e.Q e.ρ e.N B δ e.lam e.mass →
      ∀ root : BranchState, root.Valid e.N e.sig → root.index = 0 →
      root.start+10*e.q ≤ root.finish → ∀ x, e.energies K₀ Ψ root x →
      x ≤ ((2:ℝ)^e.N)^(2*e.profile root.start-potential e.profile root.start root.finish (10*e.q)
        +500*kap+10^6*(lam+sig)/kap+eta) := by
  let theta := min (eta/4) 1
  have htheta : 0 < theta := lt_min (by positivity) (by norm_num)
  obtain ⟨N₁,hN₁,h₁⟩ := uniform_actual_profile_with_overhead hlam hsig hkap hkap1 hgap hloss
    htheta (min_le_right _ _) K₀ hΨ hpos hs hone
  obtain ⟨N₂,h₂⟩ := recursion_overhead_absorption ⌈20/kap+1/sig⌉₊ heta (min_le_left (eta/4) 1)
  refine ⟨max N₁ N₂,by omega,?_⟩
  intro e hdlam hdsig hdq hdJ hN hQ hcarry B δ hprof root hv hi hw x hx
  have hNp : 0 < e.N := by omega
  have hq : 0 < e.q := by rw [hdq]; exact sourcePolicyBlock_pos hNp hkap
  have hA := hprof.discrete_lipschitz
  have hzero : e.profile 0 = 0 := by simp only [RecursiveEnvironment.profile,Nat.cast_zero,hprof.zero,zero_div,sub_zero]
  have hrootdepth := BranchState.valid_depths hv
  have hbase := source_profile_exponent_lower hA hNp hzero (by omega : 0 < 10*e.q) hw hrootdepth.2
  change -4 ≤ 2*e.profile root.start-potential e.profile root.start root.finish (10*e.q) at hbase
  have hg : -4 ≤ 2*e.profile root.start-potential e.profile root.start root.finish (10*e.q)
      +500*kap+10^6*(lam+sig)/kap+theta := by
    have hloss0 : 0 ≤ 10^6*(lam+sig)/kap := by positivity
    linarith
  have hh := h₁ e hdlam hdsig hdq hdJ (by omega) hQ hcarry B δ hprof root hv hi hw x hx
  have habs := h₂ e.N (by omega) _ hg
  have hh := hh.trans habs
  apply hh.trans_eq
  congr 1
  dsimp only [theta]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.SourceProfileEquation25
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff
theorem source_parameter_recursion_hierarchy {delta lam sig kap : ℝ}
    (hdelta : delta < 1) (hlam : 0 < lam) (hsig : 0 < sig) (hkap : 0 < kap)
    (hblock : 10^6*kap < (delta/10))
    (hgap : sig < kap/1000)
    (hloss : 10^7*(lam+sig)/kap < (delta/10)/100) :
    0 ≤ lam ∧ 0 < kap ∧ kap ≤ 1 ∧ 0 < sig ∧ sig < kap/1000 ∧ 4000*(lam+sig) < 1 := by
  have hkap1 : kap ≤ 1 := by linarith
  have he := (div_lt_iff₀ hkap).mp hloss
  have hd : (delta/10)/100 < 1 := by linarith
  have hp := mul_lt_mul_of_pos_right hd hkap
  refine ⟨hlam.le,hkap,hkap1,hsig,hgap,?_⟩
  nlinarith
theorem source_profile_equation25 {lam sig kap eta : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (hgap : sig < kap/1000) (hloss : 4000*(lam+sig) ≤ 1) (heta : 0 < eta) (K₀ : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ d : AngularStateData,
      d.lam = lam → d.sig = sig → d.q = sourcePolicyBlock d.N kap →
      d.J = sourceSmoothingLevels sig kap → N₀ ≤ d.N → d.Q.side = 1 → d.ρ d.Q.carrierᶜ = 0 →
      d.a₀ = d.a → d.t₀ = d.N → d.v = d.N → d.i = 0 →
      d.a+100*d.q < d.N → d.X.length = d.a → d.Y.length = d.a →
      ∀ B : ℕ, ∀ δ : ℝ, RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass →
      ∀ k : Fin 2 → PolicyDescriptor → ℕ, (∀ l, ∑ e ∈ d.retainedList d.a, k l e ≤ K₀) →
      ∀ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
      d.energy k h Ψ ≠ ⊤ ∧ (d.energy k h Ψ).toReal ≤
        ((2:ℝ)^d.N)^(2*d.profile d.a-potential d.profile d.a d.N (10*d.q)
          +500*kap+10^6*(lam+sig)/kap+eta) := by
  obtain ⟨N₀,hN₀,h₀⟩ := uniform_actual_recursive_profile hlam hsig hkap hkap1 hgap hloss heta K₀
    hΨ hpos hs hone
  refine ⟨N₀,hN₀,?_⟩
  intro d hdlam hdsig hdq hdJ hN hQ hcarry ha₀ ht₀ hv hi hw hX hY B δ hprof k hk h hh hhb
  let e : RecursiveEnvironment := ⟨d.Q,d.ρ,d.mass,d.N,d.q,d.J,d.lam,d.sig⟩
  have hvalid : d.branchState.Valid e.N e.sig := by
    change d.a₀ ≤ d.a ∧ d.a ≤ d.v ∧ d.v ≤ d.t₀ ∧ d.t₀ ≤ d.N ∧ (d.t₀:ℝ) ≤ d.v+d.sig*d.N
    rw [ha₀,ht₀,hv,hdsig]
    exact ⟨le_rfl,by omega,le_rfl,le_rfl,le_add_of_nonneg_right (mul_nonneg hsig.le (Nat.cast_nonneg _))⟩
  have hwide : d.branchState.start+10*e.q ≤ d.branchState.finish := by
    change d.a+10*d.q ≤ d.v
    rw [hv]
    omega
  have hmem : e.energies K₀ Ψ d.branchState (d.energy k h Ψ).toReal :=
    ⟨d.X,d.Y,hX,hY,k,hk,h,hh,hhb,rfl⟩
  have hb := h₀ e hdlam hdsig hdq hdJ hN hQ hcarry B δ hprof d.branchState hvalid hi hwide _ hmem
  let := hprof.probability
  refine ⟨d.cellEnergy_finite (by rw [hQ]; norm_num) _ k K₀ hk h hh hhb d.a hΨ hpos hs _,?_⟩
  change (d.energy k h Ψ).toReal ≤ ((2:ℝ)^d.N)^(2*d.profile d.a-
    potential d.profile d.a d.v (10*d.q)+500*kap+10^6*(lam+sig)/kap+eta) at hb
  simpa only [hv] using hb
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.TwoProfileRecursion
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ENNReal
theorem sourceAngularH_two_profile_power {R : ℝ} (hR : 0 < R) (a v : ℝ) (Ψ : ℝ → ℝ)
    (U V : ℝ × UnitCircle → ℂ) (hU : Measurable U) (hV : Measurable V)
    {g₁ g₂ : ℝ} (hf₁ : sourceAngularH a v Ψ U U ≠ ⊤) (hf₂ : sourceAngularH a v Ψ V V ≠ ⊤)
    (hb₁ : (sourceAngularH a v Ψ U U).toReal ≤ R^g₁)
    (hb₂ : (sourceAngularH a v Ψ V V).toReal ≤ R^g₂) :
    sourceAngularH a v Ψ U V ≠ ⊤ ∧
      (sourceAngularH a v Ψ U V).toReal ≤ R^((g₁+g₂)/2) := by
  have hc := sourceAngularH_two_profile a v Ψ U V hU hV
  have hfinite : (sourceAngularH a v Ψ U U)^(1/2:ℝ)*(sourceAngularH a v Ψ V V)^(1/2:ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf₁)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf₂)
  refine ⟨ne_top_of_le_ne_top hfinite hc,?_⟩
  have hreal := ENNReal.toReal_mono hfinite hc
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,← ENNReal.toReal_rpow] at hreal
  calc
    _ ≤ (sourceAngularH a v Ψ U U).toReal^(1/2:ℝ)*
        (sourceAngularH a v Ψ V V).toReal^(1/2:ℝ) := hreal
    _ ≤ (R^g₁)^(1/2:ℝ)*(R^g₂)^(1/2:ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_mul hR.le,← Real.rpow_mul hR.le,← Real.rpow_add hR]; congr 1; ring
namespace RecursiveEnvironment
public noncomputable def endpointTransform (e : RecursiveEnvironment) (c : ℕ) (X : CellPath)
    (k : PolicyDescriptor → ℕ) (h : Plane → ℂ) (z : ℝ × UnitCircle) : ℂ :=
  sourceAngularTransform e.ρ (e.Q.descendant X).carrier (((2:ℝ)^e.N)^(-e.mass c))
    (inheritedCircleSymbol ((e.angularData c e.N c e.N 0 X X).retainedList c) id k
      e.Q e.ρ e.mass e.N e.lam e.sig e.J 0 h) z.1 z.2
theorem endpointTransform_measurable (e : RecursiveEnvironment) [IsFiniteMeasure e.ρ] (c : ℕ) (X : CellPath)
    (k : PolicyDescriptor → ℕ) (h : Plane → ℂ) (hh : Measurable h) :
    Measurable (e.endpointTransform c X k h) :=
  measurable_sourceAngularTransform _ _ _ _ (measurable_inheritedCircleSymbol _ _ _ _ _ _ _ _ _ _ _ _ hh)
end RecursiveEnvironment
theorem uniform_two_profile_child_bound {lam sig kap eta : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (hgap : sig < kap/1000) (hloss : 4000*(lam+sig) ≤ 1) (heta : 0 < eta) (K : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ e : Fin 2 → RecursiveEnvironment,
      (∀ l, (e l).N = N) → (∀ l, (e l).lam = lam) → (∀ l, (e l).sig = sig) →
      (∀ l, (e l).q = sourcePolicyBlock N kap) → (∀ l, (e l).J = sourceSmoothingLevels sig kap) →
      (∀ l, (e l).Q.side = 1) → (∀ l, (e l).ρ (e l).Q.carrierᶜ = 0) →
      ∀ B : ℕ, ∀ δ : ℝ, (∀ l, RegularizedProfileData (e l).Q (e l).ρ N B δ lam (e l).mass) →
      ∀ c : ℕ, c+100*sourcePolicyBlock N kap < N →
      ∀ X : Fin 2 → CellPath, (∀ l, (X l).length = c) →
      ∀ k : Fin 2 → PolicyDescriptor → ℕ,
        (∀ l, ∑ b ∈ ((e l).angularData c N c N 0 (X l) (X l)).retainedList c, k l b ≤ K) →
      ∀ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
      let U := (e 0).endpointTransform c (X 0) (k 0) (h 0)
      let V := (e 1).endpointTransform c (X 1) (k 1) (h 1)
      sourceAngularH c N Ψ U V ≠ ⊤ ∧
      (sourceAngularH c N Ψ U V).toReal ≤ ((2:ℝ)^N)^(
        (e 0).profile c+(e 1).profile c-
        (potential (e 0).profile c N (10*sourcePolicyBlock N kap)+
         potential (e 1).profile c N (10*sourcePolicyBlock N kap))/2+
        500*kap+10^6*(lam+sig)/kap+eta) := by
  obtain ⟨N₀,hN₀,h₀⟩ := source_profile_equation25 hlam hsig hkap hkap1 hgap hloss heta K hΨ hpos hs hone
  refine ⟨N₀,hN₀,?_⟩
  intro N hN e heN heLam heSig heq heJ heQ hecarry B δ hprof c hw X hX k hk h hh hhb
  let : ∀ l, IsProbabilityMeasure (e l).ρ := fun l => (hprof l).probability
  let g := fun l => 2*(e l).profile c-potential (e l).profile c N (10*sourcePolicyBlock N kap)
    +500*kap+10^6*(lam+sig)/kap+eta
  have hb (l : Fin 2) :
      sourceAngularH c N Ψ ((e l).endpointTransform c (X l) (k l) (h l))
        ((e l).endpointTransform c (X l) (k l) (h l)) ≠ ⊤ ∧
      (sourceAngularH c N Ψ ((e l).endpointTransform c (X l) (k l) (h l))
        ((e l).endpointTransform c (X l) (k l) (h l))).toReal ≤ ((2:ℝ)^N)^(g l) := by
    let d := (e l).angularData c N c N 0 (X l) (X l)
    have hdprof : RegularizedProfileData d.Q d.ρ d.N B δ d.lam d.mass := by
      simpa only [d,RecursiveEnvironment.angularData,heN l,heLam l] using hprof l
    have hk' : ∀ j : Fin 2, ∑ b ∈ d.retainedList d.a, (fun _ : Fin 2 => k l) j b ≤ K := fun _ => hk l
    have hd := h₀ d (heLam l) (heSig l) (by simpa only [d,RecursiveEnvironment.angularData,heN l] using heq l)
      (heJ l) (by simpa only [d,RecursiveEnvironment.angularData,heN l] using hN)
      (heQ l) (hecarry l) rfl (by exact (heN l).symm) (by exact (heN l).symm) rfl
      (by simpa only [d,RecursiveEnvironment.angularData,heq l,heN l] using hw) (hX l) (hX l)
      B δ hdprof (fun _ => k l) hk' (fun _ => h l) (fun _ => hh l) (fun _ => hhb l)
    have henergy : d.energy (fun _ => k l) (fun _ => h l) Ψ =
        sourceAngularH c N Ψ ((e l).endpointTransform c (X l) (k l) (h l))
          ((e l).endpointTransform c (X l) (k l) (h l)) := by
      unfold AngularStateData.energy AngularStateData.cellEnergy
      congr 1 <;> funext z <;>
        simp only [RecursiveEnvironment.endpointTransform,d,RecursiveEnvironment.angularData,heN l]
    have hprofile : d.profile = (e l).profile := rfl
    change d.energy (fun _ => k l) (fun _ => h l) Ψ ≠ ⊤ ∧
      (d.energy (fun _ => k l) (fun _ => h l) Ψ).toReal ≤ ((2:ℝ)^d.N)^
        (2*d.profile c-potential d.profile c d.N (10*d.q)+500*kap+10^6*(lam+sig)/kap+eta) at hd
    rw [henergy,hprofile] at hd
    simpa only [d,RecursiveEnvironment.angularData,heN l,heq l,g] using hd
  have hr := sourceAngularH_two_profile_power (by positivity : 0 < (2:ℝ)^N) c N Ψ _ _
    ((e 0).endpointTransform_measurable c (X 0) (k 0) (h 0) (hh 0))
    ((e 1).endpointTransform_measurable c (X 1) (k 1) (h 1) (hh 1))
    (hb 0).1 (hb 1).1 (hb 0).2 (hb 1).2
  refine ⟨hr.1,hr.2.trans_eq ?_⟩
  congr 1
  dsimp only [g]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Recursion.OuterRecursiveTransport
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem outerDescriptorList_remaining (m : ℝ → ℝ) (N q c : ℕ) :
    (outerDescriptorList m N q c).filter (fun b => c < descriptorAnchor b) =
      remainingPolicyDescriptors (fun n => m n-(n:ℝ)/N) N q c N c := by
  classical
  ext b
  simp only [outerDescriptorList,remainingPolicyDescriptors,Finset.mem_filter,Finset.mem_insert]
  constructor
  · rintro ⟨hb | hb,hc⟩
    · subst b
      exact (Nat.lt_irrefl c hc).elim
    · exact ⟨hb,hc⟩
  · rintro ⟨hb,hc⟩
    exact ⟨Or.inr hb,hc⟩
theorem outer_remaining_budget (m : ℝ → ℝ) (N q c K : ℕ) (k : PolicyDescriptor → ℕ)
    (hk : ∑ b ∈ outerDescriptorList m N q c, k b ≤ K) :
    ∑ b ∈ remainingPolicyDescriptors (fun n => m n-(n:ℝ)/N) N q c N c, k b ≤ K := by
  rw [← outerDescriptorList_remaining]
  exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hk
theorem outer_remaining_energy (Q : Fin 2 → DyadicSquare) (ρ : Fin 2 → Measure Plane)
    (mass : Fin 2 → ℝ → ℝ) (N q c J : ℕ) (lam sig : ℝ)
    (k : Fin 2 → PolicyDescriptor → ℕ) (h : Fin 2 → Plane → ℂ) (Ψ : ℝ → ℝ)
    (row : CellPath × CellPath) (hX : row.1.length = c) (hY : row.2.length = c) :
    remainingAngularEnergy (fun l => outerDescriptorList (mass l) N q c) (fun _ => id) k
      Q ρ mass N lam sig J 0 h (((2:ℝ)^N)^(-mass 0 c)) (((2:ℝ)^N)^(-mass 1 c)) c N Ψ row =
    sourceAngularH c N Ψ
      ((⟨Q 0,ρ 0,mass 0,N,q,J,lam,sig⟩ : RecursiveEnvironment).endpointTransform c row.1 (k 0) (h 0))
      ((⟨Q 1,ρ 1,mass 1,N,q,J,lam,sig⟩ : RecursiveEnvironment).endpointTransform c row.2 (k 1) (h 1)) := by
  simp only [remainingAngularEnergy,hX,hY,id_eq,outerDescriptorList_remaining]
  rfl
theorem RootShellData.inverseShellSupremum_le (d : RootShellData) (n : ℕ)
    (v : ℝ) (Ψ : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j ∈ Finset.range (n+1), ∀ b ∈ inverseLeibnizTerms j d.indices, ∀ ξ,
      (d.inversePhasedHF v Ψ b.2 ξ).toReal ≤ M) : d.inverseShellSupremum n v Ψ ≤ M := by
  apply csSup_le (show (d.inverseShellEnergies n v Ψ).Nonempty from ⟨0,Or.inl rfl⟩)
  intro E hE
  rcases hE with rfl | ⟨j,hj,b,hb,ξ,rfl⟩
  · exact hM
  · exact h j hj b hb ξ
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OuterChildProfileBound
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ENNReal
public noncomputable def outerChildEnergy (Q : Fin 2 → DyadicSquare)
    (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ) (N q c J : ℕ)
    (lam sig : ℝ) (k : Fin 2 → PolicyDescriptor → ℕ)
    (h : Fin 2 → Plane → ℂ) (Ψ : ℝ → ℝ) (row : CellPath × CellPath) : ℝ≥0∞ :=
  sourceAngularH c N Ψ
    (fun z => sourceAngularTransform (ρ 0) ((Q 0).descendant row.1).carrier
      (((2:ℝ)^N)^(-mass 0 c))
      (inheritedCircleSymbol (outerDescriptorList (mass 0) N q c) id (k 0)
        (Q 0) (ρ 0) (mass 0) N lam sig J 0 (h 0)) z.1 z.2)
    (fun z => sourceAngularTransform (ρ 1) ((Q 1).descendant row.2).carrier
      (((2:ℝ)^N)^(-mass 1 c))
      (inheritedCircleSymbol (outerDescriptorList (mass 1) N q c) id (k 1)
        (Q 1) (ρ 1) (mass 1) N lam sig J 0 (h 1)) z.1 z.2)
theorem uniform_outer_child_profile_bound {lam sig kap eta : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (hgap : sig < kap/1000) (hloss : 4000*(lam+sig) ≤ 1) (heta : 0 < eta) (K : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀,
      ∀ (Q : Fin 2 → DyadicSquare) (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ),
      (∀ l, (Q l).side = 1) → (∀ l, ρ l (Q l).carrierᶜ = 0) →
      ∀ B : ℕ, ∀ δ : ℝ, (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l)) →
      ∀ c : ℕ, c+100*sourcePolicyBlock N kap < N →
      ∀ k : Fin 2 → PolicyDescriptor → ℕ,
        (∀ l, ∑ b ∈ outerDescriptorList (mass l) N (sourcePolicyBlock N kap) c, k l b ≤ K) →
      ∀ h : Fin 2 → Plane → ℂ, (∀ l, Measurable (h l)) → (∀ l x, ‖h l x‖ ≤ 1) →
      let A := fun l (n : ℕ) => mass l n-(n:ℝ)/N
      let E := outerChildEnergy Q ρ mass N (sourcePolicyBlock N kap) c
        (sourceSmoothingLevels sig kap) lam sig k h Ψ
      let bound := ((2:ℝ)^N)^(A 0 c+A 1 c-
        (potential (A 0) c N (10*sourcePolicyBlock N kap)+
         potential (A 1) c N (10*sourcePolicyBlock N kap))/2+
        500*kap+10^6*(lam+sig)/kap+eta)
      (∀ row : CellPath × CellPath, row.1.length = c → row.2.length = c →
        E row ≠ ⊤ ∧ (E row).toReal ≤ bound) ∧
      (∀ S : Finset (CellPath × CellPath),
        (∀ row ∈ S, row.1.length = c ∧ row.2.length = c) →
        finiteEnergyMaximum S E ≤ bound) := by
  classical
  obtain ⟨N₁,hN₁,h₁⟩ := uniform_two_profile_child_bound hlam hsig hkap hkap1 hgap hloss
    (half_pos heta) K hΨ hpos hs hone
  obtain ⟨N₂,h₂⟩ := fixed_constant_absorbed (half_pos heta) ((symbolDerivativeConstant K^K)^4)
  refine ⟨max N₁ N₂,lt_of_lt_of_le hN₁ (le_max_left _ _),?_⟩
  intro N hN Q ρ mass hQ hcarry B δ hprof c hw k hk h hh hhb
  let : ∀ l, IsProbabilityMeasure (ρ l) := fun l => (hprof l).probability
  let q := sourcePolicyBlock N kap
  let J := sourceSmoothingLevels sig kap
  let e : Fin 2 → RecursiveEnvironment := fun l => ⟨Q l,ρ l,mass l,N,q,J,lam,sig⟩
  have hQpos (l : Fin 2) : 0 < (Q l).side := by rw [hQ l]; norm_num
  dsimp only
  have hb (row : CellPath × CellPath) (hX : row.1.length = c) (hY : row.2.length = c) :
      outerChildEnergy Q ρ mass N q c J lam sig k h Ψ row ≠ ⊤ ∧
      (outerChildEnergy Q ρ mass N q c J lam sig k h Ψ row).toReal ≤
        ((2:ℝ)^N)^((e 0).profile c+(e 1).profile c-
          (potential (e 0).profile c N (10*q)+potential (e 1).profile c N (10*q))/2+
          500*kap+10^6*(lam+sig)/kap+eta) := by
    have hf := inherited_product_energy_finite (fun l => outerDescriptorList (mass l) N q c)
      (fun _ => id) k K hk Q hQpos ρ mass N lam sig J 0 h hh hhb
      ((Q 0).descendant row.1).carrier ((Q 1).descendant row.2).carrier c N
      (by positivity : 0 < ((2:ℝ)^N)^(-mass 0 c))
      (by positivity : 0 < ((2:ℝ)^N)^(-mass 1 c)) hΨ hpos hs
    refine ⟨hf,?_⟩
    let X : Fin 2 → CellPath := ![row.1,row.2]
    have hdepth (l : Fin 2) : (X l).length = c := by fin_cases l <;> assumption
    have hk' (l : Fin 2) :
        ∑ b ∈ ((e l).angularData c N c N 0 (X l) (X l)).retainedList c, k l b ≤ K :=
      outer_remaining_budget (mass l) N q c K (k l) (hk l)
    have hbase := h₁ N ((le_max_left _ _).trans hN) e (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hQ hcarry B δ hprof c hw X hdepth k hk' h hh hhb
    have hdrop := inherited_product_energy_drop_real (fun l => outerDescriptorList (mass l) N q c)
      (fun _ => id) k K hk Q hQpos ρ mass N lam sig J 0 h hh hhb row c N
      (by positivity : 0 < ((2:ℝ)^N)^(-mass 0 c))
      (by positivity : 0 < ((2:ℝ)^N)^(-mass 1 c)) hΨ hpos hs
    dsimp only at hdrop
    rw [outer_remaining_energy Q ρ mass N q c J lam sig k h Ψ row hX hY] at hdrop
    let g := (e 0).profile c+(e 1).profile c-
      (potential (e 0).profile c N (10*q)+potential (e 1).profile c N (10*q))/2+
      500*kap+10^6*(lam+sig)/kap
    calc
      _ ≤ (symbolDerivativeConstant K^K)^4 *
          (sourceAngularH c N Ψ ((e 0).endpointTransform c row.1 (k 0) (h 0))
            ((e 1).endpointTransform c row.2 (k 1) (h 1))).toReal := hdrop.2
      _ ≤ (symbolDerivativeConstant K^K)^4 * ((2:ℝ)^N)^(g+eta/2) :=
        mul_le_mul_of_nonneg_left hbase.2 (by positivity)
      _ ≤ ((2:ℝ)^N)^(eta/2) * ((2:ℝ)^N)^(g+eta/2) :=
        mul_le_mul_of_nonneg_right (h₂ N ((le_max_right _ _).trans hN)) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; dsimp only [g]; ring
  refine ⟨hb,?_⟩
  intro S hS
  apply finiteEnergyMaximum_le S _ (by positivity)
  intro row hr
  exact (hb row (hS row hr).1 (hS row hr).2).2
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Fourier.RootUniformFourier
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
theorem uniform_root_fourier_error {sig δ T : ℝ}
    (hsig : 0 < sig) (hsmall : sig ≤ 1/4) (hδ : 0 < δ) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀, ∀ d e : RootEndpointData,
    ∀ [IsProbabilityMeasure d.ρ] [IsProbabilityMeasure e.ρ],
    0 < d.Q.side → 0 < e.Q.side →
    d.S.card ≤ (N+1)^3+1 → e.S.card ≤ (N+1)^3+1 →
    (∀ b ∈ d.S, descriptorLength b ≤ N/2) →
    (∀ b ∈ e.S, descriptorLength b ≤ N/2) →
    ∀ U V : DyadicSquare, 0 < U.side → 0 < V.side →
    (∀ᵐ x ∂d.ρ, x ∈ U.carrier) → (∀ᵐ y ∂e.ρ, y ∈ V.carrier) →
    (∀ x ∈ U.carrier, ∀ y ∈ V.carrier, δ ≤ dist x y) →
    ∀ s : ℝ, U.side ≤ s → V.side ≤ s → 100*s ≤ dist U.center V.center →
    ∀ r : ℝ, (2:ℝ)^((N:ℝ)-1) ≤ r →
    Integrable (rootNormalizedKernel d e N sig n r (sourceConeCircle (sourceParentAxis U V)))
      (d.ρ.prod e.ρ) ∧
    ‖charFun (rootWeightedDistance d e N sig) r - rootNormalizedF d e N sig n U V r‖ ≤
      ((2:ℝ)^N)^(-T) := by
  obtain ⟨n,N₀,h₀⟩ := uniform_root_normalized_error (T := T) hsig hsmall hδ
  refine ⟨n,N₀,?_⟩
  intro N hN d e instd inste hd he hc₁ hc₂ hL₁ hL₂ U V hU hV hcarry₁ hcarry₂ hdist s hUs hVs hsep r hr
  have hmem := root_pair_ae_patches d e U V hcarry₁ hcarry₂
  have hdist' : ∀ᵐ z ∂d.ρ.prod e.ρ, δ ≤ dist z.1 z.2 := by
    filter_upwards [hmem] with z hz
    exact hdist z.1 hz.1 z.2 hz.2
  have herr : ∀ᵐ z ∂d.ρ.prod e.ρ,
      ‖(rootSpatialWeight d e N sig z:ℂ)*Complex.exp (Complex.I*((r*dist z.1 z.2:ℝ):ℂ)) -
        rootNormalizedKernel d e N sig n r (sourceConeCircle (sourceParentAxis U V)) z‖ ≤ ((2:ℝ)^N)^(-T) := by
    filter_upwards [hmem] with z hz
    exact h₀ N hN d e hd he hc₁ hc₂ hL₁ hL₂ U V hU hV s hUs hVs hsep r hr
      z.1 hz.1 z.2 hz.2 (hdist z.1 hz.1 z.2 hz.2)
  have hh := rootNormalizedF_error_of_pointwise d e hd he N sig n U V r _ hδ hdist' herr
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_mul] using hh
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.RootEquation21
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace RootShellData
theorem uniform_parent_bound {sig δ L eps T : ℝ}
    (hsig : 0 < sig) (hsmall : sig ≤ 1/4) (hδ : 0 < δ) (hL : 0 < L) (heps : 0 < eps) :
    ∃ n N₀ : ℕ, ∀ d : RootShellData,
    ∀ [IsProbabilityMeasure d.left.ρ] [IsProbabilityMeasure d.right.ρ],
    N₀ ≤ d.N → d.sig = sig → 0 < d.left.Q.side → 0 < d.right.Q.side →
    d.left.S.card ≤ (d.N+1)^3+1 → d.right.S.card ≤ (d.N+1)^3+1 →
    (∀ b ∈ d.left.S, descriptorLength b ≤ d.N/2) →
    (∀ b ∈ d.right.S, descriptorLength b ≤ d.N/2) →
    0 < d.U.side → 0 < d.V.side →
    (∀ᵐ x ∂d.left.ρ, x ∈ d.U.carrier) → (∀ᵐ y ∂d.right.ρ, y ∈ d.V.carrier) →
    (∀ x ∈ d.U.carrier, ∀ y ∈ d.V.carrier, δ ≤ dist x y ∧ dist x y ≤ L) →
    ∀ s : ℝ, d.U.side ≤ s → d.V.side ≤ s → 100*s ≤ dist d.U.center d.V.center →
    ∀ Ψ : ℝ → ℝ, Measurable Ψ → (∀ x, 0 ≤ Ψ x) →
    (∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) →
    ∀ W : ℝ, 0 ≤ W → (∀ x, Ψ x ≤ W) → (∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) →
    ∀ H : ℝ, 0 ≤ H →
    (∀ j ∈ Finset.range (n+1), ∀ b ∈ inverseLeibnizTerms j d.indices, ∀ ξ,
      (d.inversePhasedHF d.N Ψ b.2 ξ).toReal ≤ H) →
    (∫ r in Icc ((2:ℝ)^((d.N:ℝ)-1)) ((2:ℝ)^((d.N:ℝ)+1)), ‖charFun d.measure r‖^2) ≤
      ((2:ℝ)^d.N)^eps*H+((2:ℝ)^d.N)^(-T) := by
  obtain ⟨n,N₁,h₁⟩ := uniform_root_fourier_error (T := (T+3)/2) hsig hsmall hδ
  obtain ⟨N₂,h₂⟩ := uniform_root_spatialLeibniz_sum_subpower δ L hδ hL
    (show 0 < eps/4 by linarith) n
  obtain ⟨N₃,h₃⟩ := fixed_constant_absorbed (half_pos heps) 4
  refine ⟨n,max 1 (max N₁ (max N₂ N₃)),?_⟩
  intro d inst₁ inst₂ hN hsig' hd he hc₁ hc₂ hl₁ hl₂ hU hV hcarry₁ hcarry₂ hsep s hUs hVs hstrong Ψ hΨ hpos hs W hW hΨW hone H hH0 hH
  subst sig
  have hN1 : N₁ ≤ d.N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN2 : N₂ ≤ d.N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN3 : N₃ ≤ d.N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hdist : ∀ᵐ z ∂d.left.ρ.prod d.right.ρ, δ ≤ dist z.1 z.2 := by
    filter_upwards [root_pair_ae_patches d.left d.right d.U d.V hcarry₁ hcarry₂] with z hz
    exact (hsep z.1 hz.1 z.2 hz.2).1
  let : IsFiniteMeasure d.measure := rootWeightedDistance_isFinite d.left d.right d.N d.sig hd he hδ hdist
  let R : ℝ := (2:ℝ)^d.N
  let μ := volume.restrict (Icc ((2:ℝ)^((d.N:ℝ)-1)) ((2:ℝ)^((d.N:ℝ)+1)))
  let err := R^(-((T+3)/2))
  have herr : ∀ᵐ r ∂μ, ‖charFun d.measure r-d.mainF n r‖ ≤ err := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact (h₁ d.N hN1 d.left d.right hd he hc₁ hc₂ hl₁ hl₂ d.U d.V hU hV hcarry₁ hcarry₂
      (fun x hx y hy => (hsep x hx y hy).1) s hUs hVs hstrong r hr.1).2
  have hi : Integrable (fun r => ‖charFun d.measure r‖^2) μ :=
    integrable_norm_square_bounded μ _ measurable_charFun measureReal_nonneg
      (Eventually.of_forall (fun r => norm_charFun_le r))
  have hsq := (shell_square_approximation μ _ _
    (rootNormalizedF_measurable d.left d.right d.N d.sig n d.U d.V)
    hi (show 0 ≤ err by dsimp [err]; positivity) herr).2
  have hmain := d.mainF_parent_energy δ L hδ hL hd he hsig.le hl₁ hl₂ hcarry₁ hcarry₂ hsep n
    Ψ hΨ hpos hs hW hΨW hone hH0 hH
  let S := ∑ j ∈ Finset.range (n+1), d.cost δ L hδ hL j
  have hS : S ≤ R^(eps/4) := h₂ d.N hN2 d.left d.right hc₁ hc₂
  have hS0 : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro j hj
    apply mul_nonneg (spatialFourierCost_nonneg ..)
    apply mul_nonneg _ (by positivity)
    apply List.sum_nonneg
    intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    positivity
  have hcost : 4*S^2 ≤ R^eps := by
    calc
      _ ≤ R^(eps/2)*(R^(eps/4))^2 :=
        mul_le_mul (h₃ d.N hN3) (pow_le_pow_left₀ hS0 hS 2) (sq_nonneg _) (by positivity)
      _ = _ := by
        rw [← Real.rpow_mul_natCast (show 0 ≤ R by dsimp [R]; positivity),
          ← Real.rpow_add (show 0 < R by dsimp [R]; positivity)]
        congr 1
        norm_num
        ring
  have herror : 2*err^2*μ.real univ ≤ R^(-T) := by
    simpa only [Nat.cast_zero,neg_zero,Real.rpow_zero,one_mul] using
      high_shell_error_power d.N 0 ((le_max_left _ _).trans hN) (v := (d.N:ℝ)) le_rfl T
  calc
    _ ≤ 2*(∫ r, ‖d.mainF n r‖^2 ∂μ)+2*err^2*μ.real univ := hsq
    _ ≤ 2*(2*S^2*H)+R^(-T) :=
      add_le_add (mul_le_mul_of_nonneg_left hmain (by norm_num)) herror
    _ ≤ R^eps*H+R^(-T) := by nlinarith [mul_le_mul_of_nonneg_right hcost hH0]
end RootShellData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualRootEquation21
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
namespace RootShellData
theorem uniform_equation21 {sig δ L eps T : ℝ}
    (hsig : 0 < sig) (hsmall : sig ≤ 1/4) (hδ : 0 < δ) (hL : 0 < L) (heps : 0 < eps) :
    ∃ n N₀ : ℕ, ∀ d : RootShellData,
    ∀ [IsProbabilityMeasure d.left.ρ] [IsProbabilityMeasure d.right.ρ],
    N₀ ≤ d.N → d.sig = sig → 0 < d.left.Q.side → 0 < d.right.Q.side →
    d.left.S.card ≤ (d.N+1)^3+1 → d.right.S.card ≤ (d.N+1)^3+1 →
    (∀ b ∈ d.left.S, descriptorLength b ≤ d.N/2) →
    (∀ b ∈ d.right.S, descriptorLength b ≤ d.N/2) →
    0 < d.U.side → 0 < d.V.side →
    (∀ᵐ x ∂d.left.ρ, x ∈ d.U.carrier) → (∀ᵐ y ∂d.right.ρ, y ∈ d.V.carrier) →
    (∀ x ∈ d.U.carrier, ∀ y ∈ d.V.carrier, δ ≤ dist x y ∧ dist x y ≤ L) →
    ∀ s : ℝ, d.U.side ≤ s → d.V.side ≤ s → 100*s ≤ dist d.U.center d.V.center →
    ∀ Ψ : ℝ → ℝ, Measurable Ψ → (∀ x, 0 ≤ Ψ x) →
    (∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) →
    ∀ W : ℝ, 0 ≤ W → (∀ x, Ψ x ≤ W) → (∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) →
    (∫ r in Icc ((2:ℝ)^((d.N:ℝ)-1)) ((2:ℝ)^((d.N:ℝ)+1)), ‖charFun d.measure r‖^2) ≤
      ((2:ℝ)^d.N)^eps*d.inverseShellSupremum n d.N Ψ+((2:ℝ)^d.N)^(-T) := by
  obtain ⟨n,N₀,h₀⟩ := uniform_parent_bound (T := T) hsig hsmall hδ hL heps
  refine ⟨n,N₀,?_⟩
  intro d inst₁ inst₂ hN hsigd hd he hc₁ hc₂ hl₁ hl₂ hU hV hcarry₁ hcarry₂ hsep s hUs hVs hstrong Ψ hΨ hpos hs W hW hΨW hone
  have hsupport : ∀ x, 4 < x → Ψ x = 0 := by
    intro x hx
    by_contra hn
    exact (not_lt_of_ge hx.le) (hs x hn).2
  have hsup := d.inverseShellSupremum_majorizes hd he n d.N Ψ hW hΨW hsupport
  exact h₀ d hN hsigd hd he hc₁ hc₂ hl₁ hl₂ hU hV hcarry₁ hcarry₂ hsep s hUs hVs hstrong
    Ψ hΨ hpos hs W hW hΨW hone _ hsup.1 hsup.2
end RootShellData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.OuterRootEquation21
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory Filter
theorem source_root_sigma_small {δ β kap sig : ℝ} (hδ : δ < 1)
    (hβ : β = δ/10) (hkap : 1000000*kap < β) (hsig : sig < kap/1000) : sig ≤ 1/4 := by
  linarith
namespace RootShellData
public noncomputable def ofOuter (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (m₁ m₂ : ℝ → ℝ) (N : ℕ) (lam₁ lam₂ sig kap : ℝ) (c : ℕ) (U V : DyadicSquare) : RootShellData :=
  ⟨RootEndpointData.ofOuter Q₁ ρ m₁ N lam₁ sig kap c,
    RootEndpointData.ofOuter Q₂ ν m₂ N lam₂ sig kap c,N,sig,U,V⟩
theorem ofOuter_measure (Q₁ Q₂ : DyadicSquare) (ρ ν : Measure Plane)
    (m₁ m₂ : ℝ → ℝ) (N : ℕ) (lam₁ lam₂ sig kap : ℝ) (c : ℕ) (U V : DyadicSquare) :
    (ofOuter Q₁ Q₂ ρ ν m₁ m₂ N lam₁ lam₂ sig kap c U V).measure =
      Measure.map (fun z : Plane × Plane => dist z.1 z.2)
        ((ρ.prod ν).withDensity (fun z => ENNReal.ofReal
          ((dist z.1 z.2)^(-(1/2:ℝ)) *
            (outerEndpointMask Q₁ ρ m₁ N lam₁ sig kap c z.1 (sourceRadialUnit z.2 z.1) *
             outerEndpointMask Q₂ ν m₂ N lam₂ sig kap c z.2 (sourceRadialUnit z.2 z.1))))) := rfl
theorem uniform_outer_equation21 {sig kap δ L eps T : ℝ}
    (hsig : 0 < sig) (hsmall : sig ≤ 1/4) (hkap : 0 < kap)
    (hδ : 0 < δ) (hL : 0 < L) (heps : 0 < eps) :
    ∃ n N₀ : ℕ, ∀ N ≥ N₀,
    ∀ Q₁ Q₂ : DyadicSquare, 0 < Q₁.side → 0 < Q₂.side →
    ∀ ρ ν : Measure Plane, ∀ [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν],
    ∀ (m₁ m₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ) (c : ℕ), 2*c ≤ N →
    ∀ U V : DyadicSquare, 0 < U.side → 0 < V.side →
    (∀ᵐ x ∂ρ, x ∈ U.carrier) → (∀ᵐ y ∂ν, y ∈ V.carrier) →
    (∀ x ∈ U.carrier, ∀ y ∈ V.carrier, δ ≤ dist x y ∧ dist x y ≤ L) →
    ∀ s : ℝ, U.side ≤ s → V.side ≤ s → 100*s ≤ dist U.center V.center →
    ∀ Ψ : ℝ → ℝ, Measurable Ψ → (∀ x, 0 ≤ Ψ x) →
    (∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4) →
    ∀ W : ℝ, 0 ≤ W → (∀ x, Ψ x ≤ W) → (∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) →
    let d := ofOuter Q₁ Q₂ ρ ν m₁ m₂ N lam₁ lam₂ sig kap c U V
    (∫ r in Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1)), ‖charFun d.measure r‖^2) ≤
      ((2:ℝ)^N)^eps*d.inverseShellSupremum n N Ψ+((2:ℝ)^N)^(-T) := by
  obtain ⟨n,N₁,h₁⟩ := uniform_equation21 (T := T) hsig hsmall hδ hL heps
  refine ⟨n,max 1 N₁,?_⟩
  intro N hN Q₁ Q₂ hQ₁ hQ₂ ρ ν instρ instν m₁ m₂ lam₁ lam₂ c hc U V hU hV hcarry₁ hcarry₂ hsep s hUs hVs hstrong Ψ hΨ hpos hs W hW hΨW hone
  let d := ofOuter Q₁ Q₂ ρ ν m₁ m₂ N lam₁ lam₂ sig kap c U V
  let : IsProbabilityMeasure d.left.ρ := by change IsProbabilityMeasure ρ; infer_instance
  let : IsProbabilityMeasure d.right.ρ := by change IsProbabilityMeasure ν; infer_instance
  have hNpos : 0 < N := by have := (le_max_left 1 N₁).trans hN; omega
  have hq := sourcePolicyBlock_pos hNpos hkap
  exact h₁ d ((le_max_right _ _).trans hN) rfl hQ₁ hQ₂
    (outerDescriptorList_card m₁ hq) (outerDescriptorList_card m₂ hq)
    (fun b hb => outerDescriptorList_half m₁ hq hc hb)
    (fun b hb => outerDescriptorList_half m₂ hq hc hb)
    hU hV hcarry₁ hcarry₂ hsep s hUs hVs hstrong Ψ hΨ hpos hs W hW hΨW hone
end RootShellData
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Graphs.OuterRootGraphBound
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ENNReal
theorem uniform_outer_root_graph_bound {lam sig kap eta T : ℝ}
    (hlam : 0 ≤ lam) (hsig : 0 < sig) (hkap : 0 < kap) (hkap1 : kap ≤ 1)
    (hgap : sig < kap/1000) (hloss : 4000*(lam+sig) ≤ 1)
    (heta : 0 < eta) (hT : 0 ≤ T) (n : ℕ)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀,
      ∀ (Q : Fin 2 → DyadicSquare) (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ),
      (∀ l, (Q l).side = 1) → (∀ l, ρ l (Q l).carrierᶜ = 0) →
      100 ≤ dist (Q 0).center (Q 1).center → dist (Q 0).center (Q 1).center ≤ 2000 →
      ∀ B : ℕ, ∀ δ : ℝ, (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l)) →
      ∀ c : ℕ, c+100*sourcePolicyBlock N kap < N → kap*N ≤ (c:ℝ) → 2*c ≤ N →
      let A := fun l (t : ℕ) => mass l t-(t:ℝ)/N
      let d := RootShellData.ofOuter (Q 0) (Q 1) (ρ 0) (ρ 1) (mass 0) (mass 1)
        N lam lam sig kap c (Q 0) (Q 1)
      let bound := ((2:ℝ)^N)^(min (height (A 0) 0 c) (height (A 1) 0 c)-
        (potential (A 0) c N (10*sourcePolicyBlock N kap)+
         potential (A 1) c N (10*sourcePolicyBlock N kap))/2+
        500*kap+10^6*(lam+sig)/kap+4000*(lam+sig)+eta)+((2:ℝ)^N)^(-T)
      (∀ j ∈ Finset.range (n+1), ∀ b ∈ inverseLeibnizTerms j d.indices, ∀ ξ,
        d.inversePhasedHF N Ψ b.2 ξ ≠ ⊤ ∧ (d.inversePhasedHF N Ψ b.2 ξ).toReal ≤ bound) ∧
      d.inverseShellSupremum n N Ψ ≤ bound := by
  classical
  have hJ := sourceSmoothingLevels_pos hsig hkap
  obtain ⟨N₁,hN₁,h₁⟩ := uniform_outer_child_profile_bound hlam hsig hkap hkap1 hgap hloss
    (half_pos heta) (2*n) hΨ hpos hs hone
  obtain ⟨N₂,h₂⟩ := uniform_actual_distance_equation12 hsig
    (by linarith : 10*sig < kap) Real.pi_pos (by linarith [Real.pi_pos])
    (2*n) lam T hlam hT (half_pos heta) hJ hΨ hpos hs
  refine ⟨max N₁ N₂,lt_of_lt_of_le hN₁ (le_max_left _ _),?_⟩
  intro N hN Q ρ mass hQ hcarry hlo hhi B δ hprof c hw hc hc2
  let : ∀ l, IsProbabilityMeasure (ρ l) := fun l => (hprof l).probability
  let q := sourcePolicyBlock N kap
  let J := sourceSmoothingLevels sig kap
  let A := fun l (t : ℕ) => mass l t-(t:ℝ)/N
  let d := RootShellData.ofOuter (Q 0) (Q 1) (ρ 0) (ρ 1) (mass 0) (mass 1)
    N lam lam sig kap c (Q 0) (Q 1)
  have hNpos : 0 < N := lt_of_lt_of_le hN₁ ((le_max_left _ _).trans hN)
  have hq : 0 < q := sourcePolicyBlock_pos hNpos hkap
  have hsigsmall : sig < 1/1000 := lt_of_lt_of_le hgap (by linarith)
  have hbound : ∀ j ∈ Finset.range (n+1), ∀ b ∈ inverseLeibnizTerms j d.indices, ∀ ξ,
      d.inversePhasedHF N Ψ b.2 ξ ≠ ⊤ ∧
      (d.inversePhasedHF N Ψ b.2 ξ).toReal ≤
        ((2:ℝ)^N)^(min (height (A 0) 0 c) (height (A 1) 0 c)-
          (potential (A 0) c N (10*q)+potential (A 1) c N (10*q))/2+
          500*kap+10^6*(lam+sig)/kap+4000*(lam+sig)+eta)+((2:ℝ)^N)^(-T) := by
    intro j hj b hb ξ
    let k : Fin 2 → PolicyDescriptor → ℕ := ![(fun b' => b.2 (.inl b')),(fun b' => b.2 (.inr b'))]
    let h : Fin 2 → Plane → ℂ := fun _ => spatialFourierPhase 1 ξ
    have hh (l : Fin 2) : Measurable (h l) := by unfold h spatialFourierPhase; (have := @OAI.PlanarFalconer.spatialFourierPhase_continuous; fun_prop)
    have hhb (l : Fin 2) (x : Plane) : ‖h l x‖ ≤ 1 := by simp [h,spatialFourierPhase_norm]
    have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
    have hbudget := root_assignment_budgets d.left d.right b.2 (2*n)
      ((inverseLeibnizTerms_budget j d.indices hb).trans (Nat.mul_le_mul_left 2 hjn))
    have hk (l : Fin 2) : ∑ b' ∈ outerDescriptorList (mass l) N q c, k l b' ≤ 2*n := by
      fin_cases l
      · exact hbudget.1
      · exact hbudget.2
    have hchild := h₁ N ((le_max_left _ _).trans hN) Q ρ mass hQ hcarry B δ hprof c hw k hk h hh hhb
    have hcard (l : Fin 2) : (outerDescriptorList (mass l) N q c).card ≤ (N+1)^3+1 :=
      outerDescriptorList_card _ hq
    have hlength (l : Fin 2) (b' : PolicyDescriptor) (hb' : b' ∈ outerDescriptorList (mass l) N q c) :
        descriptorLength (id b') ≤ N/2 := outerDescriptorList_half _ hq hc2 hb'
    have hcR : 2*(c:ℝ) ≤ N := by exact_mod_cast hc2
    have hhalfR : (N/2:ℕ) ≤ (N:ℝ)/2 := by
      have hh' : 2*(N/2) ≤ N := by omega
      have hh'' : 2*((N/2:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast hh'
      linarith
    have hgraph := h₂ N ((le_max_right _ _).trans hN)
      (fun l => outerDescriptorList (mass l) N q c) (fun _ => id) k hcard hk
      (N/2) hlength Q hQ ρ mass B δ hprof 0 h hJ hh hhb 0 c N
      (by omega) hc
      (by simp only [Nat.cast_zero,zero_add]; nlinarith [mul_nonneg (show 0 ≤ 1/1000-sig by linarith) (Nat.cast_nonneg (α := ℝ) N)])
      (by simp only [Nat.cast_zero,zero_add]; nlinarith [mul_nonneg hsig.le (Nat.cast_nonneg (α := ℝ) N)])
      (by simp only [Nat.cast_zero,zero_add]; nlinarith [mul_nonneg hsig.le (Nat.cast_nonneg (α := ℝ) N)])
      (by simp)
      (fun _ => .parallel 0 c) (fun _ => Finset.mem_insert_self _ _)
      (fun _ => by simp) [] [] rfl rfl (by simpa [DyadicSquare.descendant] using hlo) (by simpa [DyadicSquare.descendant] using hhi)
    have hzero (l : Fin 2) : mass l 0 = 0 := (hprof l).zero
    have hleft : spatialPhasedSymbol 1 ξ (d.endpointLeft b.2) =
        inheritedCircleSymbol (outerDescriptorList (mass 0) N q c) id (k 0)
          (Q 0) (ρ 0) (mass 0) N lam sig J 0 (h 0) := by
      funext x dir
      dsimp only [d,RootShellData.ofOuter,RootShellData.endpointLeft,rootLeftSymbol,
        RootEndpointData.ofOuter,RootEndpointData.symbol]
      rw [spatialPhased_inherited]
      simp only [mul_one]
      rfl
    have hright : spatialPhasedSymbol 1 ξ (d.endpointRight b.2) =
        inheritedCircleSymbol (outerDescriptorList (mass 1) N q c) id (k 1)
          (Q 1) (ρ 1) (mass 1) N lam sig J 0 (h 1) := by
      funext x dir
      dsimp only [d,RootShellData.ofOuter,RootShellData.endpointRight,rootRightSymbol,
        RootEndpointData.ofOuter,RootEndpointData.symbol]
      rw [spatialPhased_inherited]
      simp only [mul_one]
      rfl
    have henergy : d.inversePhasedHF N Ψ b.2 ξ =
        sourceParentHF 0 N Ψ (Q 0) (Q 1) (ρ 0) (ρ 1) 1 1
          (inheritedCircleSymbol (outerDescriptorList (mass 0) N q c) id (k 0)
            (Q 0) (ρ 0) (mass 0) N lam sig J 0 (h 0))
          (inheritedCircleSymbol (outerDescriptorList (mass 1) N q c) id (k 1)
            (Q 1) (ρ 1) (mass 1) N lam sig J 0 (h 1)) := by
      unfold RootShellData.inversePhasedHF
      rw [hleft,hright]
      rfl
    dsimp only at hgraph hchild
    simp only [Nat.cast_zero,zero_add,sub_zero,hzero,neg_zero,Real.rpow_zero,
      zero_div,DyadicSquare.descendant] at hgraph
    rw [henergy]
    refine ⟨hgraph.1,hgraph.2.trans ?_⟩
    have hmax := hchild.2 (sourceProductVertices (Q 0) (Q 1) (ρ 0) (ρ 1) [] [] c) (by
      intro row hr
      have hv := sourceProductVertices_subset (Q 0) (Q 1) (ρ 0) (ρ 1) [] [] 0 c rfl rfl hr
      simpa only [Nat.zero_add,Finset.mem_product,mem_dyadicPaths] using hv)
    calc
      _ ≤ ((2:ℝ)^N)^(-A 0 c-A 1 c+min (height (A 0) 0 c) (height (A 1) 0 c)+4000*(lam+sig)+eta/2) *
          ((2:ℝ)^N)^(A 0 c+A 1 c-
            (potential (A 0) c N (10*q)+potential (A 1) c N (10*q))/2+
            500*kap+10^6*(lam+sig)/kap+eta/2)+((2:ℝ)^N)^(-T) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hmax (by positivity)) le_rfl
      _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 2; ring
  refine ⟨hbound,?_⟩
  exact d.inverseShellSupremum_le n N Ψ (by positivity) (fun j hj b hb ξ => (hbound j hj b hb ξ).2)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.NormalizedOuterShell
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ENNReal
theorem separated_unit_roots_distance (Q : Fin 2 → DyadicSquare)
    (hQ : ∀ l, (Q l).side = 1)
    (hlo : 100 ≤ dist (Q 0).center (Q 1).center)
    (hhi : dist (Q 0).center (Q 1).center ≤ 2000)
    (x y : Plane) (hx : x ∈ (Q 0).carrier) (hy : y ∈ (Q 1).carrier) :
    90 ≤ dist x y ∧ dist x y ≤ 2010 := by
  have hx' := (Q 0).dist_center_le_three_quarters (by rw [hQ 0]; norm_num) hx
  have hy' := (Q 1).dist_center_le_three_quarters (by rw [hQ 1]; norm_num) hy
  rw [hQ 0] at hx'
  rw [hQ 1] at hy'
  have hl := dist_triangle4 (Q 0).center x y (Q 1).center
  have hu := dist_triangle4 x (Q 0).center (Q 1).center y
  rw [dist_comm (Q 0).center x] at hl
  rw [dist_comm (Q 1).center y] at hu
  constructor <;> linarith
theorem uniform_normalized_outer_shell {δ β lam sig kap eta : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hβ : β = δ/10)
    (hlam : 0 ≤ lam) (hlamδ : lam < δ/1000) (hsig : 0 < sig)
    (hkap : 0 < kap) (hkapβ : 1000000*kap < β) (hgap : sig < kap/1000)
    (hloss : 4000*(lam+sig) ≤ 1) (heta : 0 < eta)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀,
      ∀ (Q : Fin 2 → DyadicSquare) (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ),
      (∀ l, (Q l).side = 1) → (∀ l, ρ l (Q l).carrierᶜ = 0) →
      100 ≤ dist (Q 0).center (Q 1).center → dist (Q 0).center (Q 1).center ≤ 2000 →
      ∀ B : ℕ, (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l)) →
      let c := outerEntry (mass 0) (mass 1) N β
      let d := RootShellData.ofOuter (Q 0) (Q 1) (ρ 0) (ρ 1) (mass 0) (mass 1)
        N lam lam sig kap c (Q 0) (Q 1)
      (∫ r in Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1)), ‖charFun d.measure r‖^2) ≤
        ((2:ℝ)^N)^(-β+500*kap+10^6*(lam+sig)/kap+4000*(lam+sig)+5*lam+eta) := by
  have hβpos : 0 < β := by rw [hβ]; positivity
  have hβsmall : β < 1 := by linarith
  have hkap1 : kap ≤ 1 := by linarith
  obtain ⟨n,N₁,h₁⟩ := RootShellData.uniform_outer_equation21 (δ := 90) (L := 2010) (T := 10)
    hsig (source_root_sigma_small hδ1 hβ hkapβ hgap) hkap (by norm_num) (by norm_num)
    (by positivity : 0 < eta/8)
  obtain ⟨N₂,hN₂,h₂⟩ := uniform_outer_root_graph_bound hlam hsig hkap hkap1 hgap hloss
    (by positivity : 0 < eta/8) (by norm_num : (0:ℝ) ≤ 10) n hΨ hpos hs hone
  obtain ⟨N₃,hN₃⟩ := exists_nat_ge (max (8/eta) (2/β))
  obtain ⟨N₄,h₄⟩ := fixed_constant_absorbed (half_pos heta) (3:ℝ)
  refine ⟨max 400 (max N₁ (max N₂ (max N₃ N₄))),by omega,?_⟩
  intro N hN Q ρ mass hQ hcarry hlo hhi B hprof
  have hN400 : 400 ≤ N := by omega
  have hN₁' : N₁ ≤ N := by omega
  have hN₂' : N₂ ≤ N := by omega
  have hN₃' : N₃ ≤ N := by omega
  have hN₄' : N₄ ≤ N := by omega
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hentry : 2 ≤ β*(N:ℝ) := by
    have he := (le_max_right (8/eta) (2/β)).trans (hN₃.trans (Nat.cast_le.mpr hN₃'))
    have he' := (div_le_iff₀ hβpos).mp he
    linarith
  have hsmallN : 2/(N:ℝ) ≤ eta/4 := by
    have he := (le_max_left (8/eta) (2/β)).trans (hN₃.trans (Nat.cast_le.mpr hN₃'))
    have he' := (div_le_iff₀ heta).mp he
    apply (div_le_iff₀ hNpos).mpr
    linarith
  obtain ⟨hcN,hclo,hchi,hkc,hc2,hw,htail,hgain⟩ := outer_entry_profile_bounds
    hδ hδ1 hβ hlam hlamδ hkap hkapβ N hN400 hentry Q ρ mass B hprof
  let : ∀ l, IsProbabilityMeasure (ρ l) := fun l => (hprof l).probability
  have hQpos (l : Fin 2) : 0 < (Q l).side := by rw [hQ l]; norm_num
  have hcarry' (l : Fin 2) : ∀ᵐ x ∂ρ l, x ∈ (Q l).carrier := ae_iff.mpr (hcarry l)
  obtain ⟨W,hW,hWbound⟩ := continuous_supported_bump_bound hΨ.continuous hs
  let c := outerEntry (mass 0) (mass 1) N β
  let A := fun l (t : ℕ) => mass l t-(t:ℝ)/N
  let d := RootShellData.ofOuter (Q 0) (Q 1) (ρ 0) (ρ 1) (mass 0) (mass 1)
    N lam lam sig kap c (Q 0) (Q 1)
  have hconv := h₁ N hN₁' (Q 0) (Q 1) (hQpos 0) (hQpos 1) (ρ 0) (ρ 1)
    (mass 0) (mass 1) lam lam c hc2 (Q 0) (Q 1) (hQpos 0) (hQpos 1)
    (hcarry' 0) (hcarry' 1) (fun x hx y hy => separated_unit_roots_distance Q hQ hlo hhi x y hx hy)
    1 (by rw [hQ 0]) (by rw [hQ 1]) (by simpa using hlo)
    Ψ hΨ.continuous.measurable hpos hs W hW (fun x => (le_abs_self _).trans (hWbound x)) hone
  have hgraph := (h₂ N hN₂' Q ρ mass hQ hcarry hlo hhi B δ hprof c hw hkc hc2).2
  let loss := 500*kap+10^6*(lam+sig)/kap+4000*(lam+sig)+5*lam
  let g := min (height (A 0) 0 c) (height (A 1) 0 c)-
    (potential (A 0) c N (10*sourcePolicyBlock N kap)+
     potential (A 1) c N (10*sourcePolicyBlock N kap))/2+
    500*kap+10^6*(lam+sig)/kap+4000*(lam+sig)+eta/8
  have hloss0 : 0 ≤ loss := by dsimp only [loss]; positivity
  have hexp : eta/8+g ≤ -β+loss+eta/2 := by dsimp only [g,loss]; linarith
  have hmain : ((2:ℝ)^N)^(eta/8)*((2:ℝ)^N)^g ≤ ((2:ℝ)^N)^(-β+loss+eta/2) := by
    rw [← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hexp
  have herr₁ : ((2:ℝ)^N)^(eta/8)*((2:ℝ)^N)^(-10:ℝ) ≤ ((2:ℝ)^N)^(-β+loss+eta/2) := by
    rw [← Real.rpow_add (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
  have herr₂ : ((2:ℝ)^N)^(-10:ℝ) ≤ ((2:ℝ)^N)^(-β+loss+eta/2) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
  change (∫ r in Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1)), ‖charFun d.measure r‖^2) ≤ _
  calc
    _ ≤ ((2:ℝ)^N)^(eta/8)*d.inverseShellSupremum n N Ψ+((2:ℝ)^N)^(-10:ℝ) := hconv
    _ ≤ ((2:ℝ)^N)^(eta/8)*(((2:ℝ)^N)^g+((2:ℝ)^N)^(-10:ℝ))+((2:ℝ)^N)^(-10:ℝ) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hgraph (by positivity)) le_rfl
    _ ≤ 3*((2:ℝ)^N)^(-β+loss+eta/2) := by rw [mul_add]; linarith
    _ ≤ ((2:ℝ)^N)^(eta/2)*((2:ℝ)^N)^(-β+loss+eta/2) :=
      mul_le_mul_of_nonneg_right (h₄ N hN₄') (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; dsimp only [loss]; ring
theorem uniform_normalized_equation27 {δ β lam sig kap : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hβ : β = δ/10)
    (hlam : 0 < lam) (hlamδ : lam < δ/1000) (hsig : 0 < sig)
    (hkap : 0 < kap) (hkapβ : 1000000*kap < β) (hgap : sig < kap/1000)
    (hratio : 10000000*(lam+sig)/kap < β/100)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀,
      ∀ (Q : Fin 2 → DyadicSquare) (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ),
      (∀ l, (Q l).side = 1) → (∀ l, ρ l (Q l).carrierᶜ = 0) →
      100 ≤ dist (Q 0).center (Q 1).center → dist (Q 0).center (Q 1).center ≤ 2000 →
      ∀ B : ℕ, (∀ l, RegularizedProfileData (Q l) (ρ l) N B δ lam (mass l)) →
      let c := outerEntry (mass 0) (mass 1) N β
      let d := RootShellData.ofOuter (Q 0) (Q 1) (ρ 0) (ρ 1) (mass 0) (mass 1)
        N lam lam sig kap c (Q 0) (Q 1)
      (∫ r in Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1)), ‖charFun d.measure r‖^2) ≤
        ((2:ℝ)^N)^(-β/2) := by
  have hβpos : 0 < β := by rw [hβ]; positivity
  have hkap1 : kap < 1 := by linarith
  have hloss := parameter_loss_bound hβpos hkap hkap1 hlam.le hsig.le hkapβ hratio
  have hh := source_parameter_recursion_hierarchy hδ1 hlam hsig hkap
    (by norm_num [hβ] at hkapβ ⊢; exact hkapβ) hgap (by norm_num [hβ] at hratio ⊢; exact hratio)
  let loss := 500*kap+10^6*(lam+sig)/kap+4000*(lam+sig)+5*lam
  have he : 0 < β/2-loss := by
    apply sub_pos.mpr
    dsimp only [loss]
    norm_num
    exact hloss
  obtain ⟨N₀,hN₀,h₀⟩ := uniform_normalized_outer_shell hδ hδ1 hβ hlam.le hlamδ hsig
    hkap hkapβ hgap hh.2.2.2.2.2.le he hΨ hpos hs hone
  refine ⟨N₀,hN₀,?_⟩
  intro N hN Q ρ mass hQ hcarry hlo hhi B hprof
  have hb := h₀ N hN Q ρ mass hQ hcarry hlo hhi B hprof
  apply hb.trans_eq
  congr 1
  dsimp only [loss]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.IndependentClassEquation27
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ENNReal
theorem uniform_independent_class_equation27 {δ β lam sig kap : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hβ : β = δ/10)
    (hlam : 0 < lam) (hlamδ : lam < δ/1000) (hsig : 0 < sig)
    (hkap : 0 < kap) (hkapβ : 1000000*kap < β) (hgap : sig < kap/1000)
    (hratio : 10000000*(lam+sig)/kap < β/100)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀,
      ∀ (Q : Fin 2 → DyadicSquare) (ρ : Fin 2 → Measure Plane) (mass : Fin 2 → ℝ → ℝ),
      (∀ l, (Q l).side = 1) → (∀ l, ρ l (Q l).carrierᶜ = 0) →
      100 ≤ dist (Q 0).center (Q 1).center → dist (Q 0).center (Q 1).center ≤ 2000 →
      ∀ B : Fin 2 → ℕ, (∀ l, 0 < B l) →
      (∀ l, RegularizedProfileData (Q l) (ρ l) N (B l) δ lam (mass l)) →
      let c := outerEntry (mass 0) (mass 1) N β
      let d := RootShellData.ofOuter (Q 0) (Q 1) (ρ 0) (ρ 1) (mass 0) (mass 1)
        N lam lam sig kap c (Q 0) (Q 1)
      (∫ r in Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1)), ‖charFun d.measure r‖^2) ≤
        ((2:ℝ)^N)^(-β/2) := by
  obtain ⟨N₀,hN₀,h₀⟩ := uniform_normalized_equation27 hδ hδ1 hβ hlam hlamδ hsig
    hkap hkapβ hgap hratio hΨ hpos hs hone
  refine ⟨N₀,hN₀,?_⟩
  intro N hN Q ρ mass hQ hcarry hlo hhi B hB hprof
  exact h₀ N hN Q ρ mass hQ hcarry hlo hhi 1 (fun l => (hprof l).unitBlocks (hB l))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ActualClassMass
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
public noncomputable def actualClassMass (Q : DyadicSquare) (μ : Measure Plane) (N B : ℕ) (T : List ℕ) : ℝ≥0 :=
  (μ (actualClassDomain Q μ N B T)).toNNReal
theorem coe_actualClassMass (Q : DyadicSquare) (μ : Measure Plane) [IsFiniteMeasure μ]
    (N B : ℕ) (T : List ℕ) :
    (actualClassMass Q μ N B T : ENNReal) = μ (actualClassDomain Q μ N B T) :=
  ENNReal.coe_toNNReal (measure_ne_top μ _)
public instance actualClassMeasure_instFinite (Q : DyadicSquare) (μ : Measure Plane) [IsFiniteMeasure μ]
    (N B : ℕ) (T : List ℕ) : IsFiniteMeasure (actualClassMeasure Q μ N B T) := by
  constructor
  change (normalizedClass Q μ (regularizationLeaves Q μ N) (regularizationLabel Q μ N B) T) univ < ∞
  rw [normalizedClass_apply,univ_inter]
  change (μ (actualClassDomain Q μ N B T))⁻¹ * μ (actualClassDomain Q μ N B T) < ∞
  by_cases h : μ (actualClassDomain Q μ N B T) = 0
  · simp [h]
  · rw [ENNReal.inv_mul_cancel h (measure_ne_top μ _)]
    exact ENNReal.one_lt_top
theorem actualClassMass_smul_measure (Q : DyadicSquare) (μ : Measure Plane) [IsFiniteMeasure μ]
    (N B : ℕ) (T : List ℕ) :
    actualClassMass Q μ N B T • actualClassMeasure Q μ N B T =
      μ.restrict (actualClassDomain Q μ N B T) := by
  rw [ENNReal.smul_def,coe_actualClassMass]
  simp only [actualClassMeasure,normalizedClass,classMeasure,Measure.restrict_apply_univ]
  change μ (actualClassDomain Q μ N B T) •
    ((μ (actualClassDomain Q μ N B T))⁻¹ • μ.restrict (actualClassDomain Q μ N B T)) = _
  by_cases h : μ (actualClassDomain Q μ N B T) = 0
  · rw [h,zero_smul,Measure.restrict_eq_zero.mpr h]
  · rw [smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top μ _),one_smul]
theorem actualClassMass_sum_le_one (Q : DyadicSquare) (hQ : 0 < Q.side)
    (μ : Measure Plane) [IsProbabilityMeasure μ] (N B : ℕ) (t : ENNReal) :
    (∑ T ∈ retainedClassLabels Q μ N B t, (actualClassMass Q μ N B T : ℝ)) ≤ 1 := by
  have h := retainedClass_mass_sum_le_one Q hQ μ N B t
  simp only [classMeasure,Measure.restrict_apply_univ] at h
  change (∑ T ∈ retainedClassLabels Q μ N B t, μ (actualClassDomain Q μ N B T)) ≤ 1 at h
  simp_rw [← coe_actualClassMass Q μ N B] at h
  exact_mod_cast h
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.TwoRootClassMixture
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
public noncomputable def twoRootClassCoefficient (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (N B₀ B₁ : ℕ) (a : List ℕ × List ℕ) : ℝ≥0 :=
  actualClassMass Q₀ μ N B₀ a.1 * actualClassMass Q₁ ν N B₁ a.2
public noncomputable def twoRootClassMeasure (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ)
    (a : List ℕ × List ℕ) : Measure ℝ :=
  (RootShellData.ofOuter Q₀ Q₁ (actualClassMeasure Q₀ μ N B₀ a.1)
    (actualClassMeasure Q₁ ν N B₁ a.2) (m₀ a.1) (m₁ a.2)
    N lam lam sig kap (outerEntry (m₀ a.1) (m₁ a.2) N β) Q₀ Q₁).measure
theorem twoRootClassMeasure_mask (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    (m₀ m₁ : List ℕ → ℝ → ℝ) (N B₀ B₁ : ℕ) (lam sig kap β : ℝ)
    (a : List ℕ × List ℕ) :
    twoRootClassMeasure Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a =
      (((actualClassMeasure Q₀ μ N B₀ a.1).prod (actualClassMeasure Q₁ ν N B₁ a.2)).withDensity
        (fun z => distanceWeight z * twoRootPairMask Q₀ Q₁ (actualClassMeasure Q₀ μ N B₀ a.1)
          (actualClassMeasure Q₁ ν N B₁ a.2) (m₀ a.1) (m₁ a.2) N lam sig kap β z)).map
            (fun z => dist z.1 z.2) := by
  unfold twoRootClassMeasure
  rw [RootShellData.ofOuter_measure]
  congr 2
  funext z
  simp only [twoRootPairMask,distanceWeight,outerEndpointMask_radial_swap]
  simp only [neg_div]
  exact ENNReal.ofReal_mul (Real.rpow_nonneg (dist_nonneg : 0 ≤ dist z.1 z.2) _)
theorem twoRootClassCoefficient_sum_le_one (Q₀ Q₁ : DyadicSquare)
    (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side) (μ ν : Measure Plane)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (N B₀ B₁ : ℕ) (lam : ℝ) :
    (∑ a ∈ retainedRootPairs Q₀ Q₁ μ ν N B₀ B₁ lam,
      (twoRootClassCoefficient Q₀ Q₁ μ ν N B₀ B₁ a : ℝ)) ≤ 1 := by
  have h₀ := actualClassMass_sum_le_one Q₀ hQ₀ μ N B₀ (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
  have h₁ := actualClassMass_sum_le_one Q₁ hQ₁ ν N B₁ (ENNReal.ofReal (((2:ℝ)^N)^(-lam)))
  simp only [retainedRootPairs,twoRootClassCoefficient,NNReal.coe_mul]
  rw [Finset.product_eq_sprod,Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  exact (mul_le_mul h₀ h₁ (Finset.sum_nonneg (fun _ _ => NNReal.coe_nonneg _)) zero_le_one).trans_eq (mul_one 1)
theorem twoRootClassCoefficient_prod (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (N B₀ B₁ : ℕ) (a : List ℕ × List ℕ) :
    twoRootClassCoefficient Q₀ Q₁ μ ν N B₀ B₁ a •
      (actualClassMeasure Q₀ μ N B₀ a.1).prod (actualClassMeasure Q₁ ν N B₁ a.2) =
        (μ.prod ν).restrict (actualClassDomain Q₀ μ N B₀ a.1 ×ˢ actualClassDomain Q₁ ν N B₁ a.2) := by
  rw [← Measure.prod_restrict,← actualClassMass_smul_measure Q₀ μ N B₀ a.1,
    ← actualClassMass_smul_measure Q₁ ν N B₁ a.2,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  rfl
theorem twoRootClassCoefficient_measure (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (m₀ m₁ : List ℕ → ℝ → ℝ)
    (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) (a : List ℕ × List ℕ) :
    twoRootClassCoefficient Q₀ Q₁ μ ν N B₀ B₁ a •
      twoRootClassMeasure Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a =
        ((μ.prod ν).withDensity (fun z => distanceWeight z *
          twoRootRetainedMask Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a z)).map
            (fun z => dist z.1 z.2) := by
  rw [twoRootClassMeasure_mask,
    ← _oai_Measure_map_smul _ (continuous_fst.dist continuous_snd).measurable.aemeasurable]
  congr 1
  rw [ENNReal.smul_def,← withDensity_smul_measure,← ENNReal.smul_def,twoRootClassCoefficient_prod]
  rw [← withDensity_indicator ((measurableSet_actualClassDomain ..).prod (measurableSet_actualClassDomain ..))]
  congr 1
  funext z
  classical
  unfold twoRootRetainedMask
  by_cases h : z ∈ actualClassDomain Q₀ μ N B₀ a.1 ×ˢ actualClassDomain Q₁ ν N B₁ a.2
  · simp only [Set.indicator_of_mem h]
  · simp only [Set.indicator_of_notMem h,mul_zero]
theorem restoredTwoRootCandidate_eq_sum (Q₀ Q₁ : DyadicSquare) (μ ν : Measure Plane)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (m₀ m₁ : List ℕ → ℝ → ℝ)
    (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) :
    restoredTwoRootCandidate Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β =
      ∑ a ∈ retainedRootPairs Q₀ Q₁ μ ν N B₀ B₁ lam,
        twoRootClassCoefficient Q₀ Q₁ μ ν N B₀ B₁ a •
          twoRootClassMeasure Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a := by
  simp_rw [twoRootClassCoefficient_measure]
  unfold restoredTwoRootCandidate restoredTwoRootMask
  simp_rw [Finset.mul_sum]
  rw [← Measure.map_finset_sum (by (have := @OAI.PlanarFalconer.measurable_twoRootRetainedMask; have := @OAI.PlanarFalconer.measurable_restoredTwoRootMask; fun_prop))]
  congr 1
  ext S hS
  simp only [withDensity_apply _ hS,Measure.finsetSum_apply]
  exact lintegral_finsetSum _ (fun a _ =>
    (show Measurable distanceWeight by unfold distanceWeight; (have := @OAI.PlanarFalconer.measurable_twoRootRetainedMask; have := @OAI.PlanarFalconer.measurable_restoredTwoRootMask; fun_prop)).mul
      (measurable_twoRootRetainedMask ..))
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.TwoRootMixtureFinite
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem twoRootClassMeasure_isFinite (Q₀ Q₁ : DyadicSquare)
    (hQ₀ : 0 < Q₀.side) (hQ₁ : 0 < Q₁.side) (μ ν : Measure Plane)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (m₀ m₁ : List ℕ → ℝ → ℝ)
    (N B₀ B₁ : ℕ) (lam sig kap β : ℝ) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x ∈ Q₀.carrier, ∀ y ∈ Q₁.carrier, r ≤ dist x y)
    (a : List ℕ × List ℕ) :
    IsFiniteMeasure (twoRootClassMeasure Q₀ Q₁ μ ν m₀ m₁ N B₀ B₁ lam sig kap β a) := by
  have hx : ∀ᵐ x ∂actualClassMeasure Q₀ μ N B₀ a.1, x ∈ Q₀.carrier :=
    actualClassMeasure_carry Q₀ hQ₀ μ N B₀ a.1
  have hy : ∀ᵐ y ∂actualClassMeasure Q₁ ν N B₁ a.2, y ∈ Q₁.carrier :=
    actualClassMeasure_carry Q₁ hQ₁ ν N B₁ a.2
  dsimp only [twoRootClassMeasure,RootShellData.ofOuter,RootShellData.measure,RootEndpointData.ofOuter]
  apply rootWeightedDistance_isFinite _ _ N sig hQ₀ hQ₁ hr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
    Measure.quasiMeasurePreserving_snd.ae hy] with z hz₀ hz₁
  exact hsep z.1 hz₀ z.2 hz₁
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.ShellMixtures
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ENNReal NNReal
theorem norm_weighted_sum_sq_le {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0) (z : ι → ℂ)
    (hc : (∑ i ∈ s, (c i : ℝ)) ≤ 1) :
    ‖∑ i ∈ s, (c i : ℝ) • z i‖^2 ≤ ∑ i ∈ s, (c i : ℝ) * ‖z i‖^2 := by
  have hn : ‖∑ i ∈ s, (c i : ℝ) • z i‖ ≤ ∑ i ∈ s, (c i : ℝ)*‖z i‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)] using
      norm_sum_le s (fun i => (c i : ℝ) • z i)
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f := fun i => (c i : ℝ)) (g := fun i => (c i : ℝ)*‖z i‖^2)
    (r := fun i => (c i : ℝ)*‖z i‖)
    (fun _ _ => NNReal.coe_nonneg _) (fun _ _ => by positivity)
    (fun _ _ => by nlinarith)
  have hg : 0 ≤ ∑ i ∈ s, (c i : ℝ)*‖z i‖^2 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hsq : ‖∑ i ∈ s, (c i : ℝ) • z i‖^2 ≤ (∑ i ∈ s, (c i : ℝ)*‖z i‖)^2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2
  exact hsq.trans (hs.trans (by nlinarith))
theorem charFun_weighted_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0)
    (τ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (τ i)] (r : ℝ) :
    charFun (∑ i ∈ s, c i • τ i) r = ∑ i ∈ s, (c i : ℝ) • charFun (τ i) r := by
  simp only [charFun_eq_integral_innerProbChar]
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i hi
    exact integral_smul_nnreal_measure _ _
  · intro i hi
    exact (BoundedContinuousFunction.innerProbChar r).integrable _
theorem shellEnergy_weighted_sum_le {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0)
    (τ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (τ i)] (N : ℕ)
    (hc : (∑ i ∈ s, (c i : ℝ)) ≤ 1) :
    shellEnergy (∑ i ∈ s, c i • τ i) N ≤ ∑ i ∈ s, (c i : ℝ)*shellEnergy (τ i) N := by
  have hi : IntegrableOn (fun r => ∑ i ∈ s, (c i : ℝ)*‖charFun (τ i) r‖^2) (dyadicShell N) volume :=
    integrable_finsetSum s (fun i _ => (shell_energy_integrable (τ i) N).const_mul _)
  have hpoint (r : ℝ) : ‖charFun (∑ i ∈ s, c i • τ i) r‖^2 ≤
      ∑ i ∈ s, (c i : ℝ)*‖charFun (τ i) r‖^2 := by
    rw [charFun_weighted_sum]
    exact norm_weighted_sum_sq_le s c _ hc
  unfold shellEnergy
  calc
    _ ≤ ∫ r in dyadicShell N, ∑ i ∈ s, (c i : ℝ)*‖charFun (τ i) r‖^2 :=
      integral_mono (shell_energy_integrable _ N) hi hpoint
    _ = _ := by
      rw [integral_finsetSum s (fun i _ => (shell_energy_integrable (τ i) N).const_mul _)]
      simp_rw [integral_const_mul]
theorem shellEnergy_weighted_sum_uniform {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0)
    (τ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (τ i)] (N : ℕ)
    (hc : (∑ i ∈ s, (c i : ℝ)) ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hτ : ∀ i ∈ s, shellEnergy (τ i) N ≤ C) :
    shellEnergy (∑ i ∈ s, c i • τ i) N ≤ C := by
  apply (shellEnergy_weighted_sum_le s c τ N hc).trans
  calc
    _ ≤ ∑ i ∈ s, (c i : ℝ)*C := Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (hτ i hi) (NNReal.coe_nonneg _))
    _ = (∑ i ∈ s, (c i : ℝ))*C := (Finset.sum_mul ..).symm
    _ ≤ C := by nlinarith
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.TwoSidedShell
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
theorem shellEnergy_eq_twice_positive (μ : Measure ℝ) [IsFiniteMeasure μ] (N : ℕ) :
    shellEnergy μ N = 2 *
      ∫ r in Icc ((2:ℝ)^((N:ℝ)-1)) ((2:ℝ)^((N:ℝ)+1)), ‖charFun μ r‖^2 := by
  let a := (2:ℝ)^((N:ℝ)-1)
  let b := (2:ℝ)^((N:ℝ)+1)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hsets : dyadicShell N = Icc a b ∪ Icc (-b) (-a) := by
    ext r
    change (a ≤ |r| ∧ |r| ≤ b) ↔ (a ≤ r ∧ r ≤ b) ∨ (-b ≤ r ∧ r ≤ -a)
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h]
      constructor
      · exact Or.inl
      · rintro (h | h)
        · exact h
        · exfalso; linarith
    · rw [abs_of_nonpos h]
      constructor
      · intro h; right; constructor <;> linarith
      · rintro (h | h)
        · exfalso; linarith
        · constructor <;> linarith
  have hdis : Disjoint (Icc a b) (Icc (-b) (-a)) := by
    apply Set.disjoint_left.mpr
    intro r h₀ h₁
    have := h₀.1
    have := h₁.2
    linarith
  have hi (c d : ℝ) : IntegrableOn (fun r => ‖charFun μ r‖^2) (Icc c d) :=
    (continuous_charFun.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hneg : (∫ r in Icc (-b) (-a), ‖charFun μ r‖^2) =
      ∫ r in Icc a b, ‖charFun μ r‖^2 := by
    have hemb : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    have h := hemb.setIntegral_map
      (μ := (volume : Measure ℝ)) (fun r => ‖charFun μ r‖^2) (Icc (-b) (-a))
    rw [Measure.map_neg_eq_self] at h
    have hp : (fun x : ℝ => -x) ⁻¹' Icc (-b) (-a) = Icc a b := by
      ext x
      simp only [mem_preimage,mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    simpa only [hp,fourier_energy_even] using h
  rw [shellEnergy,hsets,setIntegral_union hdis measurableSet_Icc (hi a b) (hi (-b) (-a)),hneg]
  ring
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.TwoRootShellDecay
section
namespace OAI
namespace PlanarFalconer
open Set MeasureTheory
open scoped ContDiff ENNReal
theorem uniform_two_root_shell_decay {δ β lam sig kap : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hβ : β = δ/10)
    (hlam : 0 < lam) (hlamδ : lam < δ/1000) (hsig : 0 < sig)
    (hkap : 0 < kap) (hkapβ : 1000000*kap < β) (hgap : sig < kap/1000)
    (hratio : 10000000*(lam+sig)/kap < β/100)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀,
      ∀ Q : Fin 2 → DyadicSquare, (∀ l, (Q l).side = 1) →
      100 ≤ dist (Q 0).center (Q 1).center → dist (Q 0).center (Q 1).center ≤ 2000 →
      ∀ μ ν : Measure Plane, ∀ [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀ H₀ H₁ : ℕ, 0 < H₀ → 0 < H₁ → H₀ ≤ N → H₁ ≤ N →
      ∀ m₀ m₁ : List ℕ → ℝ → ℝ,
      ActualClassFamily (Q 0) μ N H₀ δ lam sig m₀ → ActualClassFamily (Q 1) ν N H₁ δ lam sig m₁ →
      shellEnergy (restoredTwoRootCandidate (Q 0) (Q 1) μ ν m₀ m₁ N (N/H₀) (N/H₁) lam sig kap β) N ≤
        2*((2:ℝ)^N)^(-β/2) := by
  obtain ⟨N₀,hN₀,h₀⟩ := uniform_independent_class_equation27 hδ hδ1 hβ hlam hlamδ hsig
    hkap hkapβ hgap hratio hΨ hpos hs hone
  refine ⟨N₀,hN₀,?_⟩
  intro N hN Q hQ hlo hhi μ ν instμ instν H₀ H₁ hH₀ hH₁ hNH₀ hNH₁ m₀ m₁ hf₀ hf₁
  have hQ₀ : 0 < (Q 0).side := by rw [hQ 0]; norm_num
  have hQ₁ : 0 < (Q 1).side := by rw [hQ 1]; norm_num
  have hsep : ∀ x ∈ (Q 0).carrier, ∀ y ∈ (Q 1).carrier, 90 ≤ dist x y :=
    fun x hx y hy => (separated_unit_roots_distance Q hQ hlo hhi x y hx hy).1
  let : ∀ classPair : List ℕ × List ℕ, IsFiniteMeasure
      (twoRootClassMeasure (Q 0) (Q 1) μ ν m₀ m₁ N (N/H₀) (N/H₁) lam sig kap β classPair) :=
    fun classPair => twoRootClassMeasure_isFinite (Q 0) (Q 1) hQ₀ hQ₁ μ ν
      m₀ m₁ N (N/H₀) (N/H₁) lam sig kap β (by norm_num : (0:ℝ) < 90) hsep classPair
  rw [restoredTwoRootCandidate_eq_sum]
  apply shellEnergy_weighted_sum_uniform _ _ _ N
    (twoRootClassCoefficient_sum_le_one (Q 0) (Q 1) hQ₀ hQ₁ μ ν N (N/H₀) (N/H₁) lam) (by positivity)
  intro a ha
  have ha := Finset.mem_product.mp ha
  let ρ : Fin 2 → Measure Plane := ![actualClassMeasure (Q 0) μ N (N/H₀) a.1,
    actualClassMeasure (Q 1) ν N (N/H₁) a.2]
  let mass : Fin 2 → ℝ → ℝ := ![m₀ a.1,m₁ a.2]
  let B : Fin 2 → ℕ := ![N/H₀,N/H₁]
  have hcarry (l : Fin 2) : ρ l (Q l).carrierᶜ = 0 := by
    fin_cases l
    · exact actualClassMeasure_carry (Q 0) hQ₀ μ N (N/H₀) a.1
    · exact actualClassMeasure_carry (Q 1) hQ₁ ν N (N/H₁) a.2
  have hB (l : Fin 2) : 0 < B l := by
    fin_cases l
    · exact Nat.div_pos hNH₀ hH₀
    · exact Nat.div_pos hNH₁ hH₁
  have hp (l : Fin 2) : RegularizedProfileData (Q l) (ρ l) N (B l) δ lam (mass l) := by
    fin_cases l
    · exact (hf₀.profiles a.1 ha.1).1
    · exact (hf₁.profiles a.2 ha.2).1
  have hpair := h₀ N hN Q ρ mass hQ hcarry hlo hhi B hB hp
  rw [shellEnergy_eq_twice_positive]
  exact mul_le_mul_of_nonneg_left hpair (by norm_num)
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.TwoRootApproximations
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ContDiff ENNReal
theorem dyadic_negative_power (e : ℝ) (N : ℕ) :
    ((2:ℝ)^N)^(-e) = (2:ℝ)^(-e*(N:ℝ)) := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring
theorem hasShellApproximations_of_eventual (τ : FiniteMeasure ℝ)
    {eta gamma Ctv Cshell : ℝ} (heta : 0 < eta) (hgamma : 0 < gamma)
    (hCtv : 0 < Ctv) (hCshell : 0 < Cshell) (N₀ : ℕ)
    (h : ∀ N ≥ N₀, ∃ σ : FiniteMeasure ℝ,
      variationDistance τ σ ≤ ENNReal.ofReal (Ctv*(2:ℝ)^(-eta*(N:ℝ))) ∧
        shellEnergy σ N ≤ Cshell*(2:ℝ)^(-gamma*(N:ℝ))) :
    HasShellApproximations τ := by
  classical
  let σ : ℕ → FiniteMeasure ℝ := fun N => if hn : N₀ ≤ N then Classical.choose (h N hn) else 0
  refine ⟨σ,eta,gamma,Ctv,Cshell,heta,hgamma,hCtv,hCshell,N₀,?_⟩
  intro N hN
  dsimp only [σ]
  rw [dif_pos hN]
  exact Classical.choose_spec (h N hN)
theorem two_root_has_shell_approximations (Q : Fin 2 → DyadicSquare)
    (hQ : ∀ l, (Q l).side = 1)
    (hlo : 100 ≤ dist (Q 0).center (Q 1).center) (hhi : dist (Q 0).center (Q 1).center ≤ 2000)
    (μ ν : ProbabilityMeasure Plane) (hμQ : (μ:Measure Plane) (Q 0).carrierᶜ = 0)
    (hνQ : (ν:Measure Plane) (Q 1).carrierᶜ = 0)
    {δ β lam sig kap C₀ C₁ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hβ : β = δ/10)
    (hlam : 0 < lam) (hlamδ : lam < δ/1000) (hsig : 0 < sig)
    (hkap : 0 < kap) (hkapβ : 1000000*kap < β) (hgap : sig < kap/1000)
    (hratio : 10000000*(lam+sig)/kap < β/100)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hball₀ : ∀ x : Plane, ∀ r > 0, (μ:Measure Plane) (ball x r) ≤ ENNReal.ofReal (C₀*r^(1+δ)))
    (hball₁ : ∀ x : Plane, ∀ r > 0, (ν:Measure Plane) (ball x r) ≤ ENNReal.ofReal (C₁*r^(1+δ)))
    {p q : ℝ} (hpq : p.HolderConjugate q) {K : ENNReal} (hK : K ≠ ⊤)
    (hμrad : ∀ᵐ x ∂(μ:Measure Plane), sourceDensityNorm p ((ν:Measure Plane).map (sourceRadialUnit x)) ≤ K)
    (hνrad : ∀ᵐ y ∂(ν:Measure Plane), sourceDensityNorm p ((μ:Measure Plane).map (sourceRadialUnit y)) ≤ K)
    {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (hpos : ∀ x, 0 ≤ Ψ x)
    (hs : ∀ x, Ψ x ≠ 0 → x ∈ Ioo (1/4:ℝ) 4)
    (hone : ∀ x ∈ Icc (1/2:ℝ) 2, 1 ≤ Ψ x) :
    ∃ hτ : IsFiniteMeasure (weightedDistance ((μ:Measure Plane).prod ν)),
      HasShellApproximations ⟨weightedDistance ((μ:Measure Plane).prod ν),hτ⟩ := by
  have hQ₀ : 0 < (Q 0).side := by rw [hQ 0]; norm_num
  have hQ₁ : 0 < (Q 1).side := by rw [hQ 1]; norm_num
  have hsep : ∀ᵐ z ∂(μ:Measure Plane).prod (ν:Measure Plane), 90 ≤ dist z.1 z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμQ,
      Measure.quasiMeasurePreserving_snd.ae hνQ] with z hx hy
    exact (separated_unit_roots_distance Q hQ hlo hhi z.1 z.2 hx hy).1
  let := weightedProductInput_finite (μ:Measure Plane) (ν:Measure Plane) (by norm_num : (0:ℝ) < 90) hsep
  let τ : FiniteMeasure ℝ := ⟨weightedDistance ((μ:Measure Plane).prod ν),inferInstance⟩
  refine ⟨inferInstance,?_⟩
  change HasShellApproximations τ
  obtain ⟨H₀,N₀,hH₀,_,hf₀⟩ := actual_class_family (Q 0) (hQ 0) (μ:Measure Plane) hμQ hC₀ hlam hsig hball₀
  obtain ⟨H₁,N₁,hH₁,_,hf₁⟩ := actual_class_family (Q 1) (hQ 1) (ν:Measure Plane) hνQ hC₁ hlam hsig hball₁
  obtain ⟨NS,hNS,hshell⟩ := uniform_two_root_shell_decay hδ hδ1 hβ hlam hlamδ hsig
    hkap hkapβ hgap hratio hΨ hpos hs hone
  obtain ⟨eta,heta,NR,hrate⟩ := restoration_power_rate H₀ H₁ hlam hsig hpq
  let D := ENNReal.ofReal ((90:ℝ)^(-1/2:ℝ))*(4+2*K)
  have hD : D ≠ ⊤ := by dsimp only [D]; finiteness
  have hDbound : D ≤ ENNReal.ofReal (D.toReal+1) := by
    calc
      D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
      _ ≤ ENNReal.ofReal (D.toReal+1) := ENNReal.ofReal_le_ofReal (by linarith)
  apply hasShellApproximations_of_eventual τ heta (show 0 < β/2 by rw [hβ]; positivity)
    (show 0 < D.toReal+1 by positivity) (by norm_num : (0:ℝ) < 2)
    (max (max NS NR) (max (max N₀ N₁) (max H₀ H₁)))
  intro N hN
  obtain ⟨m₀,hm₀⟩ := hf₀ N (by omega)
  obtain ⟨m₁,hm₁⟩ := hf₁ N (by omega)
  have hfinite := restoredTwoRootCandidate_finite (Q 0) (Q 1) hQ₀ hQ₁ (μ:Measure Plane) (ν:Measure Plane)
    m₀ m₁ N (N/H₀) (N/H₁) lam sig kap β
  let := hfinite.1
  let := hfinite.2
  let σ : FiniteMeasure ℝ := ⟨restoredTwoRootCandidate (Q 0) (Q 1) μ ν m₀ m₁ N (N/H₀) (N/H₁) lam sig kap β,inferInstance⟩
  refine ⟨σ,?_,?_⟩
  · have hweight : ∀ᵐ z ∂(μ:Measure Plane).prod (ν:Measure Plane), distanceWeight z ≤
        ENNReal.ofReal ((90:ℝ)^(-1/2:ℝ)) := by
      filter_upwards [hsep] with z hz
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by norm_num) hz (by norm_num))
    have hremoved := two_root_restored_removed_mass_bound (Q 0) (Q 1) hQ₀ hQ₁ μ ν m₀ m₁
      (by omega : 0 < N) δ lam sig hkap β hm₀ hm₁ hpq hK hμrad hνrad hweight
    have hrate' := hrate N (by omega) (ENNReal.ofReal ((90:ℝ)^(-1/2:ℝ))) K
    change ((weightedDistance ((μ:Measure Plane).prod ν)).toSignedMeasure -
      (restoredTwoRootCandidate (Q 0) (Q 1) μ ν m₀ m₁ N (N/H₀) (N/H₁) lam sig kap β).toSignedMeasure).totalVariation univ ≤ _
    rw [restoredTwoRootCandidate_totalVariation (Q 0) (Q 1) hQ₀ hQ₁]
    apply (hremoved.trans hrate').trans
    change D*ENNReal.ofReal (((2:ℝ)^N)^(-eta)) ≤ _
    rw [dyadic_negative_power,ENNReal.ofReal_mul (show 0 ≤ D.toReal+1 by positivity)]
    exact mul_le_mul_left hDbound _
  · have hb := hshell N (by omega) Q hQ hlo hhi (μ:Measure Plane) (ν:Measure Plane)
      H₀ H₁ hH₀ hH₁ (by omega) (by omega) m₀ m₁ hm₀ hm₁
    change shellEnergy (restoredTwoRootCandidate (Q 0) (Q 1) μ ν m₀ m₁ N (N/H₀) (N/H₁) lam sig kap β) N ≤ _
    convert hb using 1
    congr 1
    simpa only [neg_div] using (dyadic_negative_power (β/2) N).symm
end PlanarFalconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.ConditionalPlanar
section
namespace OAI
namespace PlanarFalconer
open Set Metric MeasureTheory
open scoped ENNReal
theorem manuscript_main_of_published_radial (hOrponen : PublishedPlanarRadialMoment) (E : Set Plane) (hE : IsCompact E) (hd : 1 < dimH E) :
    0 < volume (distanceSet E) := by
  obtain ⟨δ,s,hδ,hδ1,hs,Q,hQ,hcent,μ,ν,_,_,hμE,hνE,_,_,hμQ,hνQ,
    C,hC,hball₀,hball₁,K,hK,hμrad,hνrad⟩ := exists_normalized_root_setup_of_published_radial hOrponen E hE hd
  obtain ⟨β,lam,sig,kap,hβ,hlam,hlamδ,hsig,hkap,hkapβ,hgap,hratio⟩ :=
    exists_source_assembly_parameters hδ hδ1
  obtain ⟨Ψ,hΨ,hpos,hsupp,hone⟩ := exists_assembly_shell_cutoff
  have hp1 : 1 < 1+δ/8 := by linarith
  have hpq : (1+δ/8).HolderConjugate ((1+δ/8)/((1+δ/8)-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp1).mpr rfl
  have hμrad' : ∀ᵐ x ∂(μ:Measure Plane),
      sourceDensityNorm (1+δ/8) ((ν:Measure Plane).map (sourceRadialUnit x)) ≤ K := by
    filter_upwards [(μ:Measure Plane).support_mem_ae] with x hx
    exact hμrad x hx
  have hνrad' : ∀ᵐ y ∂(ν:Measure Plane),
      sourceDensityNorm (1+δ/8) ((μ:Measure Plane).map (sourceRadialUnit y)) ≤ K := by
    filter_upwards [(ν:Measure Plane).support_mem_ae] with y hy
    exact hνrad y hy
  have hlo : 100 ≤ dist (Q 0).center (Q 1).center := by rw [hcent]; norm_num
  have hhi : dist (Q 0).center (Q 1).center ≤ 2000 := by rw [hcent]; norm_num
  obtain ⟨hτ,happrox⟩ := two_root_has_shell_approximations Q hQ hlo hhi μ ν hμQ hνQ
    hδ hδ1 hβ hlam hlamδ hsig hkap hkapβ hgap hratio hC.le hC.le hball₀ hball₁
    hpq hK hμrad' hνrad' hΨ hpos hsupp hone
  have hac := shell_criterion ⟨weightedDistance ((μ:Measure Plane).prod ν),hτ⟩ happrox
  have hsep : ∀ᵐ z ∂(μ:Measure Plane).prod (ν:Measure Plane),
      90 ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ 2010 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμQ,
      Measure.quasiMeasurePreserving_snd.ae hνQ] with z hx hy
    exact separated_unit_roots_distance Q hQ hlo hhi z.1 z.2 hx hy
  have hcompact : IsCompact ((fun x : Plane => s • x) '' E) := hE.image (by (have := @OAI.PlanarFalconer.measurable_sourceRadialUnit; have := @OAI.PlanarFalconer.measurable_sourceRadialUnit_joint; fun_prop))
  have hcarry₀ : (μ:Measure Plane) ((fun x : Plane => s • x) '' E)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hμE) (μ:Measure Plane).support_mem_ae
  have hcarry₁ : (ν:Measure Plane) ((fun x : Plane => s • x) '' E)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hνE) (ν:Measure Plane).support_mem_ae
  apply distanceSet_positive_of_dilate E hs
  exact positive_distance_volume_of_weighted_ac (μ:Measure Plane) (ν:Measure Plane)
    hcompact hcarry₀ hcarry₁ (by norm_num : (0:ℝ) < 90) (by norm_num : (0:ℝ) < 2010) hsep hac
end PlanarFalconer
namespace Falconer
open MeasureTheory Set
theorem planar_case_of_published_radial
    (hOrponen : PlanarFalconer.PublishedPlanarRadialMoment)
    (E : Set (Space 2)) (hE : IsCompact E) (hd : 1 < dimH E) :
    0 < volume (distanceSet E) :=
  PlanarFalconer.manuscript_main_of_published_radial hOrponen E hE hd
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Angular.AngularBootstrap
section
namespace OAI
namespace Falconer
open Set
theorem thin_tube_bootstrap_endpoint (k : ℕ) (A : Set ℝ)
    (hclosed : IsClosed A) (hstart : (k : ℝ) - 1 ∈ A)
    (hupper : ∀ q ∈ A, q ≤ (k : ℝ) - 1 / 2)
    (himprove : ∀ q ∈ A, q < (k : ℝ) - 1 / 2 → ∃ q' ∈ A, q < q') :
    (k : ℝ) - 1 / 2 ∈ A := by
  have hnonempty : A.Nonempty := ⟨_, hstart⟩
  have hbounded : BddAbove A := ⟨(k : ℝ) - 1 / 2, hupper⟩
  have hsup : sSup A ∈ A := hclosed.csSup_mem hnonempty hbounded
  have hsup_upper : sSup A ≤ (k : ℝ) - 1 / 2 := hupper _ hsup
  by_cases heq : sSup A = (k : ℝ) - 1 / 2
  · exact heq ▸ hsup
  · obtain ⟨q, hq, hlt⟩ := himprove _ hsup (lt_of_le_of_ne hsup_upper heq)
    exact False.elim ((not_lt_of_ge (le_csSup hbounded hq)) hlt)
theorem cap_exponent_loss_transfer {R u q q' e : ℝ}
    (hR : 1 ≤ R) (hu : R⁻¹ ≤ u) (hqq : q ≤ q') (hgap : q' - q ≤ e) :
    u ^ q ≤ R ^ e * u ^ q' := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hupos : 0 < u := (inv_pos.mpr hRpos).trans_le hu
  have hcompare : u ^ (q - q') ≤ R ^ e := by
    calc
      u ^ (q - q') ≤ (R⁻¹) ^ (q - q') :=
        Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hRpos) hu (sub_nonpos.mpr hqq)
      _ = R ^ (q' - q) := by
        rw [← Real.rpow_neg_eq_inv_rpow]
        congr 1
        ring
      _ ≤ R ^ e := Real.rpow_le_rpow_of_exponent_le hR hgap
  calc
    u ^ q = u ^ (q - q') * u ^ q' := by
      rw [← Real.rpow_add hupos]
      congr 1
      ring
    _ ≤ R ^ e * u ^ q' := mul_le_mul_of_nonneg_right hcompare (Real.rpow_nonneg hupos.le _)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Estimates.Availability
section
namespace OAI
namespace Falconer
open Set MeasureTheory Filter
open scoped ENNReal Topology
public noncomputable def radialDirection {d : ℕ} (x y : Space d) : Space d :=
  ‖y - x‖⁻¹ • (y - x)
public def RadialCapBound {d : ℕ} (μ ν : ProbabilityMeasure (Space d))
    (G : Set (Space d × Space d)) (N : ℕ) (e q : ℝ) : Prop :=
  (∀ x ∈ (μ : Measure (Space d)).support, ∀ w : Space d, ‖w‖ = 1 →
    ∀ u : ℝ, ((2 : ℝ) ^ N)⁻¹ ≤ u → u ≤ 1 →
    (ν : Measure (Space d)) {y | (x, y) ∈ G ∧ dist (radialDirection x y) w < u} ≤
      ENNReal.ofReal (((2 : ℝ) ^ N) ^ e * u ^ q)) ∧
  (∀ y ∈ (ν : Measure (Space d)).support, ∀ w : Space d, ‖w‖ = 1 →
    ∀ u : ℝ, ((2 : ℝ) ^ N)⁻¹ ≤ u → u ≤ 1 →
    (μ : Measure (Space d)) {x | (x, y) ∈ G ∧ dist (radialDirection y x) w < u} ≤
      ENNReal.ofReal (((2 : ℝ) ^ N) ^ e * u ^ q))
public def CapAvailable {d : ℕ} (μ ν : ProbabilityMeasure (Space d))
    (Γ : ℕ → Set (Space d × Space d)) (q : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ K : ℕ,
    ∀ N ≥ K, ∃ B : Set (Space d × Space d),
      MeasurableSet B ∧ B ⊆ Γ N ∧
      ((μ : Measure (Space d)).prod (ν : Measure (Space d))) B ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ N) ^ (-c)) ∧
      RadialCapBound μ ν (Γ N \ B) N e q
private theorem cap_power_change {R u q q' a : ℝ}
    (hR : 1 ≤ R) (hu : R⁻¹ ≤ u) (hu1 : u ≤ 1)
    (ha : 0 ≤ a) (hgap : q' - q ≤ a) : u ^ q ≤ R ^ a * u ^ q' := by
  by_cases hqq : q ≤ q'
  · exact cap_exponent_loss_transfer hR hu hqq hgap
  · have hupos : 0 < u := (inv_pos.mpr (zero_lt_one.trans_le hR)).trans_le hu
    have hp := Real.rpow_le_rpow_of_exponent_ge hupos hu1 (not_le.mp hqq).le
    exact hp.trans (le_mul_of_one_le_left (Real.rpow_nonneg hupos.le _) (Real.one_le_rpow hR ha))
private theorem cap_bound_change {R u q q' e a : ℝ}
    (hR : 1 ≤ R) (hu : R⁻¹ ≤ u) (hu1 : u ≤ 1)
    (ha : 0 ≤ a) (hgap : q' - q ≤ a) :
    R ^ e * u ^ q ≤ R ^ (e + a) * u ^ q' := by
  calc
    R ^ e * u ^ q ≤ R ^ e * (R ^ a * u ^ q') :=
      mul_le_mul_of_nonneg_left (cap_power_change hR hu hu1 ha hgap) (Real.rpow_nonneg (by linarith) _)
    _ = R ^ (e + a) * u ^ q' := by
      rw [Real.rpow_add (zero_lt_one.trans_le hR)]
      ring
theorem RadialCapBound.change_exponent {d N : ℕ} {μ ν : ProbabilityMeasure (Space d)}
    {G : Set (Space d × Space d)} {e q q' a : ℝ}
    (h : RadialCapBound μ ν G N e q) (ha : 0 ≤ a) (hgap : q' - q ≤ a) :
    RadialCapBound μ ν G N (e + a) q' := by
  have hR : 1 ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  constructor
  · intro x hx w hw u hu hu1
    exact (h.1 x hx w hw u hu hu1).trans
      (ENNReal.ofReal_le_ofReal (cap_bound_change hR hu hu1 ha hgap))
  · intro y hy w hw u hu hu1
    exact (h.2 y hy w hw u hu hu1).trans
      (ENNReal.ofReal_le_ofReal (cap_bound_change hR hu hu1 ha hgap))
theorem RadialCapBound.mono {d N : ℕ} {μ ν : ProbabilityMeasure (Space d)}
    {G H : Set (Space d × Space d)} {e q : ℝ}
    (h : RadialCapBound μ ν G N e q) (hHG : H ⊆ G) :
    RadialCapBound μ ν H N e q := by
  constructor
  · intro x hx w hw u hu hu1
    have hsets : {y | (x, y) ∈ H ∧ dist (radialDirection x y) w < u} ⊆
        {y | (x, y) ∈ G ∧ dist (radialDirection x y) w < u} := by
      rintro y ⟨hy, hd⟩
      exact ⟨hHG hy, hd⟩
    exact (measure_mono hsets).trans (h.1 x hx w hw u hu hu1)
  · intro y hy w hw u hu hu1
    have hsets : {x | (x, y) ∈ H ∧ dist (radialDirection y x) w < u} ⊆
        {x | (x, y) ∈ G ∧ dist (radialDirection y x) w < u} := by
      rintro x ⟨hx, hd⟩
      exact ⟨hHG hx, hd⟩
    exact (measure_mono hsets).trans (h.2 y hy w hw u hu hu1)
theorem CapAvailable.restrict {d : ℕ} {μ ν : ProbabilityMeasure (Space d)}
    {Γ Γ' : ℕ → Set (Space d × Space d)} {q : ℝ}
    (hq : CapAvailable μ ν Γ q) (hΓ' : ∀ N, MeasurableSet (Γ' N))
    (hsub : ∀ N, Γ' N ⊆ Γ N) : CapAvailable μ ν Γ' q := by
  intro e he
  obtain ⟨c, C, hc, hC, K, hK⟩ := hq e he
  refine ⟨c, C, hc, hC, K, ?_⟩
  intro N hN
  obtain ⟨B, hB, _, hmass, hcap⟩ := hK N hN
  refine ⟨B ∩ Γ' N, hB.inter (hΓ' N), inter_subset_right,
    (measure_mono inter_subset_left).trans hmass, hcap.mono ?_⟩
  intro z hz
  exact ⟨hsub N hz.1, fun hb => hz.2 ⟨hb, hz.1⟩⟩
theorem CapAvailable.mono {d : ℕ} {μ ν : ProbabilityMeasure (Space d)}
    {Γ : ℕ → Set (Space d × Space d)} {q q' : ℝ}
    (hq : CapAvailable μ ν Γ q) (hqq : q' ≤ q) : CapAvailable μ ν Γ q' := by
  intro e he
  obtain ⟨c, C, hc, hC, K, hK⟩ := hq e he
  refine ⟨c, C, hc, hC, K, ?_⟩
  intro N hN
  obtain ⟨B, hB, hsub, hmass, hcap⟩ := hK N hN
  refine ⟨B, hB, hsub, hmass, ?_⟩
  simpa using hcap.change_exponent (le_refl (0 : ℝ)) (sub_nonpos.mpr hqq)
theorem isClosed_capAvailable {d : ℕ} (μ ν : ProbabilityMeasure (Space d))
    (Γ : ℕ → Set (Space d × Space d)) :
    IsClosed {q : ℝ | CapAvailable μ ν Γ q} := by
  apply isClosed_of_closure_subset
  intro q hq e he
  obtain ⟨q₀, hq₀, hdist⟩ := Metric.mem_closure_iff.1 hq (e / 2) (by linarith)
  obtain ⟨c, C, hc, hC, K, hK⟩ := hq₀ (e / 2) (by linarith)
  refine ⟨c, C, hc, hC, K, ?_⟩
  intro N hN
  obtain ⟨B, hB, hsub, hmass, hcap⟩ := hK N hN
  refine ⟨B, hB, hsub, hmass, ?_⟩
  have hgap : q - q₀ ≤ e / 2 := by
    rw [Real.dist_eq] at hdist
    exact le_of_lt ((le_abs_self _).trans_lt hdist)
  convert hcap.change_exponent (by linarith : (0 : ℝ) ≤ e / 2) hgap using 1
  ring
theorem capAvailable_half_integer {d : ℕ} (k : ℕ)
    (μ ν : ProbabilityMeasure (Space d)) (Γ : ℕ → Set (Space d × Space d))
    (hstart : CapAvailable μ ν Γ ((k : ℝ) - 1))
    (himprove : ∀ q : ℝ, (k : ℝ) - 1 ≤ q → q < (k : ℝ) - 1 / 2 →
      CapAvailable μ ν Γ q →
      ∃ q' : ℝ, q < q' ∧ q' ≤ (k : ℝ) - 1 / 2 ∧ CapAvailable μ ν Γ q') :
    CapAvailable μ ν Γ ((k : ℝ) - 1 / 2) := by
  let A := Set.Icc ((k : ℝ) - 1) ((k : ℝ) - 1 / 2) ∩
    {q : ℝ | CapAvailable μ ν Γ q}
  have hclosed : IsClosed A := isClosed_Icc.inter (isClosed_capAvailable μ ν Γ)
  have hfirst : (k : ℝ) - 1 ∈ A := ⟨⟨le_rfl, by linarith⟩, hstart⟩
  have hstep : ∀ q ∈ A, q < (k : ℝ) - 1 / 2 → ∃ q' ∈ A, q < q' := by
    intro q hq hqlt
    obtain ⟨q', hqq', hq'upper, hq'available⟩ := himprove q hq.1.1 hqlt hq.2
    exact ⟨q', ⟨⟨hq.1.1.trans hqq'.le, hq'upper⟩, hq'available⟩, hqq'⟩
  exact (thin_tube_bootstrap_endpoint k A hclosed hfirst (fun q hq => hq.1.2) hstep).2
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Measures.StartingMeasures
section
namespace OAI
namespace Falconer
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
public def FrostmanBallBound {d : ℕ} (μ : Measure (Space d)) (s C : ℝ) : Prop :=
  ∀ x : Space d, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C * r^s)
public def PublishedFrostmanAboveHalf : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ E : Set (Space d), IsCompact E →
    (d : ℝ≥0∞) / 2 < dimH E →
    ∃ s : ℝ, (d : ℝ) / 2 < s ∧ s < (d : ℝ) / 2 + 1 ∧
      ∃ μ : ProbabilityMeasure (Space d), (μ : Measure (Space d)) Eᶜ = 0 ∧
        ∃ C : ℝ, 0 < C ∧ FrostmanBallBound (μ : Measure (Space d)) s C
theorem noAtoms_of_frostman {d : ℕ} (μ : Measure (Space d)) {s C : ℝ}
    (hs : 0 < s) (hb : FrostmanBallBound (μ : Measure (Space d)) s C) : NullSingletonClass μ := by
  constructor
  intro x
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (C * r^s)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => ENNReal.ofReal (C * r^s)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const hs.le))
    simpa only [Real.zero_rpow hs.ne', mul_zero, ENNReal.ofReal_zero] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measure_mono (singleton_subset_iff.mpr (mem_ball_self hr))).trans (hb x r hr)
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Slicing.SliceNormalization
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
public noncomputable def normalizedSliceLaw (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ univ ≠ 0) : ProbabilityMeasure X :=
  ⟨(μ univ)⁻¹ • μ, ⟨by
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hμ (measure_ne_top μ univ)]⟩⟩
theorem normalizedSliceLaw_apply (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ univ ≠ 0) (S : Set X) :
    (normalizedSliceLaw μ hμ : Measure X) S = (μ univ)⁻¹*μ S := rfl
theorem normalizedSliceLaw_bound (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ univ ≠ 0) (S : Set X) {L B : ℝ≥0∞}
    (hL : L ≤ μ univ) (hS : μ S ≤ B) :
    (normalizedSliceLaw μ hμ : Measure X) S ≤ L⁻¹*B := by
  rw [normalizedSliceLaw_apply]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr hL) hS
theorem normalizedSliceLaw_ae (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ univ ≠ 0) {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂(normalizedSliceLaw μ hμ : Measure X), P x :=
  Measure.ae_smul_measure hP _
theorem positive_incidence_marginals (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν] (E : Set (X × Y)) (hE : 0 < (μ.prod ν) E) :
    μ univ ≠ 0 ∧ ν univ ≠ 0 := by
  have hu : 0 < μ univ*ν univ := hE.trans_le (by
    calc
      _ ≤ (μ.prod ν) univ := measure_mono (subset_univ _)
      _ = _ := by rw [← univ_prod_univ,Measure.prod_prod])
  exact ⟨fun h => by simp only [h,zero_mul,lt_self_iff_false] at hu,
    fun h => by simp only [h,mul_zero,lt_self_iff_false] at hu⟩
theorem incidence_marginal_lower_bounds (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν] (E : Set (X × Y))
    {P M I : ℝ≥0∞} (hP : μ univ ≤ P) (hM : ν univ ≤ M)
    (hP0 : P ≠ 0) (hPtop : P ≠ ∞) (hM0 : M ≠ 0) (hMtop : M ≠ ∞)
    (hI : I ≤ (μ.prod ν) E) : I/M ≤ μ univ ∧ I/P ≤ ν univ := by
  have hi : I ≤ μ univ*ν univ := hI.trans (by
    calc
      _ ≤ (μ.prod ν) univ := measure_mono (subset_univ _)
      _ = _ := by rw [← univ_prod_univ,Measure.prod_prod])
  constructor
  · calc
      I/M ≤ (μ univ*M)*M⁻¹ := mul_le_mul_left (hi.trans (mul_le_mul_right hM _)) _
      _ = μ univ := by rw [mul_assoc,ENNReal.mul_inv_cancel hM0 hMtop,mul_one]
  · calc
      I/P ≤ (ν univ*P)*P⁻¹ := mul_le_mul_left
        (hi.trans ((mul_le_mul_left hP _).trans_eq (mul_comm _ _))) _
      _ = ν univ := by rw [mul_assoc,ENNReal.mul_inv_cancel hP0 hPtop,mul_one]
theorem normalizedSliceLaw_incidence (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ univ ≠ 0) (hν : ν univ ≠ 0) (E : Set (X × Y)) :
    ((normalizedSliceLaw μ hμ : Measure X).prod (normalizedSliceLaw ν hν : Measure Y)) E =
      (μ univ*ν univ)⁻¹*(μ.prod ν) E := by
  change (((μ univ)⁻¹ • μ).prod ((ν univ)⁻¹ • ν)) E = _
  rw [Measure.prod_smul_left,Measure.prod_smul_right,Measure.smul_apply,Measure.smul_apply,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← ENNReal.mul_inv (Or.inl hμ) (Or.inr hν)]
theorem normalizedSliceLaw_incidence_lower (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ univ ≠ 0) (hν : ν univ ≠ 0) (E : Set (X × Y))
    {P M I : ℝ≥0∞} (hP : μ univ ≤ P) (hM : ν univ ≤ M) (hI : I ≤ (μ.prod ν) E) :
    (P*M)⁻¹*I ≤
      ((normalizedSliceLaw μ hμ : Measure X).prod (normalizedSliceLaw ν hν : Measure Y)) E := by
  rw [normalizedSliceLaw_incidence]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr (mul_le_mul' hP hM)) hI
end Falconer
end OAI
end


-- OAI.MeasureTheory.Falconer.Shells.PositiveRestriction
section
namespace OAI
namespace Falconer
open Set MeasureTheory
open scoped ENNReal
variable {d m : ℕ}
public noncomputable def positiveRestriction (μ : ProbabilityMeasure (Space d))
    (A : Set (Space d)) (hA : 0 < (μ : Measure (Space d)) A) : ProbabilityMeasure (Space d) :=
  normalizedSliceLaw ((μ : Measure (Space d)).restrict A) (by simpa using hA.ne')
theorem positiveRestriction_eq (μ : ProbabilityMeasure (Space d))
    (A : Set (Space d)) (hA : 0 < (μ : Measure (Space d)) A) :
    (positiveRestriction μ A hA : Measure (Space d)) =
      ENNReal.ofReal (((μ : Measure (Space d)) A).toReal⁻¹) • (μ : Measure (Space d)).restrict A := by
  rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hA.ne' (measure_ne_top _ _)),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp only [positiveRestriction,normalizedSliceLaw,Measure.restrict_apply_univ]
  rfl
theorem positiveRestriction_support (μ : ProbabilityMeasure (Space d))
    (A : Set (Space d)) (hA : 0 < (μ : Measure (Space d)) A) (hclosed : IsClosed A) :
    (positiveRestriction μ A hA : Measure (Space d)).support ⊆ A := by
  apply Measure.support_subset_of_isClosed hclosed
  change (positiveRestriction μ A hA : Measure (Space d)) Aᶜ = 0
  rw [positiveRestriction_eq,Measure.smul_apply,Measure.restrict_apply hclosed.measurableSet.compl,
    compl_inter_self,measure_empty,smul_zero]
theorem positiveRestriction_absolutelyContinuous (μ : ProbabilityMeasure (Space d))
    (A : Set (Space d)) (hA : 0 < (μ : Measure (Space d)) A) :
    (positiveRestriction μ A hA : Measure (Space d)) ≪ (μ : Measure (Space d)) := by
  rw [positiveRestriction_eq]
  exact Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
theorem positiveRestriction_projected_frostman (μ : ProbabilityMeasure (Space d))
    (A : Set (Space d)) (hA : 0 < (μ : Measure (Space d)) A)
    (P : Space d →L[ℝ] Space m) {s C : ℝ}
    (hfrost : FrostmanBallBound ((μ : Measure (Space d)).map P) s C) :
    FrostmanBallBound ((positiveRestriction μ A hA : Measure (Space d)).map P) s
      (((μ : Measure (Space d)) A).toReal⁻¹*C) := by
  intro x r hr
  rw [positiveRestriction_eq,_oai_Measure_map_smul _ P.continuous.measurable.aemeasurable,
    Measure.smul_apply,smul_eq_mul]
  calc
    _ ≤ ENNReal.ofReal (((μ : Measure (Space d)) A).toReal⁻¹) * ENNReal.ofReal (C*r^s) :=
      mul_le_mul_right ((Measure.map_mono Measure.restrict_le_self P.continuous.measurable _).trans
        (hfrost x r hr)) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
end Falconer
end OAI
end


namespace OAI.Falconer
public def _falcMilestone_6 : Prop := ∀ (k : ℕ), 6 ≤ k + 6
end OAI.Falconer

namespace OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.Falconer._falcMilestone_6

def H2 : Prop := OAI.Falconer._falcMilestone_6 → OAI.Falconer._falconerTarget

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _; exact h2 h1

end OMA.R_wp_falconer_s_conjecture_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
