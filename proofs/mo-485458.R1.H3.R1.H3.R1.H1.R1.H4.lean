import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1

-- Step mo-485458.R1.H3.R1.H3.R1.H1.R1.H4
-- Credit: @qwe75983

/-!
Write X for the count of events occurring. Expanding X² gives the pair sum,
including the diagonal and repeated events. Integrate the elementary inequality
2t (W-X) 1_S ≤ (W-X)² + t² at t = εW. No independence is needed.
-/

open MeasureTheory

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1.H4 := by
  classical
  intro n K p F ε he
  let : MeasurableSingletonClass (SimpleGraph (Fin n)) := by
    constructor
    intro G
    rw [← Set.preimage_image_eq {G} SimpleGraph.edgeSet_injective, Set.image_singleton]
    exact SimpleGraph.measurable_edgeSet (measurableSet_singleton G.edgeSet)
  intro μ C W hv S
  let Ω := SimpleGraph (Fin n)
  have hw : 0 ≤ W := Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
  rcases hw.eq_or_lt with hw | hw
  · rw [← hw, mul_zero]
    exact Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
  let Y := fun T : Set Ω => T.indicator (1 : Ω → ℝ)
  let X := fun x => ∑ i, Y (C i) x
  have hY (T : Set Ω) : (∫ x, Y T x ∂μ) = μ.real T :=
    integral_indicator_one (Set.toFinite T).measurableSet
  have hXS (T : Set Ω) : (∫ x, X x * Y T x ∂μ) = ∑ i, μ.real (C i ∩ T) := by
    simp only [X, Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => Integrable.of_finite)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hY]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hi : x ∈ C i <;> by_cases ht : x ∈ T <;> simp [Y, hi, ht]
  have hX : (∫ x, X x ∂μ) = W := by
    simpa only [Y, Set.indicator_univ, Pi.one_apply, mul_one] using hXS Set.univ
  have hXX : (∫ x, X x * X x ∂μ) = ∑ i, ∑ j, μ.real (C i ∩ C j) := by
    have hex (x : Ω) : X x * X x = ∑ i, X x * Y (C i) x := by
      rw [← Finset.mul_sum]
    simp_rw [hex]
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite), Finset.sum_comm (f := fun i j => μ.real (C i ∩ C j))]
    exact Finset.sum_congr rfl fun i _ => hXS (C i)
  let t := ε * W
  have ht : 0 < t := mul_pos he hw
  have hi : (∫ x, 2 * t * (W * Y S x - X x * Y S x) ∂μ) ≤
      ∫ x, X x * X x - 2 * W * X x + (W ^ 2 + t ^ 2) ∂μ := by
    refine integral_mono Integrable.of_finite Integrable.of_finite fun x => ?_
    by_cases hs : x ∈ S
    · simp only [Y, Set.indicator_of_mem hs, Pi.one_apply, mul_one]
      nlinarith only [sq_nonneg (W - X x - t)]
    · simp only [Y, Set.indicator_of_notMem hs, mul_zero, sub_zero]
      nlinarith only [sq_nonneg (X x - W), sq_nonneg t]
  rw [integral_const_mul, integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul, hY, hXS, integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, hXX, integral_const_mul,
    hX, integral_const, probReal_univ, one_smul] at hi
  apply le_of_mul_le_mul_left _ ht
  dsimp [t] at hi ⊢
  linarith only [hv, hi]
