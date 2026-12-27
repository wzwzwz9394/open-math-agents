import OMAReductions.R_oeis_a222067_R1_H1_R1

-- Step oeis-a222067.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a222067.R1.H1.R1
-- Credit: @amp2600
-- H1 := ∀ x y : (EuclideanSpace ℝ (Fin 6)), 2 ≤ dist x y → volume.real (Metric.ball x 2 ∩ Metric.ball y 2) ≤ 60

open Finset
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
namespace SixLens
private abbrev E := EuclideanSpace ℝ (Fin 6)
private abbrev F := EuclideanSpace ℝ (Fin 5)
private abbrev W := WithLp 2 (ℝ × F)
noncomputable section
private def poly (t : ℝ) := 16/3 * (4 - t^2)^2 * ((6 - t^2)*5/14)

private lemma eval_poly : (∫ t in (1:ℝ)..2, poly t) ≤ 30 := by
  let g : ℝ → ℝ := fun t => 16 / 3 * (96*t - (64/3)*t^3 + (14/5)*t^5 - (1/7)*t^7) * 5/14
  have hd (t : ℝ) : HasDerivAt g (poly t) t := by
    unfold g poly
    convert! (((((((hasDerivAt_id' t).const_mul 96).sub
      (((hasDerivAt_id' t).pow 3).const_mul (64/3))).add
      (((hasDerivAt_id' t).pow 5).const_mul (14/5))).sub
      (((hasDerivAt_id' t).pow 7).const_mul (1/7))).const_mul (16/3)).mul_const 5).div_const 14 using 1
    ring
  have h : Continuous poly := by unfold poly; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g) (fun t _ => hd t)
    (h.intervalIntegrable _ _)]
  norm_num [g]

private lemma slice (t : ℝ) (ht : t ∈ Set.Icc (1:ℝ) 2) :
    volume (Metric.ball (0:F) (Real.sqrt (4 - t^2))) ≤ ENNReal.ofReal (poly t) := by
  have hp : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have h0 : 0 ≤ 4 - t^2 := by nlinarith [ht.1,ht.2]
  have h1 : Real.sqrt (4 - t^2) ≤ (6 - t^2)*5/14 := by
    nlinarith [Real.sq_sqrt h0, sq_nonneg (Real.sqrt (4 - t^2) - 7/5)]
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 2) (by simp [F])]
  simp only [F, finrank_euclideanSpace_fin]
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hh : 0 ≤ 6-t^2 := by linarith
  have hfac : (Nat.doubleFactorial 5 : ℝ) = 15 := by norm_num [Nat.doubleFactorial]
  rw [hfac, show Real.sqrt (4-t^2)^5 = (4-t^2)^2 * Real.sqrt (4-t^2) from by
    rw [show 5 = 2 * 2 + 1 by decide, pow_succ, pow_mul, Real.sq_sqrt h0]]
  unfold poly
  calc
    _ ≤ (4-t^2)^2 * ((6-t^2)*5/14) * (10*2^(2+1)/15) := by gcongr
    _ = _ := by ring

private def cap : Set (ℝ × F) :=
  {p | p.1 ∈ Set.Icc (1:ℝ) 2 ∧ p.2 ∈ Metric.ball 0 (Real.sqrt (4-p.1^2))}

private lemma cap_meas : MeasurableSet cap := by
  unfold cap
  simp only [Metric.mem_ball, dist_zero_right]
  exact (measurable_fst measurableSet_Icc).inter (measurableSet_lt
    (by fun_prop : Measurable (fun p : ℝ × F => ‖p.2‖)) (by fun_prop))

private lemma cap_volume : volume cap ≤ ENNReal.ofReal 30 := by
  have hp : Continuous poly := by unfold poly; fun_prop
  have hint : IntegrableOn poly (Set.Icc (1:ℝ) 2) volume :=
    hp.continuousOn.integrableOn_Icc
  have hpos : 0 ≤ᵐ[volume.restrict (Set.Icc (1:ℝ) 2)] poly := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change 0 ≤ poly t
    have h : 0 ≤ 6-t^2 := by nlinarith [ht.1, ht.2]
    unfold poly
    positivity
  rw [Measure.volume_eq_prod, Measure.prod_apply cap_meas]
  calc
    _ ≤ ∫⁻ t : ℝ, (Set.Icc (1:ℝ) 2).indicator (fun u => ENNReal.ofReal (poly u)) t := by
      refine lintegral_mono fun t => ?_
      by_cases h : t ∈ Set.Icc (1:ℝ) 2
      · rw [Set.indicator_of_mem h, show Prod.mk t ⁻¹' cap =
            Metric.ball (0:F) (Real.sqrt (4-t^2)) from by
          ext y
          exact and_iff_right h]
        exact slice t h
      · rw [Set.indicator_of_notMem h, show Prod.mk t ⁻¹' cap = ∅ from by
          exact Set.eq_empty_of_forall_notMem fun y hy => h hy.1, measure_empty]
    _ ≤ _ := by
      rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hint hpos]
      apply ENNReal.ofReal_le_ofReal
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2)]
      exact eval_poly

private lemma cap_mem (w : W) (ht : 1 ≤ w.fst) (hn : ‖w‖ < 2) :
    WithLp.ofLp w ∈ cap := by
  have hs := WithLp.prod_norm_sq_eq_of_L2 w
  rw [Real.norm_eq_abs, sq_abs] at hs
  have h : w.fst^2 + ‖w.snd‖^2 < 4 := by nlinarith [norm_nonneg w]
  change w.fst ∈ Set.Icc (1:ℝ) 2 ∧ w.snd ∈ Metric.ball 0 (Real.sqrt (4 - w.fst^2))
  refine ⟨⟨ht, by nlinarith [sq_nonneg ‖w.snd‖]⟩, ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)]
  linarith

private lemma rotate (u : E) : ∃ f : E ≃ₗᵢ[ℝ] W, (f u).fst = ‖u‖ := by
  have hr : Module.finrank ℝ W = 6 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × F)).finrank_eq, Module.finrank_prod]
    simp [F]
  let e : E ≃ₗᵢ[ℝ] W := ((stdOrthonormalBasis ℝ W).reindex (finCongr hr)).repr.symm
  let v : W := WithLp.toLp 2 (‖u‖, (0 : F))
  have he : ‖e u‖ = ‖v‖ := by
    rw [e.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖u‖^2 = ‖‖u‖‖^2 + ‖(0:F)‖^2
    simp
  refine ⟨e.trans (Submodule.reflection (ℝ ∙ (e u - v))ᗮ), ?_⟩
  rw [LinearIsometryEquiv.trans_apply, Submodule.reflection_sub he]
  rfl

private lemma bound (x y : E) (h : 2 ≤ dist x y) :
    volume (Metric.ball x 2 ∩ Metric.ball y 2) ≤ ENNReal.ofReal 30 + ENNReal.ofReal 30 := by
  obtain ⟨f, hf⟩ := rotate (y-x)
  let A := fun z : E => WithLp.ofLp (f (z-x))
  let B := fun z : E => WithLp.ofLp (f (y-z))
  have ha : MeasurePreserving A volume volume :=
    (WithLp.volume_preserving_ofLp ℝ F).comp (f.measurePreserving.comp
      (measurePreserving_sub_right volume x))
  have hb : MeasurePreserving B volume volume := by
    have hn : MeasurePreserving (fun z : E => y-z) volume volume := by
      simpa [Function.comp_def] using
        (Measure.measurePreserving_neg volume).comp (measurePreserving_sub_right volume y)
    exact (WithLp.volume_preserving_ofLp ℝ F).comp (f.measurePreserving.comp hn)
  have sub : Metric.ball x 2 ∩ Metric.ball y 2 ⊆ A ⁻¹' cap ∪ B ⁻¹' cap := by
    intro z hz
    have he : (f (z-x)).fst + (f (y-z)).fst = ‖y-x‖ := by
      change (f (z-x) + f (y-z)).fst = _
      rw [← map_add, show z-x+(y-z) = y-x by abel, hf]
    rw [dist_comm, dist_eq_norm] at h
    by_cases h1 : 1 ≤ (f (z-x)).fst
    · exact Or.inl (cap_mem _ h1 (by rw [f.norm_map, ← dist_eq_norm]; exact hz.1))
    · right
      have h2 : 1 ≤ (f (y-z)).fst := by linarith
      exact cap_mem _ h2 (by rw [f.norm_map, ← dist_eq_norm, dist_comm]; exact hz.2)
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [ha.measure_preimage cap_meas.nullMeasurableSet, hb.measure_preimage cap_meas.nullMeasurableSet]
  exact add_le_add cap_volume cap_volume

end
end SixLens

theorem OMA.solution : OMA.R_oeis_a222067_R1_H1_R1.H1 := by
  intro x y h
  have h' := ENNReal.toReal_mono (by finiteness) (SixLens.bound x y h)
  norm_num [Measure.real, ENNReal.toReal_add] at h' ⊢
  exact h'
