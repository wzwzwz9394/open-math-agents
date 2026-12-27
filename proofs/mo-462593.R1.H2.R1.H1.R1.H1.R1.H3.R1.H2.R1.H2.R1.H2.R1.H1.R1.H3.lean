import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
A maximizing sequence for the translation difference gives convergence under
left translates of the law. Boundedness rules out a nonzero telescoping limit.
-/

open MeasureTheory Filter OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
open scoped Topology

private theorem central_translation_le
    {C : Type} [Group C] [MeasurableSpace C] [MeasurableMul C]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (hAC : ∀ a : C, μ.map (a * ·) ≪ μ)
    (s : C) (u : C → ℝ) (hu : Measurable u) (K : ℝ) (hK : ∀ x, |u x| ≤ K)
    (hH : ∀ p, (∫ z, u (p * z) ∂μ) = u p) (hComm : ∀ x, u (x * s) = u (s * x)) :
    ∀ x, u (s * x) ≤ u x := by
  let d (x : C) := u (s * x) - u x
  let M := sSup (Set.range d)
  -- Take a sequence approaching the supremum of the translation difference.
  have hD (x : C) : |d x| ≤ 2 * K := by
    dsimp [d]
    calc
      |u (s * x) - u x| ≤ |u (s * x)| + |u x| := abs_sub _ _
      _ ≤ 2 * K := by linarith [hK (s * x), hK x]
  have hB : BddAbove (Set.range d) := by
    refine ⟨2 * K, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (le_abs_self (d x)).trans (hD x)
  have hM (x : C) : d x ≤ M := le_csSup hB ⟨x, rfl⟩
  obtain ⟨v, -, hv, hvRange⟩ := exists_seq_tendsto_sSup (Set.range_nonempty d) hB
  choose p hp using hvRange
  rw [show v = fun j => d (p j) from funext fun j => (hp j).symm] at hv
  change Tendsto (fun j => d (p j)) atTop (𝓝 M) at hv
  have hU_int (a : C) : Integrable (fun z => u (a * z)) μ := by
    apply (integrable_const K).mono' (hu.comp (measurable_const_mul a)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hK (a * z)
  have hD_int (a : C) : Integrable (fun z => d (a * z)) μ := by
    simpa only [d, mul_assoc, Pi.sub_def] using (hU_int (s * a)).sub (hU_int a)
  have hD_harm (a : C) : (∫ z, d (a * z) ∂μ) = d a := by
    simp only [d, ← mul_assoc s a]
    rw [integral_sub (hU_int (s * a)) (hU_int a), hH (s * a), hH a]
  let F (j : ℕ) (z : C) := M - d (p j * z)
  have hF_meas (j : ℕ) : Measurable (F j) := by
    dsimp [F, d]
    exact measurable_const.sub ((hu.comp (measurable_const_mul s)).sub hu |>.comp
      (measurable_const_mul (p j)))
  have hF_nn (j : ℕ) (z : C) : 0 ≤ F j z := sub_nonneg.mpr (hM _)
  have hF_bound (j : ℕ) (z : C) : ‖F j z‖ ≤ M + 2 * K := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn j z)]
    dsimp [F]
    linarith [(abs_le.mp (hD (p j * z))).1]
  have hFM (j : ℕ) (a : C) : (∫ z, F j (a * z) ∂μ) = M - d (p j * a) := by
    simp only [F, ← mul_assoc (p j) a]
    rw [integral_sub (integrable_const M) (hD_int _), hD_harm]
    simp
  have hF_int (j : ℕ) : Integrable (F j) μ :=
    (integrable_const M).sub (hD_int (p j))
  have hLp (j : ℕ) : eLpNorm (F j) 1 μ = ENNReal.ofReal (M - d (p j)) := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    have hNorm (z : C) : ‖F j z‖ₑ = ENNReal.ofReal (F j z) := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hF_nn j z)]
    simp only [hNorm]
    rw [← ofReal_integral_eq_lintegral_ofReal (hF_int j) (Filter.Eventually.of_forall (hF_nn j))]
    simpa using congrArg ENNReal.ofReal (hFM j 1)
  have hSmall : Tendsto (fun j => M - d (p j)) atTop (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
    simpa only [sub_self] using hConst.sub hv
  have hFm : TendstoInMeasure μ F atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun j => (hF_meas j).aestronglyMeasurable) aestronglyMeasurable_const ?_
    simpa only [Pi.sub_def, sub_zero, hLp, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal hSmall
  obtain ⟨i, -, hi⟩ := hFm.exists_seq_tendsto_ae
  -- Absolute continuity gives convergence under each left translate of the law.
  have hShift (a : C) :
      Tendsto (fun j => d (p (i j) * a)) atTop (𝓝 M) := by
    let η := μ.map (a * ·)
    have : IsFiniteMeasure η := Measure.isFiniteMeasure_map _ _
    have hηlim : ∀ᵐ z ∂η, Tendsto (fun j => F (i j) z) atTop (𝓝 0) := (hAC a).ae_le hi
    have hlim : Tendsto (fun j => ∫ z, F (i j) z ∂η) atTop (𝓝 0) := by
      simpa only [integral_zero] using
        tendsto_integral_of_dominated_convergence (μ := η) (f := fun _ => 0)
          (fun _ => M + 2 * K) (fun j => (hF_meas (i j)).aestronglyMeasurable)
          (integrable_const _) (fun j => Filter.Eventually.of_forall (hF_bound (i j))) hηlim
    have hηint (j : ℕ) : (∫ z, F (i j) z ∂η) = M - d (p (i j) * a) := by
      rw [integral_map (measurable_const_mul a).aemeasurable (hF_meas _).aestronglyMeasurable]
      exact hFM (i j) a
    simp only [hηint] at hlim
    have hConst : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
    simpa only [sub_sub_cancel, sub_zero] using hConst.sub hlim
  -- Telescope the difference along powers of the translation.
  have hOrbit (k : ℕ) :
      Tendsto (fun j => u (p (i j) * s ^ k) - u (p (i j))) atTop (𝓝 ((k : ℝ) * M)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      convert ih.add (hShift (s ^ k)) using 1
      · funext j
        dsimp [d]
        rw [pow_succ, ← mul_assoc, hComm]
        ring
      · simp only [Nat.cast_succ, add_mul, one_mul]
  have hKOrbit (k : ℕ) : (k : ℝ) * M ≤ 2 * K := by
    apply le_of_tendsto (hOrbit k)
    exact Filter.Eventually.of_forall fun j => by
      linarith [(abs_le.mp (hK (p (i j) * s ^ k))).2, (abs_le.mp (hK (p (i j)))).1]
  have hM_nonpos : M ≤ 0 := by
    by_contra! hPos
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * K / M)
    exact (not_lt_of_ge (hKOrbit k)) ((div_lt_iff₀ hPos).mp hk)
  intro x
  exact sub_nonpos.mp ((hM x).trans hM_nonpos)

theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro C _ _ _ μ hAC s u hm hb hh hc x
  obtain ⟨K, hK⟩ := hb
  apply le_antisymm (central_translation_le μ hAC s u hm K hK hh hc x)
  have hnegH (y : C) : (∫ z, -u (y * z) ∂(μ : Measure C)) = -u y := by
    rw [integral_neg, hh y]
  have hneg := central_translation_le μ hAC s (fun y => -u y) hm.neg K
    (fun y => by simpa only [abs_neg] using hK y) hnegH (fun y => congrArg Neg.neg (hc y)) x
  exact neg_le_neg_iff.mp hneg
