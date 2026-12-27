import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @bigdegenenergy
/-! Radial projection of Gaussian velocities gives normalized sphere measure.
Both laws are rotation invariant and supported on the same sphere. Integrating
the symmetric characteristic function kernel in the two orders proves equality. -/

open Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal NNReal Pointwise

private lemma sphere_mass_fin (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ
    0 < Measure.hausdorffMeasure (d : ℝ) S ∧ Measure.hausdorffMeasure (d : ℝ) S < ⊤ := by
  classical
  dsimp only
  set M : ℝ := ρ ^ 2 / ((d : ℝ) + 1)
  have hM_pos : 0 < M := by positivity
  have hRM_nonneg : 0 ≤ ρ ^ 2 - M := by
    dsimp only [M]
    have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have h2 : ρ ^ 2 / ((d : ℝ) + 1) ≤ ρ ^ 2 := div_le_self (sq_nonneg ρ) h1
    linarith
  set R' : ℝ := Real.sqrt (ρ ^ 2 - M)
  set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R'
  let lift (k : Fin (d + 1)) (s : Bool) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) := fun y =>
    (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm
      (k.insertNth (α := fun _ => ℝ)
        ((if s then (1 : ℝ) else -1) * Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2))
        (fun i : Fin d => y i))
  have hcov : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ ⊆
      ⋃ (k : Fin (d + 1)) (s : Bool), lift k s '' B := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hsum : ∑ k : Fin (d + 1), (x k) ^ 2 = ρ ^ 2 := by
      have h1 : ‖x‖ ^ 2 = ρ ^ 2 := by rw [hx]
      rwa [EuclideanSpace.real_norm_sq_eq] at h1
    have hex : ∃ k : Fin (d + 1), M ≤ (x k) ^ 2 := by
      by_contra hall
      push Not at hall
      have hlt : ∑ k : Fin (d + 1), (x k) ^ 2 < ∑ _k : Fin (d + 1), M :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hall k)
      have hcard : ∑ _k : Fin (d + 1), M = ρ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, M]
        field_simp
      linarith
    rcases hex with ⟨k, hk⟩
    rw [mem_iUnion]; refine ⟨k, ?_⟩
    rw [mem_iUnion]; refine ⟨decide (0 ≤ x k), ?_⟩
    let y : EuclideanSpace ℝ (Fin d) :=
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => x (k.succAbove i)
    have hy_norm_sq : ‖y‖ ^ 2 = ρ ^ 2 - (x k) ^ 2 := by
      have hsplit := Fin.sum_univ_succAbove (fun j : Fin (d + 1) => (x j) ^ 2) k
      rw [hsum] at hsplit
      rw [EuclideanSpace.real_norm_sq_eq]
      have h1 : ∑ i : Fin d, (y i) ^ 2 = ∑ i : Fin d, (x (k.succAbove i)) ^ 2 := rfl
      rw [h1]; linarith
    refine ⟨y, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le (by linarith)
    · ext j
      change k.insertNth (α := fun _ => ℝ)
        ((if decide (0 ≤ x k) then (1 : ℝ) else -1) *
          Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2)) (fun i => x (k.succAbove i)) j = x j
      refine Fin.succAboveCases k ?_ ?_ j
      · rw [Fin.insertNth_apply_same, hy_norm_sq, sub_sub_cancel, Real.sqrt_sq_eq_abs]
        by_cases hxk : 0 ≤ x k
        · simp [hxk, abs_of_nonneg hxk]
        · simp [hxk, abs_of_neg (lt_of_not_ge hxk)]
      · intro i; rw [Fin.insertNth_apply_succAbove]
  -- Lipschitz bound on each cap
  set C : NNReal := Real.toNNReal (Real.sqrt ((d : ℝ) + 2))
  have hC_sq : ((C : ℝ)) ^ 2 = (d : ℝ) + 2 := by
    dsimp only [C]
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hlip_cap : ∀ (k : Fin (d + 1)) (s : Bool), LipschitzOnWith C (lift k s) B := by
    intro k s
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hy1_sq : ‖y₁‖ ^ 2 ≤ ρ ^ 2 - M := by
      rw [Metric.mem_closedBall, dist_zero_right] at hy₁
      have h1 : ‖y₁‖ ^ 2 ≤ R' ^ 2 := by nlinarith [norm_nonneg y₁, Real.sqrt_nonneg (ρ ^ 2 - M)]
      rwa [Real.sq_sqrt hRM_nonneg] at h1
    have hy2_sq : ‖y₂‖ ^ 2 ≤ ρ ^ 2 - M := by
      rw [Metric.mem_closedBall, dist_zero_right] at hy₂
      have h1 : ‖y₂‖ ^ 2 ≤ R' ^ 2 := by nlinarith [norm_nonneg y₂, Real.sqrt_nonneg (ρ ^ 2 - M)]
      rwa [Real.sq_sqrt hRM_nonneg] at h1
    have hy1_le_R : ‖y₁‖ ≤ ρ := by nlinarith [norm_nonneg y₁]
    have hy2_le_R : ‖y₂‖ ≤ ρ := by nlinarith [norm_nonneg y₂]
    set a₁ : ℝ := Real.sqrt (ρ ^ 2 - ‖y₁‖ ^ 2)
    set a₂ : ℝ := Real.sqrt (ρ ^ 2 - ‖y₂‖ ^ 2)
    have ha1 : Real.sqrt M ≤ a₁ := Real.sqrt_le_sqrt (by linarith)
    have ha2 : Real.sqrt M ≤ a₂ := Real.sqrt_le_sqrt (by linarith)
    have ha_sum : 2 * Real.sqrt M ≤ a₁ + a₂ := by linarith
    have ha_pos : 0 < a₁ + a₂ := lt_of_lt_of_le (by positivity) ha_sum
    have ha_diff : |a₁ - a₂| ≤ Real.sqrt ((d : ℝ) + 1) * ‖y₁ - y₂‖ := by
      have hmul : (a₁ - a₂) * (a₁ + a₂) = ‖y₂‖ ^ 2 - ‖y₁‖ ^ 2 := by
        have h1 : a₁ ^ 2 = ρ ^ 2 - ‖y₁‖ ^ 2 := Real.sq_sqrt (by linarith)
        have h2 : a₂ ^ 2 = ρ ^ 2 - ‖y₂‖ ^ 2 := Real.sq_sqrt (by linarith)
        nlinarith
      have habs : |a₁ - a₂| * (a₁ + a₂) = |‖y₂‖ - ‖y₁‖| * (‖y₂‖ + ‖y₁‖) := by
        have h1 : |(a₁ - a₂) * (a₁ + a₂)| = |‖y₂‖ ^ 2 - ‖y₁‖ ^ 2| := congrArg abs hmul
        rw [abs_mul, abs_of_pos ha_pos] at h1
        have h2 : ‖y₂‖ ^ 2 - ‖y₁‖ ^ 2 = (‖y₂‖ - ‖y₁‖) * (‖y₂‖ + ‖y₁‖) := by ring
        have hpos_norm : |‖y₂‖ + ‖y₁‖| = ‖y₂‖ + ‖y₁‖ :=
          abs_of_nonneg (by linarith [norm_nonneg y₁, norm_nonneg y₂])
        rw [h2, abs_mul, hpos_norm] at h1; exact h1
      have hnorm_diff : |‖y₂‖ - ‖y₁‖| ≤ ‖y₁ - y₂‖ := by
        rw [abs_sub_comm]; exact abs_norm_sub_norm_le y₁ y₂
      have hle1 : |a₁ - a₂| * (2 * Real.sqrt M) ≤ ‖y₁ - y₂‖ * (2 * ρ) := by
        calc |a₁ - a₂| * (2 * Real.sqrt M)
            ≤ |a₁ - a₂| * (a₁ + a₂) := mul_le_mul_of_nonneg_left ha_sum (abs_nonneg _)
          _ = |‖y₂‖ - ‖y₁‖| * (‖y₂‖ + ‖y₁‖) := habs
          _ ≤ ‖y₁ - y₂‖ * (2 * ρ) := by
              nlinarith [abs_nonneg (‖y₂‖ - ‖y₁‖), norm_nonneg (y₁ - y₂)]
      have hR_eq : ρ = Real.sqrt ((d : ℝ) + 1) * Real.sqrt M := by
        dsimp only [M]
        rw [Real.sqrt_div (sq_nonneg ρ), Real.sqrt_sq hρ.le]
        have hpos : Real.sqrt ((d : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hpos]
      rw [hR_eq] at hle1
      exact le_of_mul_le_mul_right (by linarith : |a₁ - a₂| * (2 * Real.sqrt M) ≤
        (Real.sqrt ((d : ℝ) + 1) * ‖y₁ - y₂‖) * (2 * Real.sqrt M)) (by positivity)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ k]
    have hk_term : ((lift k s y₁ - lift k s y₂) k) ^ 2 = (a₁ - a₂) ^ 2 := by
      change (k.insertNth (α := fun _ => ℝ) ((if s then (1 : ℝ) else -1) * a₁) (fun i => y₁ i) k -
        k.insertNth (α := fun _ => ℝ) ((if s then (1 : ℝ) else -1) * a₂) (fun i => y₂ i) k) ^ 2 = _
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      cases s <;> simp <;> ring
    have hrest : ∑ i : Fin d, ((lift k s y₁ - lift k s y₂) (k.succAbove i)) ^ 2 =
        ‖y₁ - y₂‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (k.insertNth (α := fun _ => ℝ) _ (fun i => y₁ i) (k.succAbove i) -
        k.insertNth (α := fun _ => ℝ) _ (fun i => y₂ i) (k.succAbove i)) ^ 2 = _
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl
    rw [hk_term, hrest, mul_pow, hC_sq]
    have ha_sq : (a₁ - a₂) ^ 2 ≤ ((d : ℝ) + 1) * ‖y₁ - y₂‖ ^ 2 := by
      have h1 : |a₁ - a₂| ^ 2 ≤ (Real.sqrt ((d : ℝ) + 1) * ‖y₁ - y₂‖) ^ 2 := by
        nlinarith [abs_nonneg (a₁ - a₂), Real.sqrt_nonneg ((d : ℝ) + 1), norm_nonneg (y₁ - y₂)]
      rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h1; exact h1
    linarith
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := Measure.hausdorffMeasure (d : ℝ)
  haveI : μ.IsAddHaarMeasure := by dsimp [μ]; infer_instance
  have hBfin : μ B < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  refine ⟨?_, ?_⟩
  · let k : Fin (d + 1) := 0
    let proj (x : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => x (k.succAbove i)
    have hproj : LipschitzWith 1 proj := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _) 
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_succAbove _ k]
      have he : ∑ i : Fin d, (proj x - proj y) i ^ 2 =
          ∑ i : Fin d, (x - y) (k.succAbove i) ^ 2 := rfl
      rw [he]
      linarith [sq_nonneg ((x - y) k)]
    let U := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ
    have hU : 0 < μ U := Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hρ)
    have hsub : U ⊆ proj '' Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ := by
      intro y hy
      have hnorm : ‖y‖ < ρ := by simpa [U, Metric.mem_ball, dist_zero_right] using hy
      refine ⟨lift k true y, ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right]
        have hs : ‖lift k true y‖ ^ 2 = ρ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ k]
          change (k.insertNth (α := fun _ => ℝ)
            ((if true then (1 : ℝ) else -1) * Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2)) (fun i => y i) k) ^ 2 +
              (∑ i : Fin d, (k.insertNth (α := fun _ => ℝ)
                ((if true then (1 : ℝ) else -1) * Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2))
                (fun i => y i) (k.succAbove i)) ^ 2) = ρ ^ 2
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, if_true, one_mul,
            Real.sq_sqrt (show 0 ≤ ρ ^ 2 - ‖y‖ ^ 2 by nlinarith [norm_nonneg y]),
            ← EuclideanSpace.real_norm_sq_eq]
          ring
        nlinarith [norm_nonneg (lift k true y)]
      · ext i
        change k.insertNth (α := fun _ => ℝ)
          ((if true then (1 : ℝ) else -1) * Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2))
          (fun i => y i) (k.succAbove i) = y i
        rw [Fin.insertNth_apply_succAbove]
    have hle := (hproj.lipschitzOnWith (s := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ)).hausdorffMeasure_image_le (Nat.cast_nonneg d)
    simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hle
    exact hU.trans_le ((measure_mono hsub).trans hle)
  · refine (measure_mono hcov).trans_lt ((measure_iUnion_le _).trans_lt ?_)
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun k _ => (measure_iUnion_le _).trans_lt ?_
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.mpr fun s _ => ((hlip_cap k s).hausdorffMeasure_image_le
      (Nat.cast_nonneg d)).trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg d) ENNReal.coe_ne_top) hBfin

private lemma sphere_eq_of_rotation
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ρ : ℝ}
    (hρ : 0 < ρ)
    (hμs : ∀ᵐ x ∂μ, ‖x‖ = ρ) (hνs : ∀ᵐ x ∂ν, ‖x‖ = ρ)
    (hμr : ∀ L : E ≃ₗᵢ[ℝ] E, μ.map L = μ)
    (hνr : ∀ L : E ≃ₗᵢ[ℝ] E, ν.map L = ν) : μ = ν := by
  have radial (ω : Measure E) (hinv : ∀ L : E ≃ₗᵢ[ℝ] E, ω.map L = ω)
      (v w : E) (h : ‖v‖ = ‖w‖) : charFun ω v = charFun ω w := by
    let L := (ℝ ∙ (v - w))ᗮ.reflection
    have hL : L v = w := Submodule.reflection_sub h
    rw [← hL, charFun_apply, charFun_apply]
    conv_rhs => rw [← hinv L, integral_map L.continuous.measurable.aemeasurable
      (by fun_prop : Measurable (fun x : E => Complex.exp (↑⟪x, L v⟫_ℝ * Complex.I))).aestronglyMeasurable]
    congr 1
    funext x
    rw [L.inner_map_map]
  apply Measure.ext_of_charFun
  funext t
  let c := ‖t‖ / ρ
  let f (z : E × E) := Complex.exp (↑⟪z.1, c • z.2⟫_ℝ * Complex.I)
  have hf : Integrable f (μ.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' (by dsimp [f]; fun_prop) (ae_of_all _ fun z => ?_)
    simp [f, Complex.norm_exp]
  have hnorm (x : E) (hx : ‖x‖ = ρ) : ‖c • x‖ = ‖t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by unfold c; positivity), hx]
    exact div_mul_cancel₀ _ hρ.ne'
  calc
    charFun μ t = ∫ y, ∫ x, f (x, y) ∂μ ∂ν := by
      have hconst : (∫ _ : E, charFun μ t ∂ν) = charFun μ t := by simp
      rw [← hconst]
      refine integral_congr_ae ?_
      filter_upwards [hνs] with y hy
      exact radial μ hμr t _ (hnorm y hy).symm
    _ = ∫ x, ∫ y, f (x, y) ∂ν ∂μ :=
      (integral_prod_symm f hf).symm.trans (integral_prod f hf)
    _ = charFun ν t := by
      have hconst : (∫ _ : E, charFun ν t ∂μ) = charFun ν t := by simp
      rw [← hconst]
      refine integral_congr_ae ?_
      filter_upwards [hμs] with x hx
      have hk : (fun y => f (x, y)) = fun y => Complex.exp (↑⟪y, c • x⟫_ℝ * Complex.I) := by
        funext y
        simp [f, inner_smul_right, real_inner_comm x y]
      simpa only [hk, charFun_apply] using radial ν hνr (c • x) t (hnorm x hx)

private abbrev Config (m : ℕ) := EuclideanSpace ℝ (Fin m × Fin 2)

private lemma sphere_mass (m : ℕ) (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ) :
    let S := Metric.sphere (0 : Config m) ρ
    0 < Measure.hausdorffMeasure (2 * (m : ℝ) - 1) S ∧
      Measure.hausdorffMeasure (2 * (m : ℝ) - 1) S < ⊤ := by
  dsimp only
  set d : ℕ := 2 * m - 1
  have hd_cast : (d : ℝ) = 2 * (m : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * m := by omega
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hcard : Fintype.card (Fin m × Fin 2) = d + 1 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
  let eFin : Fin m × Fin 2 ≃ Fin (d + 1) := Fintype.equivFinOfCardEq hcard
  let e : Config m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toFun := fun x => (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm fun j => x (eFin.symm j)
      invFun := fun y => (WithLp.equiv 2 (Fin m × Fin 2 → ℝ)).symm fun p => y (eFin p)
      left_inv := fun x => by ext p; simp
      right_inv := fun y => by ext j; simp
      map_add' := fun x y => by ext j; rfl
      map_smul' := fun c x => by ext j; rfl
      norm_map' := fun x => by
        simp only [EuclideanSpace.norm_eq]; congr 1
        exact Fintype.sum_equiv eFin.symm _ _ fun j => rfl }
  have hImg : e '' Metric.sphere (0 : Config m) ρ =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ := by
    simpa only [LinearIsometryEquiv.coe_toIsometryEquiv, map_zero] using
      e.toIsometryEquiv.image_sphere 0 ρ
  have hmass := sphere_mass_fin d hρ
  have heq : Measure.hausdorffMeasure (d : ℝ) (Metric.sphere (0 : Config m) ρ) =
      Measure.hausdorffMeasure (d : ℝ) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ) := by
    rw [← hImg]
    exact (e.toIsometryEquiv.hausdorffMeasure_image _ _).symm
  rwa [← hd_cast, heq]

private lemma gaussian_ne_zero_ae (m : ℕ) (hm : 0 < m) :
    ∀ᵐ v : Config m ∂(stdGaussian (Config m)), v ≠ 0 := by
  rw [ae_iff]
  simp only [not_not, Set.ofPred_eq_eq_singleton]
  let μ := Measure.pi (fun _ : Fin m × Fin 2 => gaussianReal 0 1)
  let i : Fin m × Fin 2 := (⟨0, hm⟩, 0)
  have hEval : MeasurePreserving (fun x : (Fin m × Fin 2) → ℝ => x i) μ (gaussianReal 0 1) :=
    measurePreserving_eval _ i
  have hn : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  letI := nullSingletonClass_gaussianReal (μ := 0) hn
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  refine measure_mono_null (show (WithLp.toLp 2) ⁻¹' ({0} : Set (Config m)) ⊆
      (fun x : (Fin m × Fin 2) → ℝ => x i) ⁻¹' {0} by
    intro x hx
    have hx' : WithLp.toLp 2 x = (0 : Config m) := hx
    have hxi := congrFun (congrArg WithLp.ofLp hx') i
    exact hxi) ?_
  rw [← Measure.map_apply hEval.measurable (measurableSet_singleton _), hEval.map_eq]
  simp

private noncomputable def scaleTo {m : ℕ} (ρ : ℝ) (v : Config m) : Config m :=
  (ρ / ‖v‖) • v

private lemma gaussian_radial (m : ℕ) (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ) :
    let σ := (Measure.hausdorffMeasure (2 * (m : ℝ) - 1)).restrict (Metric.sphere (0 : Config m) ρ)
    (stdGaussian (Config m)).map (scaleTo ρ) = (σ univ)⁻¹ • σ := by
  dsimp only
  let γ := stdGaussian (Config m)
  let s := Metric.sphere (0 : Config m) ρ
  let σ := (Measure.hausdorffMeasure (2 * (m : ℝ) - 1)).restrict s
  let μ := γ.map (scaleTo ρ)
  let ν := (σ univ)⁻¹ • σ
  have hs : MeasurableSet s := Metric.isClosed_sphere.measurableSet
  have hσ : 0 < σ univ ∧ σ univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact sphere_mass m hm hρ
  have hmeas : Measurable (scaleTo (m := m) ρ) := by unfold scaleTo; fun_prop
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  haveI : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hσ.1.ne' hσ.2.ne]
  have hμs : ∀ᵐ v ∂μ, ‖v‖ = ρ := by
    rw [ae_map_iff hmeas.aemeasurable (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
    filter_upwards [gaussian_ne_zero_ae m hm] with v hv
    have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [scaleTo, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ hnorm.ne']
  have hνs : ∀ᵐ v ∂ν, ‖v‖ = ρ := by
    have hsub : ∀ᵐ v ∂σ, v ∈ s := ae_restrict_mem hs
    exact (Measure.ae_smul_measure hsub _).mono fun v hv => mem_sphere_zero_iff_norm.mp hv
  apply sphere_eq_of_rotation hρ hμs hνs
  · intro L
    have hcomm : L ∘ scaleTo ρ = scaleTo ρ ∘ L := by
      funext v
      simp [scaleTo, Function.comp_def]
    dsimp only [μ]
    rw [Measure.map_map L.continuous.measurable hmeas, hcomm,
      ← Measure.map_map hmeas L.continuous.measurable, stdGaussian_map]
  · intro L
    change Measure.map L ((σ univ)⁻¹ • σ) = _
    rw [Measure.map_smul]
    suffices h : Measure.map L σ = σ by rw [h]
    have hpre : L ⁻¹' s = s := by
      ext v
      simp [s, mem_sphere_zero_iff_norm]
    dsimp only [σ]
    conv_lhs => rw [← hpre, ← Measure.restrict_map L.continuous.measurable hs]
    exact congrArg (fun μ : Measure (Config m) => μ.restrict s)
      (L.toIsometryEquiv.map_hausdorffMeasure _)

theorem OMA.solution : OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro m R ε hm
  let ρ := Real.sqrt (2 * (m : ℝ))
  let P := {x : Config m | OMA.S_mo_463063.Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε}
  let p := OMA.S_mo_463063.normalize (volume.restrict P)
  let γ := stdGaussian (Config m)
  let σ := (Measure.hausdorffMeasure (2 * (m : ℝ) - 1)).restrict (Metric.sphere (0 : Config m) ρ)
  haveI : IsFiniteMeasure p := by
    refine ⟨?_⟩
    change ((volume.restrict P) univ)⁻¹ * (volume.restrict P) univ < ⊤
    rcases eq_or_ne ((volume.restrict P) univ) 0 with h₀ | h₀
    · simp [h₀]
    rcases eq_or_ne ((volume.restrict P) univ) ⊤ with htop | htop
    · simp [htop]
    rw [ENNReal.inv_mul_cancel h₀ htop]
    exact ENNReal.one_lt_top
  have hmeas : Measurable (scaleTo (m := m) ρ) := by unfold scaleTo; fun_prop
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hscale : (fun z : Config m × Config m => (z.1, (‖z.2‖ / ρ)⁻¹ • z.2)) =
      Prod.map id (scaleTo ρ) := by
    funext z
    simp [Prod.map, scaleTo, inv_div]
  change _ = OMA.S_mo_463063.initialLaw m R ε 1
  unfold OMA.S_mo_463063.initialLaw
  simp only [mul_one]
  change (p.prod γ).map (fun z : Config m × Config m => (z.1, (‖z.2‖ / ρ)⁻¹ • z.2)) =
    p.prod ((σ univ)⁻¹ • σ)
  rw [hscale, ← Measure.map_prod_map p γ measurable_id hmeas, Measure.map_id]
  exact congrArg (p.prod) (gaussian_radial m hm hρ)
