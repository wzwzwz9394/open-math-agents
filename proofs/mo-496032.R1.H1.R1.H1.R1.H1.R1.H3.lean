import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1

-- Step mo-496032.R1.H1.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction mo-496032.R1.H1.R1.H1.R1.H1.R1
-- Credit: @ebastos

namespace OMA.MO496032H3

open scoped Manifold ContDiff Topology NNReal
open Set Filter OMA.S_mo_496032

private lemma exists_smooth_cutoff {K U : Set E3} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E3 → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ z ∈ K, χ z = 1) ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) := by
  have hcov : ∀ z ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall z (2 * r) ⊆ U := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z (hKU hz)
    refine ⟨ε / 3, by positivity, ?_⟩
    intro w hw
    apply hball
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hw
    linarith
  choose r hr_pos hr_sub using hcov
  have hopen : ∀ z : K, IsOpen (Metric.ball z.1 (r z.1 z.2)) := fun _ => Metric.isOpen_ball
  have hsub : K ⊆ ⋃ z : K, Metric.ball z.1 (r z.1 z.2) := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos z hz)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K => Metric.ball z.1 (r z.1 z.2)) hopen hsub
  let b : (z : K) → ContDiffBump z.1 := fun z =>
    ⟨r z.1 z.2, 2 * r z.1 z.2, hr_pos z.1 z.2, by linarith [hr_pos z.1 z.2]⟩
  let bf : K → E3 → ℝ := fun z w => (b z) w
  let χ : E3 → ℝ := fun w => 1 - ∏ z ∈ t, (1 - bf z w)
  have hbf_smooth : ∀ z : K, ContDiff ℝ ∞ (bf z) := fun z => (b z).contDiff
  have hbf_bounds : ∀ (z : K) (w : E3), 0 ≤ bf z w ∧ bf z w ≤ 1 := fun z w =>
    ⟨(b z).nonneg, (b z).le_one⟩
  have hprod_smooth : ∀ s : Finset K, ContDiff ℝ ∞ (fun w => ∏ z ∈ s, (1 - bf z w)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using (contDiff_const (c := (1 : ℝ)))
    | insert a s ha ih =>
      have heq : (fun w => ∏ z ∈ insert a s, (1 - bf z w)) =
          fun w => (1 - bf a w) * ∏ z ∈ s, (1 - bf z w) := by
        funext w
        exact Finset.prod_insert ha
      rw [heq]
      exact (contDiff_const.sub (hbf_smooth a)).mul ih
  have hχ_smooth : ContDiff ℝ ∞ χ := contDiff_const.sub (hprod_smooth t)
  have hχ_bounds : ∀ w, 0 ≤ χ w ∧ χ w ≤ 1 := by
    intro w
    have hprod0 : 0 ≤ ∏ z ∈ t, (1 - bf z w) :=
      Finset.prod_nonneg fun z _ => by linarith [(hbf_bounds z w).2]
    have hprod1 : ∏ z ∈ t, (1 - bf z w) ≤ 1 :=
      Finset.prod_le_one (fun z _ => by linarith [(hbf_bounds z w).2])
        (fun z _ => by linarith [(hbf_bounds z w).1])
    exact ⟨by dsimp [χ]; linarith, by dsimp [χ]; linarith⟩
  have hχ_one : ∀ w ∈ K, χ w = 1 := by
    intro w hw
    have hw' := ht hw
    simp only [mem_iUnion, exists_prop] at hw'
    obtain ⟨z, hzt, hwb⟩ := hw'
    have hbz : bf z w = 1 :=
      (b z).one_of_mem_closedBall (Metric.ball_subset_closedBall hwb)
    have hprod : ∏ z' ∈ t, (1 - bf z' w) = 0 :=
      Finset.prod_eq_zero hzt (by rw [hbz, sub_self])
    simp [χ, hprod]
  let C : Set E3 := ⋃ z ∈ t, Metric.closedBall z.1 (2 * r z.1 z.2)
  have hC_compact : IsCompact C :=
    t.isCompact_biUnion fun z _ => isCompact_closedBall z.1 (2 * r z.1 z.2)
  have hC_sub : C ⊆ U := by
    intro w hw
    simp only [C, mem_iUnion, exists_prop] at hw
    obtain ⟨z, _, hwb⟩ := hw
    exact hr_sub z.1 z.2 hwb
  have hsupp_sub : Function.support χ ⊆ C := by
    intro w hw
    by_contra hwC
    apply hw
    have hprod : ∏ z ∈ t, (1 - bf z w) = 1 := by
      apply Finset.prod_eq_one
      intro z hzt
      have hnot : w ∉ Metric.closedBall z.1 (2 * r z.1 z.2) := by
        intro hmem
        exact hwC (mem_biUnion hzt hmem)
      rw [Metric.mem_closedBall, not_le] at hnot
      have hbz : bf z w = 0 := (b z).zero_of_le_dist hnot.le
      rw [hbz, sub_zero]
    simp [χ, hprod]
  have htsupp_sub : tsupport χ ⊆ C :=
    closure_minimal hsupp_sub hC_compact.isClosed
  refine ⟨χ, hχ_smooth, hC_compact.of_isClosed_subset isClosed_closure htsupp_sub,
    htsupp_sub.trans hC_sub, hχ_one, hχ_bounds⟩

private lemma exists_lipschitz_of_contDiff_compactSupport {χ : E3 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z₁ z₂ : E3, |χ z₁ - χ z₂| ≤ M * ‖z₁ - z₂‖ := by
  have hcont : Continuous (fun z => ‖fderiv ℝ χ z‖) :=
    (hχ.continuous_fderiv (by simp)).norm
  obtain ⟨M0, hM0⟩ := hsupp.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  let M : ℝ := max M0 0
  have hMnn : 0 ≤ M := le_max_right _ _
  have hbd : ∀ z : E3, ‖fderiv ℝ χ z‖ ≤ M := by
    intro z
    by_cases hz : z ∈ tsupport χ
    · have := hM0 z hz
      rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    · have hev : χ =ᶠ[𝓝 z] 0 := by
        have hopen : IsOpen (tsupport χ)ᶜ := isClosed_closure.isOpen_compl
        filter_upwards [hopen.mem_nhds hz] with w hw
        by_contra hne
        exact hw (subset_tsupport χ hne)
      have hfd : fderiv ℝ χ z = 0 := by
        rw [hev.fderiv_eq]
        simp
      rw [hfd, norm_zero]
      exact hMnn
  refine ⟨M, hMnn, fun z₁ z₂ => ?_⟩
  have hdiff : ∀ z ∈ (univ : Set E3), DifferentiableAt ℝ χ z :=
    fun z _ => hχ.differentiable (by simp) z
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun z _ => hbd z) convex_univ (mem_univ z₂) (mem_univ z₁)
  simpa [Real.norm_eq_abs] using hmv

private lemma exists_lipschitzOn_of_contDiffOn_compact {q : E3 → E3} {U L : Set E3}
    (hU : IsOpen U) (hL : IsCompact L) (hLU : L ⊆ U) (hq : ContDiffOn ℝ ∞ q U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z₁ ∈ L, ∀ z₂ ∈ L, ‖q z₁ - q z₂‖ ≤ M * ‖z₁ - z₂‖ := by
  by_cases hLne : L.Nonempty
  · have hloc : ∀ x ∈ L, ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall x (2 * δ) ⊆ U ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ ∈ Metric.ball x (2 * δ), ∀ z₂ ∈ Metric.ball x (2 * δ),
          ‖q z₁ - q z₂‖ ≤ C * ‖z₁ - z₂‖ := by
      intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x (hLU hx)
      let δ : ℝ := ε / 3
      have hδ : 0 < δ := by positivity
      have hcb_sub : Metric.closedBall x (2 * δ) ⊆ U := by
        intro w hw
        apply hball
        rw [Metric.mem_ball]
        rw [Metric.mem_closedBall] at hw
        dsimp [δ] at hw
        linarith
      have hcont_fd : ContinuousOn (fun z => ‖fderiv ℝ q z‖) (Metric.closedBall x (2 * δ)) := by
        have hcont_within : ContinuousOn (fderivWithin ℝ q U) U :=
          hq.continuousOn_fderivWithin hU.uniqueDiffOn (by simp)
        have hcongr : EqOn (fderiv ℝ q) (fderivWithin ℝ q U) (Metric.closedBall x (2 * δ)) := by
          intro z hz
          exact (fderivWithin_of_isOpen hU (hcb_sub hz)).symm
        exact ((hcont_within.mono hcb_sub).congr hcongr).norm
      obtain ⟨C0, hC0⟩ := (isCompact_closedBall x (2 * δ)).exists_bound_of_continuousOn hcont_fd
      let C : ℝ := max C0 0
      refine ⟨δ, hδ, hcb_sub, C, le_max_right _ _, fun z₁ hz₁ z₂ hz₂ => ?_⟩
      have hdiff : ∀ z ∈ Metric.ball x (2 * δ), DifferentiableAt ℝ q z := by
        intro z hz
        exact (hq.differentiableOn (by simp) z (hcb_sub (Metric.ball_subset_closedBall hz))).differentiableAt
          (hU.mem_nhds (hcb_sub (Metric.ball_subset_closedBall hz)))
      have hbd : ∀ z ∈ Metric.ball x (2 * δ), ‖fderiv ℝ q z‖ ≤ C := by
        intro z hz
        have h1 := hC0 z (Metric.ball_subset_closedBall hz)
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (convex_ball x (2 * δ)) hz₂ hz₁
    choose δ hδ_pos hδ_sub C hC_nn hC_lip using hloc
    have hopen : ∀ x : L, IsOpen (Metric.ball x.1 (δ x.1 x.2)) := fun _ => Metric.isOpen_ball
    have hcov : L ⊆ ⋃ x : L, Metric.ball x.1 (δ x.1 x.2) := by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ_pos x hx)⟩
    obtain ⟨t, ht⟩ := hL.elim_finite_subcover (fun x : L => Metric.ball x.1 (δ x.1 x.2)) hopen hcov
    have htne : t.Nonempty := by
      obtain ⟨x, hx⟩ := hLne
      have hx' := ht hx
      simp only [mem_iUnion, exists_prop] at hx'
      obtain ⟨y, hyt, _⟩ := hx'
      exact ⟨y, hyt⟩
    let δmin : ℝ := t.inf' htne fun x => δ x.1 x.2
    have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff htne).mpr fun x _ => hδ_pos x.1 x.2
    let Cmax : ℝ := t.sup' htne fun x => C x.1 x.2
    have hCmax_nn : 0 ≤ Cmax := by
      obtain ⟨x, hxt⟩ := htne
      exact (hC_nn x.1 x.2).trans (Finset.le_sup' (fun y : L => C y.1 y.2) hxt)
    obtain ⟨Bq0, hBq0⟩ := hL.exists_bound_of_continuousOn (hq.continuousOn.mono hLU)
    let Bq : ℝ := max Bq0 0
    have hBq_nn : 0 ≤ Bq := le_max_right _ _
    let M : ℝ := max Cmax (2 * Bq / δmin)
    have hM_nn : 0 ≤ M := hCmax_nn.trans (le_max_left _ _)
    refine ⟨M, hM_nn, fun z₁ hz₁ z₂ hz₂ => ?_⟩
    by_cases hclose : ‖z₁ - z₂‖ < δmin
    · have hz₁' := ht hz₁
      simp only [mem_iUnion, exists_prop] at hz₁'
      obtain ⟨x, hxt, hx1⟩ := hz₁'
      have hδx : δmin ≤ δ x.1 x.2 := Finset.inf'_le (fun y : L => δ y.1 y.2) hxt
      have hCx : C x.1 x.2 ≤ Cmax := Finset.le_sup' (fun y : L => C y.1 y.2) hxt
      have hz₁_2 : z₁ ∈ Metric.ball x.1 (2 * δ x.1 x.2) := by
        rw [Metric.mem_ball] at hx1 ⊢
        linarith [hδ_pos x.1 x.2]
      have hz₂_2 : z₂ ∈ Metric.ball x.1 (2 * δ x.1 x.2) := by
        rw [Metric.mem_ball] at hx1 ⊢
        have htri : dist z₂ x.1 ≤ dist z₂ z₁ + dist z₁ x.1 := dist_triangle z₂ z₁ x.1
        have hd12 : dist z₂ z₁ = ‖z₁ - z₂‖ := by rw [dist_eq_norm, norm_sub_rev]
        linarith
      calc ‖q z₁ - q z₂‖
          ≤ C x.1 x.2 * ‖z₁ - z₂‖ := hC_lip x.1 x.2 z₁ hz₁_2 z₂ hz₂_2
        _ ≤ Cmax * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hCx (norm_nonneg _)
        _ ≤ M * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · push Not at hclose
      have hb1 : ‖q z₁‖ ≤ Bq := (hBq0 z₁ hz₁).trans (le_max_left _ _)
      have hb2 : ‖q z₂‖ ≤ Bq := (hBq0 z₂ hz₂).trans (le_max_left _ _)
      have h1 : 2 * Bq = (2 * Bq / δmin) * δmin := by field_simp
      calc ‖q z₁ - q z₂‖
          ≤ ‖q z₁‖ + ‖q z₂‖ := norm_sub_le _ _
        _ ≤ 2 * Bq := by linarith
        _ = (2 * Bq / δmin) * δmin := h1
        _ ≤ (2 * Bq / δmin) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_left hclose (by positivity)
        _ ≤ M * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · rw [Set.not_nonempty_iff_eq_empty] at hLne
    refine ⟨0, le_rfl, fun z₁ hz₁ => ?_⟩
    rw [hLne] at hz₁
    exact hz₁.elim

private theorem h3_proof : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro S _ _ _ f hf ⟨U, p, hU, hrange, hleft, hp⟩
  classical
  have hK : IsCompact (range f) := isCompact_range hf.continuous
  obtain ⟨χ, hχ_smooth, hχ_supp, hχ_sub, hχ_one, hχ_bounds⟩ :=
    exists_smooth_cutoff hK hU hrange
  obtain ⟨Mχ, hMχ_nn, hMχ_lip⟩ :=
    exists_lipschitz_of_contDiff_compactSupport hχ_smooth hχ_supp
  have hfp_smooth : ContDiffOn ℝ ∞ (f ∘ p) U :=
    (contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn hp))
  obtain ⟨Mp, hMp_nn, hMp_lip⟩ :=
    exists_lipschitzOn_of_contDiffOn_compact hU hχ_supp.isCompact hχ_sub hfp_smooth
  let r : ℝ := 1 / (2 * (Mχ + Mp + 1))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr_pos, fun g hg hgb hglip => ?_⟩
  let d : E3 → E3 := fun z => if z ∈ U then χ z • (g (p z) - f (p z)) else 0
  have hgp_smooth : ContDiffOn ℝ ∞ (g ∘ p) U :=
    (contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn hp))
  have hd_zero_of_not_tsupp : ∀ z, z ∉ tsupport χ → d z = 0 := by
    intro z hz
    have hχz : χ z = 0 := by
      by_contra hne
      exact hz (subset_tsupport χ hne)
    dsimp [d]
    split_ifs <;> simp [hχz]
  have hd_smooth : ContDiff ℝ ∞ d := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · have hloc : ContDiffAt ℝ ∞ (fun w => χ w • ((g ∘ p) w - (f ∘ p) w)) z :=
        hχ_smooth.contDiffAt.smul
          ((hgp_smooth.contDiffAt (hU.mem_nhds hz)).sub (hfp_smooth.contDiffAt (hU.mem_nhds hz)))
      have hev : d =ᶠ[𝓝 z] fun w => χ w • ((g ∘ p) w - (f ∘ p) w) := by
        filter_upwards [hU.mem_nhds hz] with w hw
        simp [d, hw]
      exact hloc.congr_of_eventuallyEq hev
    · have hnot : z ∉ tsupport χ := fun hmem => hz (hχ_sub hmem)
      have hopen : IsOpen (tsupport χ)ᶜ := isClosed_closure.isOpen_compl
      have hev : d =ᶠ[𝓝 z] (fun _ => (0 : E3)) := by
        filter_upwards [hopen.mem_nhds hnot] with w hw
        exact hd_zero_of_not_tsupp w hw
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hd_supp : HasCompactSupport d := by
    have hsub : Function.support d ⊆ tsupport χ := by
      intro z hz
      by_contra hnot
      exact hz (hd_zero_of_not_tsupp z hnot)
    exact hχ_supp.isCompact.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_closure)
  have hd_lip : LipschitzWith (1 / 2) d := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    have hhalf_coe : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [hhalf_coe, dist_eq_norm, dist_eq_norm]
    have hrM : r * (Mχ + Mp) ≤ 1 / 2 := by
      dsimp [r]
      have hden : 0 < 2 * (Mχ + Mp + 1) := by positivity
      rw [one_div, inv_mul_le_iff₀ hden]
      linarith
    by_cases h1 : z₁ ∈ tsupport χ <;> by_cases h2 : z₂ ∈ tsupport χ
    · have hU1 : z₁ ∈ U := hχ_sub h1
      have hU2 : z₂ ∈ U := hχ_sub h2
      have hd1 : d z₁ = χ z₁ • (g (p z₁) - f (p z₁)) := if_pos hU1
      have hd2 : d z₂ = χ z₂ • (g (p z₂) - f (p z₂)) := if_pos hU2
      rw [hd1, hd2]
      have hsplit : χ z₁ • (g (p z₁) - f (p z₁)) - χ z₂ • (g (p z₂) - f (p z₂)) =
          (χ z₁ - χ z₂) • (g (p z₁) - f (p z₁)) +
          χ z₂ • ((g (p z₁) - f (p z₁)) - (g (p z₂) - f (p z₂))) := by
        rw [sub_smul, smul_sub (χ z₂) (g (p z₁) - f (p z₁)) (g (p z₂) - f (p z₂)), sub_add_sub_cancel]
      rw [hsplit]
      have hterm1 : ‖(χ z₁ - χ z₂) • (g (p z₁) - f (p z₁))‖ ≤ Mχ * ‖z₁ - z₂‖ * r := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hMχ_lip z₁ z₂) (hgb (p z₁)) (norm_nonneg _) (by positivity)
      have hterm2 : ‖χ z₂ • ((g (p z₁) - f (p z₁)) - (g (p z₂) - f (p z₂)))‖ ≤
          r * (Mp * ‖z₁ - z₂‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_bounds z₂).1]
        have hlip_fg := hglip (p z₁) (p z₂)
        have hfp_d : ‖f (p z₁) - f (p z₂)‖ ≤ Mp * ‖z₁ - z₂‖ := hMp_lip z₁ h1 z₂ h2
        have h2a : ‖(g (p z₁) - f (p z₁)) - (g (p z₂) - f (p z₂))‖ ≤ r * (Mp * ‖z₁ - z₂‖) :=
          hlip_fg.trans (mul_le_mul_of_nonneg_left hfp_d hr_pos.le)
        calc χ z₂ * ‖(g (p z₁) - f (p z₁)) - (g (p z₂) - f (p z₂))‖
            ≤ 1 * (r * (Mp * ‖z₁ - z₂‖)) :=
              mul_le_mul (hχ_bounds z₂).2 h2a (norm_nonneg _) zero_le_one
          _ = r * (Mp * ‖z₁ - z₂‖) := one_mul _
      calc ‖(χ z₁ - χ z₂) • (g (p z₁) - f (p z₁)) +
              χ z₂ • ((g (p z₁) - f (p z₁)) - (g (p z₂) - f (p z₂)))‖
          ≤ ‖(χ z₁ - χ z₂) • (g (p z₁) - f (p z₁))‖ +
            ‖χ z₂ • ((g (p z₁) - f (p z₁)) - (g (p z₂) - f (p z₂)))‖ := norm_add_le _ _
        _ ≤ Mχ * ‖z₁ - z₂‖ * r + r * (Mp * ‖z₁ - z₂‖) := add_le_add hterm1 hterm2
        _ = (r * (Mχ + Mp)) * ‖z₁ - z₂‖ := by ring
        _ ≤ (1 / 2) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hrM (norm_nonneg _)
    · have hU1 : z₁ ∈ U := hχ_sub h1
      have hd1 : d z₁ = χ z₁ • (g (p z₁) - f (p z₁)) := if_pos hU1
      have hd2 : d z₂ = 0 := hd_zero_of_not_tsupp z₂ h2
      have hχ2 : χ z₂ = 0 := by
        by_contra hne
        exact h2 (subset_tsupport χ hne)
      rw [hd1, hd2, sub_zero, norm_smul, Real.norm_eq_abs]
      have hχ12 : |χ z₁| ≤ Mχ * ‖z₁ - z₂‖ := by
        simpa [hχ2] using hMχ_lip z₁ z₂
      have hrM1 : Mχ * r ≤ 1 / 2 := by nlinarith [hrM, hMp_nn, hr_pos]
      calc |χ z₁| * ‖g (p z₁) - f (p z₁)‖
          ≤ (Mχ * ‖z₁ - z₂‖) * r := mul_le_mul hχ12 (hgb (p z₁)) (norm_nonneg _) (by positivity)
        _ = (Mχ * r) * ‖z₁ - z₂‖ := by ring
        _ ≤ (1 / 2) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hrM1 (norm_nonneg _)
    · have hU2 : z₂ ∈ U := hχ_sub h2
      have hd1 : d z₁ = 0 := hd_zero_of_not_tsupp z₁ h1
      have hd2 : d z₂ = χ z₂ • (g (p z₂) - f (p z₂)) := if_pos hU2
      have hχ1 : χ z₁ = 0 := by
        by_contra hne
        exact h1 (subset_tsupport χ hne)
      rw [hd1, hd2, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
      have hχ21 : |χ z₂| ≤ Mχ * ‖z₁ - z₂‖ := by
        have := hMχ_lip z₁ z₂
        simpa [hχ1] using this
      have hrM1 : Mχ * r ≤ 1 / 2 := by nlinarith [hrM, hMp_nn, hr_pos]
      calc |χ z₂| * ‖g (p z₂) - f (p z₂)‖
          ≤ (Mχ * ‖z₁ - z₂‖) * r := mul_le_mul hχ21 (hgb (p z₂)) (norm_nonneg _) (by positivity)
        _ = (Mχ * r) * ‖z₁ - z₂‖ := by ring
        _ ≤ (1 / 2) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hrM1 (norm_nonneg _)
    · rw [hd_zero_of_not_tsupp z₁ h1, hd_zero_of_not_tsupp z₂ h2, sub_self, norm_zero]
      positivity
  have hd_ext : ∀ x, f x + d (f x) = g x := by
    intro x
    have hfx : f x ∈ range f := ⟨x, rfl⟩
    have hUfx : f x ∈ U := hrange hfx
    have hχfx : χ (f x) = 1 := hχ_one (f x) hfx
    simp [d, hUfx, hχfx, hleft x]
  exact ⟨d, hd_smooth, hd_lip, hd_supp, hd_ext⟩

end OMA.MO496032H3

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1.H3 :=
  OMA.MO496032H3.h3_proof
