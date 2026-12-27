import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2

open Real Complex MeasureTheory Filter Topology Set Metric

noncomputable def cTerm (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), ((x - (n + 1 : ℝ) : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)

noncomputable def cTermTSum (s : ℂ) : ℂ :=
  ∑' n : ℕ, cTerm n s

noncomputable def majTerm (σ : ℝ) (n : ℕ) : ℝ :=
  (1 / (2 * σ)) * ((n + 1 : ℝ) ^ (-σ) - (n + 2 : ℝ) ^ (-σ))

noncomputable def cTerm2 (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
    (((x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) / (x : ℂ) ^ (s + 2)

noncomputable def cTerm2TSum (s : ℂ) : ℂ :=
  ∑' n : ℕ, cTerm2 n s

noncomputable def majTerm2 (σ : ℝ) (n : ℕ) : ℝ :=
  (1 / (6 * (σ + 1))) * ((n + 1 : ℝ) ^ (-(σ + 1)) - (n + 2 : ℝ) ^ (-(σ + 1)))

noncomputable def cTerm4 (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
    (((x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 : ℝ) : ℂ) / (x : ℂ) ^ (s + 4)

noncomputable def cTerm4TSum (s : ℂ) : ℂ :=
  ∑' n : ℕ, cTerm4 n s

noncomputable def majTerm4 (σ : ℝ) (n : ℕ) : ℝ :=
  (1 / (30 * (σ + 3))) * ((n + 1 : ℝ) ^ (-(σ + 3)) - (n + 2 : ℝ) ^ (-(σ + 3)))

private lemma integral_sub_mid_eq_zero (a : ℝ) :
    ∫ x : ℝ in a..(a + 1), (x - (a + 1 / 2)) = 0 := by
  have h1 : ∫ x : ℝ in a..(a + 1), (x - (a + 1 / 2)) =
      (∫ x : ℝ in a..(a + 1), x) - ∫ _x : ℝ in a..(a + 1), (a + 1 / 2) := by
    apply intervalIntegral.integral_sub
    · exact continuous_id.intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  rw [h1, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_one_div_rpow_step (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), 1 / x ^ (α + 1) =
      (1 / α) * ((n + 1 : ℝ) ^ (-α) - (n + 2 : ℝ) ^ (-α)) := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have hcongr : Set.EqOn (fun x : ℝ ↦ 1 / x ^ (α + 1)) (fun x : ℝ ↦ x ^ (-(α + 1)))
      (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    intro x hx
    dsimp only
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    rw [Real.rpow_neg hxpos.le, one_div]
  rw [intervalIntegral.integral_congr hcongr]
  have h0 : (0 : ℝ) ∉ uIcc (n + 1 : ℝ) (n + 2 : ℝ) := by
    rw [uIcc_of_le hle]
    intro hmem
    linarith [hmem.1, Nat.cast_nonneg (α := ℝ) n]
  have hr : -(α + 1) ≠ -1 := by linarith
  rw [integral_rpow (Or.inr ⟨hr, h0⟩)]
  have hexp : -(α + 1) + 1 = -α := by ring
  rw [hexp]
  field_simp [hα.ne']
  ring

private lemma chebyshev_rpow (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), (x - (n + 1 : ℝ)) / x ^ (σ + 1) ≤ majTerm σ n := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  let m : ℝ := (n + 1 : ℝ) + 1 / 2
  have hm_pos : 0 < m := by
    dsimp only [m]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm_rpow_pos : 0 < m ^ (σ + 1) := Real.rpow_pos_of_pos hm_pos _
  have hpt : ∀ x ∈ Icc (n + 1 : ℝ) (n + 2 : ℝ),
      (x - (n + 1 : ℝ)) / x ^ (σ + 1) ≤
        (1 / 2) * (1 / x ^ (σ + 1)) + (x - m) / m ^ (σ + 1) := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hx_rpow_pos : 0 < x ^ (σ + 1) := Real.rpow_pos_of_pos hx_pos _
    have hprod : (x - m) * (1 / x ^ (σ + 1) - 1 / m ^ (σ + 1)) ≤ 0 := by
      rcases le_total x m with hxm | hmx
      · have hpow : x ^ (σ + 1) ≤ m ^ (σ + 1) :=
          Real.rpow_le_rpow hx_pos.le hxm (by linarith)
        have hdiv : 1 / m ^ (σ + 1) ≤ 1 / x ^ (σ + 1) :=
          one_div_le_one_div_of_le hx_rpow_pos hpow
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxm) (sub_nonneg.mpr hdiv)
      · have hpow : m ^ (σ + 1) ≤ x ^ (σ + 1) :=
          Real.rpow_le_rpow hm_pos.le hmx (by linarith)
        have hdiv : 1 / x ^ (σ + 1) ≤ 1 / m ^ (σ + 1) :=
          one_div_le_one_div_of_le hm_rpow_pos hpow
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hmx) (sub_nonpos.mpr hdiv)
    have hid : (x - (n + 1 : ℝ)) / x ^ (σ + 1) -
        ((1 / 2) * (1 / x ^ (σ + 1)) + (x - m) / m ^ (σ + 1)) =
        (x - m) * (1 / x ^ (σ + 1) - 1 / m ^ (σ + 1)) := by
      dsimp only [m]
      ring
    linarith
  have hcont_f : ContinuousOn (fun x : ℝ ↦ (x - (n + 1 : ℝ)) / x ^ (σ + 1))
      (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.div (by fun_prop) ?_ ?_
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        continuousAt_id.rpow_const (Or.inl ?_)
      change x ≠ 0
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    · intro x hx
      exact (Real.rpow_pos_of_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) _).ne'
  have hcont_g1 : ContinuousOn (fun x : ℝ ↦ (1 / 2) * (1 / x ^ (σ + 1)))
      (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine continuousOn_const.mul (ContinuousOn.div continuousOn_const ?_ ?_)
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        continuousAt_id.rpow_const (Or.inl ?_)
      change x ≠ 0
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    · intro x hx
      exact (Real.rpow_pos_of_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) _).ne'
  have hcont_g2 : ContinuousOn (fun x : ℝ ↦ (x - m) / m ^ (σ + 1))
      (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by fun_prop
  have hint_le : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), (x - (n + 1 : ℝ)) / x ^ (σ + 1) ≤
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        ((1 / 2) * (1 / x ^ (σ + 1)) + (x - m) / m ^ (σ + 1)) :=
    intervalIntegral.integral_mono_on hle (hcont_f.intervalIntegrable)
      ((hcont_g1.add hcont_g2).intervalIntegrable) hpt
  have hsplit : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
      ((1 / 2) * (1 / x ^ (σ + 1)) + (x - m) / m ^ (σ + 1)) =
      (1 / 2) * (∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), 1 / x ^ (σ + 1)) +
      (∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), (x - m)) / m ^ (σ + 1) := by
    rw [intervalIntegral.integral_add hcont_g1.intervalIntegrable hcont_g2.intervalIntegrable,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
  have hzero : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), (x - m) = 0 := by
    have heq : (n + 2 : ℝ) = (n + 1 : ℝ) + 1 := by ring
    rw [heq]
    exact integral_sub_mid_eq_zero (n + 1 : ℝ)
  rw [hsplit, hzero, zero_div, add_zero, integral_one_div_rpow_step n hσ] at hint_le
  dsimp only [majTerm]
  have hhalf : (1 / 2 : ℝ) * (1 / σ) = 1 / (2 * σ) := by field_simp [hσ.ne']
  rw [← mul_assoc, hhalf] at hint_le
  exact hint_le

private lemma hasSum_majTerm {σ : ℝ} (hσ : 0 < σ) :
    HasSum (majTerm σ) (1 / (2 * σ)) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ majTerm σ n := by
    intro n
    dsimp only [majTerm]
    apply mul_nonneg (by positivity)
    rw [sub_nonneg]
    have h1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h2 : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
    rw [Real.rpow_neg h1.le, Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1 _) (Real.rpow_le_rpow h1.le h2 hσ.le)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, majTerm σ n =
      (1 / (2 * σ)) * (1 - (N + 1 : ℝ) ^ (-σ)) := by
    intro N
    induction N with
    | zero => simp [majTerm]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [majTerm]
      push_cast
      ring
  simp_rw [hsum]
  have htend : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ) ^ (-σ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-σ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hσ
    exact h1.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun N : ℕ ↦ (1 / (2 * σ)) * (1 - (N + 1 : ℝ) ^ (-σ))) atTop
      (𝓝 ((1 / (2 * σ)) * (1 - 0))) :=
    (tendsto_const_nhds.sub htend).const_mul _
  simpa using h2

private lemma norm_cTerm_le {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) (n : ℕ) :
    ‖cTerm n s‖ ≤ majTerm δ n := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have h1 : ‖cTerm n s‖ ≤
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        ‖((x - (n + 1 : ℝ) : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hle
  have h2 : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        ‖((x - (n + 1 : ℝ) : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)‖ ≤
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), (x - (n + 1 : ℝ)) / x ^ (δ + 1) := by
    have hcont1 : ContinuousOn
        (fun x : ℝ ↦ ‖((x - (n + 1 : ℝ) : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)‖)
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      rw [uIcc_of_le hle]
      refine ContinuousOn.norm (ContinuousOn.div (by fun_prop) ?_ ?_)
      · refine continuousOn_of_forall_continuousAt fun x hx ↦
          Complex.continuousAt_ofReal_cpow_const x (s + 1) (Or.inr ?_)
        have : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
        exact this.ne'
      · intro x hx
        have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
        intro h0
        have hn0 : ‖(x : ℂ) ^ (s + 1)‖ = 0 := by rw [h0, norm_zero]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
        exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
    have hcont2 : ContinuousOn (fun x : ℝ ↦ (x - (n + 1 : ℝ)) / x ^ (δ + 1))
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      rw [uIcc_of_le hle]
      refine ContinuousOn.div (by fun_prop) ?_ ?_
      · refine continuousOn_of_forall_continuousAt fun x hx ↦
          continuousAt_id.rpow_const (Or.inl ?_)
        change x ≠ 0
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      · intro x hx
        exact (Real.rpow_pos_of_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) _).ne'
    refine intervalIntegral.integral_mono_on hle hcont1.intervalIntegrable
      hcont2.intervalIntegrable fun x hx ↦ ?_
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hx1 : 1 ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1),
      Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp only [Complex.add_re, Complex.one_re]
    gcongr
    exact sub_nonneg.mpr hx.1
  exact h1.trans (h2.trans (chebyshev_rpow n hδ))

private lemma summable_cTerm {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦ cTerm n s) := by
  have hmaj := hasSum_majTerm hs
  exact Summable.of_norm <|
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm_le hs le_rfl) hmaj.summable

private lemma differentiable_cTerm (n : ℕ) : Differentiable ℂ (cTerm n) := by
  intro s₀
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  let F : ℂ → ℝ → ℂ := fun s x ↦ ((x - (n + 1 : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s x ↦
    ((x - (n + 1 : ℝ) : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1)) * Complex.log (x : ℂ) * (-1))
  have hcTerm_eq : cTerm n = fun s ↦ ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), F s x := by
    funext s
    dsimp only [cTerm, F]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Complex.cpow_neg, div_eq_mul_inv]
  rw [hcTerm_eq]
  let B : ℝ := (n + 2 : ℝ) ^ (|s₀.re| + 2) * (Real.log (n + 2 : ℝ) + 1)
  have hF_cont : ∀ s : ℂ, ContinuousOn (F s) (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    intro s
    rw [uIcc_of_le hle]
    refine ContinuousOn.mul (by fun_prop) ?_
    refine continuousOn_of_forall_continuousAt fun x hx ↦
      Complex.continuousAt_ofReal_cpow_const x (-(s + 1)) (Or.inr ?_)
    have : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    exact this.ne'
  have hF'_cont : ContinuousOn (F' s₀) (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) continuousOn_const)
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const x (-(s₀ + 1)) (Or.inr ?_)
      have : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      exact this.ne'
    · refine (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun x hx ↦ ?_)).congr fun x hx ↦ ?_
      · simp only [mem_compl_iff, mem_singleton_iff]
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      · exact (Complex.ofReal_log (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n])).symm
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F')
    (s := Metric.ball s₀ 1)
    (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s ↦ ((hF_cont s).aestronglyMeasurable measurableSet_uIcc).mono_set
      Set.uIoc_subset_uIcc)
    ((hF_cont s₀).intervalIntegrable)
    ((hF'_cont.aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
    (Eventually.of_forall fun x hx s hs ↦ by
      rw [Set.uIoc_of_le hle] at hx
      have hx1 : 1 ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      have hxpos : 0 < x := by linarith
      have hxn2 : x ≤ (n + 2 : ℝ) := hx.2
      have hdiff_le : ‖((x - (n + 1 : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]
        linarith [hx.2]
      have hdist : ‖s - s₀‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
      have hre_ge : s₀.re - 1 ≤ s.re := by
        have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        linarith [abs_le.mp (h1.trans hdist.le)]
      have hexp_le : -(s.re + 1) ≤ |s₀.re| + 2 := by
        have := neg_abs_le s₀.re
        linarith
      have hpow_le : ‖(x : ℂ) ^ (-(s + 1))‖ ≤ (n + 2 : ℝ) ^ (|s₀.re| + 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
        calc x ^ (-(s.re + 1))
            ≤ x ^ (|s₀.re| + 2) := Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
          _ ≤ (n + 2 : ℝ) ^ (|s₀.re| + 2) :=
              Real.rpow_le_rpow hxpos.le hxn2 (by positivity)
      have hlog_le : ‖Complex.log (x : ℂ)‖ ≤ Real.log (n + 2 : ℝ) + 1 := by
        rw [← Complex.ofReal_log hxpos.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg hx1)]
        have : Real.log x ≤ Real.log (n + 2 : ℝ) := Real.log_le_log hxpos hxn2
        linarith
      dsimp only [F', B]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_one, mul_one]
      calc ‖((x - (n + 1 : ℝ) : ℝ) : ℂ)‖ * (‖(x : ℂ) ^ (-(s + 1))‖ * ‖Complex.log (x : ℂ)‖)
          ≤ 1 * ((n + 2 : ℝ) ^ (|s₀.re| + 2) * (Real.log (n + 2 : ℝ) + 1)) := by
            gcongr
        _ = (n + 2 : ℝ) ^ (|s₀.re| + 2) * (Real.log (n + 2 : ℝ) + 1) := one_mul _)
    (continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun x hx s _ ↦ by
      rw [Set.uIoc_of_le hle] at hx
      have hxne : (x : ℂ) ≠ 0 := by
        exact_mod_cast (show (0 : ℝ) < x by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]).ne'
      have h1 : HasDerivAt (fun w : ℂ ↦ -(w + 1)) (-1) s :=
        ((hasDerivAt_id s).add_const (1 : ℂ)).neg
      have h2 := h1.const_cpow (c := (x : ℂ)) (Or.inl hxne)
      exact h2.const_mul ((x - (n + 1 : ℝ) : ℝ) : ℂ))
  exact hderiv.2.differentiableAt

private lemma differentiableOn_cTermTSum :
    DifferentiableOn ℂ cTermTSum {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  have hδ : 0 < s₀.re / 2 := half_pos hs₀'
  let U : Set ℂ := {s : ℂ | s₀.re / 2 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdiffU : DifferentiableOn ℂ cTermTSum U :=
    Complex.differentiableOn_tsum_of_summable_norm (hasSum_majTerm hδ).summable
      (fun n ↦ (differentiable_cTerm n).differentiableOn) hU_open
      (fun n w hw ↦ norm_cTerm_le hδ (le_of_lt hw) n)
  have hs₀U : s₀ ∈ U := by
    change s₀.re / 2 < s₀.re
    linarith
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀U)).differentiableWithinAt

private lemma isPreconnected_rightHalfPlane_sdiff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  let A1 : Set ℂ := {s : ℂ | 1 < s.re}
  let A2 : Set ℂ := {s : ℂ | 0 < s.re ∧ 0 < s.im}
  let A3 : Set ℂ := {s : ℂ | 0 < s.re ∧ s.im < 0}
  let A4 : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}
  have hA1 : Convex ℝ A1 := by
    intro x hx y hy a b ha hb hab
    simp only [A1, Set.mem_setOf_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hA2 : Convex ℝ A2 := by
    intro x hx y hy a b ha hb hab
    simp only [A2, Set.mem_setOf_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  have hA3 : Convex ℝ A3 := by
    intro x hx y hy a b ha hb hab
    simp only [A3, Set.mem_setOf_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  have hA4 : Convex ℝ A4 := by
    intro x hx y hy a b ha hb hab
    simp only [A4, Set.mem_setOf_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  have h12 : IsPreconnected (A1 ∪ A2) :=
    hA1.isPreconnected.union (2 + Complex.I)
      (by simp [A1]) (by simp [A2]) hA2.isPreconnected
  have h123 : IsPreconnected ((A1 ∪ A2) ∪ A3) :=
    h12.union (2 - Complex.I)
      (Or.inl (by simp [A1])) (by simp [A3]) hA3.isPreconnected
  have h1234 : IsPreconnected (((A1 ∪ A2) ∪ A3) ∪ A4) :=
    h123.union ((1 / 2 : ℂ) + Complex.I)
      (Or.inl (Or.inr (by norm_num [A2])))
      (by norm_num [A4]) hA4.isPreconnected
  have heq : (((A1 ∪ A2) ∪ A3) ∪ A4) = ({s : ℂ | 0 < s.re} \ {1}) := by
    ext s
    simp only [mem_union, mem_diff, mem_setOf_eq, mem_singleton_iff, A1, A2, A3, A4]
    constructor
    · rintro (((h1 | ⟨h2a, h2b⟩) | ⟨h3a, h3b⟩) | ⟨h4a, h4b⟩)
      · exact ⟨by linarith, fun h ↦ by subst h; norm_num at h1⟩
      · exact ⟨h2a, fun h ↦ by subst h; norm_num at h2b⟩
      · exact ⟨h3a, fun h ↦ by subst h; norm_num at h3b⟩
      · exact ⟨h4a, fun h ↦ by subst h; norm_num at h4b⟩
    · rintro ⟨hpos, hne⟩
      rcases lt_trichotomy s.re 1 with hlt | heq1 | hgt
      · exact Or.inr ⟨hpos, hlt⟩
      · have him : s.im ≠ 0 := by
          intro h0
          apply hne
          exact Complex.ext heq1 (by simpa using h0)
        rcases lt_or_gt_of_ne him with hneg | hposim
        · exact Or.inl (Or.inr ⟨hpos, hneg⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hpos, hposim⟩))
      · exact Or.inl (Or.inl (Or.inl hgt))
  rwa [← heq]

private lemma cTermTSum_ofReal (x : ℝ) :
    cTermTSum (x : ℂ) = ((ZetaAsymptotics.termTSum x : ℝ) : ℂ) := by
  dsimp only [cTermTSum, ZetaAsymptotics.termTSum]
  rw [Complex.ofReal_tsum]
  congr 1
  funext n
  dsimp only [cTerm, ZetaAsymptotics.term]
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ ((t - (n + 1 : ℝ) : ℝ) : ℂ) / (t : ℂ) ^ ((x : ℂ) + 1))
      (fun t : ℝ ↦ (((t - (n + 1 : ℝ)) / t ^ (x + 1) : ℝ) : ℂ))
      (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    intro t ht
    dsimp only
    rw [uIcc_of_le hle] at ht
    have htpos : 0 < t := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
    rw [Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.ofReal_cpow htpos.le]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal]
  congr 1
  simp only [Nat.cast_add, Nat.cast_one]
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]

lemma riemannZeta_eq_eulerMaclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s * (1 / (s - 1) - cTermTSum s) := by
  let V : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hf_an : AnalyticOnNhd ℂ riemannZeta V :=
    analyticOn_riemannZeta.mono fun z hz ↦ hz.2
  have hg_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z * (1 / (z - 1) - cTermTSum z)) V := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 / (w - 1)) z :=
      (differentiableAt_const _).div ((differentiableAt_id).sub (differentiableAt_const _))
        (sub_ne_zero.mpr hz.2)
    have h2 : DifferentiableAt ℂ cTermTSum z :=
      (differentiableOn_cTermTSum.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.1))
    exact ((differentiableAt_id).mul (h1.sub h2)).differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ z * (1 / (z - 1) - cTermTSum z)) V :=
    hg_diff.analyticOnNhd hV_open
  have hreal : ∀ x : ℝ, 1 < x →
      riemannZeta (x : ℂ) = (x : ℂ) * (1 / ((x : ℂ) - 1) - cTermTSum (x : ℂ)) := by
    intro x hx
    have haux := ZetaAsymptotics.zeta_limit_aux1 hx
    have hzeta : riemannZeta (x : ℂ) = ((∑' n : ℕ, 1 / (n + 1 : ℝ) ^ x : ℝ) : ℂ) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hx), Complex.ofReal_tsum]
      congr 1
      funext n
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
      norm_cast
    rw [hzeta, cTermTSum_ofReal x]
    have hsub : ((x : ℂ) - 1) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hx.ne'
    have hcast : ((∑' n : ℕ, 1 / (n + 1 : ℝ) ^ x : ℝ) : ℂ) - 1 / ((x : ℂ) - 1) =
        1 - (x : ℂ) * ((ZetaAsymptotics.termTSum x : ℝ) : ℂ) := by
      exact_mod_cast haux
    have halg : (x : ℂ) * (1 / ((x : ℂ) - 1)) = 1 + 1 / ((x : ℂ) - 1) := by
      field_simp [hsub]
      ring
    linear_combination hcast - halg
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ),
      riemannZeta z = z * (1 / (z - 1) - cTermTSum z) := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨((2 + δ : ℝ) : ℂ), hball ⟨?_, ?_⟩, hreal (2 + δ) (by linarith)⟩
    · rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : ((2 + δ : ℝ) : ℂ) - (2 : ℂ) = (δ : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re, Complex.re_ofNat] at hre
      linarith
  have heqOn := hf_an.eqOn_of_preconnected_of_frequently_eq hg_an
    isPreconnected_rightHalfPlane_sdiff_one
    (by norm_num [V] : (2 : ℂ) ∈ V) hfreq
  exact heqOn ⟨hs, hs1⟩

private lemma convex_rpow_le (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
      (x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) / x ^ (σ + 2) ≤ majTerm2 σ n := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  let a : ℝ := (n + 1 : ℝ)
  let p1 : ℝ → ℝ := fun x ↦ -((x - a) * (1 - (x - a)) * (1 - 2 * (x - a)) / 6)
  let p2 : ℝ → ℝ := fun x ↦ -((x - a) ^ 2 * (1 - (x - a)) ^ 2 / 12)
  let G : ℝ → ℝ := fun x ↦ p1 x * x ^ (-(σ + 2)) + p2 x * (σ + 2) * x ^ (-(σ + 3))
  let g1 : ℝ → ℝ := fun x ↦ ((x - a) * (1 - (x - a)) - 1 / 6) * x ^ (-(σ + 2))
  let g2 : ℝ → ℝ := fun x ↦
    ((x - a) ^ 2 * (1 - (x - a)) ^ 2 / 12) * (σ + 2) * (σ + 3) * x ^ (-(σ + 4))
  have hderiv : ∀ x ∈ uIcc (n + 1 : ℝ) (n + 2 : ℝ), HasDerivAt G (g1 x + g2 x) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hxne : x ≠ 0 := hxpos.ne'
    have hu : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h1u : HasDerivAt (fun t : ℝ ↦ 1 - (t - a)) (-1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub hu |>.congr_deriv (by ring)
    have h12u : HasDerivAt (fun t : ℝ ↦ 1 - 2 * (t - a)) (-2) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hu.const_mul 2)).congr_deriv (by ring)
    have hp1 : HasDerivAt p1 ((x - a) * (1 - (x - a)) - 1 / 6) x := by
      have hprod := (hu.mul h1u).mul h12u
      have hdiv := (hprod.div_const 6).neg
      exact hdiv.congr_deriv (by simp only [Pi.mul_apply]; ring)
    have hp2 : HasDerivAt p2 (p1 x) x := by
      have hsq1 := hu.pow 2
      have hsq2 := h1u.pow 2
      have hprod := hsq1.mul hsq2
      have hdiv := (hprod.div_const 12).neg
      exact hdiv.congr_deriv (by dsimp only [p1]; simp only [Pi.pow_apply]; ring)
    have hr1 : HasDerivAt (fun t : ℝ ↦ t ^ (-(σ + 2))) (-(σ + 2) * x ^ (-(σ + 3))) x := by
      have h := Real.hasDerivAt_rpow_const (p := -(σ + 2)) (Or.inl hxne)
      exact h.congr_deriv (by rw [show -(σ + 2) - 1 = -(σ + 3) by ring])
    have hr2 : HasDerivAt (fun t : ℝ ↦ t ^ (-(σ + 3))) (-(σ + 3) * x ^ (-(σ + 4))) x := by
      have h := Real.hasDerivAt_rpow_const (p := -(σ + 3)) (Or.inl hxne)
      exact h.congr_deriv (by rw [show -(σ + 3) - 1 = -(σ + 4) by ring])
    have ht1 := hp1.mul hr1
    have ht2 := (hp2.mul_const (σ + 2)).mul hr2
    have hsum := ht1.add ht2
    refine hsum.congr_deriv ?_
    dsimp only [p1, p2, g1, g2]
    ring
  have hcont_g1 : ContinuousOn g1 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.mul (by fun_prop) ?_
    refine continuousOn_of_forall_continuousAt fun x hx ↦
      continuousAt_id.rpow_const (Or.inl ?_)
    change x ≠ 0
    linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
  have hcont_g2 : ContinuousOn g2 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.mul (by fun_prop) ?_
    refine continuousOn_of_forall_continuousAt fun x hx ↦
      continuousAt_id.rpow_const (Or.inl ?_)
    change x ≠ 0
    linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont_g1.add hcont_g2).intervalIntegrable)
  have hGa : G (n + 1 : ℝ) = 0 := by
    dsimp only [G, p1, p2, a]
    ring
  have hGb : G (n + 2 : ℝ) = 0 := by
    dsimp only [G, p1, p2, a]
    have h1 : (n + 2 : ℝ) - (n + 1 : ℝ) = 1 := by ring
    rw [h1]
    ring
  rw [hGa, hGb, sub_zero,
    intervalIntegral.integral_add hcont_g1.intervalIntegrable hcont_g2.intervalIntegrable] at hftc
  have hg2_nonneg : 0 ≤ ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), g2 x := by
    apply intervalIntegral.integral_nonneg hle
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    dsimp only [g2]
    positivity
  have hg1_le : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), g1 x ≤ 0 := by linarith
  have hsplit : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), g1 x =
      (∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        (x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) / x ^ (σ + 2)) -
      (1 / 6) * ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), 1 / x ^ ((σ + 1) + 1) := by
    have hcongr1 : Set.EqOn g1
        (fun x : ℝ ↦ (x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) / x ^ (σ + 2) -
          (1 / 6) * (1 / x ^ ((σ + 1) + 1)))
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      intro x hx
      rw [uIcc_of_le hle] at hx
      have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      dsimp only [g1, a]
      rw [Real.rpow_neg hxpos.le, show (σ + 1) + 1 = σ + 2 by ring]
      have h1sub : 1 - (x - (n + 1 : ℝ)) = (n + 2 : ℝ) - x := by ring
      rw [h1sub]
      ring
    rw [intervalIntegral.integral_congr hcongr1]
    have hcontA : ContinuousOn
        (fun x : ℝ ↦ (x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) / x ^ (σ + 2))
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      rw [uIcc_of_le hle]
      refine ContinuousOn.div (by fun_prop) ?_ ?_
      · refine continuousOn_of_forall_continuousAt fun x hx ↦
          continuousAt_id.rpow_const (Or.inl ?_)
        change x ≠ 0
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      · intro x hx
        exact (Real.rpow_pos_of_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) _).ne'
    have hcontB : ContinuousOn (fun x : ℝ ↦ (1 / 6) * (1 / x ^ ((σ + 1) + 1)))
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      rw [uIcc_of_le hle]
      refine continuousOn_const.mul (ContinuousOn.div continuousOn_const ?_ ?_)
      · refine continuousOn_of_forall_continuousAt fun x hx ↦
          continuousAt_id.rpow_const (Or.inl ?_)
        change x ≠ 0
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      · intro x hx
        exact (Real.rpow_pos_of_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) _).ne'
    rw [intervalIntegral.integral_sub hcontA.intervalIntegrable hcontB.intervalIntegrable,
      intervalIntegral.integral_const_mul]
  rw [hsplit, integral_one_div_rpow_step n (by linarith : 0 < σ + 1)] at hg1_le
  dsimp only [majTerm2]
  have hfac : (1 / 6 : ℝ) * (1 / (σ + 1)) = 1 / (6 * (σ + 1)) := by
    have hne : σ + 1 ≠ 0 := by linarith
    field_simp [hne]
  rw [← mul_assoc, hfac] at hg1_le
  linarith

private lemma hasSum_majTerm2 {σ : ℝ} (hσ : 0 < σ) :
    HasSum (majTerm2 σ) (1 / (6 * (σ + 1))) := by
  have hα : 0 < σ + 1 := by linarith
  have hnonneg : ∀ n : ℕ, 0 ≤ majTerm2 σ n := by
    intro n
    dsimp only [majTerm2]
    apply mul_nonneg (by positivity)
    rw [sub_nonneg]
    have h1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h2 : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
    rw [Real.rpow_neg h1.le, Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1 _) (Real.rpow_le_rpow h1.le h2 hα.le)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, majTerm2 σ n =
      (1 / (6 * (σ + 1))) * (1 - (N + 1 : ℝ) ^ (-(σ + 1))) := by
    intro N
    induction N with
    | zero => simp [majTerm2]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [majTerm2]
      push_cast
      ring
  simp_rw [hsum]
  have htend : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ) ^ (-(σ + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(σ + 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hα
    exact h1.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun N : ℕ ↦ (1 / (6 * (σ + 1))) * (1 - (N + 1 : ℝ) ^ (-(σ + 1)))) atTop
      (𝓝 ((1 / (6 * (σ + 1))) * (1 - 0))) :=
    (tendsto_const_nhds.sub htend).const_mul _
  simpa using h2

private lemma norm_cTerm2_le {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖cTerm2 n s‖ ≤ majTerm2 s.re n := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have h1 : ‖cTerm2 n s‖ ≤
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        ‖(((x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) / (x : ℂ) ^ (s + 2)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hle
  have h2 : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        ‖(((x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) / (x : ℂ) ^ (s + 2)‖ =
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        (x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) / x ^ (s.re + 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hnonneg : 0 ≤ (x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) :=
      mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg,
      Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp only [Complex.add_re, Complex.re_ofNat]
  rw [h2] at h1
  exact h1.trans (convex_rpow_le n hs)

private lemma summable_cTerm2 {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦ cTerm2 n s) := by
  have hmaj := hasSum_majTerm2 hs
  exact Summable.of_norm <|
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm2_le hs) hmaj.summable

private lemma cTerm_add_cTerm2 (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    cTerm n s + ((s + 1) / 2) * cTerm2 n s =
      (1 / (2 * s)) * (((n + 1 : ℝ) : ℂ) ^ (-s) - ((n + 2 : ℝ) : ℂ) ^ (-s)) := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have hsne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have hs1ne : s + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  let a : ℝ := (n + 1 : ℝ)
  let F : ℝ → ℂ := fun x ↦
    ((((x - a) ^ 2 - (x - a)) / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) -
      (1 / (2 * s)) * (x : ℂ) ^ (-s)
  let f1 : ℝ → ℂ := fun x ↦ ((x - a : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)
  let f2 : ℝ → ℂ := fun x ↦
    ((s + 1) / 2) * ((((x - a) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) / (x : ℂ) ^ (s + 2))
  have hderiv : ∀ x ∈ uIcc (n + 1 : ℝ) (n + 2 : ℝ), HasDerivAt F (f1 x + f2 x) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hxne : x ≠ 0 := hxpos.ne'
    have hq_real : HasDerivAt (fun t : ℝ ↦ ((t - a) ^ 2 - (t - a)) / 2) (x - a - 1 / 2) x := by
      have hu : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
      exact (((hu.pow 2).sub hu).div_const 2).congr_deriv (by ring)
    have hq : HasDerivAt (fun t : ℝ ↦ ((((t - a) ^ 2 - (t - a)) / 2 : ℝ) : ℂ))
        ((x - a - 1 / 2 : ℝ) : ℂ) x := hq_real.ofReal_comp
    have hp1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-(s + 1)))
        (-(s + 1) * (x : ℂ) ^ (-(s + 2))) x := by
      have h := hasDerivAt_ofReal_cpow_const hxne (r := -(s + 1)) (neg_ne_zero.mpr hs1ne)
      convert h using 2
      ring
    have hp2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-s))
        (-s * (x : ℂ) ^ (-(s + 1))) x := by
      have h := hasDerivAt_ofReal_cpow_const hxne (r := -s) (neg_ne_zero.mpr hsne)
      convert h using 2
      ring
    have hF := (hq.mul hp1).sub (hp2.const_mul (1 / (2 * s)))
    refine hF.congr_deriv ?_
    dsimp only [f1, f2]
    have hcast1 : ((x - a - 1 / 2 : ℝ) : ℂ) = ((x - a : ℝ) : ℂ) - 1 / 2 := by
      push_cast
      ring
    have hcast2 : ((((x - a) ^ 2 - (x - a)) / 2 : ℝ) : ℂ) =
        -((((x - a) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) / 2) := by
      have hr : ((x - a) ^ 2 - (x - a)) / 2 = -((x - a) * ((n + 2 : ℝ) - x) / 2) := by
        dsimp only [a]
        ring
      rw [hr]
      push_cast
      ring
    rw [hcast1, hcast2, Complex.cpow_neg, Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv]
    field_simp [hsne]
    ring
  have hcont1 : ContinuousOn f1 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.div (by fun_prop) ?_ ?_
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const x (s + 1) (Or.inr ?_)
      exact (show (0 : ℝ) < x by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]).ne'
    · intro x hx h0
      have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      have hn0 : ‖(x : ℂ) ^ (s + 1)‖ = 0 := by rw [h0, norm_zero]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
      exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
  have hcont2 : ContinuousOn f2 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) ?_ ?_)
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const x (s + 2) (Or.inr ?_)
      exact (show (0 : ℝ) < x by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]).ne'
    · intro x hx h0
      have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      have hn0 : ‖(x : ℂ) ^ (s + 2)‖ = 0 := by rw [h0, norm_zero]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
      exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont1.add hcont2).intervalIntegrable)
  rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable] at hftc
  have hint1 : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), f1 x = cTerm n s := rfl
  have hint2 : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), f2 x = ((s + 1) / 2) * cTerm2 n s := by
    dsimp only [f2, cTerm2]
    exact intervalIntegral.integral_const_mul _ _
  have hFa : F (n + 1 : ℝ) = -(1 / (2 * s)) * ((n + 1 : ℝ) : ℂ) ^ (-s) := by
    dsimp only [F, a]
    simp
  have hFb : F (n + 2 : ℝ) = -(1 / (2 * s)) * ((n + 2 : ℝ) : ℂ) ^ (-s) := by
    dsimp only [F, a]
    have h1 : (n + 2 : ℝ) - (n + 1 : ℝ) = 1 := by ring
    rw [h1]
    norm_num
  rw [hint1, hint2, hFa, hFb] at hftc
  rw [hftc]
  ring

private lemma hasSum_tele {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n : ℕ ↦ (1 / (2 * s)) * (((n + 1 : ℝ) : ℂ) ^ (-s) - ((n + 2 : ℝ) : ℂ) ^ (-s)))
      (1 / (2 * s)) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N,
        (1 / (2 * s)) * (((n + 1 : ℝ) : ℂ) ^ (-s) - ((n + 2 : ℝ) : ℂ) ^ (-s)) =
        (1 / (2 * s)) * (1 - ((N + 1 : ℝ) : ℂ) ^ (-s)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have hcast : ((N : ℂ) + 1 + 1 : ℂ) = (N : ℂ) + 2 := by ring
        rw [hcast]
        ring
    simp_rw [hsum]
    have htend : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ N : ℕ, ‖((N + 1 : ℝ) : ℂ) ^ (-s)‖ = (N + 1 : ℝ) ^ (-s.re) := by
        intro N
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < N + 1), Complex.neg_re]
      simp_rw [hnorm]
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (-s.re)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hs
      exact h1.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun N : ℕ ↦ (1 / (2 * s)) * (1 - ((N + 1 : ℝ) : ℂ) ^ (-s))) atTop
        (𝓝 ((1 / (2 * s)) * (1 - 0))) :=
      (tendsto_const_nhds.sub htend).const_mul _
    simpa using h2
  · have hsum1 : Summable (fun n : ℕ ↦ ‖cTerm n s‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm_le hs le_rfl)
        (hasSum_majTerm hs).summable
    have hsum2 : Summable (fun n : ℕ ↦ ‖((s + 1) / 2) * cTerm2 n s‖) := by
      simp_rw [norm_mul]
      exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm2_le hs)
        (hasSum_majTerm2 hs).summable).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hsum1.add hsum2)
    rw [← cTerm_add_cTerm2 n hs]
    exact norm_add_le _ _

lemma riemannZeta_eq_eulerMaclaurin2 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = ((s + 1) / 2) * (1 / (s - 1) + s * cTerm2TSum s) := by
  have hsne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have hsubne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1 : HasSum (fun n : ℕ ↦ cTerm n s) (cTermTSum s) := (summable_cTerm hs).hasSum
  have h2 : HasSum (fun n : ℕ ↦ ((s + 1) / 2) * cTerm2 n s) (((s + 1) / 2) * cTerm2TSum s) :=
    (summable_cTerm2 hs).hasSum.mul_left _
  have h12 : HasSum (fun n : ℕ ↦ cTerm n s + ((s + 1) / 2) * cTerm2 n s)
      (cTermTSum s + ((s + 1) / 2) * cTerm2TSum s) := h1.add h2
  have htele := hasSum_tele hs
  have hcongr : (fun n : ℕ ↦ cTerm n s + ((s + 1) / 2) * cTerm2 n s) =
      (fun n : ℕ ↦ (1 / (2 * s)) * (((n + 1 : ℝ) : ℂ) ^ (-s) - ((n + 2 : ℝ) : ℂ) ^ (-s))) := by
    funext n
    exact cTerm_add_cTerm2 n hs
  rw [hcongr] at h12
  have hrel : cTermTSum s + ((s + 1) / 2) * cTerm2TSum s = 1 / (2 * s) :=
    h12.unique htele
  have hEM := riemannZeta_eq_eulerMaclaurin hs hs1
  rw [hEM]
  have hcT : cTermTSum s = 1 / (2 * s) - ((s + 1) / 2) * cTerm2TSum s :=
    eq_sub_of_add_eq hrel
  rw [hcT]
  field_simp [hsne, hsubne]
  ring

private lemma convex_rpow4_le (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
      (x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 / x ^ (σ + 4) ≤ majTerm4 σ n := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  let a : ℝ := (n + 1 : ℝ)
  let p1 : ℝ → ℝ := fun x ↦
    (1 / 5 : ℝ) * (x - a) ^ 5 - (1 / 2 : ℝ) * (x - a) ^ 4 +
      (1 / 3 : ℝ) * (x - a) ^ 3 - (1 / 30 : ℝ) * (x - a)
  let p2 : ℝ → ℝ := fun x ↦
    -((x - a) ^ 2 * (1 - (x - a)) ^ 2 * (1 + 2 * (x - a) - 2 * (x - a) ^ 2) / 60)
  let G : ℝ → ℝ := fun x ↦ p1 x * x ^ (-(σ + 4)) + p2 x * (σ + 4) * x ^ (-(σ + 5))
  let g1 : ℝ → ℝ := fun x ↦ ((x - a) ^ 2 * (1 - (x - a)) ^ 2 - 1 / 30) * x ^ (-(σ + 4))
  let g2 : ℝ → ℝ := fun x ↦
    ((x - a) ^ 2 * (1 - (x - a)) ^ 2 * (1 + 2 * (x - a) * (1 - (x - a))) / 60) *
      (σ + 4) * (σ + 5) * x ^ (-(σ + 6))
  have hderiv : ∀ x ∈ uIcc (n + 1 : ℝ) (n + 2 : ℝ), HasDerivAt G (g1 x + g2 x) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hxne : x ≠ 0 := hxpos.ne'
    have hu : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h1u : HasDerivAt (fun t : ℝ ↦ 1 - (t - a)) (-1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub hu |>.congr_deriv (by ring)
    have hq3 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * (t - a) - 2 * (t - a) ^ 2)
        (2 - 4 * (x - a)) x := by
      have h1 := ((hasDerivAt_const x (1 : ℝ)).add (hu.const_mul 2)).sub ((hu.pow 2).const_mul 2)
      exact h1.congr_deriv (by ring)
    have hp1 : HasDerivAt p1 ((x - a) ^ 2 * (1 - (x - a)) ^ 2 - 1 / 30) x := by
      have h5 := (hu.pow 5).const_mul (1 / 5 : ℝ)
      have h4 := (hu.pow 4).const_mul (1 / 2 : ℝ)
      have h3 := (hu.pow 3).const_mul (1 / 3 : ℝ)
      have h1 := hu.const_mul (1 / 30 : ℝ)
      exact (((h5.sub h4).add h3).sub h1).congr_deriv (by ring)
    have hp2 : HasDerivAt p2 (p1 x) x := by
      have hprod := ((hu.pow 2).mul (h1u.pow 2)).mul hq3
      have hdiv := (hprod.div_const 60).neg
      exact hdiv.congr_deriv (by dsimp only [p1]; simp only [Pi.mul_apply, Pi.pow_apply]; ring)
    have hr1 : HasDerivAt (fun t : ℝ ↦ t ^ (-(σ + 4))) (-(σ + 4) * x ^ (-(σ + 5))) x := by
      have h := Real.hasDerivAt_rpow_const (p := -(σ + 4)) (Or.inl hxne)
      exact h.congr_deriv (by rw [show -(σ + 4) - 1 = -(σ + 5) by ring])
    have hr2 : HasDerivAt (fun t : ℝ ↦ t ^ (-(σ + 5))) (-(σ + 5) * x ^ (-(σ + 6))) x := by
      have h := Real.hasDerivAt_rpow_const (p := -(σ + 5)) (Or.inl hxne)
      exact h.congr_deriv (by rw [show -(σ + 5) - 1 = -(σ + 6) by ring])
    have ht1 := hp1.mul hr1
    have ht2 := (hp2.mul_const (σ + 4)).mul hr2
    have hsum := ht1.add ht2
    refine hsum.congr_deriv ?_
    dsimp only [p1, p2, g1, g2]
    ring
  have hcont_g1 : ContinuousOn g1 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.mul (by fun_prop) ?_
    refine continuousOn_of_forall_continuousAt fun x hx ↦
      continuousAt_id.rpow_const (Or.inl ?_)
    change x ≠ 0
    linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
  have hcont_g2 : ContinuousOn g2 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.mul (by fun_prop) ?_
    refine continuousOn_of_forall_continuousAt fun x hx ↦
      continuousAt_id.rpow_const (Or.inl ?_)
    change x ≠ 0
    linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont_g1.add hcont_g2).intervalIntegrable)
  have hGa : G (n + 1 : ℝ) = 0 := by
    dsimp only [G, p1, p2, a]
    ring
  have hGb : G (n + 2 : ℝ) = 0 := by
    dsimp only [G, p1, p2, a]
    have h1 : (n + 2 : ℝ) - (n + 1 : ℝ) = 1 := by ring
    rw [h1]
    ring
  rw [hGa, hGb, sub_zero,
    intervalIntegral.integral_add hcont_g1.intervalIntegrable hcont_g2.intervalIntegrable] at hftc
  have hg2_nonneg : 0 ≤ ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), g2 x := by
    apply intervalIntegral.integral_nonneg hle
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hu0 : 0 ≤ x - a := by dsimp only [a]; linarith [hx.1]
    have hu1 : 0 ≤ 1 - (x - a) := by dsimp only [a]; linarith [hx.2]
    dsimp only [g2]
    positivity
  have hg1_le : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), g1 x ≤ 0 := by linarith
  have hsplit : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), g1 x =
      (∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        (x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 / x ^ (σ + 4)) -
      (1 / 30) * ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), 1 / x ^ ((σ + 3) + 1) := by
    have hcongr1 : Set.EqOn g1
        (fun x : ℝ ↦ (x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 / x ^ (σ + 4) -
          (1 / 30) * (1 / x ^ ((σ + 3) + 1)))
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      intro x hx
      rw [uIcc_of_le hle] at hx
      have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      dsimp only [g1, a]
      rw [Real.rpow_neg hxpos.le, show (σ + 3) + 1 = σ + 4 by ring]
      have h1sub : 1 - (x - (n + 1 : ℝ)) = (n + 2 : ℝ) - x := by ring
      rw [h1sub]
      ring
    rw [intervalIntegral.integral_congr hcongr1]
    have hcontA : ContinuousOn
        (fun x : ℝ ↦ (x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 / x ^ (σ + 4))
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      rw [uIcc_of_le hle]
      refine ContinuousOn.div (by fun_prop) ?_ ?_
      · refine continuousOn_of_forall_continuousAt fun x hx ↦
          continuousAt_id.rpow_const (Or.inl ?_)
        change x ≠ 0
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      · intro x hx
        exact (Real.rpow_pos_of_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) _).ne'
    have hcontB : ContinuousOn (fun x : ℝ ↦ (1 / 30) * (1 / x ^ ((σ + 3) + 1)))
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      rw [uIcc_of_le hle]
      refine continuousOn_const.mul (ContinuousOn.div continuousOn_const ?_ ?_)
      · refine continuousOn_of_forall_continuousAt fun x hx ↦
          continuousAt_id.rpow_const (Or.inl ?_)
        change x ≠ 0
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      · intro x hx
        exact (Real.rpow_pos_of_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) _).ne'
    rw [intervalIntegral.integral_sub hcontA.intervalIntegrable hcontB.intervalIntegrable,
      intervalIntegral.integral_const_mul]
  rw [hsplit, integral_one_div_rpow_step n (by linarith : 0 < σ + 3)] at hg1_le
  dsimp only [majTerm4]
  have hfac : (1 / 30 : ℝ) * (1 / (σ + 3)) = 1 / (30 * (σ + 3)) := by
    have hne : σ + 3 ≠ 0 := by linarith
    field_simp [hne]
  rw [← mul_assoc, hfac] at hg1_le
  linarith

private lemma hasSum_majTerm4 {σ : ℝ} (hσ : 0 < σ) :
    HasSum (majTerm4 σ) (1 / (30 * (σ + 3))) := by
  have hα : 0 < σ + 3 := by linarith
  have hnonneg : ∀ n : ℕ, 0 ≤ majTerm4 σ n := by
    intro n
    dsimp only [majTerm4]
    apply mul_nonneg (by positivity)
    rw [sub_nonneg]
    have h1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h2 : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
    rw [Real.rpow_neg h1.le, Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1 _) (Real.rpow_le_rpow h1.le h2 hα.le)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, majTerm4 σ n =
      (1 / (30 * (σ + 3))) * (1 - (N + 1 : ℝ) ^ (-(σ + 3))) := by
    intro N
    induction N with
    | zero => simp [majTerm4]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [majTerm4]
      push_cast
      ring
  simp_rw [hsum]
  have htend : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ) ^ (-(σ + 3))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(σ + 3))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hα
    exact h1.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun N : ℕ ↦ (1 / (30 * (σ + 3))) * (1 - (N + 1 : ℝ) ^ (-(σ + 3)))) atTop
      (𝓝 ((1 / (30 * (σ + 3))) * (1 - 0))) :=
    (tendsto_const_nhds.sub htend).const_mul _
  simpa using h2

private lemma norm_cTerm4_le {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖cTerm4 n s‖ ≤ majTerm4 s.re n := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have h1 : ‖cTerm4 n s‖ ≤
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        ‖(((x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 : ℝ) : ℂ) / (x : ℂ) ^ (s + 4)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hle
  have h2 : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        ‖(((x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 : ℝ) : ℂ) / (x : ℂ) ^ (s + 4)‖ =
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        (x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 / x ^ (s.re + 4) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hnonneg : 0 ≤ (x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 := by positivity
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg,
      Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp only [Complex.add_re, Complex.re_ofNat]
  rw [h2] at h1
  exact h1.trans (convex_rpow4_le n hs)

private lemma summable_cTerm4 {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦ cTerm4 n s) := by
  have hmaj := hasSum_majTerm4 hs
  exact Summable.of_norm <|
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm4_le hs) hmaj.summable

private lemma cTerm2_add_cTerm4 (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    cTerm2 n s + ((s + 2) * (s + 3) / 12) * cTerm4 n s =
      (1 / (6 * (s + 1))) * (((n + 1 : ℝ) : ℂ) ^ (-(s + 1)) - ((n + 2 : ℝ) : ℂ) ^ (-(s + 1))) := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have hs1ne : s + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hs2ne : s + 2 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
    linarith
  have hs3ne : s + 3 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
    linarith
  let a : ℝ := (n + 1 : ℝ)
  let p1 : ℝ → ℝ := fun x ↦ -((x - a) * (1 - (x - a)) * (1 - 2 * (x - a)) / 6)
  let p2 : ℝ → ℝ := fun x ↦ -((x - a) ^ 2 * (1 - (x - a)) ^ 2 / 12)
  let F : ℝ → ℂ := fun x ↦
    ((p1 x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 2)) +
      ((p2 x : ℝ) : ℂ) * (s + 2) * (x : ℂ) ^ (-(s + 3)) -
      (1 / (6 * (s + 1))) * (x : ℂ) ^ (-(s + 1))
  let f1 : ℝ → ℂ := fun x ↦
    (((x - a) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) / (x : ℂ) ^ (s + 2)
  let f2 : ℝ → ℂ := fun x ↦
    ((s + 2) * (s + 3) / 12) *
      ((((x - a) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 : ℝ) : ℂ) / (x : ℂ) ^ (s + 4))
  have hderiv : ∀ x ∈ uIcc (n + 1 : ℝ) (n + 2 : ℝ), HasDerivAt F (f1 x + f2 x) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hxne : x ≠ 0 := hxpos.ne'
    have hu : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h1u : HasDerivAt (fun t : ℝ ↦ 1 - (t - a)) (-1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub hu |>.congr_deriv (by ring)
    have h12u : HasDerivAt (fun t : ℝ ↦ 1 - 2 * (t - a)) (-2) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hu.const_mul 2)).congr_deriv (by ring)
    have hp1_r : HasDerivAt p1 ((x - a) * (1 - (x - a)) - 1 / 6) x := by
      have hprod := (hu.mul h1u).mul h12u
      have hdiv := (hprod.div_const 6).neg
      exact hdiv.congr_deriv (by simp only [Pi.mul_apply]; ring)
    have hp2_r : HasDerivAt p2 (p1 x) x := by
      have hprod := (hu.pow 2).mul (h1u.pow 2)
      have hdiv := (hprod.div_const 12).neg
      exact hdiv.congr_deriv (by dsimp only [p1]; simp only [Pi.pow_apply]; ring)
    have hp1 : HasDerivAt (fun t : ℝ ↦ ((p1 t : ℝ) : ℂ))
        (((x - a) * (1 - (x - a)) - 1 / 6 : ℝ) : ℂ) x := hp1_r.ofReal_comp
    have hp2 : HasDerivAt (fun t : ℝ ↦ ((p2 t : ℝ) : ℂ)) ((p1 x : ℝ) : ℂ) x :=
      hp2_r.ofReal_comp
    have hpow1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-(s + 1)))
        (-(s + 1) * (x : ℂ) ^ (-(s + 2))) x := by
      have h := hasDerivAt_ofReal_cpow_const hxne (r := -(s + 1)) (neg_ne_zero.mpr hs1ne)
      convert h using 2
      ring
    have hpow2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-(s + 2)))
        (-(s + 2) * (x : ℂ) ^ (-(s + 3))) x := by
      have h := hasDerivAt_ofReal_cpow_const hxne (r := -(s + 2)) (neg_ne_zero.mpr hs2ne)
      convert h using 2
      ring
    have hpow3 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-(s + 3)))
        (-(s + 3) * (x : ℂ) ^ (-(s + 4))) x := by
      have h := hasDerivAt_ofReal_cpow_const hxne (r := -(s + 3)) (neg_ne_zero.mpr hs3ne)
      convert h using 2
      ring
    have hF := ((hp1.mul hpow2).add ((hp2.mul_const (s + 2)).mul hpow3)).sub
      (hpow1.const_mul (1 / (6 * (s + 1))))
    refine hF.congr_deriv ?_
    dsimp only [f1, f2, p2]
    have h1sub : 1 - (x - a) = (n + 2 : ℝ) - x := by dsimp only [a]; ring
    have hcast1 : (((x - a) * (1 - (x - a)) - 1 / 6 : ℝ) : ℂ) =
        (((x - a) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) - 1 / 6 := by
      rw [h1sub]
      push_cast
      ring
    have hcast2 : ((-((x - a) ^ 2 * (1 - (x - a)) ^ 2 / 12) : ℝ) : ℂ) =
        -((((x - a) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 : ℝ) : ℂ) / 12) := by
      rw [h1sub]
      push_cast
      ring
    rw [hcast1, hcast2, Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg,
      div_eq_mul_inv, div_eq_mul_inv]
    field_simp [hs1ne]
    ring
  have hcont1 : ContinuousOn f1 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.div (by fun_prop) ?_ ?_
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const x (s + 2) (Or.inr ?_)
      exact (show (0 : ℝ) < x by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]).ne'
    · intro x hx h0
      have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      have hn0 : ‖(x : ℂ) ^ (s + 2)‖ = 0 := by rw [h0, norm_zero]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
      exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
  have hcont2 : ContinuousOn f2 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) ?_ ?_)
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const x (s + 4) (Or.inr ?_)
      exact (show (0 : ℝ) < x by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]).ne'
    · intro x hx h0
      have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      have hn0 : ‖(x : ℂ) ^ (s + 4)‖ = 0 := by rw [h0, norm_zero]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
      exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont1.add hcont2).intervalIntegrable)
  rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable] at hftc
  have hint1 : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), f1 x = cTerm2 n s := rfl
  have hint2 : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), f2 x =
      ((s + 2) * (s + 3) / 12) * cTerm4 n s := by
    dsimp only [f2, cTerm4]
    exact intervalIntegral.integral_const_mul _ _
  have hFa : F (n + 1 : ℝ) = -(1 / (6 * (s + 1))) * ((n + 1 : ℝ) : ℂ) ^ (-(s + 1)) := by
    dsimp only [F, p1, p2, a]
    simp
  have hFb : F (n + 2 : ℝ) = -(1 / (6 * (s + 1))) * ((n + 2 : ℝ) : ℂ) ^ (-(s + 1)) := by
    dsimp only [F, p1, p2, a]
    have h1 : (n + 2 : ℝ) - (n + 1 : ℝ) = 1 := by ring
    rw [h1]
    norm_num
  rw [hint1, hint2, hFa, hFb] at hftc
  rw [hftc]
  ring

private lemma hasSum_tele4 {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n : ℕ ↦ (1 / (6 * (s + 1))) *
      (((n + 1 : ℝ) : ℂ) ^ (-(s + 1)) - ((n + 2 : ℝ) : ℂ) ^ (-(s + 1))))
      (1 / (6 * (s + 1))) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N,
        (1 / (6 * (s + 1))) *
          (((n + 1 : ℝ) : ℂ) ^ (-(s + 1)) - ((n + 2 : ℝ) : ℂ) ^ (-(s + 1))) =
        (1 / (6 * (s + 1))) * (1 - ((N + 1 : ℝ) : ℂ) ^ (-(s + 1))) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have hcast : ((N : ℂ) + 1 + 1 : ℂ) = (N : ℂ) + 2 := by ring
        rw [hcast]
        ring
    simp_rw [hsum]
    have htend : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) : ℂ) ^ (-(s + 1))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ N : ℕ, ‖((N + 1 : ℝ) : ℂ) ^ (-(s + 1))‖ = (N + 1 : ℝ) ^ (-(s.re + 1)) := by
        intro N
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < N + 1)]
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      simp_rw [hnorm]
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(s.re + 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      exact h1.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun N : ℕ ↦ (1 / (6 * (s + 1))) * (1 - ((N + 1 : ℝ) : ℂ) ^ (-(s + 1))))
        atTop (𝓝 ((1 / (6 * (s + 1))) * (1 - 0))) :=
      (tendsto_const_nhds.sub htend).const_mul _
    simpa using h2
  · have hsum1 : Summable (fun n : ℕ ↦ ‖cTerm2 n s‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm2_le hs)
        (hasSum_majTerm2 hs).summable
    have hsum2 : Summable (fun n : ℕ ↦ ‖((s + 2) * (s + 3) / 12) * cTerm4 n s‖) := by
      simp_rw [norm_mul]
      exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm4_le hs)
        (hasSum_majTerm4 hs).summable).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hsum1.add hsum2)
    rw [← cTerm2_add_cTerm4 n hs]
    exact norm_add_le _ _

lemma riemannZeta_eq_eulerMaclaurin4 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 / (s - 1) + 1 / 2 + s / 12 -
        (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4TSum s := by
  have hs1ne : s + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hsubne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1 : HasSum (fun n : ℕ ↦ cTerm2 n s) (cTerm2TSum s) := (summable_cTerm2 hs).hasSum
  have h2 : HasSum (fun n : ℕ ↦ ((s + 2) * (s + 3) / 12) * cTerm4 n s)
      (((s + 2) * (s + 3) / 12) * cTerm4TSum s) :=
    (summable_cTerm4 hs).hasSum.mul_left _
  have h12 : HasSum (fun n : ℕ ↦ cTerm2 n s + ((s + 2) * (s + 3) / 12) * cTerm4 n s)
      (cTerm2TSum s + ((s + 2) * (s + 3) / 12) * cTerm4TSum s) := h1.add h2
  have htele := hasSum_tele4 hs
  have hcongr : (fun n : ℕ ↦ cTerm2 n s + ((s + 2) * (s + 3) / 12) * cTerm4 n s) =
      (fun n : ℕ ↦ (1 / (6 * (s + 1))) *
        (((n + 1 : ℝ) : ℂ) ^ (-(s + 1)) - ((n + 2 : ℝ) : ℂ) ^ (-(s + 1)))) := by
    funext n
    exact cTerm2_add_cTerm4 n hs
  rw [hcongr] at h12
  have hrel : cTerm2TSum s + ((s + 2) * (s + 3) / 12) * cTerm4TSum s = 1 / (6 * (s + 1)) :=
    h12.unique htele
  have hEM2 := riemannZeta_eq_eulerMaclaurin2 hs hs1
  rw [hEM2]
  have hcT2 : cTerm2TSum s = 1 / (6 * (s + 1)) - ((s + 2) * (s + 3) / 12) * cTerm4TSum s :=
    eq_sub_of_add_eq hrel
  rw [hcT2]
  field_simp [hs1ne, hsubne]
  ring


private lemma cTerm_eval (k : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    cTerm k s =
      ((((k + 1 : ℝ) : ℂ) ^ (1 - s) - ((k + 2 : ℝ) : ℂ) ^ (1 - s)) / (s - 1)) -
        ((k + 1 : ℝ) : ℂ) * ((((k + 1 : ℝ) : ℂ) ^ (-s) - ((k + 2 : ℝ) : ℂ) ^ (-s)) / s) := by
  have hsne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have hsubne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1sne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  let a : ℝ := (k + 1 : ℝ)
  let b : ℝ := (k + 2 : ℝ)
  let F : ℝ → ℂ := fun x ↦ -((x : ℂ) ^ (1 - s)) / (s - 1) + (a : ℂ) * ((x : ℂ) ^ (-s) / s)
  let f : ℝ → ℂ := fun x ↦ ((x - a : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)
  have hle : a ≤ b := by dsimp only [a, b]; linarith
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt F (f x) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by
      have ha : (0 : ℝ) < a := by dsimp only [a]; positivity
      linarith [hx.1]
    have hxne : x ≠ 0 := hxpos.ne'
    have hxcne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxne
    have hp1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (1 - s)) ((1 - s) * (x : ℂ) ^ (-s)) x := by
      have h := hasDerivAt_ofReal_cpow_const hxne (r := 1 - s) h1sne
      convert h using 2
      ring
    have hp2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (-s * (x : ℂ) ^ (-(s + 1))) x := by
      have h := hasDerivAt_ofReal_cpow_const hxne (r := -s) (neg_ne_zero.mpr hsne)
      convert h using 2
      ring
    have hF := ((hp1.neg).div_const (s - 1)).add ((hp2.div_const s).const_mul (a : ℂ))
    refine hF.congr_deriv ?_
    dsimp only [f]
    have hcp : (x : ℂ) ^ (s + 1) = (x : ℂ) ^ s * (x : ℂ) := by
      rw [Complex.cpow_add _ _ hxcne, Complex.cpow_one]
    have hpow_ne : (x : ℂ) ^ s ≠ 0 := by
      intro h0
      have hn0 : ‖(x : ℂ) ^ s‖ = 0 := by rw [h0, norm_zero]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
      exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
    rw [Complex.cpow_neg, Complex.cpow_neg, hcp]
    push_cast
    field_simp [hsne, hsubne, hxcne, hpow_ne]
    ring
  have hcont : ContinuousOn f (uIcc a b) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.div (by fun_prop) ?_ ?_
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const x (s + 1) (Or.inr ?_)
      have ha : (0 : ℝ) < a := by dsimp only [a]; positivity
      exact (show (0 : ℝ) < x by linarith [hx.1]).ne'
    · intro x hx h0
      have ha : (0 : ℝ) < a := by dsimp only [a]; positivity
      have hxpos : 0 < x := by linarith [hx.1]
      have hn0 : ‖(x : ℂ) ^ (s + 1)‖ = 0 := by rw [h0, norm_zero]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
      exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hc : cTerm k s = ∫ x : ℝ in a..b, f x := rfl
  rw [hc, hftc]
  dsimp only [F, a, b]
  ring

private lemma eulerMaclaurin4_step (k : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    -(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4 k s =
      ((k + 1 : ℝ) : ℂ) ^ (-s) +
        ((k + 2 : ℝ) : ℂ) ^ (-s) *
          (((k + 2 : ℝ) : ℂ) / (s - 1) + 1 / 2 + s / (12 * ((k + 2 : ℝ) : ℂ))) -
        ((k + 1 : ℝ) : ℂ) ^ (-s) *
          (((k + 1 : ℝ) : ℂ) / (s - 1) + 1 / 2 + s / (12 * ((k + 1 : ℝ) : ℂ))) := by
  have hsne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have hsubne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hs1ne : s + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  let a : ℂ := ((k + 1 : ℝ) : ℂ)
  let b : ℂ := ((k + 2 : ℝ) : ℂ)
  have ha_ne : a ≠ 0 := by
    dsimp only [a]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hb_ne : b ≠ 0 := by
    dsimp only [b]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hba : b = a + 1 := by dsimp only [a, b]; push_cast; ring
  have hapow1 : a ^ (1 - s) = a * a ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ ha_ne, Complex.cpow_one]
  have hbpow1 : b ^ (1 - s) = b * b ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ hb_ne, Complex.cpow_one]
  have hapow2 : a ^ (-(s + 1)) = a ^ (-s) / a := by
    rw [show -(s + 1 : ℂ) = -s + (-1) by ring, Complex.cpow_add _ _ ha_ne,
      Complex.cpow_neg_one, div_eq_mul_inv]
  have hbpow2 : b ^ (-(s + 1)) = b ^ (-s) / b := by
    rw [show -(s + 1 : ℂ) = -s + (-1) by ring, Complex.cpow_add _ _ hb_ne,
      Complex.cpow_neg_one, div_eq_mul_inv]
  have h0 := cTerm_eval k hs hs1
  have h12 := cTerm_add_cTerm2 k hs
  have h24 := cTerm2_add_cTerm4 k hs
  change cTerm k s = ((a ^ (1 - s) - b ^ (1 - s)) / (s - 1)) - a * ((a ^ (-s) - b ^ (-s)) / s) at h0
  change cTerm k s + ((s + 1) / 2) * cTerm2 k s = (1 / (2 * s)) * (a ^ (-s) - b ^ (-s)) at h12
  change cTerm2 k s + ((s + 2) * (s + 3) / 12) * cTerm4 k s =
      (1 / (6 * (s + 1))) * (a ^ (-(s + 1)) - b ^ (-(s + 1))) at h24
  rw [hapow1, hbpow1] at h0
  rw [hapow2, hbpow2] at h24
  have hrel1 : ((s + 1) / 2) * cTerm2 k s = (1 / (2 * s)) * (a ^ (-s) - b ^ (-s)) - cTerm k s :=
    eq_sub_of_add_eq' h12
  have hrel2 : ((s + 2) * (s + 3) / 12) * cTerm4 k s =
      (1 / (6 * (s + 1))) * (a ^ (-s) / a - b ^ (-s) / b) - cTerm2 k s :=
    eq_sub_of_add_eq' h24
  have hc4 : -(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4 k s =
      -(s * (s + 1) / 2) * (((s + 2) * (s + 3) / 12) * cTerm4 k s) := by ring
  have hc2 : (s * (s + 1) / 2) * cTerm2 k s = s * (((s + 1) / 2) * cTerm2 k s) := by ring
  change -(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4 k s =
      a ^ (-s) + b ^ (-s) * (b / (s - 1) + 1 / 2 + s / (12 * b)) -
        a ^ (-s) * (a / (s - 1) + 1 / 2 + s / (12 * a))
  rw [hc4, hrel2, mul_sub, neg_mul, neg_mul, sub_neg_eq_add, hc2, hrel1, h0]
  have hsub_ba : b - a = 1 := by rw [hba]; ring
  field_simp [hsne, hsubne, hs1ne, ha_ne, hb_ne]
  rw [hba]
  ring

private lemma cpow_neg_re_eq {a : ℝ} (ha : 0 < a) (s : ℂ) :
    ((a : ℂ) ^ (-s)).re = a ^ (-s.re) * Real.cos (s.im * Real.log a) := by
  have hane : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero hane, ← Complex.ofReal_log ha.le, Complex.exp_re]
  have hre : ((Real.log a : ℂ) * (-s)).re = -s.re * Real.log a := by
    simp [Complex.mul_re]; ring
  have him : ((Real.log a : ℂ) * (-s)).im = -(s.im * Real.log a) := by
    simp [Complex.mul_im]; ring
  rw [hre, him, Real.cos_neg, Real.rpow_def_of_pos ha, mul_comm (-s.re) (Real.log a)]

private lemma cpow_neg_im_eq {a : ℝ} (ha : 0 < a) (s : ℂ) :
    ((a : ℂ) ^ (-s)).im = -(a ^ (-s.re) * Real.sin (s.im * Real.log a)) := by
  have hane : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero hane, ← Complex.ofReal_log ha.le, Complex.exp_im]
  have hre : ((Real.log a : ℂ) * (-s)).re = -s.re * Real.log a := by
    simp [Complex.mul_re]; ring
  have him : ((Real.log a : ℂ) * (-s)).im = -(s.im * Real.log a) := by
    simp [Complex.mul_im]; ring
  rw [hre, him, Real.sin_neg, Real.rpow_def_of_pos ha, mul_comm (-s.re) (Real.log a)]
  ring



private lemma gammaR_ne_zero_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) : Complex.Gammaℝ s ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
  have him := congrArg Complex.im hn
  simp at him
  exact hs him

private lemma gammaR_conj (s : ℂ) :
    Complex.Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Complex.Gammaℝ s) := by
  rw [Complex.Gammaℝ, Complex.Gammaℝ, map_mul, ← Complex.Gamma_conj]
  congr 1
  · have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
    rw [Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne,
      ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hpi.le, Complex.conj_ofReal]
    congr 2
    simp [map_div₀, map_neg, map_ofNat]
  · congr 1
    simp [map_div₀, map_ofNat]

private lemma completedRiemannZeta_conj_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) :
    completedRiemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (completedRiemannZeta s) := by
  have hs0 : s ≠ 0 := fun h => hs (by rw [h]; simp)
  have hsc0 : starRingEnd ℂ s ≠ 0 := by simp [hs0]
  have hcs_im : (starRingEnd ℂ s).im ≠ 0 := by simp [hs]
  have h1 : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ (gammaR_ne_zero_of_im_ne_zero hs)]
  have h2 : completedRiemannZeta (starRingEnd ℂ s) =
      riemannZeta (starRingEnd ℂ s) * Complex.Gammaℝ (starRingEnd ℂ s) := by
    rw [riemannZeta_def_of_ne_zero hsc0, div_mul_cancel₀ _ (gammaR_ne_zero_of_im_ne_zero hcs_im)]
  rw [h2, h1, map_mul, riemannZeta_conj, gammaR_conj]

private lemma analyticOnNhd_completedRiemannZeta {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hRt : R < c.im) :
    AnalyticOnNhd ℂ completedRiemannZeta (closedBall c |R|) := by
  rw [abs_of_nonneg hR]
  have hsub : closedBall c R ⊆ ball c c.im := closedBall_subset_ball hRt
  have hdiff : DifferentiableOn ℂ completedRiemannZeta (ball c c.im) := by
    intro z hz
    have hdist : ‖z - c‖ < c.im := by simpa [dist_eq_norm] using hz
    have hzim : 0 < z.im := by
      have h1 : |z.im - c.im| ≤ ‖z - c‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - c)
      linarith [(abs_le.mp h1).1]
    have hz0 : z ≠ 0 := fun h => by rw [h] at hzim; simp at hzim
    have hz1 : z ≠ 1 := fun h => by rw [h] at hzim; simp at hzim
    exact (differentiableAt_completedZeta hz0 hz1).differentiableWithinAt
  exact (hdiff.analyticOnNhd isOpen_ball).mono hsub


private lemma norm_Gamma_half_add_I_mul_sq (y : ℝ) :
    ‖Complex.Gamma ⟨1 / 2, y⟩‖ ^ 2 = Real.pi / Real.cosh (Real.pi * y) := by
  let z : ℂ := ⟨1 / 2, y⟩
  have h1z : 1 - z = starRingEnd ℂ z := by
    apply Complex.ext
    · simp [z]; norm_num
    · simp [z]
  have href := Complex.Gamma_mul_Gamma_one_sub z
  rw [h1z, Complex.Gamma_conj] at href
  have hnorm := congrArg norm href
  have hmul : ‖Complex.Gamma z * starRingEnd ℂ (Complex.Gamma z)‖ = ‖Complex.Gamma z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_conj, sq]
  rw [hmul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hnorm
  have hsin : Complex.sin (Real.pi * z) = (Real.cosh (Real.pi * y) : ℂ) := by
    have harg : (Real.pi : ℂ) * z = (Real.pi / 2 : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [z]; ring
      · simp [z]
    rw [harg, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, one_mul, zero_mul,
      add_zero, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  rw [hsin, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le] at hnorm
  exact hnorm

private lemma log_norm_Gamma_half_sub_le {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 0 < y₀) :
    Real.log ‖Complex.Gamma ⟨1 / 2, y⟩‖ - Real.log ‖Complex.Gamma ⟨1 / 2, y₀⟩‖ ≤
      -(Real.pi / 2) * (y - y₀) + (1 / 2) * Real.exp (-2 * Real.pi * y₀) := by
  have hformula : ∀ t : ℝ, 0 < t →
      Real.log ‖Complex.Gamma ⟨1 / 2, t⟩‖ =
        (1 / 2) * Real.log (2 * Real.pi) - (Real.pi / 2) * t -
          (1 / 2) * Real.log (1 + Real.exp (-2 * Real.pi * t)) := by
    intro t ht
    have hsq := norm_Gamma_half_add_I_mul_sq t
    have hcosh : Real.cosh (Real.pi * t) =
        Real.exp (Real.pi * t) * (1 + Real.exp (-2 * Real.pi * t)) / 2 := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (Real.pi * t) * (1 + Real.exp (-2 * Real.pi * t)) =
          Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t)) := by
        rw [mul_add, mul_one, ← Real.exp_add]
        congr 2; ring
      rw [h1]
    have hlog_sq : 2 * Real.log ‖Complex.Gamma ⟨1 / 2, t⟩‖ =
        Real.log (2 * Real.pi) - Real.pi * t - Real.log (1 + Real.exp (-2 * Real.pi * t)) := by
      rw [show (2 : ℝ) * Real.log ‖Complex.Gamma ⟨1 / 2, t⟩‖ =
        ((2 : ℕ) : ℝ) * Real.log ‖Complex.Gamma ⟨1 / 2, t⟩‖ by norm_num,
        ← Real.log_pow, hsq, hcosh]
      have hdiv : Real.pi / (Real.exp (Real.pi * t) * (1 + Real.exp (-2 * Real.pi * t)) / 2) =
          (2 * Real.pi) / (Real.exp (Real.pi * t) * (1 + Real.exp (-2 * Real.pi * t))) := by
        field_simp
      rw [hdiv, Real.log_div (by positivity) (by positivity),
        Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
      ring
    linarith
  rw [hformula y hy, hformula y₀ hy₀]
  have h1 : 0 ≤ Real.log (1 + Real.exp (-2 * Real.pi * y)) :=
    Real.log_nonneg (by linarith [Real.exp_pos (-2 * Real.pi * y)])
  have h2 : Real.log (1 + Real.exp (-2 * Real.pi * y₀)) ≤ Real.exp (-2 * Real.pi * y₀) := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-2 * Real.pi * y₀))
    linarith
  linarith

private lemma unimodal_sum_bounds {u y : ℝ} (hu : 0 < u) (hy : 0 < y) (n : ℕ)
    (hn : ⌊y⌋₊ + 2 ≤ n) :
    let f : ℝ → ℝ := fun t => 2 * (u + t) / ((u + t) ^ 2 + y ^ 2)
    (∫ t in (0 : ℝ)..(n : ℝ), f t) - 1 / y ≤ ∑ k ∈ Finset.range (n + 1), f k ∧
    ∑ k ∈ Finset.range (n + 1), f k ≤ (∫ t in (0 : ℝ)..(n : ℝ), f t) + 2 / y := by
  intro f
  have hf_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := fun t ht => by dsimp only [f]; positivity
  have hf_le : ∀ t : ℝ, 0 ≤ t → f t ≤ 1 / y := fun t ht => by
    dsimp only [f]
    rw [div_le_div_iff₀ (by positivity) hy]
    nlinarith [sq_nonneg (u + t - y)]
  have hf_cont : ContinuousOn f (Ici 0) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro t _; positivity
  have hf_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable f volume a b := fun a b ha hab =>
    (hf_cont.mono (by rw [uIcc_of_le hab]; intro x hx; exact ha.trans hx.1)).intervalIntegrable
  have hf_mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → u + t ≤ y → f s ≤ f t := fun s t hs hst hty => by
    dsimp only [f]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 2 * (u + t) * ((u + s) ^ 2 + y ^ 2) - 2 * (u + s) * ((u + t) ^ 2 + y ^ 2) =
        2 * (t - s) * (y ^ 2 - (u + s) * (u + t)) := by ring
    have hprod : (u + s) * (u + t) ≤ y ^ 2 := by nlinarith
    nlinarith
  have hf_anti : ∀ s t : ℝ, 0 ≤ s → s ≤ t → y ≤ u + s → f t ≤ f s := fun s t hs hst hsy => by
    dsimp only [f]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 2 * (u + s) * ((u + t) ^ 2 + y ^ 2) - 2 * (u + t) * ((u + s) ^ 2 + y ^ 2) =
        2 * (t - s) * ((u + s) * (u + t) - y ^ 2) := by ring
    have hprod : y ^ 2 ≤ (u + s) * (u + t) := by nlinarith
    nlinarith
  let m : ℕ := ⌊max 0 (y - u)⌋₊
  have hm_le : m + 1 ≤ n := by
    have h1 : m ≤ ⌊y⌋₊ := Nat.floor_mono (max_le hy.le (by linarith))
    omega
  have hm_ub : (m : ℝ) ≤ max 0 (y - u) := Nat.floor_le (le_max_left _ _)
  have hm_lb : max 0 (y - u) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hstep_inc : ∀ k : ℕ, k < m →
      f k ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t ∧
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t ≤ f (k + 1 : ℕ) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (k + 1 : ℕ) := by push_cast; linarith
    have hk1_le : (k + 1 : ℝ) ≤ m := by exact_mod_cast hk
    have hty : u + (k + 1 : ℝ) ≤ y := by
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (by omega)
      have hmax : max 0 (y - u) = y - u := by
        by_contra h
        have hle0 : y - u ≤ 0 := le_of_not_gt (fun hgt => h (max_eq_right hgt.le))
        have : m = 0 := by dsimp only [m]; rw [max_eq_left hle0]; simp
        omega
      linarith
    constructor
    · calc f k = ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f k := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        _ ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t := by
              apply intervalIntegral.integral_mono_on hk_le intervalIntegrable_const
                (hf_int _ _ (Nat.cast_nonneg k) hk_le)
              intro t ht
              exact hf_mono k t (Nat.cast_nonneg k) ht.1 (by push_cast at ht; linarith [ht.2])
    · calc ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t
          ≤ ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f (k + 1 : ℕ) := by
              apply intervalIntegral.integral_mono_on hk_le (hf_int _ _ (Nat.cast_nonneg k) hk_le)
                intervalIntegrable_const
              intro t ht
              exact hf_mono t (k + 1 : ℕ) (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]) ht.2
                (by push_cast; linarith)
        _ = f (k + 1 : ℕ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  have hstep_dec : ∀ k : ℕ, m + 1 ≤ k →
      f (k + 1 : ℕ) ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t ∧
      ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t ≤ f k := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (k + 1 : ℕ) := by push_cast; linarith
    have hky : y ≤ u + (k : ℝ) := by
      have h1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
      have h2 : y - u < (m : ℝ) + 1 := lt_of_le_of_lt (le_max_right _ _) hm_lb
      linarith
    constructor
    · calc f (k + 1 : ℕ) = ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f (k + 1 : ℕ) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        _ ≤ ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t := by
              apply intervalIntegral.integral_mono_on hk_le intervalIntegrable_const
                (hf_int _ _ (Nat.cast_nonneg k) hk_le)
              intro t ht
              exact hf_anti t (k + 1 : ℕ) (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) k]) ht.2
                (by linarith [ht.1])
    · calc ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t
          ≤ ∫ _t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f k := by
              apply intervalIntegral.integral_mono_on hk_le (hf_int _ _ (Nat.cast_nonneg k) hk_le)
                intervalIntegrable_const
              intro t ht
              exact hf_anti k t (Nat.cast_nonneg k) ht.1 hky
        _ = f k := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  have hmid_nn : 0 ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t := by
    apply intervalIntegral.integral_nonneg (by push_cast; linarith)
    intro t ht; exact hf_nn t (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) m])
  have hmid_le : ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t ≤ 1 / y := by
    calc ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t
        ≤ ∫ _t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (1 / y) := by
          apply intervalIntegral.integral_mono_on (by push_cast; linarith)
            (hf_int _ _ (Nat.cast_nonneg m) (by push_cast; linarith)) intervalIntegrable_const
          intro t ht; exact hf_le t (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) m])
      _ = 1 / y := by rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  have hint_split : ∀ a b : ℕ, a ≤ b →
      ∑ k ∈ Finset.Ico a b, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t =
        ∫ t in (a : ℝ)..(b : ℝ), f t := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := Nat.eq_zero_of_le_zero hab
      subst this; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
        rw [Finset.sum_Ico_succ_top hab', ih hab']
        exact intervalIntegral.integral_add_adjacent_intervals
          (hf_int a b (Nat.cast_nonneg a) (Nat.cast_le.mpr hab'))
          (hf_int b (b + 1 : ℕ) (Nat.cast_nonneg b) (by push_cast; linarith))
  have hint_split0 : ∑ k ∈ Finset.Ico 0 m, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t =
      ∫ t in (0 : ℝ)..(m : ℝ), f t := by
    simpa using hint_split 0 m (Nat.zero_le m)
  have hint_tot : ∫ t in (0 : ℝ)..(n : ℝ), f t =
      (∫ t in (0 : ℝ)..(m : ℝ), f t) +
      (∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t) +
      (∫ t in ((m + 1 : ℕ) : ℝ)..(n : ℝ), f t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int 0 m le_rfl (Nat.cast_nonneg m))
      (hf_int m (m + 1 : ℕ) (Nat.cast_nonneg m) (by push_cast; linarith))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int 0 (m + 1 : ℕ) le_rfl (Nat.cast_nonneg _))
      (hf_int (m + 1 : ℕ) n (Nat.cast_nonneg _) (Nat.cast_le.mpr hm_le))
    linarith
  have hsum_split : ∑ k ∈ Finset.range (n + 1), f k =
      (∑ k ∈ Finset.Ico 0 m, f k) + f m + f (m + 1 : ℕ) +
      (∑ k ∈ Finset.Ico (m + 2) (n + 1), f k) := by
    rw [Finset.range_eq_Ico]
    have h1 := (Finset.sum_Ico_consecutive (f := fun k : ℕ => f k) (Nat.zero_le m) (by omega : m ≤ m + 1)).symm
    have h2 := (Finset.sum_Ico_consecutive (f := fun k : ℕ => f k) (Nat.zero_le (m + 1)) (by omega : m + 1 ≤ m + 2)).symm
    have h3 := (Finset.sum_Ico_consecutive (f := fun k : ℕ => f k) (Nat.zero_le (m + 2)) (by omega : m + 2 ≤ n + 1)).symm
    rw [Finset.sum_Ico_succ_top (le_refl m), Finset.Ico_self, Finset.sum_empty, zero_add] at h1
    rw [Finset.sum_Ico_succ_top (le_refl (m + 1)), Finset.Ico_self, Finset.sum_empty, zero_add] at h2
    linarith
  have hsum_split2 : ∑ k ∈ Finset.range (n + 1), f k =
      f 0 + (∑ k ∈ Finset.Ico 1 (m + 1), f k) + (∑ k ∈ Finset.Ico (m + 1) n, f k) + f n := by
    rw [Finset.range_eq_Ico]
    have h1 := (Finset.sum_Ico_consecutive (f := fun k : ℕ => f k) (Nat.zero_le 1) (by omega : 1 ≤ m + 1)).symm
    have h2 := (Finset.sum_Ico_consecutive (f := fun k : ℕ => f k) (Nat.zero_le (m + 1)) (by omega : m + 1 ≤ n)).symm
    have h3 := (Finset.sum_Ico_consecutive (f := fun k : ℕ => f k) (Nat.zero_le n) (by omega : n ≤ n + 1)).symm
    rw [Finset.sum_Ico_succ_top (le_refl 0), Finset.Ico_self, Finset.sum_empty, zero_add] at h1
    rw [Finset.sum_Ico_succ_top (le_refl n), Finset.Ico_self, Finset.sum_empty, zero_add] at h3
    simp only [Nat.cast_zero] at h1
    linarith
  constructor
  · have hinc_ge : ∫ t in (0 : ℝ)..(m : ℝ), f t ≤ ∑ k ∈ Finset.Ico 1 (m + 1), f k := by
      rw [← hint_split0]
      have hshift : ∑ k ∈ Finset.Ico 1 (m + 1), f k = ∑ k ∈ Finset.Ico 0 m, f (k + 1 : ℕ) := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel, Nat.sub_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; push_cast; ring
      rw [hshift]
      exact Finset.sum_le_sum fun k hk => (hstep_inc k (Finset.mem_Ico.mp hk).2).2
    have hdec_ge : ∫ t in ((m + 1 : ℕ) : ℝ)..(n : ℝ), f t ≤ ∑ k ∈ Finset.Ico (m + 1) n, f k := by
      rw [← hint_split (m + 1) n hm_le]
      exact Finset.sum_le_sum fun k hk => (hstep_dec k (Finset.mem_Ico.mp hk).1).2
    linarith [hf_nn 0 le_rfl, hf_nn n (Nat.cast_nonneg n)]
  · have hinc_le : ∑ k ∈ Finset.Ico 0 m, f k ≤ ∫ t in (0 : ℝ)..(m : ℝ), f t := by
      rw [← hint_split0]
      exact Finset.sum_le_sum fun k hk => (hstep_inc k (Finset.mem_Ico.mp hk).2).1
    have hdec_le : ∑ k ∈ Finset.Ico (m + 2) (n + 1), f k ≤ ∫ t in ((m + 1 : ℕ) : ℝ)..(n : ℝ), f t := by
      rw [← hint_split (m + 1) n hm_le]
      have hshift : ∑ k ∈ Finset.Ico (m + 2) (n + 1), f k =
          ∑ k ∈ Finset.Ico (m + 1) n, f (k + 1 : ℕ) := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
        have hsub : n + 1 - (m + 2) = n - (m + 1) := by omega
        rw [hsub]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; push_cast; ring
      rw [hshift]
      exact Finset.sum_le_sum fun k hk => (hstep_dec k (Finset.mem_Ico.mp hk).1).1
    have hfm : f m ≤ 1 / y := hf_le m (Nat.cast_nonneg m)
    have hfm1 : f (m + 1 : ℕ) ≤ 1 / y := hf_le (m + 1 : ℕ) (Nat.cast_nonneg _)
    have h2y : 1 / y + 1 / y = 2 / y := by ring
    linarith

private lemma log_norm_Gamma_sub_bounds {a b y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hy : 0 < y) :
    (1 / 2) * (∫ u in a..b, Real.log (u ^ 2 + y ^ 2)) - (b - a) / y ≤
      Real.log ‖Complex.Gamma ⟨b, y⟩‖ - Real.log ‖Complex.Gamma ⟨a, y⟩‖ ∧
    Real.log ‖Complex.Gamma ⟨b, y⟩‖ - Real.log ‖Complex.Gamma ⟨a, y⟩‖ ≤
      (1 / 2) * (∫ u in a..b, Real.log (u ^ 2 + y ^ 2)) + (b - a) / (2 * y) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let za : ℂ := ⟨a, y⟩
  let zb : ℂ := ⟨b, y⟩
  have hga_ne : Complex.Gamma za ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa [za])
  have hgb_ne : Complex.Gamma zb ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa [zb])
  have hseq_diff : Tendsto (fun n : ℕ =>
      2 * (Real.log ‖Complex.GammaSeq zb n‖ - Real.log ‖Complex.GammaSeq za n‖)) atTop
      (𝓝 (2 * (Real.log ‖Complex.Gamma zb‖ - Real.log ‖Complex.Gamma za‖))) := by
    have ha_t := ((Complex.GammaSeq_tendsto_Gamma za).norm.log (norm_ne_zero_iff.mpr hga_ne))
    have hb_t := ((Complex.GammaSeq_tendsto_Gamma zb).norm.log (norm_ne_zero_iff.mpr hgb_ne))
    exact (hb_t.sub ha_t).const_mul 2
  have hsum_int_able : ∀ n : ℕ,
      IntervalIntegrable (fun u : ℝ => ∑ k ∈ Finset.range (n + 1), 2 * (u + k) / ((u + k) ^ 2 + y ^ 2))
        volume a b := by
    intro n
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_finsetSum _ fun k _ =>
      ContinuousOn.div (by fun_prop) (by fun_prop) (fun u _ => by positivity)
  have hseq_eq : ∀ n : ℕ, 1 ≤ n →
      2 * (Real.log ‖Complex.GammaSeq zb n‖ - Real.log ‖Complex.GammaSeq za n‖) =
      ∫ u in a..b, (2 * Real.log n - ∑ k ∈ Finset.range (n + 1), 2 * (u + k) / ((u + k) ^ 2 + y ^ 2)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnorm_seq : ∀ u : ℝ, 0 < u →
        2 * Real.log ‖Complex.GammaSeq ⟨u, y⟩ n‖ =
          2 * u * Real.log n + 2 * Real.log (Nat.factorial n : ℝ) -
            ∑ k ∈ Finset.range (n + 1), Real.log ((u + k) ^ 2 + y ^ 2) := by
      intro u hu
      have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hnorm : ‖Complex.GammaSeq ⟨u, y⟩ n‖ =
          (n : ℝ) ^ u * (Nat.factorial n : ℝ) / ∏ k ∈ Finset.range (n + 1), ‖(⟨u, y⟩ : ℂ) + k‖ := by
        rw [Complex.GammaSeq, norm_div, norm_mul, ← Complex.ofReal_natCast n,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.norm_natCast, norm_prod]
      rw [hnorm, Real.log_div (by positivity) (Finset.prod_ne_zero_iff.mpr fun k _ => by
        intro h0
        have hre := congrArg Complex.re (norm_eq_zero.mp h0)
        simp at hre; linarith [Nat.cast_nonneg (α := ℝ) k]),
        Real.log_mul (by positivity) hfac_pos.ne', Real.log_rpow hn_pos,
        Real.log_prod fun k _ => by
          intro h0
          have hre := congrArg Complex.re (norm_eq_zero.mp h0)
          simp at hre; linarith [Nat.cast_nonneg (α := ℝ) k]]
      have hsum2 : 2 * ∑ k ∈ Finset.range (n + 1), Real.log ‖(⟨u, y⟩ : ℂ) + k‖ =
          ∑ k ∈ Finset.range (n + 1), Real.log ((u + k) ^ 2 + y ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show (2 : ℝ) * Real.log ‖(⟨u, y⟩ : ℂ) + k‖ =
          ((2 : ℕ) : ℝ) * Real.log ‖(⟨u, y⟩ : ℂ) + k‖ by norm_num,
          ← Real.log_pow, Complex.sq_norm, Complex.normSq_apply]
        simp; ring
      linarith
    rw [mul_sub, hnorm_seq b hb, hnorm_seq a ha]
    have hftc : ∀ k : ℕ, Real.log ((b + k) ^ 2 + y ^ 2) - Real.log ((a + k) ^ 2 + y ^ 2) =
        ∫ u in a..b, 2 * (u + k) / ((u + k) ^ 2 + y ^ 2) := by
      intro k
      symm
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => Real.log ((u + k) ^ 2 + y ^ 2))
      · intro u _
        have h1 : HasDerivAt (fun u : ℝ => (u + k) ^ 2 + y ^ 2) (2 * (u + k)) u := by
          have := ((hasDerivAt_id u).add_const (k : ℝ)).pow 2
          simpa [mul_one, add_zero] using this.add_const (y ^ 2)
        have hne : (u + k) ^ 2 + y ^ 2 ≠ 0 := by positivity
        simpa [div_eq_mul_inv] using h1.log hne
      · exact (ContinuousOn.div (by fun_prop) (by fun_prop) (fun u _ => by positivity)).intervalIntegrable
    have hsum_int : (∑ k ∈ Finset.range (n + 1), Real.log ((b + k) ^ 2 + y ^ 2)) -
        (∑ k ∈ Finset.range (n + 1), Real.log ((a + k) ^ 2 + y ^ 2)) =
        ∫ u in a..b, ∑ k ∈ Finset.range (n + 1), 2 * (u + k) / ((u + k) ^ 2 + y ^ 2) := by
      rw [← Finset.sum_sub_distrib, intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun k _ => hftc k
      · intro k _
        exact (ContinuousOn.div (by fun_prop) (by fun_prop) (fun u _ => by positivity)).intervalIntegrable
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hsum_int_able n),
      intervalIntegral.integral_const, smul_eq_mul, ← hsum_int]
    ring
  have hlog_int_eq : ∀ u : ℝ, 0 < u → ∀ n : ℕ, 1 ≤ n →
      ∫ t in (0 : ℝ)..(n : ℝ), 2 * (u + t) / ((u + t) ^ 2 + y ^ 2) =
        Real.log ((u + n) ^ 2 + y ^ 2) - Real.log (u ^ 2 + y ^ 2) := by
    intro u hu n hn
    have h0 : Real.log ((u + 0) ^ 2 + y ^ 2) = Real.log (u ^ 2 + y ^ 2) := by simp
    rw [← h0]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log ((u + t) ^ 2 + y ^ 2))
    · intro t _
      have h1 : HasDerivAt (fun t : ℝ => (u + t) ^ 2 + y ^ 2) (2 * (u + t)) t := by
        have := ((hasDerivAt_id t).const_add u).pow 2
        simpa [mul_one, add_zero] using this.add_const (y ^ 2)
      simpa [div_eq_mul_inv] using h1.log (by positivity)
    · exact (ContinuousOn.div (by fun_prop) (by fun_prop) (fun t _ => by positivity)).intervalIntegrable
  have hcont_log : IntervalIntegrable (fun u : ℝ => Real.log (u ^ 2 + y ^ 2)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ContinuousOn.log (by fun_prop) (fun u _ => by positivity)
  constructor
  · have hlow_seq : ∀ n : ℕ, ⌊y⌋₊ + 2 ≤ n →
        (b - a) * Real.log ((n : ℝ) ^ 2 / ((b + n) ^ 2 + y ^ 2)) +
          (∫ u in a..b, Real.log (u ^ 2 + y ^ 2)) - (b - a) * (2 / y) ≤
        2 * (Real.log ‖Complex.GammaSeq zb n‖ - Real.log ‖Complex.GammaSeq za n‖) := by
      intro n hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [hseq_eq n hn1]
      have hconst : (b - a) * Real.log ((n : ℝ) ^ 2 / ((b + n) ^ 2 + y ^ 2)) +
          (∫ u in a..b, Real.log (u ^ 2 + y ^ 2)) - (b - a) * (2 / y) =
          ∫ u in a..b, (Real.log ((n : ℝ) ^ 2 / ((b + n) ^ 2 + y ^ 2)) + Real.log (u ^ 2 + y ^ 2) - 2 / y) := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hcont_log) intervalIntegrable_const,
          intervalIntegral.integral_add intervalIntegrable_const hcont_log,
          intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
      rw [hconst]
      apply intervalIntegral.integral_mono_on hab
        ((intervalIntegrable_const.add hcont_log).sub intervalIntegrable_const)
        (intervalIntegrable_const.sub (hsum_int_able n))
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      have hub := (unimodal_sum_bounds hu_pos hy n hn).2
      dsimp only at hub
      rw [hlog_int_eq u hu_pos n hn1] at hub
      have hlog_ratio : Real.log ((n : ℝ) ^ 2 / ((b + n) ^ 2 + y ^ 2)) ≤
          2 * Real.log n - Real.log ((u + n) ^ 2 + y ^ 2) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
        have hle : (u + n) ^ 2 + y ^ 2 ≤ (b + n) ^ 2 + y ^ 2 := by nlinarith [hu.2]
        have := Real.log_le_log (by positivity) hle
        push_cast; linarith
      linarith
    have htend_low : Tendsto (fun n : ℕ =>
        (b - a) * Real.log ((n : ℝ) ^ 2 / ((b + n) ^ 2 + y ^ 2)) +
          (∫ u in a..b, Real.log (u ^ 2 + y ^ 2)) - (b - a) * (2 / y)) atTop
        (𝓝 ((∫ u in a..b, Real.log (u ^ 2 + y ^ 2)) - (b - a) * (2 / y))) := by
      have hrat : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / ((b + n) ^ 2 + y ^ 2)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hden : Tendsto (fun n : ℕ => (b * (n : ℝ)⁻¹ + 1) ^ 2 + y ^ 2 * ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 1) := by
          have h1 : Tendsto (fun n : ℕ => b * (n : ℝ)⁻¹ + (1 : ℝ)) atTop (𝓝 (b * 0 + 1)) :=
            (hinv.const_mul b).add tendsto_const_nhds
          have h2 : Tendsto (fun n : ℕ => y ^ 2 * ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 (y ^ 2 * 0 ^ 2)) :=
            (hinv.pow 2).const_mul (y ^ 2)
          simpa using (h1.pow 2).add h2
        have h1 := hden.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
        simp only [inv_one] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) ^ 2 / ((b + n) ^ 2 + y ^ 2))) atTop (𝓝 0) := by
        have h1 := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hrat
        rw [Real.log_one] at h1
        exact h1
      have hlim_eq : Tendsto (fun n : ℕ =>
          (b - a) * Real.log ((n : ℝ) ^ 2 / ((b + n) ^ 2 + y ^ 2)) +
            (∫ u in a..b, Real.log (u ^ 2 + y ^ 2)) - (b - a) * (2 / y)) atTop
          (𝓝 ((b - a) * 0 + (∫ u in a..b, Real.log (u ^ 2 + y ^ 2)) - (b - a) * (2 / y))) :=
        ((hlog.const_mul (b - a)).add tendsto_const_nhds).sub tendsto_const_nhds
      simpa using hlim_eq
    have hlim := le_of_tendsto_of_tendsto htend_low hseq_diff
      (eventually_atTop.mpr ⟨⌊y⌋₊ + 2, hlow_seq⟩)
    have hdiv2 : (b - a) * (2 / y) = 2 * ((b - a) / y) := by ring
    linarith
  · have hup_seq : ∀ n : ℕ, ⌊y⌋₊ + 2 ≤ n →
        2 * (Real.log ‖Complex.GammaSeq zb n‖ - Real.log ‖Complex.GammaSeq za n‖) ≤
        (∫ u in a..b, Real.log (u ^ 2 + y ^ 2)) + (b - a) * (1 / y) := by
      intro n hn
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [hseq_eq n hn1]
      have hconst : (∫ u in a..b, Real.log (u ^ 2 + y ^ 2)) + (b - a) * (1 / y) =
          ∫ u in a..b, (Real.log (u ^ 2 + y ^ 2) + 1 / y) := by
        rw [intervalIntegral.integral_add hcont_log intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst]
      apply intervalIntegral.integral_mono_on hab
        (intervalIntegrable_const.sub (hsum_int_able n))
        (hcont_log.add intervalIntegrable_const)
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      have hlb := (unimodal_sum_bounds hu_pos hy n hn).1
      dsimp only at hlb
      rw [hlog_int_eq u hu_pos n hn1] at hlb
      have hlog_le : 2 * Real.log n ≤ Real.log ((u + n) ^ 2 + y ^ 2) := by
        have h1 : (n : ℝ) ^ 2 ≤ (u + n) ^ 2 + y ^ 2 := by nlinarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2; push_cast at h2; linarith
      linarith
    have hlim := le_of_tendsto hseq_diff (eventually_atTop.mpr ⟨⌊y⌋₊ + 2, hup_seq⟩)
    have hdiv2 : (b - a) * (1 / y) = 2 * ((b - a) / (2 * y)) := by ring
    linarith


private lemma integral_cos_half_pi : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos θ = 2 := by
  rw [integral_cos, Real.sin_pi_div_two, show -Real.pi / 2 = -(Real.pi / 2) by ring,
    Real.sin_neg, Real.sin_pi_div_two]
  ring

private lemma integral_cos_cube_half_pi :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (Real.cos θ) ^ 3 = 4 / 3 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ : ℝ => Real.sin θ - (Real.sin θ) ^ 3 / 3)
    (f' := fun θ : ℝ => (Real.cos θ) ^ 3)
    (a := -Real.pi / 2) (b := Real.pi / 2)
    (fun θ _ => by
      have hd1 : HasDerivAt Real.sin (Real.cos θ) θ := Real.hasDerivAt_sin θ
      have hd2 : HasDerivAt (fun x => (Real.sin x) ^ 3 / 3)
          (((3 : ℕ) : ℝ) * (Real.sin θ) ^ 2 * Real.cos θ / 3) θ := (hd1.pow 3).div_const 3
      have hd := hd1.sub hd2
      have heq : Real.cos θ - ((3 : ℕ) : ℝ) * (Real.sin θ) ^ 2 * Real.cos θ / 3 = (Real.cos θ) ^ 3 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        push_cast
        linear_combination -Real.cos θ * hsc
      rwa [heq] at hd)
    ((Real.continuous_cos.pow 3).intervalIntegrable _ _)
  rw [h, Real.sin_pi_div_two, show -Real.pi / 2 = -(Real.pi / 2) by ring,
    Real.sin_neg, Real.sin_pi_div_two]
  ring


private lemma log_norm_completedRiemannZeta_eq {s : ℂ} (hs_im : 0 < s.im) (hzs : riemannZeta s ≠ 0) :
    Real.log ‖completedRiemannZeta s‖ =
      -(s.re / 2) * Real.log Real.pi + Real.log ‖Complex.Gamma (s / 2)‖ +
      Real.log ‖riemannZeta s‖ := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs_im; simp at hs_im
  have hgs_ne : Complex.Gammaℝ s ≠ 0 := gammaR_ne_zero_of_im_ne_zero hs_im.ne'
  have hcs_eq : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ hgs_ne]
  rw [hcs_eq, norm_mul, Complex.Gammaℝ, norm_mul]
  have hpinorm : ‖(Real.pi : ℂ) ^ (-s / 2)‖ = Real.pi ^ (-s.re / 2) := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos hpi_pos (-s / 2)
    simpa [Complex.div_ofNat_re, Complex.neg_re] using h
  rw [hpinorm]
  have hpi_pow_pos : 0 < Real.pi ^ (-s.re / 2) := Real.rpow_pos_of_pos hpi_pos _
  have hgam_ne : Complex.Gamma (s / 2) ≠ 0 := by
    intro h0; apply hgs_ne; rw [Complex.Gammaℝ, h0, mul_zero]
  rw [Real.log_mul (norm_ne_zero_iff.mpr hzs) (by positivity),
    Real.log_mul hpi_pow_pos.ne' (norm_ne_zero_iff.mpr hgam_ne),
    Real.log_rpow hpi_pos]
  ring


private lemma lt_log_of_exp_div_lt {x a r : ℝ} {k : ℕ} (hx : 0 < x) (hk : 0 < k)
    (ha0 : 0 ≤ a) (ha1 : a / k ≤ 1)
    (hser : (∑ i ∈ Finset.range 7, (a / k) ^ i / (Nat.factorial i : ℝ)) +
      (a / k) ^ 7 * (((7 : ℕ) + 1 : ℝ) / ((Nat.factorial 7 : ℝ) * 7)) < r)
    (hr : r ^ k ≤ x) : a < Real.log x := by
  rw [Real.lt_log_iff_exp_lt hx]
  have habs : |a / k| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact ha1
  have hb := Real.exp_bound habs (n := 7) (by norm_num)
  have h1 := (abs_sub_le_iff.mp hb).1
  rw [abs_of_nonneg (by positivity)] at h1
  have hexp_lt : Real.exp (a / k) < r := by linarith
  have hpow : Real.exp a = (Real.exp (a / k)) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hkne]
  rw [hpow]
  have hlt : (Real.exp (a / k)) ^ k < r ^ k :=
    pow_lt_pow_left₀ hexp_lt (Real.exp_pos _).le hk.ne'
  linarith

private lemma log_lt_of_exp_div_gt {x b r : ℝ} {k : ℕ} (hx : 0 < x) (hk : 0 < k)
    (hb0 : 0 ≤ b)
    (hser : r < ∑ i ∈ Finset.range 7, (b / k) ^ i / (Nat.factorial i : ℝ))
    (hr : x ≤ r ^ k) (hr0 : 0 ≤ r) : Real.log x < b := by
  rw [Real.log_lt_iff_lt_exp hx]
  have h1 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ b / k) 7
  have hexp_gt : r < Real.exp (b / k) := by linarith
  have hpow : Real.exp b = (Real.exp (b / k)) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hkne]
  rw [hpow]
  have hlt : r ^ k < (Real.exp (b / k)) ^ k := pow_lt_pow_left₀ hexp_gt hr0 hk.ne'
  linarith

private lemma log_3_bounds : (109861 / 100000 : ℝ) < Real.log 3 ∧ Real.log 3 < 109862 / 100000 := by
  constructor
  · exact lt_log_of_exp_div_lt (k := 4) (r := 13160736 / 10000000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact log_lt_of_exp_div_gt (k := 4) (r := 13160753 / 10000000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)

private lemma log_5_bounds : (160943 / 100000 : ℝ) < Real.log 5 ∧ Real.log 5 < 160944 / 100000 := by
  constructor
  · exact lt_log_of_exp_div_lt (k := 5) (r := 13797286 / 10000000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact log_lt_of_exp_div_gt (k := 5) (r := 13797299 / 10000000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)

private lemma cos_sin_small_bounds {u u_lo u_hi umax umin : ℝ}
    (hlo : u_lo ≤ u) (hhi : u ≤ u_hi) (hmax1 : umax ≤ 1)
    (hmax_lo : -umax ≤ u_lo) (hmax_hi : u_hi ≤ umax)
    (hmin_nn : 0 ≤ umin) (hmin : umin ≤ |u|) :
    1 - umax ^ 2 / 2 - umax ^ 4 * (5 / 96) ≤ Real.cos u ∧
    Real.cos u ≤ 1 - umin ^ 2 / 2 + umax ^ 4 * (5 / 96) ∧
    u_lo - u_lo ^ 3 / 6 - umax ^ 5 / 100 ≤ Real.sin u ∧
    Real.sin u ≤ u_hi - u_hi ^ 3 / 6 + umax ^ 5 / 100 := by
  have habs : |u| ≤ umax := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs1 : |u| ≤ 1 := habs.trans hmax1
  have hc := Real.cos_bound habs1
  have hs := Real.sin_bound habs1
  have hc1 := abs_sub_le_iff.mp hc
  have hs1 := abs_sub_le_iff.mp hs
  have hu2_le : u ^ 2 ≤ umax ^ 2 := by
    have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    rw [this]; exact pow_le_pow_left₀ (abs_nonneg u) habs 2
  have hu2_ge : umin ^ 2 ≤ u ^ 2 := by
    have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    rw [this]; exact pow_le_pow_left₀ hmin_nn hmin 2
  have hu4_le : |u| ^ 4 ≤ umax ^ 4 := pow_le_pow_left₀ (abs_nonneg u) habs 4
  have hu5_le : |u| ^ 5 ≤ umax ^ 5 := pow_le_pow_left₀ (abs_nonneg u) habs 5
  -- x - x^3/6 is increasing on [-1, 1] since (x - y) * (1 - (x^2 + xy + y^2)/6) >= 0
  have hcubic_lo : u_lo - u_lo ^ 3 / 6 ≤ u - u ^ 3 / 6 := by
    have hdiff : (u - u ^ 3 / 6) - (u_lo - u_lo ^ 3 / 6) =
        (u - u_lo) * (1 - (u ^ 2 + u * u_lo + u_lo ^ 2) / 6) := by ring
    have h1 : u ^ 2 + u * u_lo + u_lo ^ 2 ≤ 3 := by
      have hulo1 : |u_lo| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs u, sq_abs u_lo, sq_nonneg (u - u_lo), abs_le.mp habs1, abs_le.mp hulo1]
    nlinarith
  have hcubic_hi : u - u ^ 3 / 6 ≤ u_hi - u_hi ^ 3 / 6 := by
    have hdiff : (u_hi - u_hi ^ 3 / 6) - (u - u ^ 3 / 6) =
        (u_hi - u) * (1 - (u_hi ^ 2 + u_hi * u + u ^ 2) / 6) := by ring
    have h1 : u_hi ^ 2 + u_hi * u + u ^ 2 ≤ 3 := by
      have huhi1 : |u_hi| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs u, sq_abs u_hi, sq_nonneg (u_hi - u), abs_le.mp habs1, abs_le.mp huhi1]
    nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma cos_add_int_mul_two_pi (x : ℝ) (k : ℕ) :
    Real.cos (x + k * (2 * Real.pi)) = Real.cos x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_two_pi, ih]

private lemma sin_add_int_mul_two_pi (x : ℝ) (k : ℕ) :
    Real.sin (x + k * (2 * Real.pi)) = Real.sin x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.sin_add_two_pi, ih]

private lemma rpow_neg_half_bounds {n : ℝ} {lo hi : ℝ} (hn : 0 < n) (hlo : 0 ≤ lo)
    (h1 : lo ^ 2 * n ≤ 1) (h2 : 1 ≤ hi ^ 2 * n) (hhi : 0 ≤ hi) :
    lo ≤ n ^ (-(1 / 2 : ℝ)) ∧ n ^ (-(1 / 2 : ℝ)) ≤ hi := by
  have hpos : 0 < n ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hn _
  have hsq : (n ^ (-(1 / 2 : ℝ))) ^ 2 * n = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
    norm_num [Real.rpow_neg hn.le]
    exact inv_mul_cancel₀ hn.ne'
  constructor <;> nlinarith


/- Cosine Band Bounds and Rational Power Bounds -/

private lemma cos_pi_div_four_gt : (70 / 100 : ℝ) ≤ Real.cos (Real.pi / 4) := by
  rw [Real.cos_pi_div_four]
  have h : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma cos_three_pi_div_eight_ge : (38 / 100 : ℝ) ≤ Real.cos (3 * Real.pi / 8) := by
  rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.cos_pi_div_two_sub]
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hx : 0 < Real.pi / 8 := by positivity
  have hsin := Real.sin_gt_sub_cube hx
  have hsq : (Real.pi / 8) ^ 2 < 16 / 100 := by nlinarith
  have hcube : (Real.pi / 8) ^ 3 < (4 / 10) * (16 / 100) := by rw [pow_succ]; nlinarith
  linarith

private lemma cos_seven_pi_div_sixteen_ge : (19 / 100 : ℝ) ≤ Real.cos (7 * Real.pi / 16) := by
  rw [show 7 * Real.pi / 16 = Real.pi / 2 - Real.pi / 16 by ring, Real.cos_pi_div_two_sub]
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hx : 0 < Real.pi / 16 := by positivity
  have hsin := Real.sin_gt_sub_cube hx
  have hsq : (Real.pi / 16) ^ 2 < 4 / 100 := by nlinarith
  have hcube : (Real.pi / 16) ^ 3 < (2 / 10) * (4 / 100) := by rw [pow_succ]; nlinarith
  linarith

private lemma rpow_neg_le_nat_rat {a σ r : ℝ} (ha : 1 ≤ a) (ha_pos : 0 < a) (hr : 0 ≤ r)
    {p q : ℕ} (hq : 0 < q) (hσ : (p : ℝ) / (q : ℝ) ≤ σ) (hpow : 1 ≤ r ^ q * a ^ p) :
    a ^ (-σ) ≤ r := by
  have h1 : a ^ (-σ) ≤ a ^ (-((p : ℝ) / (q : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  have hpos : 0 < a ^ (-((p : ℝ) / (q : ℝ))) := Real.rpow_pos_of_pos ha_pos _
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hpow_eq : (a ^ (-((p : ℝ) / (q : ℝ)))) ^ q * a ^ p = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le, ← Real.rpow_natCast a p,
      ← Real.rpow_add ha_pos]
    have hexp : -((p : ℝ) / (q : ℝ)) * (q : ℝ) + (p : ℝ) = 0 := by field_simp [hqne]; ring
    rw [hexp, Real.rpow_zero]
  have hle : a ^ (-((p : ℝ) / (q : ℝ))) ≤ r := by
    by_contra hgt
    push Not at hgt
    have hlt : r ^ q < (a ^ (-((p : ℝ) / (q : ℝ)))) ^ q := pow_lt_pow_left₀ hgt hr hq.ne'
    have hapos : 0 < a ^ p := pow_pos ha_pos p
    nlinarith
  linarith

noncomputable def circleReflC1 (t₀ R θ : ℝ) : ℂ :=
  ⟨1 / 2 + |1 / 2 + R * Real.cos θ|, t₀ + R * Real.sin θ⟩

noncomputable def IubC1 (R : ℝ) : ℝ :=
  (2 * R + 1 / (4 * R) + 1 / (32 * R ^ 3)) / Real.pi

private lemma norm_completedRiemannZeta_circleReflC1 {t₀ R θ : ℝ}
    (hR : 0 < R) (hRt : R < t₀) :
    ‖completedRiemannZeta (circleMap (⟨1, t₀⟩ : ℂ) R θ)‖ =
      ‖completedRiemannZeta (circleReflC1 t₀ R θ)‖ := by
  let z : ℂ := circleMap (⟨1, t₀⟩ : ℂ) R θ
  have hz_re : z.re = 1 + R * Real.cos θ := by
    simp only [z, circleMap, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  have hz_im : z.im = t₀ + R * Real.sin θ := by
    simp only [z, circleMap, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
  by_cases h : 0 ≤ 1 / 2 + R * Real.cos θ
  · have heq : circleReflC1 t₀ R θ = z := by
      apply Complex.ext
      · simp only [circleReflC1, hz_re, abs_of_nonneg h]; ring
      · simp only [circleReflC1, hz_im]
    rw [heq]
  · have hlt : 1 / 2 + R * Real.cos θ < 0 := not_le.mp h
    have heq : circleReflC1 t₀ R θ = 1 - starRingEnd ℂ z := by
      apply Complex.ext
      · simp only [circleReflC1, Complex.sub_re, Complex.one_re, Complex.conj_re, hz_re,
          abs_of_neg hlt]
        ring
      · simp only [circleReflC1, Complex.sub_im, Complex.one_im, Complex.conj_im, hz_im]
        ring
    have him : 0 < z.im := by rw [hz_im]; nlinarith [Real.neg_one_le_sin θ]
    rw [heq, completedRiemannZeta_one_sub, completedRiemannZeta_conj_of_im_ne_zero him.ne',
      Complex.norm_conj]

private lemma log_norm_Gamma_pointwise_ub_c1 {x y y₀ : ℝ} (hx : 1 / 4 ≤ x) (hy : 0 < y) (hy₀ : 0 < y₀) :
    Real.log ‖Complex.Gamma ⟨x, y⟩‖ - Real.log ‖Complex.Gamma ⟨1 / 2, y₀⟩‖ ≤
      (x - 1 / 2) * Real.log y - (Real.pi / 2) * (y - y₀) +
      x ^ 3 / (6 * y ^ 2) + (1 / 2) * Real.exp (-2 * Real.pi * y₀) +
      (if 1 / 2 ≤ x then (x - 1 / 2) / (2 * y) else (1 / 2 - x) / y) := by
  have hB := log_norm_Gamma_half_sub_le hy hy₀
  have hA : Real.log ‖Complex.Gamma ⟨x, y⟩‖ - Real.log ‖Complex.Gamma ⟨1 / 2, y⟩‖ ≤
      (x - 1 / 2) * Real.log y + x ^ 3 / (6 * y ^ 2) +
      (if 1 / 2 ≤ x then (x - 1 / 2) / (2 * y) else (1 / 2 - x) / y) := by
    split_ifs with hge
    · have hA_raw := (log_norm_Gamma_sub_bounds (a := 1 / 2) (b := x) (y := y)
        (by norm_num) hge hy).2
      have hcont : IntervalIntegrable (fun u : ℝ => Real.log (u ^ 2 + y ^ 2)) volume (1 / 2) x :=
        (ContinuousOn.log (by fun_prop) (fun u _ => by positivity)).intervalIntegrable
      have hub_int : IntervalIntegrable (fun u : ℝ => 2 * Real.log y + u ^ 2 / y ^ 2) volume (1 / 2) x :=
        (ContinuousOn.add continuousOn_const (ContinuousOn.div (by fun_prop) continuousOn_const
          (fun _ _ => by positivity))).intervalIntegrable
      have hle : ∫ u in (1 / 2 : ℝ)..x, Real.log (u ^ 2 + y ^ 2) ≤
          ∫ u in (1 / 2 : ℝ)..x, (2 * Real.log y + u ^ 2 / y ^ 2) := by
        apply intervalIntegral.integral_mono_on hge hcont hub_int
        intro u _
        have h1 : Real.log (u ^ 2 + y ^ 2) = 2 * Real.log y + Real.log (1 + u ^ 2 / y ^ 2) := by
          have hfact : u ^ 2 + y ^ 2 = y ^ 2 * (1 + u ^ 2 / y ^ 2) := by field_simp [hy.ne']; ring
          rw [hfact, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
        have h2 : Real.log (1 + u ^ 2 / y ^ 2) ≤ u ^ 2 / y ^ 2 := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u ^ 2 / y ^ 2)
          linarith
        linarith
      have heval : ∫ u in (1 / 2 : ℝ)..x, (2 * Real.log y + u ^ 2 / y ^ 2) =
          2 * (x - 1 / 2) * Real.log y + (x ^ 3 - (1 / 2 : ℝ) ^ 3) / (3 * y ^ 2) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          (((continuous_pow 2).div_const _).intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div, integral_pow]
        ring
      have hnum : (1 / 2) * ((x ^ 3 - (1 / 2 : ℝ) ^ 3) / (3 * y ^ 2)) ≤ x ^ 3 / (6 * y ^ 2) := by
        have : x ^ 3 / (6 * y ^ 2) - (1 / 2) * ((x ^ 3 - (1 / 2 : ℝ) ^ 3) / (3 * y ^ 2)) =
            (1 / 48 : ℝ) / y ^ 2 := by field_simp [hy.ne']; ring
        have hpos : (0 : ℝ) ≤ (1 / 48 : ℝ) / y ^ 2 := by positivity
        linarith
      linarith
    · push Not at hge
      have hA_raw := (log_norm_Gamma_sub_bounds (a := x) (b := 1 / 2) (y := y)
        (by linarith) hge.le hy).1
      have hcont : IntervalIntegrable (fun u : ℝ => Real.log (u ^ 2 + y ^ 2)) volume x (1 / 2) :=
        (ContinuousOn.log (by fun_prop) (fun u _ => by positivity)).intervalIntegrable
      have hge_int : 2 * (1 / 2 - x) * Real.log y ≤ ∫ u in x..(1 / 2 : ℝ), Real.log (u ^ 2 + y ^ 2) := by
        have hconst : 2 * (1 / 2 - x) * Real.log y = ∫ _u in x..(1 / 2 : ℝ), (2 * Real.log y) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        apply intervalIntegral.integral_mono_on hge.le intervalIntegrable_const hcont
        intro u _
        have h1 : y ^ 2 ≤ u ^ 2 + y ^ 2 := by nlinarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2; push_cast at h2; linarith
      have hx3 : 0 ≤ x ^ 3 / (6 * y ^ 2) := by positivity
      linarith
  linarith

private lemma integral_abs_half_add_R_cos_le {R : ℝ} (hR_ge : 2 ≤ R) :
    (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), |1 / 2 + R * Real.cos θ| ≤ IubC1 R := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR : 0 < R := by linarith
  have hcont : Continuous (fun θ : ℝ => |1 / 2 + R * Real.cos θ|) := by fun_prop
  have heven : ∫ θ in (-Real.pi)..(Real.pi), |1 / 2 + R * Real.cos θ| =
      2 * ∫ θ in (0 : ℝ)..(Real.pi), |1 / 2 + R * Real.cos θ| := by
    have hsplit : ∫ θ in (-Real.pi)..(Real.pi), |1 / 2 + R * Real.cos θ| =
        (∫ θ in (-Real.pi)..(0 : ℝ), |1 / 2 + R * Real.cos θ|) +
        (∫ θ in (0 : ℝ)..(Real.pi), |1 / 2 + R * Real.cos θ|) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi)).symm
    have hneg : ∫ θ in (-Real.pi)..(0 : ℝ), |1 / 2 + R * Real.cos θ| =
        ∫ θ in (0 : ℝ)..(Real.pi), |1 / 2 + R * Real.cos θ| := by
      have h1 := intervalIntegral.integral_comp_neg (f := fun θ : ℝ => |1 / 2 + R * Real.cos θ|)
        (a := 0) (b := Real.pi)
      simp only [neg_zero, Real.cos_neg] at h1
      linarith
    linarith
  rw [heven]
  let u : ℝ := 1 / (2 * R)
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hu_le : u ≤ 1 / 4 := by
    dsimp only [u]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let θ₀ : ℝ := Real.arccos (-u)
  have hθ0_ge : 0 ≤ θ₀ := Real.arccos_nonneg (-u)
  have hθ0_le : θ₀ ≤ Real.pi := Real.arccos_le_pi (-u)
  have hcos_θ0 : Real.cos θ₀ = -u := Real.cos_arccos (by linarith) (by linarith)
  have hsin_θ0 : Real.sin θ₀ = Real.sqrt (1 - u ^ 2) := by
    rw [Real.sin_arccos]; ring_nf
  have hsplit : ∫ θ in (0 : ℝ)..(Real.pi), |1 / 2 + R * Real.cos θ| =
      (∫ θ in (0 : ℝ)..θ₀, |1 / 2 + R * Real.cos θ|) +
      (∫ θ in θ₀..(Real.pi), |1 / 2 + R * Real.cos θ|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 θ₀) (hcont.intervalIntegrable θ₀ Real.pi)).symm
  have hI1 : ∫ θ in (0 : ℝ)..θ₀, |1 / 2 + R * Real.cos θ| = θ₀ / 2 + R * Real.sin θ₀ := by
    have hcongr : Set.EqOn (fun θ : ℝ => |1 / 2 + R * Real.cos θ|)
        (fun θ : ℝ => 1 / 2 + R * Real.cos θ) (uIcc 0 θ₀) := by
      intro θ hθ
      dsimp only
      rw [uIcc_of_le hθ0_ge] at hθ
      have hcle : Real.cos θ₀ ≤ Real.cos θ :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 hθ0_le hθ.2
      rw [hcos_θ0] at hcle
      have hnn : 0 ≤ 1 / 2 + R * Real.cos θ := by
        have hRu : R * (-u) = -(1 / 2) := by dsimp only [u]; field_simp [hR.ne']
        nlinarith
      exact abs_of_nonneg hnn
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add intervalIntegrable_const
        ((Real.continuous_cos.const_mul R).intervalIntegrable 0 θ₀),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_cos, Real.sin_zero]
    ring
  have hI2 : ∫ θ in θ₀..(Real.pi), |1 / 2 + R * Real.cos θ| =
      -(Real.pi - θ₀) / 2 + R * Real.sin θ₀ := by
    have hcongr : Set.EqOn (fun θ : ℝ => |1 / 2 + R * Real.cos θ|)
        (fun θ : ℝ => -(1 / 2) - R * Real.cos θ) (uIcc θ₀ Real.pi) := by
      intro θ hθ
      dsimp only
      rw [uIcc_of_le hθ0_le] at hθ
      have hcle : Real.cos θ ≤ Real.cos θ₀ :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθ0_ge hθ.2 hθ.1
      rw [hcos_θ0] at hcle
      have hnp : 1 / 2 + R * Real.cos θ ≤ 0 := by
        have hRu : R * (-u) = -(1 / 2) := by dsimp only [u]; field_simp [hR.ne']
        nlinarith
      rw [abs_of_nonpos hnp]; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((Real.continuous_cos.const_mul R).intervalIntegrable θ₀ Real.pi),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi]
    ring
  have hsum : ∫ θ in (0 : ℝ)..(Real.pi), |1 / 2 + R * Real.cos θ| =
      (θ₀ - Real.pi / 2) + 2 * R * Real.sin θ₀ := by
    rw [hsplit, hI1, hI2]; ring
  have hsqrt_le : 2 * R * Real.sin θ₀ ≤ 2 * R - 1 / (4 * R) := by
    rw [hsin_θ0]
    have hprod : 2 * R * Real.sqrt (1 - u ^ 2) = Real.sqrt (4 * R ^ 2 - 1) := by
      have hnn : (0 : ℝ) ≤ 2 * R := by linarith
      rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (by positivity)]
      congr 1
      dsimp only [u]; field_simp [hR.ne']; ring
    rw [hprod, Real.sqrt_le_iff]
    refine ⟨?_, ?_⟩
    · have : 1 / (4 * R) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    · have h1 : (2 * R - 1 / (4 * R)) ^ 2 - (4 * R ^ 2 - 1) = 1 / (16 * R ^ 2) := by
        field_simp [hR.ne']; ring
      have hpos : (0 : ℝ) ≤ 1 / (16 * R ^ 2) := by positivity
      linarith
  have harcsin_le : θ₀ - Real.pi / 2 ≤ u + u ^ 3 / 4 := by
    have hθ_eq : θ₀ - Real.pi / 2 = Real.arcsin u := by
      dsimp only [θ₀]
      rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_neg]
      ring
    rw [hθ_eq]
    let α : ℝ := u + u ^ 3 / 4
    have hα_pos : 0 < α := by dsimp only [α]; positivity
    have hα_le_pi2 : α ≤ Real.pi / 2 := by dsimp only [α]; nlinarith [Real.pi_gt_three]
    have hsin_gt := Real.sin_gt_sub_cube hα_pos
    have hα_bound : u ≤ α - α ^ 3 / 6 := by
      dsimp only [α]
      have h1 : (u + u ^ 3 / 4) - (u + u ^ 3 / 4) ^ 3 / 6 - u =
          u ^ 3 * (1 / 4 - (1 + u ^ 2 / 4) ^ 3 / 6) := by ring
      have h2 : (1 + u ^ 2 / 4) ^ 3 / 6 ≤ 1 / 4 := by
        have hu2 : 1 + u ^ 2 / 4 ≤ 11 / 10 := by nlinarith
        have h3 : (1 + u ^ 2 / 4) ^ 3 ≤ (11 / 10 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hu2 3
        linarith
      nlinarith [pow_nonneg hu_pos.le 3]
    have hu_lt_sin : u ≤ Real.sin α := by linarith
    calc Real.arcsin u ≤ Real.arcsin (Real.sin α) := Real.arcsin_le_arcsin hu_lt_sin
      _ = α := Real.arcsin_sin (by linarith) hα_le_pi2
  have hu3_eq : u + u ^ 3 / 4 = 1 / (2 * R) + 1 / (32 * R ^ 3) := by
    dsimp only [u]; field_simp [hR.ne']; ring
  have htot : ∫ θ in (0 : ℝ)..(Real.pi), |1 / 2 + R * Real.cos θ| ≤
      2 * R + 1 / (4 * R) + 1 / (32 * R ^ 3) := by
    have hcombine : (1 / (2 * R) + 1 / (32 * R ^ 3)) + (2 * R - 1 / (4 * R)) =
        2 * R + 1 / (4 * R) + 1 / (32 * R ^ 3) := by
      field_simp [hR.ne']; ring
    linarith [hsum, hsqrt_le, harcsin_le, hu3_eq, hcombine]
  have hmul : (2 * Real.pi)⁻¹ * (2 * ∫ θ in (0 : ℝ)..(Real.pi), |1 / 2 + R * Real.cos θ|) =
      (∫ θ in (0 : ℝ)..(Real.pi), |1 / 2 + R * Real.cos θ|) / Real.pi := by
    field_simp [hpi.ne']
  rw [hmul]
  dsimp only [IubC1]
  exact div_le_div_of_nonneg_right htot hpi.le

private lemma integral_abs_cos_pi :
    ∫ θ in (-Real.pi)..(Real.pi), |Real.cos θ| = 4 := by
  have h1 : ∫ θ in (-Real.pi)..(-Real.pi / 2), |Real.cos θ| = 1 := by
    have hcongr : Set.EqOn (fun θ : ℝ => |Real.cos θ|) (fun θ : ℝ => -Real.cos θ)
        (uIcc (-Real.pi) (-Real.pi / 2)) := by
      intro θ hθ
      dsimp only
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hnp : Real.cos θ ≤ 0 := by
        have hpos : 0 ≤ Real.cos (θ + Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        rw [Real.cos_add_pi] at hpos; linarith
      exact abs_of_nonpos hnp
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, integral_cos,
      show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two,
      Real.sin_neg, Real.sin_pi]
    ring
  have h2 : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), |Real.cos θ| = 2 := by
    have hcongr : Set.EqOn (fun θ : ℝ => |Real.cos θ|) Real.cos (uIcc (-Real.pi / 2) (Real.pi / 2)) := by
      intro θ hθ
      dsimp only
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)
    rw [intervalIntegral.integral_congr hcongr, integral_cos_half_pi]
  have h3 : ∫ θ in (Real.pi / 2)..(Real.pi), |Real.cos θ| = 1 := by
    have hcongr : Set.EqOn (fun θ : ℝ => |Real.cos θ|) (fun θ : ℝ => -Real.cos θ)
        (uIcc (Real.pi / 2) Real.pi) := by
      intro θ hθ
      dsimp only
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hnp : Real.cos θ ≤ 0 := by
        have hpos : 0 ≤ Real.cos (θ - Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        rw [Real.cos_sub_pi] at hpos; linarith
      exact abs_of_nonpos hnp
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, integral_cos,
      Real.sin_pi, Real.sin_pi_div_two]
    ring
  have hcont : Continuous (fun θ : ℝ => |Real.cos θ|) := by fun_prop
  have ha : (∫ θ in (-Real.pi)..(-Real.pi / 2), |Real.cos θ|) +
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), |Real.cos θ|) =
      ∫ θ in (-Real.pi)..(Real.pi / 2), |Real.cos θ| :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) (-Real.pi / 2))
      (hcont.intervalIntegrable (-Real.pi / 2) (Real.pi / 2))
  have hb : (∫ θ in (-Real.pi)..(Real.pi / 2), |Real.cos θ|) +
      (∫ θ in (Real.pi / 2)..(Real.pi), |Real.cos θ|) =
      ∫ θ in (-Real.pi)..(Real.pi), |Real.cos θ| :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) (Real.pi / 2))
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi)
  linarith

private lemma integral_cos_sq_pi :
    ∫ θ in (-Real.pi)..(Real.pi), (Real.cos θ) ^ 2 = Real.pi := by
  have h1 : ∀ θ : ℝ, (Real.cos θ) ^ 2 = 1 / 2 + Real.cos (2 * θ) / 2 := fun θ => by
    have h2 := Real.cos_two_mul θ; linarith
  simp_rw [h1]
  have hcont2 : Continuous (fun θ : ℝ => Real.cos (2 * θ) / 2) := by fun_prop
  rw [intervalIntegral.integral_add intervalIntegrable_const (hcont2.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div]
  have hsub : ∫ θ in (-Real.pi)..(Real.pi), Real.cos (2 * θ) = 0 := by
    have hc := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := -Real.pi) (b := Real.pi)
      (c := (2 : ℝ)) (by norm_num)
    rw [smul_eq_mul, integral_cos] at hc
    have hs1 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
    have hs2 : Real.sin (2 * -Real.pi) = 0 := by
      rw [show 2 * -Real.pi = -(2 * Real.pi) by ring, Real.sin_neg, Real.sin_two_pi, neg_zero]
    rw [hs1, hs2, sub_self, mul_zero] at hc
    exact hc
  rw [hsub, zero_div, add_zero]; ring

private lemma integral_abs_cos_cube_pi :
    ∫ θ in (-Real.pi)..(Real.pi), |Real.cos θ| ^ 3 = 8 / 3 := by
  have h1 : ∫ θ in (-Real.pi)..(-Real.pi / 2), |Real.cos θ| ^ 3 = 2 / 3 := by
    have hcongr : Set.EqOn (fun θ : ℝ => |Real.cos θ| ^ 3)
        (fun θ : ℝ => -((Real.cos θ) ^ 3)) (uIcc (-Real.pi) (-Real.pi / 2)) := by
      intro θ hθ
      dsimp only
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hnp : Real.cos θ ≤ 0 := by
        have hpos : 0 ≤ Real.cos (θ + Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        rw [Real.cos_add_pi] at hpos; linarith
      rw [abs_of_nonpos hnp]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
    have hderiv : ∀ θ ∈ uIcc (-Real.pi) (-Real.pi / 2),
        HasDerivAt (fun t : ℝ => Real.sin t - (Real.sin t) ^ 3 / 3) ((Real.cos θ) ^ 3) θ := by
      intro θ _
      have hd1 : HasDerivAt Real.sin (Real.cos θ) θ := Real.hasDerivAt_sin θ
      have hd2 : HasDerivAt (fun x => (Real.sin x) ^ 3 / 3)
          (((3 : ℕ) : ℝ) * (Real.sin θ) ^ 2 * Real.cos θ / 3) θ := (hd1.pow 3).div_const 3
      have hd := hd1.sub hd2
      have heq : Real.cos θ - ((3 : ℕ) : ℝ) * (Real.sin θ) ^ 2 * Real.cos θ / 3 = (Real.cos θ) ^ 3 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        push_cast
        linear_combination -Real.cos θ * hsc
      rwa [heq] at hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((Real.continuous_cos.pow 3).intervalIntegrable _ _)]
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two,
      Real.sin_neg, Real.sin_pi]
    ring
  have h2 : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), |Real.cos θ| ^ 3 = 4 / 3 := by
    have hcongr : Set.EqOn (fun θ : ℝ => |Real.cos θ| ^ 3) (fun θ : ℝ => (Real.cos θ) ^ 3)
        (uIcc (-Real.pi / 2) (Real.pi / 2)) := by
      intro θ hθ
      dsimp only
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)]
    rw [intervalIntegral.integral_congr hcongr, integral_cos_cube_half_pi]
  have h3 : ∫ θ in (Real.pi / 2)..(Real.pi), |Real.cos θ| ^ 3 = 2 / 3 := by
    have hcongr : Set.EqOn (fun θ : ℝ => |Real.cos θ| ^ 3)
        (fun θ : ℝ => -((Real.cos θ) ^ 3)) (uIcc (Real.pi / 2) Real.pi) := by
      intro θ hθ
      dsimp only
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hnp : Real.cos θ ≤ 0 := by
        have hpos : 0 ≤ Real.cos (θ - Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        rw [Real.cos_sub_pi] at hpos; linarith
      rw [abs_of_nonpos hnp]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
    have hderiv : ∀ θ ∈ uIcc (Real.pi / 2) Real.pi,
        HasDerivAt (fun t : ℝ => Real.sin t - (Real.sin t) ^ 3 / 3) ((Real.cos θ) ^ 3) θ := by
      intro θ _
      have hd1 : HasDerivAt Real.sin (Real.cos θ) θ := Real.hasDerivAt_sin θ
      have hd2 : HasDerivAt (fun x => (Real.sin x) ^ 3 / 3)
          (((3 : ℕ) : ℝ) * (Real.sin θ) ^ 2 * Real.cos θ / 3) θ := (hd1.pow 3).div_const 3
      have hd := hd1.sub hd2
      have heq : Real.cos θ - ((3 : ℕ) : ℝ) * (Real.sin θ) ^ 2 * Real.cos θ / 3 = (Real.cos θ) ^ 3 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        push_cast
        linear_combination -Real.cos θ * hsc
      rwa [heq] at hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((Real.continuous_cos.pow 3).intervalIntegrable _ _)]
    rw [Real.sin_pi, Real.sin_pi_div_two]
    ring
  have hcont : Continuous (fun θ : ℝ => |Real.cos θ| ^ 3) := by fun_prop
  have ha : (∫ θ in (-Real.pi)..(-Real.pi / 2), |Real.cos θ| ^ 3) +
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), |Real.cos θ| ^ 3) =
      ∫ θ in (-Real.pi)..(Real.pi / 2), |Real.cos θ| ^ 3 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) (-Real.pi / 2))
      (hcont.intervalIntegrable (-Real.pi / 2) (Real.pi / 2))
  have hb : (∫ θ in (-Real.pi)..(Real.pi / 2), |Real.cos θ| ^ 3) +
      (∫ θ in (Real.pi / 2)..(Real.pi), |Real.cos θ| ^ 3) =
      ∫ θ in (-Real.pi)..(Real.pi), |Real.cos θ| ^ 3 :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-Real.pi) (Real.pi / 2))
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi)
  linarith

private lemma integral_x_sub_half_log_y_c1_ub {t₀ R : ℝ} (hR_ge : 2 ≤ R) (hRt : R + 2 ≤ t₀) :
    (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi),
      ((1 / 4 + |1 / 2 + R * Real.cos θ| / 2) - 1 / 2) *
        Real.log ((t₀ / 2 + (R / 2) * Real.sin θ) / (t₀ / 2)) ≤
      (1 / 4) * (Real.log (t₀ / 2) - (1 / 2) * Real.log ((t₀ / 2) ^ 2 - (R / 2) ^ 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set y₀ : ℝ := t₀ / 2
  set r : ℝ := R / 2
  have hy0_pos : 0 < y₀ := by dsimp only [y₀]; linarith
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hy_sub : 0 < y₀ - r := by dsimp only [y₀, r]; linarith
  have hdiff_pos : 0 < y₀ ^ 2 - r ^ 2 := by nlinarith
  let x : ℝ → ℝ := fun θ => 1 / 4 + |1 / 2 + R * Real.cos θ| / 2
  let f : ℝ → ℝ := fun θ => (x θ - 1 / 2) * Real.log ((y₀ + r * Real.sin θ) / y₀)
  change (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), f θ ≤
    (1 / 4) * (Real.log y₀ - (1 / 2) * Real.log (y₀ ^ 2 - r ^ 2))
  have hf_cont : Continuous f := by
    refine Continuous.mul (by unfold x; fun_prop) ?_
    refine Continuous.log (by fun_prop) (fun θ => ?_)
    have hy_pos : 0 < y₀ + r * Real.sin θ := by nlinarith [Real.neg_one_le_sin θ]
    exact (div_pos hy_pos hy0_pos).ne'
  have hsplit : ∫ θ in (-Real.pi)..(Real.pi), f θ =
      (∫ θ in (-Real.pi)..(0 : ℝ), f θ) + (∫ θ in (0 : ℝ)..(Real.pi), f θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-Real.pi) 0) (hf_cont.intervalIntegrable 0 Real.pi)).symm
  have hneg : ∫ θ in (-Real.pi)..(0 : ℝ), f θ = ∫ θ in (0 : ℝ)..(Real.pi), f (-θ) := by
    have h1 := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := Real.pi)
    simp only [neg_zero] at h1
    exact h1.symm
  have hpair : ∫ θ in (-Real.pi)..(Real.pi), f θ =
      ∫ θ in (0 : ℝ)..(Real.pi), (f θ + f (-θ)) := by
    have hf_neg : IntervalIntegrable (fun θ => f (-θ)) volume 0 Real.pi :=
      (hf_cont.comp continuous_neg).intervalIntegrable 0 Real.pi
    rw [hsplit, hneg, add_comm,
      ← intervalIntegral.integral_add (hf_cont.intervalIntegrable 0 Real.pi) hf_neg]
  rw [hpair]
  let C : ℝ := (1 / 2) * (Real.log y₀ - (1 / 2) * Real.log (y₀ ^ 2 - r ^ 2))
  have hpt : ∀ θ ∈ Icc (0 : ℝ) Real.pi, f θ + f (-θ) ≤ C := by
    intro θ _
    have hx_even : x (-θ) = x θ := by dsimp only [x]; rw [Real.cos_neg]
    have hy_p : 0 < y₀ + r * Real.sin θ := by nlinarith [Real.neg_one_le_sin θ]
    have hy_m : 0 < y₀ - r * Real.sin θ := by nlinarith [Real.sin_le_one θ]
    have hsum_log : f θ + f (-θ) =
        (x θ - 1 / 2) * Real.log ((y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2) / y₀ ^ 2) := by
      dsimp only [f]
      rw [hx_even, Real.sin_neg, mul_neg, ← sub_eq_add_neg, ← mul_add,
        ← Real.log_mul (div_pos hy_p hy0_pos).ne' (div_pos hy_m hy0_pos).ne']
      congr 2; ring
    rw [hsum_log]
    have hnum_pos : 0 < y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2 := by
      have hs2 : (Real.sin θ) ^ 2 ≤ 1 := by nlinarith [Real.sin_le_one θ, Real.neg_one_le_sin θ]
      nlinarith
    have harg_le1 : (y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2) / y₀ ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (Real.sin θ)]
    have hlog_np : Real.log ((y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2) / y₀ ^ 2) ≤ 0 :=
      Real.log_nonpos (div_pos hnum_pos (by positivity)).le harg_le1
    have harg_ge : (y₀ ^ 2 - r ^ 2) / y₀ ^ 2 ≤ (y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2) / y₀ ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hs2 : (Real.sin θ) ^ 2 ≤ 1 := by nlinarith [Real.sin_le_one θ, Real.neg_one_le_sin θ]
      nlinarith
    have hlog_ge : Real.log (y₀ ^ 2 - r ^ 2) - 2 * Real.log y₀ ≤
        Real.log ((y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2) / y₀ ^ 2) := by
      have h1 : Real.log ((y₀ ^ 2 - r ^ 2) / y₀ ^ 2) =
          Real.log (y₀ ^ 2 - r ^ 2) - 2 * Real.log y₀ := by
        rw [Real.log_div hdiff_pos.ne' (by positivity), Real.log_pow]; push_cast; ring
      rw [← h1]
      exact Real.log_le_log (by positivity) harg_ge
    by_cases hx_ge : 1 / 2 ≤ x θ
    · have hprod_np : (x θ - 1 / 2) * Real.log ((y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2) / y₀ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog_np
      have hC_nn : 0 ≤ C := by
        dsimp only [C]
        have h1 : Real.log (y₀ ^ 2 - r ^ 2) ≤ 2 * Real.log y₀ := by
          have := Real.log_le_log hdiff_pos (by nlinarith : y₀ ^ 2 - r ^ 2 ≤ y₀ ^ 2)
          rw [Real.log_pow] at this; push_cast at this; linarith
        linarith
      linarith
    · have hx_lt : x θ < 1 / 2 := not_le.mp hx_ge
      have hx_lo : 1 / 4 ≤ x θ := by dsimp only [x]; linarith [abs_nonneg (1 / 2 + R * Real.cos θ)]
      have hle_quarter : 1 / 2 - x θ ≤ 1 / 4 := by linarith
      have hneg_log_le : -Real.log ((y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2) / y₀ ^ 2) ≤
          2 * Real.log y₀ - Real.log (y₀ ^ 2 - r ^ 2) := by linarith
      have heq_mul : (x θ - 1 / 2) * Real.log ((y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2) / y₀ ^ 2) =
          (1 / 2 - x θ) * (-Real.log ((y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2) / y₀ ^ 2)) := by ring
      rw [heq_mul]
      have hC_eq : C = (1 / 4) * (2 * Real.log y₀ - Real.log (y₀ ^ 2 - r ^ 2)) := by
        dsimp only [C]; ring
      rw [hC_eq]
      exact mul_le_mul hle_quarter hneg_log_le (by linarith) (by norm_num)
  have hint_le : ∫ θ in (0 : ℝ)..(Real.pi), (f θ + f (-θ)) ≤
      ∫ _θ in (0 : ℝ)..(Real.pi), C :=
    intervalIntegral.integral_mono_on hpi.le
      ((hf_cont.add (hf_cont.comp continuous_neg)).intervalIntegrable 0 Real.pi)
      intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
  have hrhs : (2 * Real.pi)⁻¹ * (Real.pi * C) = (1 / 4) * (Real.log y₀ - (1 / 2) * Real.log (y₀ ^ 2 - r ^ 2)) := by
    dsimp only [C]; field_simp [hpi.ne']; ring
  linarith

private lemma jensen_circle_P_c1_int_and_ub {t₀ R : ℝ} (hR_ge : 2 ≤ R) (hRt : R + 2 ≤ t₀)
    (ht_ge : 14 ≤ t₀) :
    let P : ℝ → ℝ := fun θ =>
      -((circleReflC1 t₀ R θ).re - 1) / 2 * Real.log Real.pi +
        (Real.log ‖Complex.Gamma (circleReflC1 t₀ R θ / 2)‖ -
          Real.log ‖Complex.Gamma ((⟨1, t₀⟩ : ℂ) / 2)‖)
    (∀ a b : ℝ, IntervalIntegrable P volume a b) ∧
    (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), P θ ≤
      ((IubC1 R - 1 / 2) / 2) * (Real.log (t₀ / 2) - Real.log Real.pi) +
      ((1 / 8) + (3 / 4) * (R / 2) * (2 / Real.pi) + (3 / 2) * (R / 2) ^ 2 * (1 / 2) +
        (R / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((t₀ - R) / 2) ^ 2) +
      (1 / 4) * (Real.log (t₀ / 2) - (1 / 2) * Real.log ((t₀ / 2) ^ 2 - (R / 2) ^ 2)) +
      (IubC1 R + 1) / (4 * ((t₀ - R) / 2)) +
      (1 / 2) * Real.exp (-Real.pi * t₀) := by
  intro P
  have hpi : 0 < Real.pi := Real.pi_pos
  have hR_pos : 0 < R := by linarith
  have hP_cont : Continuous P := by
    have hre_cont : Continuous (fun θ : ℝ => (circleReflC1 t₀ R θ).re) := by
      unfold circleReflC1; dsimp only; fun_prop
    have hw_cont : Continuous (fun θ : ℝ => circleReflC1 t₀ R θ / 2) := by
      have h1 : (fun θ : ℝ => circleReflC1 t₀ R θ) =
          fun θ => ((1 / 2 + |1 / 2 + R * Real.cos θ| : ℝ) : ℂ) +
            ((t₀ + R * Real.sin θ : ℝ) : ℂ) * Complex.I := by
        funext θ
        apply Complex.ext <;>
          simp only [circleReflC1, Complex.add_re, Complex.add_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, sub_zero, add_zero, zero_add]
      have h1c : Continuous (fun θ : ℝ => circleReflC1 t₀ R θ) := by rw [h1]; fun_prop
      exact h1c.div_const 2
    refine Continuous.add (by fun_prop) (Continuous.sub ?_ continuous_const)
    refine Continuous.log (Continuous.norm ?_) (fun θ => ?_)
    · rw [continuous_iff_continuousAt]
      intro θ
      have hre : 0 < (circleReflC1 t₀ R θ / 2).re := by
        simp only [circleReflC1, Complex.div_ofNat_re]
        linarith [abs_nonneg (1 / 2 + R * Real.cos θ)]
      have hdiff : DifferentiableAt ℂ Complex.Gamma (circleReflC1 t₀ R θ / 2) :=
        Complex.differentiableAt_Gamma _ fun m h => by
          rw [h] at hre; simp only [Complex.neg_re, Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
      exact ContinuousAt.comp (g := Complex.Gamma) (f := fun θ : ℝ => circleReflC1 t₀ R θ / 2)
        hdiff.continuousAt hw_cont.continuousAt
    · have hre : 0 < (circleReflC1 t₀ R θ / 2).re := by
        simp only [circleReflC1, Complex.div_ofNat_re]
        linarith [abs_nonneg (1 / 2 + R * Real.cos θ)]
      exact norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hre)
  refine ⟨fun a b => hP_cont.intervalIntegrable a b, ?_⟩
  set y₀ : ℝ := t₀ / 2
  set r : ℝ := R / 2
  set y_lo : ℝ := (t₀ - R) / 2
  have hy0_pos : 0 < y₀ := by dsimp only [y₀]; linarith
  have hy_lo_pos : 0 < y_lo := by dsimp only [y_lo]; linarith
  have hlog_pos : 0 < Real.log y₀ - Real.log Real.pi := by
    have hlt : Real.pi < y₀ := by dsimp only [y₀]; linarith [Real.pi_lt_four]
    linarith [Real.log_lt_log hpi hlt]
  let a : ℝ → ℝ := fun θ => |1 / 2 + R * Real.cos θ|
  have ha_cont : Continuous a := by unfold a; fun_prop
  let x : ℝ → ℝ := fun θ => 1 / 4 + a θ / 2
  let y : ℝ → ℝ := fun θ => y₀ + r * Real.sin θ
  let Q1 : ℝ → ℝ := fun θ => ((a θ - 1 / 2) / 2) * (Real.log y₀ - Real.log Real.pi)
  let Q2 : ℝ → ℝ := fun θ => (x θ - 1 / 2) * Real.log (y θ / y₀)
  let Q3 : ℝ → ℝ := fun θ => -(Real.pi / 2) * (r * Real.sin θ)
  let Q4 : ℝ → ℝ := fun θ => (1 / 2 + r * |Real.cos θ|) ^ 3 / (6 * y_lo ^ 2)
  let Q5 : ℝ → ℝ := fun θ => (a θ + 1) / (4 * y_lo) + (1 / 2) * Real.exp (-Real.pi * t₀)
  have hpt : ∀ θ ∈ Icc (-Real.pi) Real.pi, P θ ≤ Q1 θ + Q2 θ + Q3 θ + Q4 θ + Q5 θ := by
    intro θ _
    have hy_ge : y_lo ≤ y θ := by
      dsimp only [y, y_lo, y₀, r]; nlinarith [Real.neg_one_le_sin θ]
    have hy_pos : 0 < y θ := by linarith
    have hx_ge : 1 / 4 ≤ x θ := by dsimp only [x, a]; linarith [abs_nonneg (1 / 2 + R * Real.cos θ)]
    have hw_eq : circleReflC1 t₀ R θ / 2 = ⟨x θ, y θ⟩ := by
      apply Complex.ext
      · simp only [circleReflC1, Complex.div_ofNat_re, x, a]; ring
      · simp only [circleReflC1, Complex.div_ofNat_im, y, y₀, r]; ring
    have hc_eq : (⟨1, t₀⟩ : ℂ) / 2 = ⟨1 / 2, y₀⟩ := by
      apply Complex.ext
      · simp [Complex.div_ofNat_re]
      · simp [Complex.div_ofNat_im, y₀]
    have hgam := log_norm_Gamma_pointwise_ub_c1 hx_ge hy_pos hy0_pos
    rw [← hw_eq, ← hc_eq] at hgam
    have hlog_split : (x θ - 1 / 2) * Real.log (y θ) =
        (x θ - 1 / 2) * Real.log y₀ + (x θ - 1 / 2) * Real.log (y θ / y₀) := by
      rw [Real.log_div hy_pos.ne' hy0_pos.ne']; ring
    have hre_sub : -((circleReflC1 t₀ R θ).re - 1) / 2 * Real.log Real.pi +
        (x θ - 1 / 2) * Real.log y₀ = Q1 θ := by
      simp only [circleReflC1, Q1, x, a]; ring
    have hy_sub_eq : y θ - y₀ = r * Real.sin θ := by dsimp only [y]; ring
    have hx_ub : x θ ≤ 1 / 2 + r * |Real.cos θ| := by
      dsimp only [x, a, r]
      have htri : |1 / 2 + R * Real.cos θ| ≤ 1 / 2 + R * |Real.cos θ| := by
        calc |1 / 2 + R * Real.cos θ| ≤ |1 / 2| + |R * Real.cos θ| := abs_add_le _ _
          _ = 1 / 2 + R * |Real.cos θ| := by rw [abs_of_nonneg (by norm_num), abs_mul, abs_of_pos hR_pos]
      linarith
    have hx3_le : (x θ) ^ 3 / (6 * (y θ) ^ 2) ≤ Q4 θ := by
      dsimp only [Q4]
      have hnum : (x θ) ^ 3 ≤ (1 / 2 + r * |Real.cos θ|) ^ 3 :=
        pow_le_pow_left₀ (by linarith) hx_ub 3
      have hden : 6 * y_lo ^ 2 ≤ 6 * (y θ) ^ 2 := by nlinarith
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hlin_le : (if 1 / 2 ≤ x θ then (x θ - 1 / 2) / (2 * y θ) else (1 / 2 - x θ) / y θ) ≤
        (a θ + 1) / (4 * y_lo) := by
      have ha_eq : (a θ + 1) / (4 * y_lo) = (x θ + 1 / 4) / (2 * y_lo) := by
        dsimp only [x]; field_simp [hy_lo_pos.ne']; ring
      rw [ha_eq]
      split_ifs with hge
      · exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
      · have h1 : (1 / 2 - x θ) / y θ ≤ (1 / 4) / y_lo :=
          div_le_div₀ (by norm_num) (by linarith) hy_lo_pos hy_ge
        have h2 : (1 / 4) / y_lo ≤ (x θ + 1 / 4) / (2 * y_lo) := by
          have : (1 / 4) / y_lo = (1 / 2) / (2 * y_lo) := by field_simp [hy_lo_pos.ne']; ring
          rw [this]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
    have hexp_eq : -2 * Real.pi * y₀ = -Real.pi * t₀ := by dsimp only [y₀]; ring
    dsimp only [P, Q2, Q3, Q5]
    rw [hlog_split, hy_sub_eq, hexp_eq] at hgam
    linarith
  have hQ1_c : Continuous Q1 := by unfold Q1 a; fun_prop
  have hQ2_c : Continuous Q2 := by
    refine Continuous.mul (by unfold x a; fun_prop) ?_
    refine Continuous.log (by unfold y; fun_prop) (fun θ => ?_)
    have hy_pos : 0 < y θ := by dsimp only [y, y₀, r]; nlinarith [Real.neg_one_le_sin θ]
    exact (div_pos hy_pos hy0_pos).ne'
  have hQ3_c : Continuous Q3 := by unfold Q3; fun_prop
  have hQ4_c : Continuous Q4 := by unfold Q4; fun_prop
  have hQ5_c : Continuous Q5 := by unfold Q5 a; fun_prop
  have h12_i : IntervalIntegrable (fun θ => Q1 θ + Q2 θ) volume (-Real.pi) Real.pi :=
    (hQ1_c.add hQ2_c).intervalIntegrable _ _
  have h123_i : IntervalIntegrable (fun θ => Q1 θ + Q2 θ + Q3 θ) volume (-Real.pi) Real.pi :=
    ((hQ1_c.add hQ2_c).add hQ3_c).intervalIntegrable _ _
  have h1234_i : IntervalIntegrable (fun θ => Q1 θ + Q2 θ + Q3 θ + Q4 θ) volume (-Real.pi) Real.pi :=
    (((hQ1_c.add hQ2_c).add hQ3_c).add hQ4_c).intervalIntegrable _ _
  have h12345_i : IntervalIntegrable (fun θ => Q1 θ + Q2 θ + Q3 θ + Q4 θ + Q5 θ) volume (-Real.pi) Real.pi :=
    ((((hQ1_c.add hQ2_c).add hQ3_c).add hQ4_c).add hQ5_c).intervalIntegrable _ _
  have hint_le : ∫ θ in (-Real.pi)..(Real.pi), P θ ≤
      ∫ θ in (-Real.pi)..(Real.pi), (Q1 θ + Q2 θ + Q3 θ + Q4 θ + Q5 θ) :=
    intervalIntegral.integral_mono_on (by linarith) (hP_cont.intervalIntegrable _ _) h12345_i hpt
  have hsplit_Q : ∫ θ in (-Real.pi)..(Real.pi), (Q1 θ + Q2 θ + Q3 θ + Q4 θ + Q5 θ) =
      (∫ θ in (-Real.pi)..(Real.pi), Q1 θ) + (∫ θ in (-Real.pi)..(Real.pi), Q2 θ) +
      (∫ θ in (-Real.pi)..(Real.pi), Q3 θ) + (∫ θ in (-Real.pi)..(Real.pi), Q4 θ) +
      (∫ θ in (-Real.pi)..(Real.pi), Q5 θ) := by
    rw [intervalIntegral.integral_add h1234_i (hQ5_c.intervalIntegrable _ _),
      intervalIntegral.integral_add h123_i (hQ4_c.intervalIntegrable _ _),
      intervalIntegral.integral_add h12_i (hQ3_c.intervalIntegrable _ _),
      intervalIntegral.integral_add (hQ1_c.intervalIntegrable _ _) (hQ2_c.intervalIntegrable _ _)]
  have hIabs : (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), a θ ≤ IubC1 R :=
    integral_abs_half_add_R_cos_le hR_ge
  have hB1 : (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), Q1 θ ≤
      ((IubC1 R - 1 / 2) / 2) * (Real.log y₀ - Real.log Real.pi) := by
    have hrewrite : ∫ θ in (-Real.pi)..(Real.pi), Q1 θ =
        ((Real.log y₀ - Real.log Real.pi) / 2) *
          ((∫ θ in (-Real.pi)..(Real.pi), a θ) - Real.pi) := by
      have hf : ∀ θ, Q1 θ = ((Real.log y₀ - Real.log Real.pi) / 2) * (a θ - 1 / 2) := fun θ => by
        dsimp only [Q1]; ring
      simp_rw [hf]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (ha_cont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hrewrite]
    have halg : (2 * Real.pi)⁻¹ * (((Real.log y₀ - Real.log Real.pi) / 2) *
        ((∫ θ in (-Real.pi)..(Real.pi), a θ) - Real.pi)) =
        (((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), a θ) - 1 / 2) / 2 *
          (Real.log y₀ - Real.log Real.pi) := by
      field_simp [hpi.ne']
    rw [halg]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_right hIabs (1 / 2)) (by norm_num : (0 : ℝ) ≤ 2))
      hlog_pos.le
  have hB2 : (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), Q2 θ ≤
      (1 / 4) * (Real.log y₀ - (1 / 2) * Real.log (y₀ ^ 2 - r ^ 2)) :=
    integral_x_sub_half_log_y_c1_ub hR_ge hRt
  have hB3 : (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), Q3 θ = 0 := by
    have hf : ∀ θ, Q3 θ = (-(Real.pi / 2) * r) * Real.sin θ := fun θ => by dsimp only [Q3]; ring
    simp_rw [hf]
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_neg, sub_self, mul_zero, mul_zero]
  have hB4 : (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), Q4 θ =
      ((1 / 8) + (3 / 4) * r * (2 / Real.pi) + (3 / 2) * r ^ 2 * (1 / 2) +
        r ^ 3 * (4 / (3 * Real.pi))) / (6 * y_lo ^ 2) := by
    let f0 : ℝ → ℝ := fun _ => (1 / 8 : ℝ)
    let f1 : ℝ → ℝ := fun θ => (3 / 4) * r * |Real.cos θ|
    let f2 : ℝ → ℝ := fun θ => (3 / 2) * r ^ 2 * (Real.cos θ) ^ 2
    let f3 : ℝ → ℝ := fun θ => r ^ 3 * |Real.cos θ| ^ 3
    have hexp : ∀ θ, Q4 θ = (f0 θ + f1 θ + f2 θ + f3 θ) / (6 * y_lo ^ 2) := fun θ => by
      dsimp only [Q4, f0, f1, f2, f3]
      have hsq : |Real.cos θ| ^ 2 = (Real.cos θ) ^ 2 := sq_abs (Real.cos θ)
      have hcube : (1 / 2 + r * |Real.cos θ|) ^ 3 =
          1 / 8 + 3 / 4 * r * |Real.cos θ| + 3 / 2 * r ^ 2 * |Real.cos θ| ^ 2 +
            r ^ 3 * |Real.cos θ| ^ 3 := by ring
      rw [hcube, hsq]
    simp_rw [hexp]
    rw [intervalIntegral.integral_div]
    have hf1_c : Continuous f1 := by unfold f1; fun_prop
    have hf2_c : Continuous f2 := by unfold f2; fun_prop
    have hf3_c : Continuous f3 := by unfold f3; fun_prop
    have hi01 : IntervalIntegrable (fun θ => f0 θ + f1 θ) volume (-Real.pi) Real.pi :=
      (continuous_const.add hf1_c).intervalIntegrable _ _
    have hi012 : IntervalIntegrable (fun θ => f0 θ + f1 θ + f2 θ) volume (-Real.pi) Real.pi :=
      ((continuous_const.add hf1_c).add hf2_c).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi012 (hf3_c.intervalIntegrable _ _),
      intervalIntegral.integral_add hi01 (hf2_c.intervalIntegrable _ _),
      intervalIntegral.integral_add intervalIntegrable_const (hf1_c.intervalIntegrable _ _)]
    have hI0 : ∫ θ in (-Real.pi)..(Real.pi), f0 θ = Real.pi / 4 := by
      dsimp only [f0]; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hI1 : ∫ θ in (-Real.pi)..(Real.pi), f1 θ = 3 * r := by
      dsimp only [f1]; rw [intervalIntegral.integral_const_mul, integral_abs_cos_pi]; ring
    have hI2 : ∫ θ in (-Real.pi)..(Real.pi), f2 θ = (3 / 2) * r ^ 2 * Real.pi := by
      dsimp only [f2]; rw [intervalIntegral.integral_const_mul, integral_cos_sq_pi]
    have hI3 : ∫ θ in (-Real.pi)..(Real.pi), f3 θ = r ^ 3 * (8 / 3) := by
      dsimp only [f3]; rw [intervalIntegral.integral_const_mul, integral_abs_cos_cube_pi]
    rw [hI0, hI1, hI2, hI3]
    field_simp [hpi.ne', hy_lo_pos.ne']
    ring
  have hB5 : (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), Q5 θ ≤
      (IubC1 R + 1) / (4 * y_lo) + (1 / 2) * Real.exp (-Real.pi * t₀) := by
    have ha_c : Continuous (fun θ => (a θ + 1) / (4 * y_lo)) := by unfold a; fun_prop
    have h5s : ∫ θ in (-Real.pi)..(Real.pi), Q5 θ =
        ((∫ θ in (-Real.pi)..(Real.pi), a θ) + 2 * Real.pi) / (4 * y_lo) +
        (2 * Real.pi) * ((1 / 2) * Real.exp (-Real.pi * t₀)) := by
      dsimp only [Q5]
      rw [intervalIntegral.integral_add (ha_c.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_div,
        intervalIntegral.integral_add (ha_cont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
      ring
    rw [h5s]
    have halg : (2 * Real.pi)⁻¹ * (((∫ θ in (-Real.pi)..(Real.pi), a θ) + 2 * Real.pi) / (4 * y_lo) +
        (2 * Real.pi) * ((1 / 2) * Real.exp (-Real.pi * t₀))) =
        (((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), a θ) + 1) / (4 * y_lo) +
        (1 / 2) * Real.exp (-Real.pi * t₀) := by
      field_simp [hpi.ne', hy_lo_pos.ne']
    rw [halg]
    have hdiv : (((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), a θ) + 1) / (4 * y_lo) ≤
        (IubC1 R + 1) / (4 * y_lo) :=
      div_le_div_of_nonneg_right (by linarith only [hIabs]) (by positivity)
    linarith only [hdiv]
  have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
  rw [hsplit_Q, mul_add, mul_add, mul_add, mul_add] at hmul
  linarith

private lemma finite_zeros_on_circle_c1 {t₀ R : ℝ} (hR_pos : 0 < R) (hRt : R < t₀)
    (hc_ne : completedRiemannZeta ⟨1, t₀⟩ ≠ 0) :
    {θ ∈ Icc (-Real.pi) Real.pi |
      riemannZeta (circleReflC1 t₀ R θ) = 0}.Finite := by
  let c : ℂ := ⟨1, t₀⟩
  have hana : AnalyticOnNhd ℂ completedRiemannZeta (closedBall c |R|) :=
    analyticOnNhd_completedRiemannZeta hR_pos.le (by simpa [c] using hRt)
  have hc_mem : c ∈ closedBall c |R| := by simp
  have hord_c : analyticOrderAt completedRiemannZeta c = 0 :=
    (hana c hc_mem).analyticOrderAt_eq_zero.mpr hc_ne
  let Z := (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|)).support
  have hZ_fin : Z.Finite :=
    (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|)).finiteSupport
      (isCompact_closedBall c |R|)
  have hinj_pos : Set.InjOn (circleMap c R) (Icc 0 Real.pi) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hre := congrArg Complex.re heq
    simp only [circleMap, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re] at hre
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by nlinarith
    exact Real.strictAntiOn_cos.injOn hθ₁ hθ₂ hcos
  have hinj_neg : Set.InjOn (circleMap c R) (Icc (-Real.pi) 0) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hre := congrArg Complex.re heq
    simp only [circleMap, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re] at hre
    have hcos : Real.cos (-θ₁) = Real.cos (-θ₂) := by
      rw [Real.cos_neg, Real.cos_neg]; nlinarith
    have hneg_eq := Real.strictAntiOn_cos.injOn
      ⟨by linarith [hθ₁.2], by linarith [hθ₁.1]⟩
      ⟨by linarith [hθ₂.2], by linarith [hθ₂.1]⟩ hcos
    linarith
  have hfin_pos : (Icc 0 Real.pi ∩ (circleMap c R) ⁻¹' Z).Finite :=
    Set.Finite.of_finite_image (hZ_fin.subset (Set.image_subset_iff.mpr Set.inter_subset_right))
      (hinj_pos.mono Set.inter_subset_left)
  have hfin_neg : (Icc (-Real.pi) 0 ∩ (circleMap c R) ⁻¹' Z).Finite :=
    Set.Finite.of_finite_image (hZ_fin.subset (Set.image_subset_iff.mpr Set.inter_subset_right))
      (hinj_neg.mono Set.inter_subset_left)
  refine (hfin_neg.union hfin_pos).subset ?_
  intro θ ⟨hθ_mem, hθ_zero⟩
  have hmem_Z : circleMap c R θ ∈ Z := by
    have hmem_ball : circleMap c R θ ∈ closedBall c |R| := by
      rw [mem_closedBall, dist_eq_norm, abs_of_pos hR_pos]
      simp [circleMap, Complex.norm_exp_ofReal_mul_I, abs_of_pos hR_pos]
    have him_pos : 0 < (circleReflC1 t₀ R θ).im := by
      simp only [circleReflC1]; nlinarith [Real.neg_one_le_sin θ]
    have hne0 : circleReflC1 t₀ R θ ≠ 0 := fun h => by rw [h] at him_pos; simp at him_pos
    have hcomp_refl : completedRiemannZeta (circleReflC1 t₀ R θ) = 0 := by
      rw [riemannZeta_def_of_ne_zero hne0] at hθ_zero
      exact (div_eq_zero_iff.mp hθ_zero).resolve_right (gammaR_ne_zero_of_im_ne_zero him_pos.ne')
    have hcomp0 : completedRiemannZeta (circleMap c R θ) = 0 := by
      have hnorm := norm_completedRiemannZeta_circleReflC1 hR_pos hRt (θ := θ)
      rw [hcomp_refl, norm_zero] at hnorm
      exact norm_eq_zero.mp hnorm
    have hnetop : analyticOrderAt completedRiemannZeta (circleMap c R θ) ≠ ⊤ :=
      hana.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c |R|).isPreconnected
        hc_mem hmem_ball (by rw [hord_c]; exact WithTop.coe_ne_top)
    have hpos_ord : analyticOrderAt completedRiemannZeta (circleMap c R θ) ≠ 0 := fun h0 =>
      ((hana _ hmem_ball).analyticOrderAt_eq_zero.mp h0) hcomp0
    change (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|)) (circleMap c R θ) ≠ 0
    rw [MeromorphicOn.divisor_apply hana.meromorphicOn hmem_ball,
      (hana _ hmem_ball).meromorphicOrderAt_eq]
    cases hh : analyticOrderAt completedRiemannZeta (circleMap c R θ) with
    | top => exact absurd hh hnetop
    | coe n =>
      rw [hh] at hpos_ord
      have hn0 : n ≠ 0 := fun h0 => hpos_ord (by rw [h0]; rfl)
      simp [hn0]
  by_cases hle0 : θ ≤ 0
  · exact Or.inl ⟨⟨hθ_mem.1, hle0⟩, hmem_Z⟩
  · exact Or.inr ⟨⟨(not_le.mp hle0).le, hθ_mem.2⟩, hmem_Z⟩

private lemma jensen_circle_gL_int_c1 {t₀ R : ℝ} (hR_pos : 0 < R) (hRt' : R < t₀)
    (a b : ℝ) (ha : -Real.pi ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    IntervalIntegrable (fun θ => Real.log ‖completedRiemannZeta (circleMap ⟨1, t₀⟩ R θ)‖) volume a b := by
  let c : ℂ := ⟨1, t₀⟩
  let gL : ℝ → ℝ := fun θ => Real.log ‖completedRiemannZeta (circleMap c R θ)‖
  have hpi : 0 < Real.pi := Real.pi_pos
  have hana : AnalyticOnNhd ℂ completedRiemannZeta (closedBall c |R|) :=
    analyticOnNhd_completedRiemannZeta hR_pos.le (by simpa [c] using hRt')
  have hint0 : IntervalIntegrable gL volume 0 (2 * Real.pi) :=
    (hana.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hper : Function.Periodic gL (2 * Real.pi) := fun x => by
    dsimp only [gL]; rw [periodic_circleMap c R x]
  have hint_neg : IntervalIntegrable gL volume (-Real.pi) 0 := by
    have hsub : IntervalIntegrable gL volume Real.pi (2 * Real.pi) :=
      hint0.mono_set (uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hpi.le, by linarith⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, le_rfl⟩)))
    have hcomp := hsub.comp_add_right (2 * Real.pi)
    have heq : (fun θ => gL (θ + 2 * Real.pi)) = gL := funext hper
    rw [heq] at hcomp
    convert hcomp using 1 <;> ring
  have hint_pos : IntervalIntegrable gL volume 0 Real.pi :=
    hint0.mono_set (uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨hpi.le, by linarith⟩)))
  have hint_full : IntervalIntegrable gL volume (-Real.pi) Real.pi :=
    hint_neg.trans hint_pos
  exact hint_full.mono_set (uIcc_subset_uIcc
    (Set.mem_uIcc.mpr (Or.inl ⟨ha, by linarith⟩))
    (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hb⟩)))

private lemma integral_split13 (f : ℝ → ℝ)
    (hf : ∀ a b : ℝ, -Real.pi ≤ a → a ≤ b → b ≤ Real.pi →
      IntervalIntegrable f volume a b) :
    ∫ θ in (-Real.pi)..(Real.pi), f θ =
      (∫ θ in (-Real.pi)..(-3 * Real.pi / 4), f θ) +
      (∫ θ in (-3 * Real.pi / 4)..(-5 * Real.pi / 8), f θ) +
      (∫ θ in (-5 * Real.pi / 8)..(-9 * Real.pi / 16), f θ) +
      (∫ θ in (-9 * Real.pi / 16)..(-Real.pi / 2), f θ) +
      (∫ θ in (-Real.pi / 2)..(-3 * Real.pi / 8), f θ) +
      (∫ θ in (-3 * Real.pi / 8)..(-Real.pi / 4), f θ) +
      (∫ θ in (-Real.pi / 4)..(Real.pi / 4), f θ) +
      (∫ θ in (Real.pi / 4)..(3 * Real.pi / 8), f θ) +
      (∫ θ in (3 * Real.pi / 8)..(Real.pi / 2), f θ) +
      (∫ θ in (Real.pi / 2)..(9 * Real.pi / 16), f θ) +
      (∫ θ in (9 * Real.pi / 16)..(5 * Real.pi / 8), f θ) +
      (∫ θ in (5 * Real.pi / 8)..(3 * Real.pi / 4), f θ) +
      (∫ θ in (3 * Real.pi / 4)..(Real.pi), f θ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have a1 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi) (-3 * Real.pi / 4) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (-3 * Real.pi / 4) (-5 * Real.pi / 8) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a2 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi) (-5 * Real.pi / 8) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (-5 * Real.pi / 8) (-9 * Real.pi / 16) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a3 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi) (-9 * Real.pi / 16) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (-9 * Real.pi / 16) (-Real.pi / 2) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a4 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi) (-Real.pi / 2) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (-Real.pi / 2) (-3 * Real.pi / 8) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a5 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi) (-3 * Real.pi / 8) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (-3 * Real.pi / 8) (-Real.pi / 4) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a6 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi) (-Real.pi / 4) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (-Real.pi / 4) (Real.pi / 4) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a7 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi) (Real.pi / 4) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (Real.pi / 4) (3 * Real.pi / 8) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a8 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi) (3 * Real.pi / 8) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (3 * Real.pi / 8) (Real.pi / 2) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a9 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi) (Real.pi / 2) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (Real.pi / 2) (9 * Real.pi / 16) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a10 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi) (9 * Real.pi / 16) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (9 * Real.pi / 16) (5 * Real.pi / 8) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a11 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi) (5 * Real.pi / 8) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (5 * Real.pi / 8) (3 * Real.pi / 4) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a12 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi) (3 * Real.pi / 4) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (3 * Real.pi / 4) Real.pi (by linarith only [hpi]) (by linarith only [hpi]) le_rfl)
  rw [← a12, ← a11, ← a10, ← a9, ← a8, ← a7, ← a6, ← a5, ← a4, ← a3, ← a2, ← a1]

private lemma sum13_le {Fsum Psum C : ℝ}
    {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 : ℝ}
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : ℝ}
    {c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : ℝ}
    (hF : Fsum = f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 + f9 + f10 + f11 + f12 + f13)
    (hP : Psum = p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 + p11 + p12 + p13)
    (hC : c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 = C)
    (h1 : f1 ≤ p1 + c1) (h2 : f2 ≤ p2 + c2) (h3 : f3 ≤ p3 + c3) (h4 : f4 ≤ p4 + c4)
    (h5 : f5 ≤ p5 + c5) (h6 : f6 ≤ p6 + c6) (h7 : f7 ≤ p7 + c7) (h8 : f8 ≤ p8 + c8)
    (h9 : f9 ≤ p9 + c9) (h10 : f10 ≤ p10 + c10) (h11 : f11 ≤ p11 + c11)
    (h12 : f12 ≤ p12 + c12) (h13 : f13 ≤ p13 + c13) :
    Fsum ≤ Psum + C := by
  linarith


private lemma cos_three_pi_div_eight_gt : (1 / 3 : ℝ) < Real.cos (3 * Real.pi / 8) := by
  linarith [cos_three_pi_div_eight_ge]

private lemma circleMap_reflect {t₀ R θ : ℝ} :
    circleMap (⟨1 / 2, t₀⟩ : ℂ) R (Real.pi - θ) =
      1 - starRingEnd ℂ (circleMap (⟨1 / 2, t₀⟩ : ℂ) R θ) := by
  apply Complex.ext
  · simp only [circleMap, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Complex.sub_re, Complex.one_re,
      Complex.conj_re, Real.cos_pi_sub]
    ring
  · simp only [circleMap, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, Complex.sub_im, Complex.one_im,
      Complex.conj_im, Real.sin_pi_sub]
    ring

private lemma norm_completedRiemannZeta_circleMap_reflect {t₀ R θ : ℝ}
    (hR : 0 < R) (hRt : R < t₀) :
    ‖completedRiemannZeta (circleMap (⟨1 / 2, t₀⟩ : ℂ) R (Real.pi - θ))‖ =
      ‖completedRiemannZeta (circleMap (⟨1 / 2, t₀⟩ : ℂ) R θ)‖ := by
  rw [circleMap_reflect, completedRiemannZeta_one_sub]
  have him : 0 < (circleMap (⟨1 / 2, t₀⟩ : ℂ) R θ).im := by
    simp only [circleMap, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.neg_one_le_sin θ]
  rw [completedRiemannZeta_conj_of_im_ne_zero him.ne', Complex.norm_conj]

private lemma circleAverage_completedRiemannZeta_eq_half {t₀ R : ℝ}
    (hR : 0 < R) (hRt : R < t₀) :
    Real.circleAverage (fun z ↦ Real.log ‖completedRiemannZeta z‖) ⟨1 / 2, t₀⟩ R =
      Real.pi⁻¹ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        Real.log ‖completedRiemannZeta (circleMap ⟨1 / 2, t₀⟩ R θ)‖ := by
  let c : ℂ := ⟨1 / 2, t₀⟩
  let g : ℝ → ℝ := fun θ => Real.log ‖completedRiemannZeta (circleMap c R θ)‖
  have hana : AnalyticOnNhd ℂ completedRiemannZeta (closedBall c |R|) :=
    analyticOnNhd_completedRiemannZeta hR.le (by simpa [c] using hRt)
  have hint0 : IntervalIntegrable g volume 0 (2 * Real.pi) :=
    (hana.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hper : Function.Periodic g (2 * Real.pi) := fun x => by
    dsimp only [g]; rw [periodic_circleMap c R x]
  have hint_neg : IntervalIntegrable g volume (-Real.pi / 2) 0 := by
    have hsub : IntervalIntegrable g volume (3 * Real.pi / 2) (2 * Real.pi) :=
      hint0.mono_set (uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], le_rfl⟩)))
    have hcomp := hsub.comp_add_right (2 * Real.pi)
    have heq : (fun θ => g (θ + 2 * Real.pi)) = g := funext hper
    rw [heq] at hcomp
    convert hcomp using 1 <;> ring
  have hint_pos : IntervalIntegrable g volume 0 (3 * Real.pi / 2) :=
    hint0.mono_set (uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, by linarith [Real.pi_pos]⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)))
  have hint_shift : IntervalIntegrable g volume (-Real.pi / 2) (3 * Real.pi / 2) :=
    hint_neg.trans hint_pos
  have hint_left : IntervalIntegrable g volume (-Real.pi / 2) (Real.pi / 2) :=
    hint_shift.mono_set (uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, by linarith [Real.pi_pos]⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)))
  have hint_right : IntervalIntegrable g volume (Real.pi / 2) (3 * Real.pi / 2) :=
    hint_shift.mono_set (uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], le_rfl⟩)))
  have hshift_eq : Real.circleAverage (fun z ↦ Real.log ‖completedRiemannZeta z‖) c R =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi / 2)..(3 * Real.pi / 2), g θ := by
    rw [Real.circleAverage_eq_integral_add (-Real.pi / 2), smul_eq_mul]
    congr 1
    change ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + (-Real.pi / 2)) = _
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> ring
  have hright_eq : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), g θ =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2), g θ := by
    have hsub : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), g (Real.pi - θ) =
        ∫ u in (-Real.pi / 2)..(Real.pi / 2), g u := by
      rw [intervalIntegral.integral_comp_sub_left]
      congr 1 <;> ring
    rw [← hsub]
    apply intervalIntegral.integral_congr
    intro θ _
    dsimp only [g, c]
    rw [norm_completedRiemannZeta_circleMap_reflect hR hRt]
  rw [hshift_eq, ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right, hright_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

private lemma log_norm_Gamma_pointwise_ub {x y y₀ : ℝ} (hx : 1 / 4 ≤ x) (hy : 0 < y) (hy₀ : 0 < y₀) :
    Real.log ‖Complex.Gamma ⟨x, y⟩‖ - Real.log ‖Complex.Gamma ⟨1 / 4, y₀⟩‖ ≤
      (x - 1 / 2) * Real.log y + (1 / 4) * Real.log y₀ - (Real.pi / 2) * (y - y₀) +
      x ^ 3 / (6 * y ^ 2) + (1 / 8) / (6 * y₀ ^ 2) + (1 / 4) / (2 * y₀) +
      (1 / 2) * Real.exp (-2 * Real.pi * y₀) +
      (if 1 / 2 ≤ x then (x - 1 / 2) / (2 * y) else (1 / 2 - x) / y) := by
  have hB := log_norm_Gamma_half_sub_le hy hy₀
  have hC_raw := (log_norm_Gamma_sub_bounds (a := 1 / 4) (b := 1 / 2) (y := y₀)
    (by norm_num) (by norm_num) hy₀).2
  have hC_int : ∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), Real.log (u ^ 2 + y₀ ^ 2) ≤
      (1 / 2) * Real.log y₀ + (1 / 4) / (6 * y₀ ^ 2) := by
    have hcont : IntervalIntegrable (fun u : ℝ => Real.log (u ^ 2 + y₀ ^ 2)) volume (1 / 4) (1 / 2) :=
      (ContinuousOn.log (by fun_prop) (fun u _ => by positivity)).intervalIntegrable
    have hub_int : IntervalIntegrable (fun u : ℝ => 2 * Real.log y₀ + u ^ 2 / y₀ ^ 2) volume (1 / 4) (1 / 2) :=
      (ContinuousOn.add continuousOn_const (ContinuousOn.div (by fun_prop) continuousOn_const
        (fun _ _ => by positivity))).intervalIntegrable
    have hle : ∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), Real.log (u ^ 2 + y₀ ^ 2) ≤
        ∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), (2 * Real.log y₀ + u ^ 2 / y₀ ^ 2) := by
      apply intervalIntegral.integral_mono_on (by norm_num) hcont hub_int
      intro u _
      have h1 : Real.log (u ^ 2 + y₀ ^ 2) = 2 * Real.log y₀ + Real.log (1 + u ^ 2 / y₀ ^ 2) := by
        have hfact : u ^ 2 + y₀ ^ 2 = y₀ ^ 2 * (1 + u ^ 2 / y₀ ^ 2) := by field_simp [hy₀.ne']; ring
        rw [hfact, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
      have h2 : Real.log (1 + u ^ 2 / y₀ ^ 2) ≤ u ^ 2 / y₀ ^ 2 := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u ^ 2 / y₀ ^ 2)
        linarith
      linarith
    have heval : ∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), (2 * Real.log y₀ + u ^ 2 / y₀ ^ 2) =
        (1 / 2) * Real.log y₀ + ((1 / 2 : ℝ) ^ 3 - (1 / 4 : ℝ) ^ 3) / (3 * y₀ ^ 2) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (((continuous_pow 2).div_const _).intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div, integral_pow]
      ring
    have hnum : ((1 / 2 : ℝ) ^ 3 - (1 / 4 : ℝ) ^ 3) / (3 * y₀ ^ 2) ≤ (1 / 4) / (6 * y₀ ^ 2) := by
      have : (1 / 4 : ℝ) / (6 * y₀ ^ 2) - ((1 / 2 : ℝ) ^ 3 - (1 / 4 : ℝ) ^ 3) / (3 * y₀ ^ 2) =
          (1 / 192 : ℝ) / y₀ ^ 2 := by field_simp [hy₀.ne']; ring
      have hpos : (0 : ℝ) ≤ (1 / 192 : ℝ) / y₀ ^ 2 := by positivity
      linarith
    linarith
  have hC : Real.log ‖Complex.Gamma ⟨1 / 2, y₀⟩‖ - Real.log ‖Complex.Gamma ⟨1 / 4, y₀⟩‖ ≤
      (1 / 4) * Real.log y₀ + (1 / 8) / (6 * y₀ ^ 2) + (1 / 4) / (2 * y₀) := by
    have hsub : (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by norm_num
    have hhalf : (1 / 2 : ℝ) * ((1 / 4) / (6 * y₀ ^ 2)) = (1 / 8) / (6 * y₀ ^ 2) := by ring
    rw [hsub] at hC_raw
    linarith
  have hA : Real.log ‖Complex.Gamma ⟨x, y⟩‖ - Real.log ‖Complex.Gamma ⟨1 / 2, y⟩‖ ≤
      (x - 1 / 2) * Real.log y + x ^ 3 / (6 * y ^ 2) +
      (if 1 / 2 ≤ x then (x - 1 / 2) / (2 * y) else (1 / 2 - x) / y) := by
    split_ifs with hge
    · have hA_raw := (log_norm_Gamma_sub_bounds (a := 1 / 2) (b := x) (y := y)
        (by norm_num) hge hy).2
      have hcont : IntervalIntegrable (fun u : ℝ => Real.log (u ^ 2 + y ^ 2)) volume (1 / 2) x :=
        (ContinuousOn.log (by fun_prop) (fun u _ => by positivity)).intervalIntegrable
      have hub_int : IntervalIntegrable (fun u : ℝ => 2 * Real.log y + u ^ 2 / y ^ 2) volume (1 / 2) x :=
        (ContinuousOn.add continuousOn_const (ContinuousOn.div (by fun_prop) continuousOn_const
          (fun _ _ => by positivity))).intervalIntegrable
      have hle : ∫ u in (1 / 2 : ℝ)..x, Real.log (u ^ 2 + y ^ 2) ≤
          ∫ u in (1 / 2 : ℝ)..x, (2 * Real.log y + u ^ 2 / y ^ 2) := by
        apply intervalIntegral.integral_mono_on hge hcont hub_int
        intro u _
        have h1 : Real.log (u ^ 2 + y ^ 2) = 2 * Real.log y + Real.log (1 + u ^ 2 / y ^ 2) := by
          have hfact : u ^ 2 + y ^ 2 = y ^ 2 * (1 + u ^ 2 / y ^ 2) := by field_simp [hy.ne']; ring
          rw [hfact, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
        have h2 : Real.log (1 + u ^ 2 / y ^ 2) ≤ u ^ 2 / y ^ 2 := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u ^ 2 / y ^ 2)
          linarith
        linarith
      have heval : ∫ u in (1 / 2 : ℝ)..x, (2 * Real.log y + u ^ 2 / y ^ 2) =
          2 * (x - 1 / 2) * Real.log y + (x ^ 3 - (1 / 2 : ℝ) ^ 3) / (3 * y ^ 2) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          (((continuous_pow 2).div_const _).intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div, integral_pow]
        ring
      have hnum : (1 / 2) * ((x ^ 3 - (1 / 2 : ℝ) ^ 3) / (3 * y ^ 2)) ≤ x ^ 3 / (6 * y ^ 2) := by
        have : x ^ 3 / (6 * y ^ 2) - (1 / 2) * ((x ^ 3 - (1 / 2 : ℝ) ^ 3) / (3 * y ^ 2)) =
            (1 / 48 : ℝ) / y ^ 2 := by field_simp [hy.ne']; ring
        have hpos : (0 : ℝ) ≤ (1 / 48 : ℝ) / y ^ 2 := by positivity
        linarith
      linarith
    · push Not at hge
      have hA_raw := (log_norm_Gamma_sub_bounds (a := x) (b := 1 / 2) (y := y)
        (by linarith) hge.le hy).1
      have hcont : IntervalIntegrable (fun u : ℝ => Real.log (u ^ 2 + y ^ 2)) volume x (1 / 2) :=
        (ContinuousOn.log (by fun_prop) (fun u _ => by positivity)).intervalIntegrable
      have hge_int : 2 * (1 / 2 - x) * Real.log y ≤ ∫ u in x..(1 / 2 : ℝ), Real.log (u ^ 2 + y ^ 2) := by
        have hconst : 2 * (1 / 2 - x) * Real.log y = ∫ _u in x..(1 / 2 : ℝ), (2 * Real.log y) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        apply intervalIntegral.integral_mono_on hge.le intervalIntegrable_const hcont
        intro u _
        have h1 : y ^ 2 ≤ u ^ 2 + y ^ 2 := by nlinarith
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_pow] at h2; push_cast at h2; linarith
      have hx3 : 0 ≤ x ^ 3 / (6 * y ^ 2) := by positivity
      linarith
  linarith

private lemma integral_sin_half_pi : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.sin θ = 0 := by
  rw [integral_sin, Real.cos_pi_div_two, show -Real.pi / 2 = -(Real.pi / 2) by ring,
    Real.cos_neg, Real.cos_pi_div_two]
  ring

private lemma integral_cos_sq_half_pi :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (Real.cos θ) ^ 2 = Real.pi / 2 := by
  have h1 : ∀ θ : ℝ, (Real.cos θ) ^ 2 = 1 / 2 + Real.cos (2 * θ) / 2 := fun θ => by
    rw [Real.cos_two_mul]; ring
  simp_rw [h1]
  have hint2 : IntervalIntegrable (fun θ : ℝ => Real.cos (2 * θ) / 2) volume (-Real.pi / 2) (Real.pi / 2) :=
    (by fun_prop : Continuous (fun θ : ℝ => Real.cos (2 * θ) / 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hint2,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div]
  have hc2 : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), Real.cos (2 * θ) = 0 := by
    have h := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := -Real.pi / 2)
      (b := Real.pi / 2) (by norm_num : (2 : ℝ) ≠ 0)
    rw [h, integral_cos]
    have h1 : 2 * (Real.pi / 2) = Real.pi := by ring
    have h2 : 2 * (-Real.pi / 2) = -Real.pi := by ring
    rw [h1, h2, Real.sin_pi, Real.sin_neg, Real.sin_pi]
    ring
  rw [hc2]
  ring

private lemma integral_x_sub_half_log_y_ub {y₀ r : ℝ} (hr_ge : 1 ≤ r) (hy_sub : 0 < y₀ - r) :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      ((1 / 4 + r * Real.cos θ) - 1 / 2) * Real.log (y₀ + r * Real.sin θ) ≤
      (2 * r - Real.pi / 4) * Real.log y₀ +
      (Real.pi / 4) * (1 / 4) * (Real.log y₀ - (1 / 2) * Real.log (y₀ ^ 2 - r ^ 2)) := by
  have hy₀_pos : 0 < y₀ := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let x : ℝ → ℝ := fun θ => 1 / 4 + r * Real.cos θ
  let y : ℝ → ℝ := fun θ => y₀ + r * Real.sin θ
  have hy_ge : ∀ θ : ℝ, y₀ - r ≤ y θ := fun θ => by
    dsimp only [y]; nlinarith [Real.neg_one_le_sin θ]
  have hx_ge : ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2), 1 / 4 ≤ x θ := fun θ hθ => by
    dsimp only [x]
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
    nlinarith
  have hx_ge_half : ∀ θ ∈ Icc (-3 * Real.pi / 8) (3 * Real.pi / 8), 1 / 2 ≤ x θ := fun θ hθ => by
    dsimp only [x]
    have hcos_ge : Real.cos (3 * Real.pi / 8) ≤ Real.cos θ := by
      have habs : |θ| ≤ 3 * Real.pi / 8 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith) habs
    nlinarith [cos_three_pi_div_eight_gt]
  let fLog : ℝ → ℝ := fun θ => (x θ - 1 / 2) * Real.log (y θ)
  have hfLog_cont : Continuous fLog :=
    Continuous.mul (by dsimp only [x]; fun_prop)
      (Continuous.log (by dsimp only [y]; fun_prop) (fun θ => by linarith [hy_ge θ]))
  have hfLog_pair : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), fLog θ =
      (1 / 2) * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (x θ - 1 / 2) * Real.log (y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2) := by
    have hneg : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), fLog (-θ) =
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2), fLog θ := by
      rw [intervalIntegral.integral_comp_neg]
      congr 1 <;> ring
    have hsum : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (fLog θ + fLog (-θ)) =
        ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
          (x θ - 1 / 2) * Real.log (y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2) := by
      apply intervalIntegral.integral_congr
      intro θ _
      dsimp only [fLog, x, y]
      rw [Real.cos_neg, Real.sin_neg]
      have hpos1 : 0 < y₀ + r * Real.sin θ := by linarith [hy_ge θ]
      have hpos2 : 0 < y₀ + r * (-Real.sin θ) := by
        have h := hy_ge (-θ)
        dsimp only [y] at h
        rw [Real.sin_neg] at h
        linarith
      rw [← mul_add, ← Real.log_mul hpos1.ne' hpos2.ne']
      congr 2; ring
    have hadd_eq : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (fLog θ + fLog (-θ)) =
        (∫ θ in (-Real.pi / 2)..(Real.pi / 2), fLog θ) +
        (∫ θ in (-Real.pi / 2)..(Real.pi / 2), fLog (-θ)) :=
      intervalIntegral.integral_add (hfLog_cont.intervalIntegrable _ _)
        ((hfLog_cont.comp continuous_neg).intervalIntegrable _ _)
    rw [hadd_eq, hneg] at hsum
    linarith
  change ∫ θ in (-Real.pi / 2)..(Real.pi / 2), fLog θ ≤ _
  rw [hfLog_pair]
  let H : ℝ → ℝ := fun θ => (x θ - 1 / 2) * Real.log (y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2)
  have hH_cont : Continuous H := by
    refine Continuous.mul (by dsimp only [x]; fun_prop) ?_
    refine Continuous.log (by fun_prop) fun θ => ?_
    have hs : (Real.sin θ) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_le_one θ]
    nlinarith
  have hH_mid : ∀ θ ∈ Icc (-3 * Real.pi / 8) (3 * Real.pi / 8),
      H θ ≤ (x θ - 1 / 2) * (2 * Real.log y₀) := fun θ hθ => by
    dsimp only [H]
    have hge : 0 ≤ x θ - 1 / 2 := by linarith [hx_ge_half θ hθ]
    have hle : Real.log (y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2) ≤ 2 * Real.log y₀ := by
      have h1 : y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2 ≤ y₀ ^ 2 := by nlinarith [sq_nonneg (Real.sin θ)]
      have hpos : 0 < y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2 := by
        have hs := Real.sin_sq_le_one θ; nlinarith
      have h2 := Real.log_le_log hpos h1
      rw [Real.log_pow] at h2; push_cast at h2; linarith
    exact mul_le_mul_of_nonneg_left hle hge
  let C_neg : ℝ := (1 / 4) * (2 * Real.log y₀ - Real.log (y₀ ^ 2 - r ^ 2))
  have hH_all : ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2),
      H θ ≤ (x θ - 1 / 2) * (2 * Real.log y₀) + C_neg := fun θ hθ => by
    dsimp only [H, C_neg]
    have hs := Real.sin_sq_le_one θ
    have hpos : 0 < y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2 := by nlinarith
    have hpos_r : 0 < y₀ ^ 2 - r ^ 2 := by nlinarith
    have hlog_ub : Real.log (y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2) ≤ 2 * Real.log y₀ := by
      have h2 := Real.log_le_log hpos (show y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2 ≤ y₀ ^ 2 by nlinarith)
      rw [Real.log_pow] at h2; push_cast at h2; linarith
    have hlog_lb : Real.log (y₀ ^ 2 - r ^ 2) ≤ Real.log (y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2) :=
      Real.log_le_log hpos_r (by nlinarith)
    by_cases hge : 1 / 2 ≤ x θ
    · have h1 := mul_le_mul_of_nonneg_left hlog_ub (by linarith only [hge] : 0 ≤ x θ - 1 / 2)
      have h2 : 0 ≤ 2 * Real.log y₀ - Real.log (y₀ ^ 2 - r ^ 2) := by linarith only [hlog_ub, hlog_lb]
      linarith only [h1, h2]
    · have hdiff : (x θ - 1 / 2) * Real.log (y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2) -
          (x θ - 1 / 2) * (2 * Real.log y₀) =
          (1 / 2 - x θ) * (2 * Real.log y₀ - Real.log (y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2)) := by ring
      have hx14 := hx_ge θ hθ
      have hprod : (1 / 2 - x θ) * (2 * Real.log y₀ - Real.log (y₀ ^ 2 - r ^ 2 * (Real.sin θ) ^ 2)) ≤
          (1 / 4) * (2 * Real.log y₀ - Real.log (y₀ ^ 2 - r ^ 2)) :=
        mul_le_mul (by linarith only [hx14]) (by linarith only [hlog_lb])
          (by linarith only [hlog_ub]) (by norm_num)
      linarith only [hdiff, hprod]
  have hH1 := intervalIntegral.integral_add_adjacent_intervals
    (hH_cont.intervalIntegrable (μ := volume) (-Real.pi / 2) (-3 * Real.pi / 8))
    (hH_cont.intervalIntegrable (μ := volume) (-3 * Real.pi / 8) (3 * Real.pi / 8))
  have hH2 := intervalIntegral.integral_add_adjacent_intervals
    (hH_cont.intervalIntegrable (μ := volume) (-Real.pi / 2) (3 * Real.pi / 8))
    (hH_cont.intervalIntegrable (μ := volume) (3 * Real.pi / 8) (Real.pi / 2))
  let B : ℝ → ℝ := fun θ => (x θ - 1 / 2) * (2 * Real.log y₀)
  have hB_cont : Continuous B := by dsimp only [B, x]; fun_prop
  have hB1 := intervalIntegral.integral_add_adjacent_intervals
    (hB_cont.intervalIntegrable (μ := volume) (-Real.pi / 2) (-3 * Real.pi / 8))
    (hB_cont.intervalIntegrable (μ := volume) (-3 * Real.pi / 8) (3 * Real.pi / 8))
  have hB2 := intervalIntegral.integral_add_adjacent_intervals
    (hB_cont.intervalIntegrable (μ := volume) (-Real.pi / 2) (3 * Real.pi / 8))
    (hB_cont.intervalIntegrable (μ := volume) (3 * Real.pi / 8) (Real.pi / 2))
  have hHL : ∫ θ in (-Real.pi / 2)..(-3 * Real.pi / 8), H θ ≤
      (∫ θ in (-Real.pi / 2)..(-3 * Real.pi / 8), B θ) + (Real.pi / 8) * C_neg := by
    have hm := intervalIntegral.integral_mono_on (by linarith only [hpi_pos])
      (hH_cont.intervalIntegrable (μ := volume) (-Real.pi / 2) (-3 * Real.pi / 8))
      ((hB_cont.intervalIntegrable (μ := volume) (-Real.pi / 2) (-3 * Real.pi / 8)).add intervalIntegrable_const)
      (fun θ hθ => hH_all θ ⟨hθ.1, by linarith only [hθ.2, hpi_pos]⟩)
    rw [intervalIntegral.integral_add (hB_cont.intervalIntegrable (μ := volume) (-Real.pi / 2) (-3 * Real.pi / 8)) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith only [hm]
  have hHM : ∫ θ in (-3 * Real.pi / 8)..(3 * Real.pi / 8), H θ ≤
      ∫ θ in (-3 * Real.pi / 8)..(3 * Real.pi / 8), B θ :=
    intervalIntegral.integral_mono_on (by linarith only [hpi_pos])
      (hH_cont.intervalIntegrable (μ := volume) (-3 * Real.pi / 8) (3 * Real.pi / 8))
      (hB_cont.intervalIntegrable (μ := volume) (-3 * Real.pi / 8) (3 * Real.pi / 8)) hH_mid
  have hHR : ∫ θ in (3 * Real.pi / 8)..(Real.pi / 2), H θ ≤
      (∫ θ in (3 * Real.pi / 8)..(Real.pi / 2), B θ) + (Real.pi / 8) * C_neg := by
    have hm := intervalIntegral.integral_mono_on (by linarith only [hpi_pos])
      (hH_cont.intervalIntegrable (μ := volume) (3 * Real.pi / 8) (Real.pi / 2))
      ((hB_cont.intervalIntegrable (μ := volume) (3 * Real.pi / 8) (Real.pi / 2)).add intervalIntegrable_const)
      (fun θ hθ => hH_all θ ⟨by linarith only [hθ.1, hpi_pos], hθ.2⟩)
    rw [intervalIntegral.integral_add (hB_cont.intervalIntegrable (μ := volume) (3 * Real.pi / 8) (Real.pi / 2)) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith only [hm]
  have hB_eval : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), B θ =
      (2 * r - Real.pi / 4) * (2 * Real.log y₀) := by
    have hBeq : ∀ θ, B θ = (r * Real.cos θ - 1 / 4) * (2 * Real.log y₀) := fun θ => by
      dsimp only [B, x]; ring
    simp_rw [hBeq]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub ((Real.continuous_cos.const_mul r).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_cos_half_pi, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have hCneg_eq : (1 / 2) * ((Real.pi / 4) * C_neg) =
      (Real.pi / 4) * (1 / 4) * (Real.log y₀ - (1 / 2) * Real.log (y₀ ^ 2 - r ^ 2)) := by
    dsimp only [C_neg]; ring
  linarith only [hH1, hH2, hB1, hB2, hHL, hHM, hHR, hB_eval, hCneg_eq]

private lemma circleAverage_gamma_upper_bound {t₀ R : ℝ} (hR_ge : 2 ≤ R) (hRt : R + 2 ≤ t₀) :
    let y₀ : ℝ := t₀ / 2
    let r : ℝ := R / 2
    Real.pi⁻¹ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      (Real.log ‖Complex.Gamma (circleMap ⟨1 / 2, t₀⟩ R θ / 2)‖ -
        Real.log ‖Complex.Gamma (⟨1 / 2, t₀⟩ / 2)‖) ≤
      (2 * r / Real.pi) * Real.log y₀ +
      ((1 / 4) ^ 3 + 3 * (1 / 4) ^ 2 * r * (2 / Real.pi) +
        3 * (1 / 4) * r ^ 2 * (1 / 2) + r ^ 3 * (4 / (3 * Real.pi))) /
          (6 * (y₀ - r) ^ 2) +
      (1 / 4) * (1 / 4) * (Real.log y₀ - (1 / 2) * Real.log (y₀ ^ 2 - r ^ 2)) +
      (2 * r / Real.pi - 1 / 4) / (2 * (y₀ - r)) + (1 / 4) * ((3 / 8) / (y₀ - r)) +
      (1 / 8) / (6 * y₀ ^ 2) + (1 / 4) / (2 * y₀) +
      (1 / 2) * Real.exp (-2 * Real.pi * y₀) := by
  intro y₀ r
  have hr_ge : 1 ≤ r := by dsimp only [r]; linarith
  have hy₀_pos : 0 < y₀ := by dsimp only [y₀]; linarith
  have hy_sub_pos : 0 < y₀ - r := by dsimp only [y₀, r]; linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hle_pi : -Real.pi / 2 ≤ Real.pi / 2 := by linarith
  -- Express circleMap/2 as ⟨x θ, y θ⟩
  let x : ℝ → ℝ := fun θ => 1 / 4 + r * Real.cos θ
  let y : ℝ → ℝ := fun θ => y₀ + r * Real.sin θ
  have hcm_div2 : ∀ θ : ℝ, circleMap (⟨1 / 2, t₀⟩ : ℂ) R θ / 2 = ⟨x θ, y θ⟩ := by
    intro θ
    apply Complex.ext
    · simp only [circleMap, Complex.div_ofNat_re, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, x, r]
      ring
    · simp only [circleMap, Complex.div_ofNat_im, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, y, y₀, r]
      ring
  have hc_div2 : (⟨1 / 2, t₀⟩ : ℂ) / 2 = ⟨1 / 4, y₀⟩ := by
    apply Complex.ext <;> simp [y₀] <;> ring
  have hy_ge : ∀ θ : ℝ, y₀ - r ≤ y θ := fun θ => by
    dsimp only [y]; nlinarith [Real.neg_one_le_sin θ]
  have hx_ge : ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2), 1 / 4 ≤ x θ := fun θ hθ => by
    dsimp only [x]
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
    nlinarith
  have hx_ge_half : ∀ θ ∈ Icc (-3 * Real.pi / 8) (3 * Real.pi / 8), 1 / 2 ≤ x θ := fun θ hθ => by
    dsimp only [x]
    have hcos_ge : Real.cos (3 * Real.pi / 8) ≤ Real.cos θ := by
      have habs : |θ| ≤ 3 * Real.pi / 8 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith) habs
    nlinarith [cos_three_pi_div_eight_gt]
  -- Continuity of LHS integrand
  have hg_cont : ContinuousOn (fun θ : ℝ =>
      Real.log ‖Complex.Gamma (circleMap ⟨1 / 2, t₀⟩ R θ / 2)‖ -
        Real.log ‖Complex.Gamma (⟨1 / 2, t₀⟩ / 2)‖) (Icc (-Real.pi / 2) (Real.pi / 2)) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine ContinuousOn.log ?_ ?_
    · refine ContinuousOn.norm ?_
      intro θ hθ
      have hre : 0 < (circleMap (⟨1 / 2, t₀⟩ : ℂ) R θ / 2).re := by
        rw [hcm_div2]; linarith [hx_ge θ hθ]
      have hdiff : DifferentiableAt ℂ Complex.Gamma (circleMap ⟨1 / 2, t₀⟩ R θ / 2) :=
        Complex.differentiableAt_Gamma _ fun m => by
          intro h
          rw [h] at hre
          simp only [Complex.neg_re, Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
      have hcm_cont : Continuous (fun θ : ℝ => circleMap (⟨1 / 2, t₀⟩ : ℂ) R θ / 2) := by
        unfold circleMap; fun_prop
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.comp (g := Complex.Gamma) (f := fun θ : ℝ => circleMap (⟨1 / 2, t₀⟩ : ℂ) R θ / 2)
          hdiff.continuousAt hcm_cont.continuousAt)
    · intro θ hθ
      have hre : 0 < (circleMap (⟨1 / 2, t₀⟩ : ℂ) R θ / 2).re := by
        rw [hcm_div2]; linarith [hx_ge θ hθ]
      exact norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hre)
  -- Define smooth upper bound function U(θ) on [-pi/2, pi/2], plus the outer correction C_out on |θ| > 3*pi/8
  let C_const : ℝ := (1 / 4) * Real.log y₀ + (1 / 8) / (6 * y₀ ^ 2) + (1 / 4) / (2 * y₀) +
      (1 / 2) * Real.exp (-2 * Real.pi * y₀)
  let U : ℝ → ℝ := fun θ =>
      (x θ - 1 / 2) * Real.log (y θ) - (Real.pi / 2) * (y θ - y₀) +
      (x θ) ^ 3 / (6 * (y₀ - r) ^ 2) + (x θ - 1 / 2) / (2 * (y₀ - r)) + C_const
  let outer_err : ℝ := (3 / 8) / (y₀ - r)
  have hU_cont : Continuous U := by
    refine Continuous.add (Continuous.add (Continuous.add (Continuous.sub ?_ ?_) ?_) ?_) continuous_const
    · refine Continuous.mul (by dsimp only [x]; fun_prop) ?_
      exact Continuous.log (by dsimp only [y]; fun_prop) (fun θ => by linarith [hy_ge θ])
    · dsimp only [y]; fun_prop
    · dsimp only [x]; fun_prop
    · dsimp only [x]; fun_prop
  -- Pointwise bound on each of the 3 subintervals: [-pi/2, -3pi/8], [-3pi/8, 3pi/8], [3pi/8, pi/2]
  have hpt_mid : ∀ θ ∈ Icc (-3 * Real.pi / 8) (3 * Real.pi / 8),
      Real.log ‖Complex.Gamma (circleMap ⟨1 / 2, t₀⟩ R θ / 2)‖ -
        Real.log ‖Complex.Gamma (⟨1 / 2, t₀⟩ / 2)‖ ≤ U θ := by
    intro θ hθ
    have hθ' : θ ∈ Icc (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [hcm_div2, hc_div2]
    have hpw := log_norm_Gamma_pointwise_ub (x := x θ) (y := y θ) (y₀ := y₀)
      (hx_ge θ hθ') (by linarith [hy_ge θ]) hy₀_pos
    have hge : 1 / 2 ≤ x θ := hx_ge_half θ hθ
    rw [if_pos hge] at hpw
    have hy_le1 : (x θ) ^ 3 / (6 * (y θ) ^ 2) ≤ (x θ) ^ 3 / (6 * (y₀ - r) ^ 2) := by
      have hx3_nn : 0 ≤ (x θ) ^ 3 := by have := hx_ge θ hθ'; positivity
      exact div_le_div_of_nonneg_left hx3_nn (by positivity) (by nlinarith [hy_ge θ])
    have hy_le2 : (x θ - 1 / 2) / (2 * y θ) ≤ (x θ - 1 / 2) / (2 * (y₀ - r)) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith [hy_ge θ])
    dsimp only [U, C_const]
    linarith
  have hpt_all : ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2),
      Real.log ‖Complex.Gamma (circleMap ⟨1 / 2, t₀⟩ R θ / 2)‖ -
        Real.log ‖Complex.Gamma (⟨1 / 2, t₀⟩ / 2)‖ ≤ U θ + outer_err := by
    intro θ hθ
    rw [hcm_div2, hc_div2]
    have hpw := log_norm_Gamma_pointwise_ub (x := x θ) (y := y θ) (y₀ := y₀)
      (hx_ge θ hθ) (by linarith [hy_ge θ]) hy₀_pos
    have hy_le1 : (x θ) ^ 3 / (6 * (y θ) ^ 2) ≤ (x θ) ^ 3 / (6 * (y₀ - r) ^ 2) := by
      have hx3_nn : 0 ≤ (x θ) ^ 3 := by have := hx_ge θ hθ; positivity
      exact div_le_div_of_nonneg_left hx3_nn (by positivity) (by nlinarith [hy_ge θ])
    have hif_le : (if 1 / 2 ≤ x θ then (x θ - 1 / 2) / (2 * y θ) else (1 / 2 - x θ) / y θ) ≤
        (x θ - 1 / 2) / (2 * (y₀ - r)) + outer_err := by
      split_ifs with hge
      · have h1 : (x θ - 1 / 2) / (2 * y θ) ≤ (x θ - 1 / 2) / (2 * (y₀ - r)) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith [hy_ge θ])
        have h2 : 0 ≤ outer_err := by dsimp only [outer_err]; positivity
        linarith
      · have h1 : (1 / 2 - x θ) / y θ ≤ (1 / 4) / (y₀ - r) := by
          have hx14 := hx_ge θ hθ
          calc (1 / 2 - x θ) / y θ ≤ (1 / 4) / y θ :=
                div_le_div_of_nonneg_right (by linarith) (by linarith [hy_ge θ])
            _ ≤ (1 / 4) / (y₀ - r) :=
                div_le_div_of_nonneg_left (by norm_num) hy_sub_pos (hy_ge θ)
        have h2 : -(1 / 8) / (y₀ - r) ≤ (x θ - 1 / 2) / (2 * (y₀ - r)) := by
          have hx14 := hx_ge θ hθ
          rw [div_le_div_iff₀ hy_sub_pos (by positivity)]
          nlinarith
        have h3 : -(1 / 8) / (y₀ - r) + outer_err = (1 / 4) / (y₀ - r) := by
          dsimp only [outer_err]; ring
        linarith
    dsimp only [U, C_const]
    linarith
  -- Split integral of LHS into 3 subintervals
  let G : ℝ → ℝ := fun θ =>
      Real.log ‖Complex.Gamma (circleMap ⟨1 / 2, t₀⟩ R θ / 2)‖ -
        Real.log ‖Complex.Gamma (⟨1 / 2, t₀⟩ / 2)‖
  have hG_int : ∀ a b : ℝ, -Real.pi / 2 ≤ a → a ≤ b → b ≤ Real.pi / 2 →
      IntervalIntegrable G volume a b := fun a b ha hab hb =>
    (hg_cont.mono (by rw [uIcc_of_le hab]; intro θ hθ; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)).intervalIntegrable
  have hG_split : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), G θ ≤
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), U θ) + (Real.pi / 4) * outer_err := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hG_int (-Real.pi / 2) (-3 * Real.pi / 8) le_rfl (by linarith) (by linarith))
      (hG_int (-3 * Real.pi / 8) (3 * Real.pi / 8) (by linarith) (by linarith) (by linarith))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hG_int (-Real.pi / 2) (3 * Real.pi / 8) le_rfl (by linarith) (by linarith))
      (hG_int (3 * Real.pi / 8) (Real.pi / 2) (by linarith) (by linarith) le_rfl)
    have hU1 := intervalIntegral.integral_add_adjacent_intervals
      (hU_cont.intervalIntegrable (μ := volume) (-Real.pi / 2) (-3 * Real.pi / 8))
      (hU_cont.intervalIntegrable (μ := volume) (-3 * Real.pi / 8) (3 * Real.pi / 8))
    have hU2 := intervalIntegral.integral_add_adjacent_intervals
      (hU_cont.intervalIntegrable (μ := volume) (-Real.pi / 2) (3 * Real.pi / 8))
      (hU_cont.intervalIntegrable (μ := volume) (3 * Real.pi / 8) (Real.pi / 2))
    have hL : ∫ θ in (-Real.pi / 2)..(-3 * Real.pi / 8), G θ ≤
        (∫ θ in (-Real.pi / 2)..(-3 * Real.pi / 8), U θ) + (Real.pi / 8) * outer_err := by
      have hm := intervalIntegral.integral_mono_on (by linarith)
        (hG_int (-Real.pi / 2) (-3 * Real.pi / 8) le_rfl (by linarith) (by linarith))
        ((hU_cont.intervalIntegrable (μ := volume) (-Real.pi / 2) (-3 * Real.pi / 8)).add intervalIntegrable_const)
        (fun θ hθ => hpt_all θ ⟨hθ.1, by linarith [hθ.2]⟩)
      rw [intervalIntegral.integral_add (hU_cont.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith only [hm]
    have hM : ∫ θ in (-3 * Real.pi / 8)..(3 * Real.pi / 8), G θ ≤
        ∫ θ in (-3 * Real.pi / 8)..(3 * Real.pi / 8), U θ :=
      intervalIntegral.integral_mono_on (by linarith)
        (hG_int (-3 * Real.pi / 8) (3 * Real.pi / 8) (by linarith) (by linarith) (by linarith))
        (hU_cont.intervalIntegrable (μ := volume) _ _) hpt_mid
    have hR : ∫ θ in (3 * Real.pi / 8)..(Real.pi / 2), G θ ≤
        (∫ θ in (3 * Real.pi / 8)..(Real.pi / 2), U θ) + (Real.pi / 8) * outer_err := by
      have hm := intervalIntegral.integral_mono_on (by linarith)
        (hG_int (3 * Real.pi / 8) (Real.pi / 2) (by linarith) (by linarith) le_rfl)
        ((hU_cont.intervalIntegrable (μ := volume) (3 * Real.pi / 8) (Real.pi / 2)).add intervalIntegrable_const)
        (fun θ hθ => hpt_all θ ⟨by linarith [hθ.1], hθ.2⟩)
      rw [intervalIntegral.integral_add (hU_cont.intervalIntegrable (μ := volume) _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith only [hm]
    linarith only [h1, h2, hU1, hU2, hL, hM, hR]
  let fLog : ℝ → ℝ := fun θ => (x θ - 1 / 2) * Real.log (y θ)
  have hfLog_cont : Continuous fLog :=
    Continuous.mul (by dsimp only [x]; fun_prop)
      (Continuous.log (by dsimp only [y]; fun_prop) (fun θ => by linarith [hy_ge θ]))
  have hfLog_ub : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), fLog θ ≤
      (2 * r - Real.pi / 4) * Real.log y₀ +
      (Real.pi / 4) * (1 / 4) * (Real.log y₀ - (1 / 2) * Real.log (y₀ ^ 2 - r ^ 2)) :=
    integral_x_sub_half_log_y_ub hr_ge hy_sub_pos
  -- Evaluate remaining exact integrals in ∫ U
  have hint_y : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (Real.pi / 2) * (y θ - y₀) = 0 := by
    have h : ∀ θ, (Real.pi / 2) * (y θ - y₀) = (Real.pi / 2 * r) * Real.sin θ := fun θ => by
      dsimp only [y]; ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, integral_sin_half_pi, mul_zero]
  have hint_x3 : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (x θ) ^ 3 / (6 * (y₀ - r) ^ 2) =
      Real.pi * (((1 / 4) ^ 3 + 3 * (1 / 4) ^ 2 * r * (2 / Real.pi) +
        3 * (1 / 4) * r ^ 2 * (1 / 2) + r ^ 3 * (4 / (3 * Real.pi))) / (6 * (y₀ - r) ^ 2)) := by
    rw [intervalIntegral.integral_div]
    have hexp : ∀ θ, (x θ) ^ 3 = (1 / 4) ^ 3 + 3 * (1 / 4) ^ 2 * r * Real.cos θ +
        3 * (1 / 4) * r ^ 2 * (Real.cos θ) ^ 2 + r ^ 3 * (Real.cos θ) ^ 3 := fun θ => by
      dsimp only [x]; ring
    simp_rw [hexp]
    have hc1 : IntervalIntegrable (fun θ => 3 * (1 / 4 : ℝ) ^ 2 * r * Real.cos θ) volume (-Real.pi / 2) (Real.pi / 2) :=
      (Real.continuous_cos.const_mul _).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun θ => 3 * (1 / 4 : ℝ) * r ^ 2 * (Real.cos θ) ^ 2) volume (-Real.pi / 2) (Real.pi / 2) :=
      ((Real.continuous_cos.pow 2).const_mul _).intervalIntegrable _ _
    have hc3 : IntervalIntegrable (fun θ => r ^ 3 * (Real.cos θ) ^ 3) volume (-Real.pi / 2) (Real.pi / 2) :=
      ((Real.continuous_cos.pow 3).const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ((intervalIntegrable_const.add hc1).add hc2) hc3,
      intervalIntegral.integral_add (intervalIntegrable_const.add hc1) hc2,
      intervalIntegral.integral_add intervalIntegrable_const hc1,
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_cos_half_pi,
      intervalIntegral.integral_const_mul, integral_cos_sq_half_pi,
      intervalIntegral.integral_const_mul, integral_cos_cube_half_pi]
    have hyr_ne : y₀ - r ≠ 0 := by linarith
    field_simp [hpi_pos.ne', hyr_ne]
    ring
  have hint_lin : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), (x θ - 1 / 2) / (2 * (y₀ - r)) =
      Real.pi * ((2 * r / Real.pi - 1 / 4) / (2 * (y₀ - r))) := by
    rw [intervalIntegral.integral_div]
    have h : ∀ θ, x θ - 1 / 2 = r * Real.cos θ - 1 / 4 := fun θ => by dsimp only [x]; ring
    simp_rw [h]
    rw [intervalIntegral.integral_sub ((Real.continuous_cos.const_mul r).intervalIntegrable _ _)
      intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_cos_half_pi,
      intervalIntegral.integral_const, smul_eq_mul]
    have hyr_ne : y₀ - r ≠ 0 := by linarith
    field_simp [hpi_pos.ne', hyr_ne]
    ring
  have hU_eval : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), U θ =
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), fLog θ) -
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), (Real.pi / 2) * (y θ - y₀)) +
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), (x θ) ^ 3 / (6 * (y₀ - r) ^ 2)) +
      (∫ θ in (-Real.pi / 2)..(Real.pi / 2), (x θ - 1 / 2) / (2 * (y₀ - r))) +
      Real.pi * C_const := by
    have h1 : IntervalIntegrable (fun θ => (Real.pi / 2) * (y θ - y₀)) volume (-Real.pi / 2) (Real.pi / 2) :=
      (by dsimp only [y]; fun_prop : Continuous _).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun θ => (x θ) ^ 3 / (6 * (y₀ - r) ^ 2)) volume (-Real.pi / 2) (Real.pi / 2) :=
      (by dsimp only [x]; fun_prop : Continuous _).intervalIntegrable _ _
    have h3 : IntervalIntegrable (fun θ => (x θ - 1 / 2) / (2 * (y₀ - r))) volume (-Real.pi / 2) (Real.pi / 2) :=
      (by dsimp only [x]; fun_prop : Continuous _).intervalIntegrable _ _
    have h0 := hfLog_cont.intervalIntegrable (μ := volume) (-Real.pi / 2) (Real.pi / 2)
    dsimp only [U]
    rw [intervalIntegral.integral_add (((h0.sub h1).add h2).add h3) intervalIntegrable_const,
      intervalIntegral.integral_add ((h0.sub h1).add h2) h3,
      intervalIntegral.integral_add (h0.sub h1) h2,
      intervalIntegral.integral_sub h0 h1,
      intervalIntegral.integral_const, smul_eq_mul]
    congr 1; ring
  have htot : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), G θ ≤
      Real.pi * ((2 * r / Real.pi) * Real.log y₀ +
        ((1 / 4) ^ 3 + 3 * (1 / 4) ^ 2 * r * (2 / Real.pi) +
          3 * (1 / 4) * r ^ 2 * (1 / 2) + r ^ 3 * (4 / (3 * Real.pi))) /
            (6 * (y₀ - r) ^ 2) +
        (1 / 4) * (1 / 4) * (Real.log y₀ - (1 / 2) * Real.log (y₀ ^ 2 - r ^ 2)) +
        (2 * r / Real.pi - 1 / 4) / (2 * (y₀ - r)) + (1 / 4) * ((3 / 8) / (y₀ - r)) +
        (1 / 8) / (6 * y₀ ^ 2) + (1 / 4) / (2 * y₀) +
        (1 / 2) * Real.exp (-2 * Real.pi * y₀)) := by
    have hkey : (2 * r - Real.pi / 4) * Real.log y₀ + Real.pi * C_const =
        Real.pi * ((2 * r / Real.pi) * Real.log y₀ +
          (1 / 8) / (6 * y₀ ^ 2) + (1 / 4) / (2 * y₀) +
          (1 / 2) * Real.exp (-2 * Real.pi * y₀)) := by
      dsimp only [C_const]
      have h1 : Real.pi * (2 * r / Real.pi) = 2 * r := mul_div_cancel₀ _ hpi_pos.ne'
      calc (2 * r - Real.pi / 4) * Real.log y₀ +
            Real.pi * ((1 / 4) * Real.log y₀ + (1 / 8) / (6 * y₀ ^ 2) + (1 / 4) / (2 * y₀) +
              (1 / 2) * Real.exp (-2 * Real.pi * y₀))
          = (2 * r) * Real.log y₀ +
            Real.pi * ((1 / 8) / (6 * y₀ ^ 2) + (1 / 4) / (2 * y₀) +
              (1 / 2) * Real.exp (-2 * Real.pi * y₀)) := by ring
        _ = Real.pi * (2 * r / Real.pi) * Real.log y₀ +
            Real.pi * ((1 / 8) / (6 * y₀ ^ 2) + (1 / 4) / (2 * y₀) +
              (1 / 2) * Real.exp (-2 * Real.pi * y₀)) := by rw [h1]
        _ = _ := by ring
    have hout : (Real.pi / 4) * outer_err = Real.pi * ((1 / 4) * ((3 / 8) / (y₀ - r))) := by
      dsimp only [outer_err]; ring
    have hneg_eq : (Real.pi / 4) * (1 / 4) * (Real.log y₀ - (1 / 2) * Real.log (y₀ ^ 2 - r ^ 2)) =
        Real.pi * ((1 / 4) * (1 / 4) * (Real.log y₀ - (1 / 2) * Real.log (y₀ ^ 2 - r ^ 2))) := by
      ring
    have hstep1 : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), G θ ≤
        (∫ θ in (-Real.pi / 2)..(Real.pi / 2), fLog θ) +
        Real.pi * (((1 / 4) ^ 3 + 3 * (1 / 4) ^ 2 * r * (2 / Real.pi) +
          3 * (1 / 4) * r ^ 2 * (1 / 2) + r ^ 3 * (4 / (3 * Real.pi))) / (6 * (y₀ - r) ^ 2)) +
        Real.pi * ((2 * r / Real.pi - 1 / 4) / (2 * (y₀ - r))) +
        Real.pi * C_const + Real.pi * ((1 / 4) * ((3 / 8) / (y₀ - r))) := by
      rw [hU_eval, hint_y, hint_x3, hint_lin, hout] at hG_split
      linarith only [hG_split]
    have hstep2 : (∫ θ in (-Real.pi / 2)..(Real.pi / 2), fLog θ) + Real.pi * C_const ≤
        Real.pi * ((2 * r / Real.pi) * Real.log y₀ +
          (1 / 8) / (6 * y₀ ^ 2) + (1 / 4) / (2 * y₀) +
          (1 / 2) * Real.exp (-2 * Real.pi * y₀)) +
        Real.pi * ((1 / 4) * (1 / 4) * (Real.log y₀ - (1 / 2) * Real.log (y₀ ^ 2 - r ^ 2))) := by
      linarith only [hfLog_ub, hkey, hneg_eq]
    have hrhs_eq : Real.pi * ((2 * r / Real.pi) * Real.log y₀ +
          (1 / 8) / (6 * y₀ ^ 2) + (1 / 4) / (2 * y₀) +
          (1 / 2) * Real.exp (-2 * Real.pi * y₀)) +
        Real.pi * ((1 / 4) * (1 / 4) * (Real.log y₀ - (1 / 2) * Real.log (y₀ ^ 2 - r ^ 2))) +
        Real.pi * (((1 / 4) ^ 3 + 3 * (1 / 4) ^ 2 * r * (2 / Real.pi) +
          3 * (1 / 4) * r ^ 2 * (1 / 2) + r ^ 3 * (4 / (3 * Real.pi))) / (6 * (y₀ - r) ^ 2)) +
        Real.pi * ((2 * r / Real.pi - 1 / 4) / (2 * (y₀ - r))) +
        Real.pi * ((1 / 4) * ((3 / 8) / (y₀ - r))) =
        Real.pi * ((2 * r / Real.pi) * Real.log y₀ +
          ((1 / 4) ^ 3 + 3 * (1 / 4) ^ 2 * r * (2 / Real.pi) +
            3 * (1 / 4) * r ^ 2 * (1 / 2) + r ^ 3 * (4 / (3 * Real.pi))) /
              (6 * (y₀ - r) ^ 2) +
          (1 / 4) * (1 / 4) * (Real.log y₀ - (1 / 2) * Real.log (y₀ ^ 2 - r ^ 2)) +
          (2 * r / Real.pi - 1 / 4) / (2 * (y₀ - r)) + (1 / 4) * ((3 / 8) / (y₀ - r)) +
          (1 / 8) / (6 * y₀ ^ 2) + (1 / 4) / (2 * y₀) +
          (1 / 2) * Real.exp (-2 * Real.pi * y₀)) := by ring
    linarith only [hstep1, hstep2, hrhs_eq]
  have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hpi_pos.le)
  rwa [inv_mul_cancel_left₀ hpi_pos.ne'] at hmul

private lemma finite_zeros_on_semicircle {t₀ R : ℝ} (hR_pos : 0 < R) (hRt : R < t₀)
    (hc_ne : completedRiemannZeta ⟨1 / 2, t₀⟩ ≠ 0) :
    {θ ∈ Icc (-Real.pi / 2) (Real.pi / 2) |
      riemannZeta (circleMap ⟨1 / 2, t₀⟩ R θ) = 0}.Finite := by
  let c : ℂ := ⟨1 / 2, t₀⟩
  have hana : AnalyticOnNhd ℂ completedRiemannZeta (closedBall c |R|) :=
    analyticOnNhd_completedRiemannZeta hR_pos.le (by simpa [c] using hRt)
  have hc_mem : c ∈ closedBall c |R| := by simp
  have hord_c : analyticOrderAt completedRiemannZeta c = 0 :=
    (hana c hc_mem).analyticOrderAt_eq_zero.mpr hc_ne
  let Z := (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|)).support
  have hZ_fin : Z.Finite :=
    (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|)).finiteSupport
      (isCompact_closedBall c |R|)
  have hinj : Set.InjOn (circleMap c R) (Icc (-Real.pi / 2) (Real.pi / 2)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have him := congrArg Complex.im heq
    simp only [circleMap, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im] at him
    have hsin : Real.sin θ₁ = Real.sin θ₂ := by nlinarith
    exact Real.strictMonoOn_sin.injOn ⟨by linarith [hθ₁.1], hθ₁.2⟩ ⟨by linarith [hθ₂.1], hθ₂.2⟩ hsin
  have hfin_inter : (Icc (-Real.pi / 2) (Real.pi / 2) ∩ (circleMap c R) ⁻¹' Z).Finite := by
    refine Set.Finite.of_finite_image (f := circleMap c R) ?_ (hinj.mono Set.inter_subset_left)
    exact hZ_fin.subset (Set.image_subset_iff.mpr Set.inter_subset_right)
  refine hfin_inter.subset ?_
  intro θ ⟨hθ_mem, hθ_zero⟩
  refine ⟨hθ_mem, ?_⟩
  have hmem_ball : circleMap c R θ ∈ closedBall c |R| := by
    rw [mem_closedBall, dist_eq_norm, abs_of_pos hR_pos]
    simp [circleMap, Complex.norm_exp_ofReal_mul_I, abs_of_pos hR_pos]
  have him_pos : 0 < (circleMap c R θ).im := by
    simp only [circleMap, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.neg_one_le_sin θ]
  have hne0 : circleMap c R θ ≠ 0 := fun h => by rw [h] at him_pos; simp at him_pos
  have hcomp0 : completedRiemannZeta (circleMap c R θ) = 0 := by
    rw [riemannZeta_def_of_ne_zero hne0] at hθ_zero
    exact (div_eq_zero_iff.mp hθ_zero).resolve_right (gammaR_ne_zero_of_im_ne_zero him_pos.ne')
  have hnetop : analyticOrderAt completedRiemannZeta (circleMap c R θ) ≠ ⊤ :=
    hana.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c |R|).isPreconnected
      hc_mem hmem_ball (by rw [hord_c]; exact WithTop.coe_ne_top)
  have hpos_ord : analyticOrderAt completedRiemannZeta (circleMap c R θ) ≠ 0 := fun h0 =>
    ((hana _ hmem_ball).analyticOrderAt_eq_zero.mp h0) hcomp0
  change (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|)) (circleMap c R θ) ≠ 0
  rw [MeromorphicOn.divisor_apply hana.meromorphicOn hmem_ball,
    (hana _ hmem_ball).meromorphicOrderAt_eq]
  cases h : analyticOrderAt completedRiemannZeta (circleMap c R θ) with
  | top => exact absurd h hnetop
  | coe n =>
    rw [h] at hpos_ord
    have hn0 : n ≠ 0 := fun h0 => hpos_ord (by rw [h0]; rfl)
    simp [hn0]

private lemma integral_split7 (f : ℝ → ℝ)
    (hf : ∀ a b : ℝ, -Real.pi / 2 ≤ a → a ≤ b → b ≤ Real.pi / 2 →
      IntervalIntegrable f volume a b) :
    ∫ θ in (-Real.pi / 2)..(Real.pi / 2), f θ =
      (∫ θ in (-Real.pi / 2)..(-7 * Real.pi / 16), f θ) +
      (∫ θ in (-7 * Real.pi / 16)..(-3 * Real.pi / 8), f θ) +
      (∫ θ in (-3 * Real.pi / 8)..(-Real.pi / 4), f θ) +
      (∫ θ in (-Real.pi / 4)..(Real.pi / 4), f θ) +
      (∫ θ in (Real.pi / 4)..(3 * Real.pi / 8), f θ) +
      (∫ θ in (3 * Real.pi / 8)..(7 * Real.pi / 16), f θ) +
      (∫ θ in (7 * Real.pi / 16)..(Real.pi / 2), f θ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have a1 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi / 2) (-7 * Real.pi / 16) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (-7 * Real.pi / 16) (-3 * Real.pi / 8) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a2 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi / 2) (-3 * Real.pi / 8) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (-3 * Real.pi / 8) (-Real.pi / 4) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a3 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi / 2) (-Real.pi / 4) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (-Real.pi / 4) (Real.pi / 4) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a4 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi / 2) (Real.pi / 4) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (Real.pi / 4) (3 * Real.pi / 8) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a5 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi / 2) (3 * Real.pi / 8) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (3 * Real.pi / 8) (7 * Real.pi / 16) (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]))
  have a6 := intervalIntegral.integral_add_adjacent_intervals
    (hf (-Real.pi / 2) (7 * Real.pi / 16) le_rfl (by linarith only [hpi]) (by linarith only [hpi]))
    (hf (7 * Real.pi / 16) (Real.pi / 2) (by linarith only [hpi]) (by linarith only [hpi]) le_rfl)
  linarith only [a1, a2, a3, a4, a5, a6]

private lemma jensen_semicircle_gL_int {t₀ R : ℝ} (hR_pos : 0 < R) (hRt' : R < t₀)
    (a b : ℝ) (ha : -Real.pi / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    IntervalIntegrable (fun θ => Real.log ‖completedRiemannZeta (circleMap ⟨1 / 2, t₀⟩ R θ)‖) volume a b := by
  let c : ℂ := ⟨1 / 2, t₀⟩
  let gL : ℝ → ℝ := fun θ => Real.log ‖completedRiemannZeta (circleMap c R θ)‖
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hana : AnalyticOnNhd ℂ completedRiemannZeta (closedBall c |R|) :=
    analyticOnNhd_completedRiemannZeta hR_pos.le (by simpa [c] using hRt')
  have hint0 : IntervalIntegrable gL volume 0 (2 * Real.pi) :=
    (hana.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hper : Function.Periodic gL (2 * Real.pi) := fun x => by
    dsimp only [gL]; rw [periodic_circleMap c R x]
  have hint_neg : IntervalIntegrable gL volume (-Real.pi / 2) 0 := by
    have hsub : IntervalIntegrable gL volume (3 * Real.pi / 2) (2 * Real.pi) :=
      hint0.mono_set (uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, le_rfl⟩)))
    have hcomp := hsub.comp_add_right (2 * Real.pi)
    have heq : (fun θ => gL (θ + 2 * Real.pi)) = gL := funext hper
    rw [heq] at hcomp
    convert hcomp using 1 <;> ring
  have hint_pos : IntervalIntegrable gL volume 0 (Real.pi / 2) :=
    hint0.mono_set (uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, by linarith⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
  have hint_full : IntervalIntegrable gL volume (-Real.pi / 2) (Real.pi / 2) :=
    hint_neg.trans hint_pos
  exact hint_full.mono_set (uIcc_subset_uIcc
    (Set.mem_uIcc.mpr (Or.inl ⟨ha, by linarith⟩))
    (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hb⟩)))

private lemma jensen_semicircle_P_int_and_ub {t₀ R : ℝ} (hR_ge : 2 ≤ R) (hRt : R + 2 ≤ t₀) :
    (∀ a b : ℝ, -Real.pi / 2 ≤ a → a ≤ b → b ≤ Real.pi / 2 →
      IntervalIntegrable (fun θ => -(R * Real.cos θ / 2) * Real.log Real.pi +
        (Real.log ‖Complex.Gamma (circleMap ⟨1 / 2, t₀⟩ R θ / 2)‖ -
          Real.log ‖Complex.Gamma ((⟨1 / 2, t₀⟩ : ℂ) / 2)‖)) volume a b) ∧
    Real.pi⁻¹ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (-(R * Real.cos θ / 2) * Real.log Real.pi +
          (Real.log ‖Complex.Gamma (circleMap ⟨1 / 2, t₀⟩ R θ / 2)‖ -
            Real.log ‖Complex.Gamma ((⟨1 / 2, t₀⟩ : ℂ) / 2)‖)) ≤
      -(R / Real.pi) * Real.log Real.pi +
      ((R / Real.pi) * Real.log (t₀ / 2) +
        ((1 / 4) ^ 3 + 3 * (1 / 4) ^ 2 * (R / 2) * (2 / Real.pi) +
          3 * (1 / 4) * (R / 2) ^ 2 * (1 / 2) + (R / 2) ^ 3 * (4 / (3 * Real.pi))) /
            (6 * ((t₀ - R) / 2) ^ 2) +
        (1 / 4) * (1 / 4) * (Real.log (t₀ / 2) - (1 / 2) * Real.log ((t₀ / 2) ^ 2 - (R / 2) ^ 2)) +
        (R / Real.pi - 1 / 4) / (t₀ - R) + (1 / 4) * ((3 / 4) / (t₀ - R)) +
        (1 / 8) / (6 * (t₀ / 2) ^ 2) + (1 / 4) / t₀ +
        (1 / 2) * Real.exp (-Real.pi * t₀)) := by
  let c : ℂ := ⟨1 / 2, t₀⟩
  let P : ℝ → ℝ := fun θ =>
    -(R * Real.cos θ / 2) * Real.log Real.pi +
      (Real.log ‖Complex.Gamma (circleMap c R θ / 2)‖ - Real.log ‖Complex.Gamma (c / 2)‖)
  have hR_pos : 0 < R := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hP_cont : ContinuousOn P (Icc (-Real.pi / 2) (Real.pi / 2)) := by
    refine ContinuousOn.add (by fun_prop) (ContinuousOn.sub ?_ continuousOn_const)
    refine ContinuousOn.log (ContinuousOn.norm ?_) ?_
    · intro θ hθ
      have hre : 0 < (circleMap c R θ / 2).re := by
        simp only [circleMap, c, Complex.div_ofNat_re, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
        have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
        nlinarith
      have hdiff : DifferentiableAt ℂ Complex.Gamma (circleMap c R θ / 2) :=
        Complex.differentiableAt_Gamma _ fun m h => by
          rw [h] at hre; simp only [Complex.neg_re, Complex.natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
      have hcm_cont : Continuous (fun θ : ℝ => circleMap c R θ / 2) := by unfold circleMap; fun_prop
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.comp (g := Complex.Gamma) (f := fun θ : ℝ => circleMap c R θ / 2)
          hdiff.continuousAt hcm_cont.continuousAt)
    · intro θ hθ
      have hre : 0 < (circleMap c R θ / 2).re := by
        simp only [circleMap, c, Complex.div_ofNat_re, Complex.add_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
        have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
        nlinarith
      exact norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hre)
  have hP_int : ∀ a b : ℝ, -Real.pi / 2 ≤ a → a ≤ b → b ≤ Real.pi / 2 →
      IntervalIntegrable P volume a b := fun a b ha hab hb =>
    (hP_cont.mono (by rw [uIcc_of_le hab]; intro θ hθ; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)).intervalIntegrable
  refine ⟨hP_int, ?_⟩
  have hgam := circleAverage_gamma_upper_bound hR_ge hRt
  dsimp only at hgam
  have hpi_int : Real.pi⁻¹ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      -(R * Real.cos θ / 2) * Real.log Real.pi = -(R / Real.pi) * Real.log Real.pi := by
    have h : ∀ θ, -(R * Real.cos θ / 2) * Real.log Real.pi =
        (-(R / 2) * Real.log Real.pi) * Real.cos θ := fun θ => by ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, integral_cos_half_pi]
    field_simp [hpi_pos.ne']
  have hcos_int : IntervalIntegrable (fun θ : ℝ => -(R * Real.cos θ / 2) * Real.log Real.pi)
      volume (-Real.pi / 2) (Real.pi / 2) :=
    (by fun_prop : Continuous (fun θ : ℝ => -(R * Real.cos θ / 2) * Real.log Real.pi)).intervalIntegrable _ _
  have hgam_int : IntervalIntegrable (fun θ =>
      Real.log ‖Complex.Gamma (circleMap c R θ / 2)‖ - Real.log ‖Complex.Gamma (c / 2)‖)
      volume (-Real.pi / 2) (Real.pi / 2) := by
    have hsub : (fun θ => Real.log ‖Complex.Gamma (circleMap c R θ / 2)‖ - Real.log ‖Complex.Gamma (c / 2)‖) =
        fun θ => P θ - (-(R * Real.cos θ / 2) * Real.log Real.pi) := by
      ext θ; dsimp only [P]; ring
    rw [hsub]
    exact (hP_int _ _ le_rfl (by linarith) le_rfl).sub hcos_int
  have hsplit : Real.pi⁻¹ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), P θ =
      (Real.pi⁻¹ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), -(R * Real.cos θ / 2) * Real.log Real.pi) +
      (Real.pi⁻¹ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (Real.log ‖Complex.Gamma (circleMap c R θ / 2)‖ - Real.log ‖Complex.Gamma (c / 2)‖)) := by
    dsimp only [P]
    rw [intervalIntegral.integral_add hcos_int hgam_int, mul_add]
  rw [hsplit, hpi_int]
  have heq1 : 2 * (R / 2) / Real.pi = R / Real.pi := by ring
  have heq2 : t₀ / 2 - R / 2 = (t₀ - R) / 2 := by ring
  have heq5 : 2 * (t₀ / 2) = t₀ := by ring
  have heq6 : -2 * Real.pi * (t₀ / 2) = -Real.pi * t₀ := by ring
  rw [heq1, heq2] at hgam
  have hgam' : Real.pi⁻¹ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      (Real.log ‖Complex.Gamma (circleMap c R θ / 2)‖ - Real.log ‖Complex.Gamma (c / 2)‖) ≤
      (R / Real.pi) * Real.log (t₀ / 2) +
      ((1 / 4) ^ 3 + 3 * (1 / 4) ^ 2 * (R / 2) * (2 / Real.pi) +
        3 * (1 / 4) * (R / 2) ^ 2 * (1 / 2) + (R / 2) ^ 3 * (4 / (3 * Real.pi))) /
          (6 * ((t₀ - R) / 2) ^ 2) +
      (1 / 4) * (1 / 4) * (Real.log (t₀ / 2) - (1 / 2) * Real.log ((t₀ / 2) ^ 2 - (R / 2) ^ 2)) +
      (R / Real.pi - 1 / 4) / (t₀ - R) + (1 / 4) * ((3 / 4) / (t₀ - R)) +
      (1 / 8) / (6 * (t₀ / 2) ^ 2) + (1 / 4) / t₀ +
      (1 / 2) * Real.exp (-Real.pi * t₀) := by
    have ha : 2 * ((t₀ - R) / 2) = t₀ - R := by ring
    have hb : (3 / 8 : ℝ) / ((t₀ - R) / 2) = (3 / 4) / (t₀ - R) := by
      have hne : t₀ - R ≠ 0 := by linarith
      field_simp [hne]; ring
    rwa [ha, hb, heq5, heq6] at hgam
  linarith only [hgam']


/- General Inductive Fourth-Order Euler-Maclaurin -/

noncomputable def cTerm4Tail (k : ℕ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, cTerm4 (n + k) s

private lemma riemannZeta_eq_eulerMaclaurin4_from (k : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (∑ j ∈ Finset.range k, ((j + 1 : ℝ) : ℂ) ^ (-s)) +
      ((k + 1 : ℝ) : ℂ) ^ (-s) *
        (((k + 1 : ℝ) : ℂ) / (s - 1) + 1 / 2 + s / (12 * ((k + 1 : ℝ) : ℂ))) -
      (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail k s := by
  induction k with
  | zero =>
    have htail : cTerm4Tail 0 s = cTerm4TSum s := by simp [cTerm4Tail, cTerm4TSum]
    rw [Finset.sum_range_zero, zero_add, htail]
    have h1 : (((0 : ℕ) + 1 : ℝ) : ℂ) = 1 := by norm_num
    rw [h1, Complex.one_cpow, one_mul, mul_one]
    exact riemannZeta_eq_eulerMaclaurin4 hs hs1
  | succ k ih =>
    have hsum : Summable (fun n : ℕ ↦ cTerm4 (n + k) s) :=
      (summable_nat_add_iff k).mpr (summable_cTerm4 hs)
    have hsplit : cTerm4Tail k s = cTerm4 k s + cTerm4Tail (k + 1) s := by
      unfold cTerm4Tail
      rw [hsum.tsum_eq_zero_add, zero_add]
      congr 1
      apply tsum_congr
      intro n
      congr 1
      omega
    have hstep := eulerMaclaurin4_step k hs hs1
    rw [ih, hsplit, Finset.sum_range_succ]
    have hcast : (((k + 1 : ℕ) : ℝ) + 1 : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have hcastC : ((((k + 1 : ℕ) + 1 : ℝ) : ℂ)) = ((k + 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcastC]
    linear_combination hstep

private lemma tsum_majTerm4_shift (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∑' n : ℕ, majTerm4 σ (n + k) = (1 / (30 * (σ + 3))) * ((k + 1 : ℝ)) ^ (-(σ + 3)) := by
  induction k with
  | zero =>
    simpa [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] using (hasSum_majTerm4 hσ).tsum_eq
  | succ k ih =>
    have hsum : Summable (fun n : ℕ ↦ majTerm4 σ (n + k)) :=
      (summable_nat_add_iff k).mpr (hasSum_majTerm4 hσ).summable
    have hsplit : ∑' n : ℕ, majTerm4 σ (n + k) =
        majTerm4 σ k + ∑' n : ℕ, majTerm4 σ (n + (k + 1)) := by
      rw [hsum.tsum_eq_zero_add, zero_add]
      congr 1
      apply tsum_congr
      intro n
      congr 1
      omega
    rw [hsplit] at ih
    have hk : majTerm4 σ k =
        (1 / (30 * (σ + 3))) * ((k + 1 : ℝ) ^ (-(σ + 3)) - (k + 2 : ℝ) ^ (-(σ + 3))) := rfl
    have hdist : (1 / (30 * (σ + 3))) * ((k + 1 : ℝ) ^ (-(σ + 3)) - (k + 2 : ℝ) ^ (-(σ + 3))) =
        (1 / (30 * (σ + 3))) * (k + 1 : ℝ) ^ (-(σ + 3)) -
        (1 / (30 * (σ + 3))) * (k + 2 : ℝ) ^ (-(σ + 3)) := by ring
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith only [ih, hk, hdist]

private lemma norm_cTerm4Tail_le (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖cTerm4Tail k s‖ ≤ (1 / (30 * (s.re + 3))) * ((k + 1 : ℝ)) ^ (-(s.re + 3)) := by
  have hmaj_shift : Summable (fun n : ℕ ↦ majTerm4 s.re (n + k)) :=
    (summable_nat_add_iff k).mpr (hasSum_majTerm4 hs).summable
  have hnorm_le : ∀ n : ℕ, ‖cTerm4 (n + k) s‖ ≤ majTerm4 s.re (n + k) :=
    fun n ↦ norm_cTerm4_le hs (n + k)
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖cTerm4 (n + k) s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hmaj_shift
  calc ‖cTerm4Tail k s‖
      ≤ ∑' n : ℕ, ‖cTerm4 (n + k) s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, majTerm4 s.re (n + k) := hnorm_sum.tsum_le_tsum hnorm_le hmaj_shift
    _ = (1 / (30 * (s.re + 3))) * ((k + 1 : ℝ)) ^ (-(s.re + 3)) := tsum_majTerm4_shift k hs

private lemma norm_riemannZeta_em4_from12_le {s : ℂ} {σ₀ t_lo S0 S1 S2 S3 : ℝ}
    (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ s.re) (ht_lo : 0 < t_lo) (ht : t_lo ≤ s.im)
    (hS0 : 0 ≤ S0) (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2) (hS3 : 0 ≤ S3)
    (hn0 : ‖s‖ ≤ S0) (hn1 : ‖s + 1‖ ≤ S1) (hn2 : ‖s + 2‖ ≤ S2) (hn3 : ‖s + 3‖ ≤ S3) :
    ‖riemannZeta s‖ ≤
      1 + (2 : ℝ) ^ (-σ₀) + (3 : ℝ) ^ (-σ₀) + (4 : ℝ) ^ (-σ₀) + (5 : ℝ) ^ (-σ₀) +
        (6 : ℝ) ^ (-σ₀) + (7 : ℝ) ^ (-σ₀) + (8 : ℝ) ^ (-σ₀) + (9 : ℝ) ^ (-σ₀) +
        (10 : ℝ) ^ (-σ₀) + (11 : ℝ) ^ (-σ₀) +
        (12 : ℝ) ^ (-σ₀) * (12 / t_lo + 1 / 2 + S0 / 144) +
        (S0 * S1 * S2 * S3) / (720 * (σ₀ + 3)) * ((12 : ℝ) ^ (-σ₀) / 1728) := by
  have hs_pos : 0 < s.re := lt_of_lt_of_le hσ₀ hσ
  have hs1 : s ≠ 1 := fun h => by rw [h] at ht; simp at ht; linarith
  rw [riemannZeta_eq_eulerMaclaurin4_from 11 hs_pos hs1]
  have hterm : ∀ n : ℕ, 1 ≤ n → ‖((n : ℝ) : ℂ) ^ (-s)‖ ≤ (n : ℝ) ^ (-σ₀) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hsum_le : ‖∑ j ∈ Finset.range 11, ((j + 1 : ℝ) : ℂ) ^ (-s)‖ ≤
      1 + (2 : ℝ) ^ (-σ₀) + (3 : ℝ) ^ (-σ₀) + (4 : ℝ) ^ (-σ₀) + (5 : ℝ) ^ (-σ₀) +
        (6 : ℝ) ^ (-σ₀) + (7 : ℝ) ^ (-σ₀) + (8 : ℝ) ^ (-σ₀) + (9 : ℝ) ^ (-σ₀) +
        (10 : ℝ) ^ (-σ₀) + (11 : ℝ) ^ (-σ₀) := by
    have h1 : ‖∑ j ∈ Finset.range 11, ((j + 1 : ℝ) : ℂ) ^ (-s)‖ ≤
        ∑ j ∈ Finset.range 11, ‖((j + 1 : ℝ) : ℂ) ^ (-s)‖ := norm_sum_le _ _
    have h2 : ∑ j ∈ Finset.range 11, ‖((j + 1 : ℝ) : ℂ) ^ (-s)‖ ≤
        ∑ j ∈ Finset.range 11, ((j + 1 : ℝ)) ^ (-σ₀) := by
      apply Finset.sum_le_sum
      intro j _
      have := hterm (j + 1) (Nat.succ_pos j)
      simpa [Nat.cast_add, Nat.cast_one] using this
    have h3 : ∑ j ∈ Finset.range 11, ((j + 1 : ℝ)) ^ (-σ₀) =
        1 + (2 : ℝ) ^ (-σ₀) + (3 : ℝ) ^ (-σ₀) + (4 : ℝ) ^ (-σ₀) + (5 : ℝ) ^ (-σ₀) +
        (6 : ℝ) ^ (-σ₀) + (7 : ℝ) ^ (-σ₀) + (8 : ℝ) ^ (-σ₀) + (9 : ℝ) ^ (-σ₀) +
        (10 : ℝ) ^ (-σ₀) + (11 : ℝ) ^ (-σ₀) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num
    linarith
  have h12n : ‖(((11 : ℕ) + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ (12 : ℝ) ^ (-σ₀) := by
    rw [show (((11 : ℕ) + 1 : ℝ) : ℂ) = (((12 : ℕ) : ℝ) : ℂ) by norm_num]
    simpa only [Nat.cast_ofNat] using hterm 12 (by norm_num)
  have hs1_ge : t_lo ≤ ‖s - 1‖ := by
    have h1 := Complex.abs_im_le_norm (s - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
    rw [abs_of_pos (by linarith)] at h1
    linarith
  have hw : ‖(((11 : ℕ) + 1 : ℝ) : ℂ) / (s - 1) + 1 / 2 + s / (12 * (((11 : ℕ) + 1 : ℝ) : ℂ))‖ ≤
      12 / t_lo + 1 / 2 + S0 / 144 := by
    have hc12 : (((11 : ℕ) + 1 : ℝ) : ℂ) = 12 := by norm_num
    have hc144 : (12 : ℂ) * 12 = 144 := by norm_num
    rw [hc12, hc144]
    have h1 : ‖(12 : ℂ) / (s - 1)‖ ≤ 12 / t_lo := by
      rw [norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_left (by norm_num) ht_lo hs1_ge
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h3 : ‖s / 144‖ ≤ S0 / 144 := by
      rw [norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right hn0 (by norm_num)
    calc ‖(12 : ℂ) / (s - 1) + 1 / 2 + s / 144‖
        ≤ ‖(12 : ℂ) / (s - 1) + 1 / 2‖ + ‖s / 144‖ := norm_add_le _ _
      _ ≤ ‖(12 : ℂ) / (s - 1)‖ + ‖(1 / 2 : ℂ)‖ + ‖s / 144‖ := by
          linarith [norm_add_le ((12 : ℂ) / (s - 1)) (1 / 2)]
      _ ≤ 12 / t_lo + 1 / 2 + S0 / 144 := by linarith
  have h12w : ‖(((11 : ℕ) + 1 : ℝ) : ℂ) ^ (-s) *
      ((((11 : ℕ) + 1 : ℝ) : ℂ) / (s - 1) + 1 / 2 + s / (12 * (((11 : ℕ) + 1 : ℝ) : ℂ)))‖ ≤
      (12 : ℝ) ^ (-σ₀) * (12 / t_lo + 1 / 2 + S0 / 144) := by
    rw [norm_mul]
    exact mul_le_mul h12n hw (norm_nonneg _) (by positivity)
  have htail : ‖(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail 11 s‖ ≤
      (S0 * S1 * S2 * S3) / (720 * (σ₀ + 3)) * ((12 : ℝ) ^ (-σ₀) / 1728) := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hprod : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ S0 * S1 * S2 * S3 := by
      have p01 := mul_le_mul hn0 hn1 (norm_nonneg _) hS0
      have p23 := mul_le_mul hn2 hn3 (norm_nonneg _) hS2
      have := mul_le_mul p01 p23 (by positivity) (by positivity)
      linarith
    have hc12 : ‖cTerm4Tail 11 s‖ ≤ (1 / (30 * (σ₀ + 3))) * ((12 : ℝ) ^ (-σ₀) / 1728) := by
      have h1 := norm_cTerm4Tail_le 11 hs_pos
      have h12cast : ((11 : ℕ) + 1 : ℝ) = 12 := by norm_num
      rw [h12cast] at h1
      have h12s : (12 : ℝ) ^ (-(σ₀ + 3)) = (12 : ℝ) ^ (-σ₀) / 1728 := by
        rw [show -(σ₀ + 3 : ℝ) = -σ₀ + (-3) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 12)]
        norm_num [Real.rpow_neg]
        ring
      calc ‖cTerm4Tail 11 s‖
          ≤ (1 / (30 * (s.re + 3))) * (12 : ℝ) ^ (-(s.re + 3)) := h1
        _ ≤ (1 / (30 * (σ₀ + 3))) * (12 : ℝ) ^ (-(σ₀ + 3)) := by
            apply mul_le_mul
            · exact one_div_le_one_div_of_le (by linarith) (by linarith)
            · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            · positivity
            · positivity
        _ = (1 / (30 * (σ₀ + 3))) * ((12 : ℝ) ^ (-σ₀) / 1728) := by rw [h12s]
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 24))
      hc12 (norm_nonneg _) (by positivity)
    have heq : S0 * S1 * S2 * S3 / 24 * (1 / (30 * (σ₀ + 3)) * ((12 : ℝ) ^ (-σ₀) / 1728)) =
        S0 * S1 * S2 * S3 / (720 * (σ₀ + 3)) * ((12 : ℝ) ^ (-σ₀) / 1728) := by
      have hne : σ₀ + 3 ≠ 0 := by linarith
      field_simp [hne]; ring
    linarith
  have ht1 := norm_sub_le ((∑ j ∈ Finset.range 11, ((j + 1 : ℝ) : ℂ) ^ (-s)) +
      (((11 : ℕ) + 1 : ℝ) : ℂ) ^ (-s) *
        ((((11 : ℕ) + 1 : ℝ) : ℂ) / (s - 1) + 1 / 2 + s / (12 * (((11 : ℕ) + 1 : ℝ) : ℂ))))
      ((s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail 11 s)
  have ht2 := norm_add_le (∑ j ∈ Finset.range 11, ((j + 1 : ℝ) : ℂ) ^ (-s))
      ((((11 : ℕ) + 1 : ℝ) : ℂ) ^ (-s) *
        ((((11 : ℕ) + 1 : ℝ) : ℂ) / (s - 1) + 1 / 2 + s / (12 * (((11 : ℕ) + 1 : ℝ) : ℂ))))
  linarith


/- Generalized Two-Zero Jensen Engine at c = 1 + i t₀ and One-Zero Engine at c = 1/2 + i t₀ -/

private lemma jensen_two_zeros_lower_bound_c1 {t₀ R P₀ : ℝ}
    (hP₀ : 0 < P₀) (hR_pos : 0 < R) (hRt : R < t₀)
    {ρ₁ ρ₂ : ℂ} (hne : ρ₁ ≠ ρ₂)
    (hρ1_im : 0 < ρ₁.im) (hρ2_im : 0 < ρ₂.im)
    (hρ1_nec : ρ₁ ≠ ⟨1, t₀⟩) (hρ2_nec : ρ₂ ≠ ⟨1, t₀⟩)
    (hd1_lt : ‖ρ₁ - ⟨1, t₀⟩‖ < R) (hd2_lt : ‖ρ₂ - ⟨1, t₀⟩‖ < R)
    (hprod_le : ‖ρ₁ - ⟨1, t₀⟩‖ * ‖ρ₂ - ⟨1, t₀⟩‖ ≤ P₀)
    (hρ1_0 : riemannZeta ρ₁ = 0) (hρ2_0 : riemannZeta ρ₂ = 0)
    (hc_ne : completedRiemannZeta ⟨1, t₀⟩ ≠ 0) :
    Real.log (R ^ 2 / P₀) ≤
      Real.circleAverage (fun z ↦ Real.log ‖completedRiemannZeta z‖) ⟨1, t₀⟩ R -
        Real.log ‖completedRiemannZeta ⟨1, t₀⟩‖ := by
  let c : ℂ := ⟨1, t₀⟩
  have hana : AnalyticOnNhd ℂ completedRiemannZeta (closedBall c |R|) :=
    analyticOnNhd_completedRiemannZeta hR_pos.le (by simpa [c] using hRt)
  have hjensen := hana.circleAverage_log_norm hR_pos.ne' hc_ne
  have hsub_eq : Real.circleAverage (fun z ↦ Real.log ‖completedRiemannZeta z‖) c R -
      Real.log ‖completedRiemannZeta c‖ =
      ∑ᶠ u, (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) *
        Real.log (R * ‖c - u‖⁻¹) := by
    linarith [hjensen]
  rw [hsub_eq]
  have hcomp1 : completedRiemannZeta ρ₁ = 0 := by
    have h0 : ρ₁ ≠ 0 := fun h => by rw [h] at hρ1_im; simp at hρ1_im
    rw [riemannZeta_def_of_ne_zero h0] at hρ1_0
    exact (div_eq_zero_iff.mp hρ1_0).resolve_right (gammaR_ne_zero_of_im_ne_zero hρ1_im.ne')
  have hcomp2 : completedRiemannZeta ρ₂ = 0 := by
    have h0 : ρ₂ ≠ 0 := fun h => by rw [h] at hρ2_im; simp at hρ2_im
    rw [riemannZeta_def_of_ne_zero h0] at hρ2_0
    exact (div_eq_zero_iff.mp hρ2_0).resolve_right (gammaR_ne_zero_of_im_ne_zero hρ2_im.ne')
  have hρ1_mem : ρ₁ ∈ closedBall c |R| := by
    rw [mem_closedBall, dist_eq_norm, abs_of_pos hR_pos]; exact hd1_lt.le
  have hρ2_mem : ρ₂ ∈ closedBall c |R| := by
    rw [mem_closedBall, dist_eq_norm, abs_of_pos hR_pos]; exact hd2_lt.le
  have hc_mem : c ∈ closedBall c |R| := by simp
  have hord_c : analyticOrderAt completedRiemannZeta c = 0 :=
    (hana c hc_mem).analyticOrderAt_eq_zero.mpr hc_ne
  have hord_ne_top : ∀ u ∈ closedBall c |R|, analyticOrderAt completedRiemannZeta u ≠ ⊤ :=
    fun u hu => hana.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c |R|).isPreconnected
      hc_mem hu (by rw [hord_c]; exact WithTop.coe_ne_top)
  have hdiv_ge_one : ∀ u ∈ closedBall c |R|, completedRiemannZeta u = 0 →
      (1 : ℝ) ≤ (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) := by
    intro u hu hu0
    have hpos : (0 : ℕ∞) < analyticOrderAt completedRiemannZeta u := by
      have hne0 : analyticOrderAt completedRiemannZeta u ≠ 0 := fun h0 =>
        ((hana u hu).analyticOrderAt_eq_zero.mp h0) hu0
      exact pos_iff_ne_zero.mpr hne0
    have hnetop := hord_ne_top u hu
    rw [MeromorphicOn.divisor_apply hana.meromorphicOn hu, (hana u hu).meromorphicOrderAt_eq]
    have hnat : 1 ≤ (analyticOrderAt completedRiemannZeta u).toNat := by
      cases hh : analyticOrderAt completedRiemannZeta u with
      | top => exact absurd hh hnetop
      | coe n =>
        simp only [ENat.toNat_natCast]
        rw [hh] at hpos
        exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hpos.ne')
    have hcast : ((analyticOrderAt completedRiemannZeta u).map (Nat.cast : ℕ → ℤ)).untop₀ =
        ((analyticOrderAt completedRiemannZeta u).toNat : ℤ) := by
      cases hh : analyticOrderAt completedRiemannZeta u with
      | top => exact absurd hh hnetop
      | coe n => simp
    rw [hcast]
    exact_mod_cast hnat
  have hfin : (Function.support fun u ↦
      (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) *
        Real.log (R * ‖c - u‖⁻¹)).Finite := by
    have hs := (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|)).finiteSupport
      (isCompact_closedBall c |R|)
    exact hs.subset fun u hu => by
      simp only [Function.mem_support, ne_eq] at hu ⊢
      intro h0; apply hu; simp [h0]
  have hterm_nn : ∀ u, 0 ≤ (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) *
      Real.log (R * ‖c - u‖⁻¹) := by
    intro u
    by_cases hu : u ∈ closedBall c |R|
    · by_cases huc : u = c
      · subst huc
        rw [MeromorphicOn.divisor_apply hana.meromorphicOn hc_mem,
          (hana c hc_mem).meromorphicOrderAt_eq, hord_c]
        simp
      · have hdiv_nn : (0 : ℝ) ≤ (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) := by
          rw [MeromorphicOn.divisor_apply hana.meromorphicOn hu, (hana u hu).meromorphicOrderAt_eq]
          cases analyticOrderAt completedRiemannZeta u with
          | top => simp
          | coe n => simp
        have hnorm_pos : 0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm huc))
        have hnorm_le : ‖c - u‖ ≤ R := by
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev, abs_of_pos hR_pos] at hu
          exact hu
        have hge1 : 1 ≤ R * ‖c - u‖⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hnorm_pos]; exact hnorm_le
        exact mul_nonneg hdiv_nn (Real.log_nonneg hge1)
    · have h0 : MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u = 0 :=
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
      simp [h0]
  have hsum_ge :
      (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) ρ₁ : ℝ) *
        Real.log (R * ‖c - ρ₁‖⁻¹) +
      (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) ρ₂ : ℝ) *
        Real.log (R * ‖c - ρ₂‖⁻¹) ≤
      ∑ᶠ u, (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) *
        Real.log (R * ‖c - u‖⁻¹) := by
    let g : ℂ → ℝ := fun u =>
      (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) *
        Real.log (R * ‖c - u‖⁻¹)
    change g ρ₁ + g ρ₂ ≤ ∑ᶠ u, g u
    rw [finsum_eq_sum _ hfin, ← Finset.sum_pair hne]
    have h2 : ∑ u ∈ ({ρ₁, ρ₂} : Finset ℂ), g u =
        ∑ u ∈ ({ρ₁, ρ₂} : Finset ℂ) ∩ hfin.toFinset, g u := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro u hu_mem hu_not
      have hu_notS : u ∉ hfin.toFinset := fun hh => hu_not (Finset.mem_inter.mpr ⟨hu_mem, hh⟩)
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hu_notS
      exact hu_notS
    rw [h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun u _ _ => hterm_nn u)
  have hpos1 : 0 < ‖c - ρ₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hρ1_nec))
  have hpos2 : 0 < ‖c - ρ₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hρ2_nec))
  have hlog1_nn : 0 ≤ Real.log (R * ‖c - ρ₁‖⁻¹) := by
    rw [← div_eq_mul_inv]
    exact Real.log_nonneg ((one_le_div hpos1).mpr (by rw [norm_sub_rev]; exact hd1_lt.le))
  have hlog2_nn : 0 ≤ Real.log (R * ‖c - ρ₂‖⁻¹) := by
    rw [← div_eq_mul_inv]
    exact Real.log_nonneg ((one_le_div hpos2).mpr (by rw [norm_sub_rev]; exact hd2_lt.le))
  have hd1 := hdiv_ge_one ρ₁ hρ1_mem hcomp1
  have hd2 := hdiv_ge_one ρ₂ hρ2_mem hcomp2
  have ht1 : Real.log (R * ‖c - ρ₁‖⁻¹) ≤
      (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) ρ₁ : ℝ) *
        Real.log (R * ‖c - ρ₁‖⁻¹) := by
    calc Real.log (R * ‖c - ρ₁‖⁻¹) = 1 * Real.log (R * ‖c - ρ₁‖⁻¹) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hd1 hlog1_nn
  have ht2 : Real.log (R * ‖c - ρ₂‖⁻¹) ≤
      (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) ρ₂ : ℝ) *
        Real.log (R * ‖c - ρ₂‖⁻¹) := by
    calc Real.log (R * ‖c - ρ₂‖⁻¹) = 1 * Real.log (R * ‖c - ρ₂‖⁻¹) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hd2 hlog2_nn
  have hlog_add : Real.log (R ^ 2 / P₀) ≤ Real.log (R * ‖c - ρ₁‖⁻¹) + Real.log (R * ‖c - ρ₂‖⁻¹) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    have hprod_eq : (R * ‖c - ρ₁‖⁻¹) * (R * ‖c - ρ₂‖⁻¹) = R ^ 2 / (‖ρ₁ - c‖ * ‖ρ₂ - c‖) := by
      rw [norm_sub_rev c ρ₁, norm_sub_rev c ρ₂, div_eq_mul_inv, mul_inv]; ring
    rw [hprod_eq]
    have hpos_prod : 0 < ‖ρ₁ - c‖ * ‖ρ₂ - c‖ := by
      rw [norm_sub_rev ρ₁ c, norm_sub_rev ρ₂ c]; exact mul_pos hpos1 hpos2
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hpos_prod hprod_le)
  linarith

private lemma jensen_disk_two_zeros_c1 {t₀ R P₀ M₁ M₂ M₃ M₄ M₅ M₆ M₇ zc : ℝ}
    (hP₀ : 0 < P₀) (hR_ge : 2 ≤ R) (hRt : R + 2 ≤ t₀) (ht_ge : 14 ≤ t₀)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃) (hM₄ : 0 < M₄)
    (hM₅ : 0 < M₅) (hM₆ : 0 < M₆) (hM₇ : 0 < M₇) (hzc : 0 < zc)
    (hζ_c : zc ≤ ‖riemannZeta ⟨1, t₀⟩‖)
    (hζ₁ : ∀ θ ∈ Icc (-Real.pi / 4) (Real.pi / 4),
      ‖riemannZeta (circleReflC1 t₀ R θ)‖ ≤ M₁)
    (hζ₂ : ∀ θ ∈ Icc (-3 * Real.pi / 8) (3 * Real.pi / 8),
      Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleReflC1 t₀ R θ)‖ ≤ M₂)
    (hζ₃ : ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2),
      3 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleReflC1 t₀ R θ)‖ ≤ M₃)
    (hζ₄ : ∀ θ ∈ Icc (-9 * Real.pi / 16) (9 * Real.pi / 16),
      Real.pi / 2 ≤ |θ| → ‖riemannZeta (circleReflC1 t₀ R θ)‖ ≤ M₄)
    (hζ₅ : ∀ θ ∈ Icc (-5 * Real.pi / 8) (5 * Real.pi / 8),
      9 * Real.pi / 16 ≤ |θ| → ‖riemannZeta (circleReflC1 t₀ R θ)‖ ≤ M₅)
    (hζ₆ : ∀ θ ∈ Icc (-3 * Real.pi / 4) (3 * Real.pi / 4),
      5 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleReflC1 t₀ R θ)‖ ≤ M₆)
    (hζ₇ : ∀ θ ∈ Icc (-Real.pi) Real.pi,
      3 * Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleReflC1 t₀ R θ)‖ ≤ M₇)
    (hbound :
      ((IubC1 R - 1 / 2) / 2) * (Real.log (t₀ / 2) - Real.log Real.pi) +
      ((1 / 8) + (3 / 4) * (R / 2) * (2 / Real.pi) + (3 / 2) * (R / 2) ^ 2 * (1 / 2) +
        (R / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((t₀ - R) / 2) ^ 2) +
      (1 / 4) * (Real.log (t₀ / 2) - (1 / 2) * Real.log ((t₀ / 2) ^ 2 - (R / 2) ^ 2)) +
      (IubC1 R + 1) / (4 * ((t₀ - R) / 2)) +
      (1 / 2) * Real.exp (-Real.pi * t₀) +
      ((1 / 4) * Real.log M₁ + (1 / 8) * Real.log M₂ + (1 / 8) * Real.log M₃ +
        (1 / 16) * Real.log M₄ + (1 / 16) * Real.log M₅ + (1 / 8) * Real.log M₆ +
        (1 / 4) * Real.log M₇) -
      Real.log zc < Real.log (R ^ 2 / P₀))
    {ρ₁ ρ₂ : ℂ} (hne : ρ₁ ≠ ρ₂)
    (hρ1_im : 0 < ρ₁.im) (hρ2_im : 0 < ρ₂.im)
    (hρ1_nec : ρ₁ ≠ ⟨1, t₀⟩) (hρ2_nec : ρ₂ ≠ ⟨1, t₀⟩)
    (hd1_lt : ‖ρ₁ - ⟨1, t₀⟩‖ < R) (hd2_lt : ‖ρ₂ - ⟨1, t₀⟩‖ < R)
    (hprod_le : ‖ρ₁ - ⟨1, t₀⟩‖ * ‖ρ₂ - ⟨1, t₀⟩‖ ≤ P₀)
    (hρ1_0 : riemannZeta ρ₁ = 0) (hρ2_0 : riemannZeta ρ₂ = 0) :
    False := by
  let c : ℂ := ⟨1, t₀⟩
  have hR_pos : 0 < R := by linarith
  have hRt' : R < t₀ := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc0 : c ≠ 0 := fun heq => by have := congrArg Complex.im heq; simp [c] at this; linarith
  have hzc_ne : riemannZeta c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hzc hζ_c)
  have hgc_ne : Complex.Gammaℝ c ≠ 0 := gammaR_ne_zero_of_im_ne_zero (by simp [c]; linarith)
  have hcc_eq : completedRiemannZeta c = riemannZeta c * Complex.Gammaℝ c := by
    rw [riemannZeta_def_of_ne_zero hc0, div_mul_cancel₀ _ hgc_ne]
  have hc_ne : completedRiemannZeta c ≠ 0 := by rw [hcc_eq]; exact mul_ne_zero hzc_ne hgc_ne
  have hlb := jensen_two_zeros_lower_bound_c1 hP₀ hR_pos hRt' hne hρ1_im hρ2_im hρ1_nec hρ2_nec
    hd1_lt hd2_lt hprod_le hρ1_0 hρ2_0 hc_ne
  let gL : ℝ → ℝ := fun θ => Real.log ‖completedRiemannZeta (circleMap c R θ)‖
  have havg_eq : Real.circleAverage (fun z ↦ Real.log ‖completedRiemannZeta z‖) c R =
      (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), gL θ := by
    rw [Real.circleAverage_eq_integral_add (-Real.pi), smul_eq_mul]
    congr 1
    change ∫ θ in (0 : ℝ)..(2 * Real.pi), gL (θ + (-Real.pi)) = _
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> ring
  rw [havg_eq] at hlb
  have hlog_c := log_norm_completedRiemannZeta_eq (s := c) (by simp [c]; linarith) hzc_ne
  have hfin_zeros : {θ ∈ Icc (-Real.pi) Real.pi |
      riemannZeta (circleReflC1 t₀ R θ) = 0}.Finite :=
    finite_zeros_on_circle_c1 hR_pos hRt' hc_ne
  have hgL_int : ∀ a b : ℝ, -Real.pi ≤ a → a ≤ b → b ≤ Real.pi →
      IntervalIntegrable gL volume a b :=
    jensen_circle_gL_int_c1 hR_pos hRt'
  let P : ℝ → ℝ := fun θ =>
    -((circleReflC1 t₀ R θ).re - 1) / 2 * Real.log Real.pi +
      (Real.log ‖Complex.Gamma (circleReflC1 t₀ R θ / 2)‖ -
        Real.log ‖Complex.Gamma (c / 2)‖)
  obtain ⟨hP_int_raw, hP_ub⟩ := jensen_circle_P_c1_int_and_ub hR_ge hRt ht_ge
  have hP_int : ∀ a b : ℝ, IntervalIntegrable P volume a b := hP_int_raw
  let F : ℝ → ℝ := fun θ => gL θ - Real.log ‖completedRiemannZeta c‖
  have hpiece : ∀ a b M : ℝ, -Real.pi ≤ a → a ≤ b → b ≤ Real.pi → 0 < M →
      (∀ θ ∈ Icc a b, ‖riemannZeta (circleReflC1 t₀ R θ)‖ ≤ M) →
      ∫ θ in a..b, F θ ≤ (∫ θ in a..b, P θ) + (b - a) * (Real.log M - Real.log zc) := by
    intro a b M ha hab hb hM hMb
    have hconst_int : (∫ θ in a..b, P θ) + (b - a) * (Real.log M - Real.log zc) =
        ∫ θ in a..b, (P θ + (Real.log M - Real.log zc)) := by
      rw [intervalIntegral.integral_add (hP_int a b) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst_int]
    apply intervalIntegral.integral_mono_ae_restrict hab
      ((hgL_int a b ha hab hb).sub intervalIntegrable_const)
      ((hP_int a b).add intervalIntegrable_const)
    have hmeas0 : volume ({θ ∈ Icc (-Real.pi) Real.pi |
        riemannZeta (circleReflC1 t₀ R θ) = 0}) = 0 := hfin_zeros.measure_zero volume
    have hae_ne : ∀ᵐ θ ∂(volume.restrict (Icc a b)),
        θ ∉ {θ ∈ Icc (-Real.pi) Real.pi | riemannZeta (circleReflC1 t₀ R θ) = 0} := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hae0 : ∀ᵐ θ ∂volume, θ ∉ {θ ∈ Icc (-Real.pi) Real.pi |
          riemannZeta (circleReflC1 t₀ R θ) = 0} := by
        rw [ae_iff]; convert hmeas0 using 2; ext θ; simp [and_assoc]
      filter_upwards [hae0] with θ hθ _ using hθ
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with θ hθ_icc hθ_notz
    have hθ_full : θ ∈ Icc (-Real.pi) Real.pi := ⟨by linarith [hθ_icc.1], by linarith [hθ_icc.2]⟩
    have hzs : riemannZeta (circleReflC1 t₀ R θ) ≠ 0 := fun hz => hθ_notz ⟨hθ_full, hz⟩
    have him_pos : 0 < (circleReflC1 t₀ R θ).im := by
      simp only [circleReflC1]; nlinarith [Real.neg_one_le_sin θ]
    have hfac := log_norm_completedRiemannZeta_eq him_pos hzs
    have hlogM : Real.log ‖riemannZeta (circleReflC1 t₀ R θ)‖ ≤ Real.log M :=
      Real.log_le_log (norm_pos_iff.mpr hzs) (hMb θ hθ_icc)
    have hlogzc : Real.log zc ≤ Real.log ‖riemannZeta c‖ := Real.log_le_log hzc hζ_c
    have hrefl : ‖completedRiemannZeta (circleMap c R θ)‖ =
        ‖completedRiemannZeta (circleReflC1 t₀ R θ)‖ :=
      norm_completedRiemannZeta_circleReflC1 hR_pos hRt'
    dsimp only [F, gL, P]
    rw [hrefl, hfac, hlog_c]
    have hpi_sub : -((circleReflC1 t₀ R θ).re / 2) * Real.log Real.pi - -(c.re / 2) * Real.log Real.pi =
        -((circleReflC1 t₀ R θ).re - 1) / 2 * Real.log Real.pi := by simp only [c]; ring
    linarith only [hpi_sub, hlogM, hlogzc]
  have hp1 := hpiece (-Real.pi) (-3 * Real.pi / 4) M₇ le_rfl (by linarith only [hpi]) (by linarith only [hpi]) hM₇
    (fun θ hθ => hζ₇ θ ⟨hθ.1, by linarith only [hθ.2, hpi]⟩
      (by rw [abs_of_nonpos (by linarith only [hθ.2, hpi])]; linarith only [hθ.2]))
  have hp2 := hpiece (-3 * Real.pi / 4) (-5 * Real.pi / 8) M₆ (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]) hM₆
    (fun θ hθ => hζ₆ θ ⟨hθ.1, by linarith only [hθ.2, hpi]⟩
      (by rw [abs_of_nonpos (by linarith only [hθ.2, hpi])]; linarith only [hθ.2]))
  have hp3 := hpiece (-5 * Real.pi / 8) (-9 * Real.pi / 16) M₅ (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]) hM₅
    (fun θ hθ => hζ₅ θ ⟨hθ.1, by linarith only [hθ.2, hpi]⟩
      (by rw [abs_of_nonpos (by linarith only [hθ.2, hpi])]; linarith only [hθ.2]))
  have hp4 := hpiece (-9 * Real.pi / 16) (-Real.pi / 2) M₄ (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]) hM₄
    (fun θ hθ => hζ₄ θ ⟨hθ.1, by linarith only [hθ.2, hpi]⟩
      (by rw [abs_of_nonpos (by linarith only [hθ.2, hpi])]; linarith only [hθ.2]))
  have hp5 := hpiece (-Real.pi / 2) (-3 * Real.pi / 8) M₃ (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]) hM₃
    (fun θ hθ => hζ₃ θ ⟨hθ.1, by linarith only [hθ.2, hpi]⟩
      (by rw [abs_of_nonpos (by linarith only [hθ.2, hpi])]; linarith only [hθ.2]))
  have hp6 := hpiece (-3 * Real.pi / 8) (-Real.pi / 4) M₂ (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]) hM₂
    (fun θ hθ => hζ₂ θ ⟨hθ.1, by linarith only [hθ.2, hpi]⟩
      (by rw [abs_of_nonpos (by linarith only [hθ.2, hpi])]; linarith only [hθ.2]))
  have hp7 := hpiece (-Real.pi / 4) (Real.pi / 4) M₁ (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]) hM₁ hζ₁
  have hp8 := hpiece (Real.pi / 4) (3 * Real.pi / 8) M₂ (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]) hM₂
    (fun θ hθ => hζ₂ θ ⟨by linarith only [hθ.1, hpi], hθ.2⟩
      (by rw [abs_of_nonneg (by linarith only [hθ.1, hpi])]; linarith only [hθ.1]))
  have hp9 := hpiece (3 * Real.pi / 8) (Real.pi / 2) M₃ (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]) hM₃
    (fun θ hθ => hζ₃ θ ⟨by linarith only [hθ.1, hpi], hθ.2⟩
      (by rw [abs_of_nonneg (by linarith only [hθ.1, hpi])]; linarith only [hθ.1]))
  have hp10 := hpiece (Real.pi / 2) (9 * Real.pi / 16) M₄ (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]) hM₄
    (fun θ hθ => hζ₄ θ ⟨by linarith only [hθ.1, hpi], hθ.2⟩
      (by rw [abs_of_nonneg (by linarith only [hθ.1, hpi])]; linarith only [hθ.1]))
  have hp11 := hpiece (9 * Real.pi / 16) (5 * Real.pi / 8) M₅ (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]) hM₅
    (fun θ hθ => hζ₅ θ ⟨by linarith only [hθ.1, hpi], hθ.2⟩
      (by rw [abs_of_nonneg (by linarith only [hθ.1, hpi])]; linarith only [hθ.1]))
  have hp12 := hpiece (5 * Real.pi / 8) (3 * Real.pi / 4) M₆ (by linarith only [hpi]) (by linarith only [hpi]) (by linarith only [hpi]) hM₆
    (fun θ hθ => hζ₆ θ ⟨by linarith only [hθ.1, hpi], hθ.2⟩
      (by rw [abs_of_nonneg (by linarith only [hθ.1, hpi])]; linarith only [hθ.1]))
  have hp13 := hpiece (3 * Real.pi / 4) Real.pi M₇ (by linarith only [hpi]) (by linarith only [hpi]) le_rfl hM₇
    (fun θ hθ => hζ₇ θ ⟨by linarith only [hθ.1, hpi], hθ.2⟩
      (by rw [abs_of_nonneg (by linarith only [hθ.1, hpi])]; linarith only [hθ.1]))
  have hF_int : ∀ a b : ℝ, -Real.pi ≤ a → a ≤ b → b ≤ Real.pi →
      IntervalIntegrable F volume a b := fun a b ha hab hb =>
    (hgL_int a b ha hab hb).sub intervalIntegrable_const
  have hF_sum := integral_split13 F hF_int
  have hP_sum := integral_split13 P (fun a b _ _ _ => hP_int a b)
  have hsum13 : ∫ θ in (-Real.pi)..(Real.pi), F θ ≤
      (∫ θ in (-Real.pi)..(Real.pi), P θ) +
      (2 * Real.pi) * ((1 / 4) * Real.log M₁ + (1 / 8) * Real.log M₂ + (1 / 8) * Real.log M₃ +
        (1 / 16) * Real.log M₄ + (1 / 16) * Real.log M₅ + (1 / 8) * Real.log M₆ +
        (1 / 4) * Real.log M₇ - Real.log zc) := by
    have halg : (-3 * Real.pi / 4 - -Real.pi) * (Real.log M₇ - Real.log zc) +
        (-5 * Real.pi / 8 - -3 * Real.pi / 4) * (Real.log M₆ - Real.log zc) +
        (-9 * Real.pi / 16 - -5 * Real.pi / 8) * (Real.log M₅ - Real.log zc) +
        (-Real.pi / 2 - -9 * Real.pi / 16) * (Real.log M₄ - Real.log zc) +
        (-3 * Real.pi / 8 - -Real.pi / 2) * (Real.log M₃ - Real.log zc) +
        (-Real.pi / 4 - -3 * Real.pi / 8) * (Real.log M₂ - Real.log zc) +
        (Real.pi / 4 - -Real.pi / 4) * (Real.log M₁ - Real.log zc) +
        (3 * Real.pi / 8 - Real.pi / 4) * (Real.log M₂ - Real.log zc) +
        (Real.pi / 2 - 3 * Real.pi / 8) * (Real.log M₃ - Real.log zc) +
        (9 * Real.pi / 16 - Real.pi / 2) * (Real.log M₄ - Real.log zc) +
        (5 * Real.pi / 8 - 9 * Real.pi / 16) * (Real.log M₅ - Real.log zc) +
        (3 * Real.pi / 4 - 5 * Real.pi / 8) * (Real.log M₆ - Real.log zc) +
        (Real.pi - 3 * Real.pi / 4) * (Real.log M₇ - Real.log zc) =
        (2 * Real.pi) * ((1 / 4) * Real.log M₁ + (1 / 8) * Real.log M₂ + (1 / 8) * Real.log M₃ +
          (1 / 16) * Real.log M₄ + (1 / 16) * Real.log M₅ + (1 / 8) * Real.log M₆ +
          (1 / 4) * Real.log M₇ - Real.log zc) := by ring
    exact sum13_le hF_sum hP_sum halg hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8 hp9 hp10 hp11 hp12 hp13
  have hF_le : (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), F θ ≤
      (2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..(Real.pi), P θ) +
      ((1 / 4) * Real.log M₁ + (1 / 8) * Real.log M₂ + (1 / 8) * Real.log M₃ +
        (1 / 16) * Real.log M₄ + (1 / 16) * Real.log M₅ + (1 / 8) * Real.log M₆ +
        (1 / 4) * Real.log M₇) - Real.log zc := by
    have hmul := mul_le_mul_of_nonneg_left hsum13 (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)
    rw [mul_add, inv_mul_cancel_left₀ (by positivity : (2 * Real.pi) ≠ 0)] at hmul
    linarith only [hmul]
  have hF_eq : (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..(Real.pi), F θ =
      (2 * Real.pi)⁻¹ * (∫ θ in (-Real.pi)..(Real.pi), gL θ) - Real.log ‖completedRiemannZeta c‖ := by
    dsimp only [F]
    rw [intervalIntegral.integral_sub (hgL_int _ _ le_rfl (by linarith) le_rfl) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_sub]
    have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [hsub, inv_mul_cancel_left₀ (by positivity : (2 * Real.pi) ≠ 0)]
  linarith only [hlb, hF_eq, hF_le, hP_ub, hbound]

private lemma jensen_one_zero_lower_bound_half {t₀ R r₀ : ℝ}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hRt : R < t₀)
    {ρ : ℂ} (hρ_ball : ‖ρ - (⟨1 / 2, t₀⟩ : ℂ)‖ ≤ r₀)
    (hρ0 : riemannZeta ρ = 0) (hc_ne : completedRiemannZeta ⟨1 / 2, t₀⟩ ≠ 0) :
    Real.log (R / r₀) ≤
      Real.circleAverage (fun z ↦ Real.log ‖completedRiemannZeta z‖) ⟨1 / 2, t₀⟩ R -
        Real.log ‖completedRiemannZeta ⟨1 / 2, t₀⟩‖ := by
  let c : ℂ := ⟨1 / 2, t₀⟩
  have hR_pos : 0 < R := lt_trans hr₀ hrR
  have hana : AnalyticOnNhd ℂ completedRiemannZeta (closedBall c |R|) :=
    analyticOnNhd_completedRiemannZeta hR_pos.le (by simpa [c] using hRt)
  have hjensen := hana.circleAverage_log_norm hR_pos.ne' hc_ne
  have hsub_eq : Real.circleAverage (fun z ↦ Real.log ‖completedRiemannZeta z‖) c R -
      Real.log ‖completedRiemannZeta c‖ =
      ∑ᶠ u, (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) *
        Real.log (R * ‖c - u‖⁻¹) := by
    linarith [hjensen]
  rw [hsub_eq]
  have hρ_im_pos : 0 < ρ.im := by
    have h1 := Complex.abs_im_le_norm (ρ - c)
    simp only [Complex.sub_im, c] at h1
    have h2 := (abs_le.mp (h1.trans hρ_ball)).1
    linarith
  have hcomp_ρ : completedRiemannZeta ρ = 0 := by
    have h0 : ρ ≠ 0 := fun h => by rw [h] at hρ_im_pos; simp at hρ_im_pos
    rw [riemannZeta_def_of_ne_zero h0] at hρ0
    exact (div_eq_zero_iff.mp hρ0).resolve_right (gammaR_ne_zero_of_im_ne_zero hρ_im_pos.ne')
  have hρ_nec : ρ ≠ c := fun h => hc_ne (by
    have h' : ρ = ⟨1 / 2, t₀⟩ := h
    rwa [← h'])
  have hρ_mem : ρ ∈ closedBall c |R| := by
    rw [mem_closedBall, dist_eq_norm, abs_of_pos hR_pos]
    exact hρ_ball.trans hrR.le
  have hc_mem : c ∈ closedBall c |R| := by simp
  have hord_c : analyticOrderAt completedRiemannZeta c = 0 :=
    (hana c hc_mem).analyticOrderAt_eq_zero.mpr hc_ne
  have hord_ne_top : ∀ u ∈ closedBall c |R|, analyticOrderAt completedRiemannZeta u ≠ ⊤ :=
    fun u hu => hana.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c |R|).isPreconnected
      hc_mem hu (by rw [hord_c]; exact WithTop.coe_ne_top)
  have hdiv_ge_one : (1 : ℝ) ≤ (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) ρ : ℝ) := by
    have hpos : (0 : ℕ∞) < analyticOrderAt completedRiemannZeta ρ := by
      have hne0 : analyticOrderAt completedRiemannZeta ρ ≠ 0 := fun h0 =>
        ((hana ρ hρ_mem).analyticOrderAt_eq_zero.mp h0) hcomp_ρ
      exact pos_iff_ne_zero.mpr hne0
    have hnetop := hord_ne_top ρ hρ_mem
    rw [MeromorphicOn.divisor_apply hana.meromorphicOn hρ_mem, (hana ρ hρ_mem).meromorphicOrderAt_eq]
    have hnat : 1 ≤ (analyticOrderAt completedRiemannZeta ρ).toNat := by
      cases hh : analyticOrderAt completedRiemannZeta ρ with
      | top => exact absurd hh hnetop
      | coe n =>
        simp only [ENat.toNat_natCast]
        rw [hh] at hpos
        exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hpos.ne')
    have hcast : ((analyticOrderAt completedRiemannZeta ρ).map (Nat.cast : ℕ → ℤ)).untop₀ =
        ((analyticOrderAt completedRiemannZeta ρ).toNat : ℤ) := by
      cases hh : analyticOrderAt completedRiemannZeta ρ with
      | top => exact absurd hh hnetop
      | coe n => simp
    rw [hcast]
    exact_mod_cast hnat
  have hfin : (Function.support fun u ↦
      (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) *
        Real.log (R * ‖c - u‖⁻¹)).Finite := by
    have hs := (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|)).finiteSupport
      (isCompact_closedBall c |R|)
    exact hs.subset fun u hu => by
      simp only [Function.mem_support, ne_eq] at hu ⊢
      intro h0; apply hu; simp [h0]
  have hterm_nn : ∀ u, 0 ≤ (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) *
      Real.log (R * ‖c - u‖⁻¹) := by
    intro u
    by_cases hu : u ∈ closedBall c |R|
    · by_cases huc : u = c
      · subst huc
        rw [MeromorphicOn.divisor_apply hana.meromorphicOn hc_mem,
          (hana c hc_mem).meromorphicOrderAt_eq, hord_c]
        simp
      · have hdiv_nn : (0 : ℝ) ≤ (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) := by
          rw [MeromorphicOn.divisor_apply hana.meromorphicOn hu, (hana u hu).meromorphicOrderAt_eq]
          cases analyticOrderAt completedRiemannZeta u with
          | top => simp
          | coe n => simp
        have hnorm_pos : 0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm huc))
        have hnorm_le : ‖c - u‖ ≤ R := by
          rw [mem_closedBall, dist_eq_norm, norm_sub_rev, abs_of_pos hR_pos] at hu; exact hu
        have hge1 : 1 ≤ R * ‖c - u‖⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hnorm_pos]; exact hnorm_le
        exact mul_nonneg hdiv_nn (Real.log_nonneg hge1)
    · have h0 : MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u = 0 :=
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
      simp [h0]
  have hsum_ge :
      (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) ρ : ℝ) *
        Real.log (R * ‖c - ρ‖⁻¹) ≤
      ∑ᶠ u, (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) *
        Real.log (R * ‖c - u‖⁻¹) := by
    let g : ℂ → ℝ := fun u =>
      (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) u : ℝ) *
        Real.log (R * ‖c - u‖⁻¹)
    change g ρ ≤ ∑ᶠ u, g u
    rw [finsum_eq_sum _ hfin]
    by_cases hmem : ρ ∈ hfin.toFinset
    · exact Finset.single_le_sum (fun u _ => hterm_nn u) hmem
    · have hg0 : g ρ = 0 := by
        rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hmem; exact hmem
      rw [hg0]
      exact Finset.sum_nonneg (fun u _ => hterm_nn u)
  have hpos1 : 0 < ‖c - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hρ_nec))
  have hle_r0 : ‖c - ρ‖ ≤ r₀ := by rw [norm_sub_rev]; exact hρ_ball
  have hlog_ge : Real.log (R / r₀) ≤ Real.log (R * ‖c - ρ‖⁻¹) := by
    rw [← div_eq_mul_inv]
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hR_pos.le hpos1 hle_r0)
  have hlog_nn : 0 ≤ Real.log (R / r₀) := Real.log_nonneg ((one_le_div hr₀).mpr hrR.le)
  have ht1 : Real.log (R / r₀) ≤
      (MeromorphicOn.divisor completedRiemannZeta (closedBall c |R|) ρ : ℝ) *
        Real.log (R * ‖c - ρ‖⁻¹) := by
    calc Real.log (R / r₀) = 1 * Real.log (R / r₀) := (one_mul _).symm
      _ ≤ _ := mul_le_mul hdiv_ge_one hlog_ge hlog_nn (by linarith)
  linarith

private lemma jensen_disk_one_zero_half {t₀ R r₀ M₁ M₂ M₃ M₄ zc : ℝ}
    (hr₀ : 0 < r₀) (hrR : r₀ < R) (hR_ge : 2 ≤ R) (hRt : R + 2 ≤ t₀)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃) (hM₄ : 0 < M₄) (hzc : 0 < zc)
    (hζ_c : zc ≤ ‖riemannZeta ⟨1 / 2, t₀⟩‖)
    (hζ₁ : ∀ θ ∈ Icc (-Real.pi / 4) (Real.pi / 4),
      ‖riemannZeta (circleMap ⟨1 / 2, t₀⟩ R θ)‖ ≤ M₁)
    (hζ₂ : ∀ θ ∈ Icc (-3 * Real.pi / 8) (3 * Real.pi / 8),
      Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleMap ⟨1 / 2, t₀⟩ R θ)‖ ≤ M₂)
    (hζ₃ : ∀ θ ∈ Icc (-7 * Real.pi / 16) (7 * Real.pi / 16),
      3 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleMap ⟨1 / 2, t₀⟩ R θ)‖ ≤ M₃)
    (hζ₄ : ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2),
      7 * Real.pi / 16 ≤ |θ| → ‖riemannZeta (circleMap ⟨1 / 2, t₀⟩ R θ)‖ ≤ M₄)
    (hbound :
      -(R / Real.pi) * Real.log Real.pi +
      ((R / Real.pi) * Real.log (t₀ / 2) +
        ((1 / 4) ^ 3 + 3 * (1 / 4) ^ 2 * (R / 2) * (2 / Real.pi) +
          3 * (1 / 4) * (R / 2) ^ 2 * (1 / 2) + (R / 2) ^ 3 * (4 / (3 * Real.pi))) /
            (6 * ((t₀ - R) / 2) ^ 2) +
        (1 / 4) * (1 / 4) * (Real.log (t₀ / 2) - (1 / 2) * Real.log ((t₀ / 2) ^ 2 - (R / 2) ^ 2)) +
        (R / Real.pi - 1 / 4) / (t₀ - R) + (1 / 4) * ((3 / 4) / (t₀ - R)) +
        (1 / 8) / (6 * (t₀ / 2) ^ 2) + (1 / 4) / t₀ +
        (1 / 2) * Real.exp (-Real.pi * t₀)) +
      ((1 / 2) * Real.log M₁ + (1 / 4) * Real.log M₂ + (1 / 8) * Real.log M₃ + (1 / 8) * Real.log M₄) -
      Real.log zc < Real.log (R / r₀))
    {ρ : ℂ} (hρ_ball : ‖ρ - (⟨1 / 2, t₀⟩ : ℂ)‖ ≤ r₀) :
    riemannZeta ρ ≠ 0 := by
  intro hρ0
  let c : ℂ := ⟨1 / 2, t₀⟩
  have hR_pos : 0 < R := by linarith
  have hRt' : R < t₀ := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc0 : c ≠ 0 := fun h => by have := congrArg Complex.im h; simp [c] at this; linarith
  have hzc_ne : riemannZeta c ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hzc hζ_c)
  have hgc_ne : Complex.Gammaℝ c ≠ 0 := gammaR_ne_zero_of_im_ne_zero (by simp [c]; linarith)
  have hcc_eq : completedRiemannZeta c = riemannZeta c * Complex.Gammaℝ c := by
    rw [riemannZeta_def_of_ne_zero hc0, div_mul_cancel₀ _ hgc_ne]
  have hc_ne : completedRiemannZeta c ≠ 0 := by rw [hcc_eq]; exact mul_ne_zero hzc_ne hgc_ne
  have hlb := jensen_one_zero_lower_bound_half hr₀ hrR hRt' hρ_ball hρ0 hc_ne
  rw [circleAverage_completedRiemannZeta_eq_half hR_pos hRt'] at hlb
  have hlog_c := log_norm_completedRiemannZeta_eq (s := c) (by simp [c]; linarith) hzc_ne
  have hfin_zeros : {θ ∈ Icc (-Real.pi / 2) (Real.pi / 2) |
      riemannZeta (circleMap c R θ) = 0}.Finite :=
    finite_zeros_on_semicircle hR_pos hRt' hc_ne
  let gL : ℝ → ℝ := fun θ => Real.log ‖completedRiemannZeta (circleMap c R θ)‖
  have hgL_int : ∀ a b : ℝ, -Real.pi / 2 ≤ a → a ≤ b → b ≤ Real.pi / 2 →
      IntervalIntegrable gL volume a b :=
    jensen_semicircle_gL_int hR_pos hRt'
  let P : ℝ → ℝ := fun θ =>
    -(R * Real.cos θ / 2) * Real.log Real.pi +
      (Real.log ‖Complex.Gamma (circleMap c R θ / 2)‖ - Real.log ‖Complex.Gamma (c / 2)‖)
  obtain ⟨hP_int, hP_ub⟩ := jensen_semicircle_P_int_and_ub hR_ge hRt
  have hpiece : ∀ a b M : ℝ, -Real.pi / 2 ≤ a → a ≤ b → b ≤ Real.pi / 2 → 0 < M →
      (∀ θ ∈ Icc a b, ‖riemannZeta (circleMap c R θ)‖ ≤ M) →
      ∫ θ in a..b, (gL θ - Real.log ‖completedRiemannZeta c‖) ≤
        (∫ θ in a..b, P θ) + (b - a) * (Real.log M - Real.log zc) := by
    intro a b M ha hab hb hM hMb
    have hconst_int : (∫ θ in a..b, P θ) + (b - a) * (Real.log M - Real.log zc) =
        ∫ θ in a..b, (P θ + (Real.log M - Real.log zc)) := by
      rw [intervalIntegral.integral_add (hP_int a b ha hab hb) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst_int]
    apply intervalIntegral.integral_mono_ae_restrict hab
      ((hgL_int a b ha hab hb).sub intervalIntegrable_const)
      ((hP_int a b ha hab hb).add intervalIntegrable_const)
    have hmeas0 : volume ({θ ∈ Icc (-Real.pi / 2) (Real.pi / 2) |
        riemannZeta (circleMap c R θ) = 0}) = 0 := hfin_zeros.measure_zero volume
    have hae_ne : ∀ᵐ θ ∂(volume.restrict (Icc a b)),
        θ ∉ {θ ∈ Icc (-Real.pi / 2) (Real.pi / 2) | riemannZeta (circleMap c R θ) = 0} := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hae0 : ∀ᵐ θ ∂volume, θ ∉ {θ ∈ Icc (-Real.pi / 2) (Real.pi / 2) |
          riemannZeta (circleMap c R θ) = 0} := by
        rw [ae_iff]; convert hmeas0 using 2; ext θ; simp [and_assoc]
      filter_upwards [hae0] with θ hθ _ using hθ
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with θ hθ_icc hθ_notz
    have hθ_full : θ ∈ Icc (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hθ_icc.1], by linarith [hθ_icc.2]⟩
    have hzs : riemannZeta (circleMap c R θ) ≠ 0 := fun hz => hθ_notz ⟨hθ_full, hz⟩
    have him_pos : 0 < (circleMap c R θ).im := by
      simp only [circleMap, c, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
      nlinarith [Real.neg_one_le_sin θ]
    have hfac := log_norm_completedRiemannZeta_eq him_pos hzs
    have hre_eq : (circleMap c R θ).re - c.re = R * Real.cos θ := by
      simp only [circleMap, c, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]; ring
    have hlogM : Real.log ‖riemannZeta (circleMap c R θ)‖ ≤ Real.log M :=
      Real.log_le_log (norm_pos_iff.mpr hzs) (hMb θ hθ_icc)
    have hlogzc : Real.log zc ≤ Real.log ‖riemannZeta c‖ := Real.log_le_log hzc hζ_c
    dsimp only [gL, P]
    rw [hfac, hlog_c]
    have hpi_sub : -((circleMap c R θ).re / 2) * Real.log Real.pi - -(c.re / 2) * Real.log Real.pi =
        -(R * Real.cos θ / 2) * Real.log Real.pi := by
      linear_combination -(Real.log Real.pi / 2) * hre_eq
    linarith only [hpi_sub, hlogM, hlogzc]
  have hp1 := hpiece (-Real.pi / 2) (-7 * Real.pi / 16) M₄ le_rfl (by linarith only [hpi_pos]) (by linarith only [hpi_pos]) hM₄
    (fun θ hθ => hζ₄ θ ⟨hθ.1, by linarith only [hθ.2, hpi_pos]⟩
      (by rw [abs_of_nonpos (by linarith only [hθ.2, hpi_pos])]; linarith only [hθ.2]))
  have hp2 := hpiece (-7 * Real.pi / 16) (-3 * Real.pi / 8) M₃ (by linarith only [hpi_pos]) (by linarith only [hpi_pos]) (by linarith only [hpi_pos]) hM₃
    (fun θ hθ => hζ₃ θ ⟨hθ.1, by linarith only [hθ.2, hpi_pos]⟩
      (by rw [abs_of_nonpos (by linarith only [hθ.2, hpi_pos])]; linarith only [hθ.2]))
  have hp3 := hpiece (-3 * Real.pi / 8) (-Real.pi / 4) M₂ (by linarith only [hpi_pos]) (by linarith only [hpi_pos]) (by linarith only [hpi_pos]) hM₂
    (fun θ hθ => hζ₂ θ ⟨hθ.1, by linarith only [hθ.2, hpi_pos]⟩
      (by rw [abs_of_nonpos (by linarith only [hθ.2, hpi_pos])]; linarith only [hθ.2]))
  have hp4 := hpiece (-Real.pi / 4) (Real.pi / 4) M₁ (by linarith only [hpi_pos]) (by linarith only [hpi_pos]) (by linarith only [hpi_pos]) hM₁ hζ₁
  have hp5 := hpiece (Real.pi / 4) (3 * Real.pi / 8) M₂ (by linarith only [hpi_pos]) (by linarith only [hpi_pos]) (by linarith only [hpi_pos]) hM₂
    (fun θ hθ => hζ₂ θ ⟨by linarith only [hθ.1, hpi_pos], hθ.2⟩
      (by rw [abs_of_nonneg (by linarith only [hθ.1, hpi_pos])]; linarith only [hθ.1]))
  have hp6 := hpiece (3 * Real.pi / 8) (7 * Real.pi / 16) M₃ (by linarith only [hpi_pos]) (by linarith only [hpi_pos]) (by linarith only [hpi_pos]) hM₃
    (fun θ hθ => hζ₃ θ ⟨by linarith only [hθ.1, hpi_pos], hθ.2⟩
      (by rw [abs_of_nonneg (by linarith only [hθ.1, hpi_pos])]; linarith only [hθ.1]))
  have hp7 := hpiece (7 * Real.pi / 16) (Real.pi / 2) M₄ (by linarith only [hpi_pos]) (by linarith only [hpi_pos]) le_rfl hM₄
    (fun θ hθ => hζ₄ θ ⟨by linarith only [hθ.1, hpi_pos], hθ.2⟩
      (by rw [abs_of_nonneg (by linarith only [hθ.1, hpi_pos])]; linarith only [hθ.1]))
  let F : ℝ → ℝ := fun θ => gL θ - Real.log ‖completedRiemannZeta c‖
  have hF_int : ∀ a b : ℝ, -Real.pi / 2 ≤ a → a ≤ b → b ≤ Real.pi / 2 →
      IntervalIntegrable F volume a b := fun a b ha hab hb =>
    (hgL_int a b ha hab hb).sub intervalIntegrable_const
  have hF_sum := integral_split7 F hF_int
  have hP_sum := integral_split7 P hP_int
  have hF_le : Real.pi⁻¹ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F θ ≤
      Real.pi⁻¹ * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), P θ) +
      ((1 / 2) * Real.log M₁ + (1 / 4) * Real.log M₂ + (1 / 8) * Real.log M₃ + (1 / 8) * Real.log M₄) -
      Real.log zc := by
    have hsum7 : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F θ ≤
        (∫ θ in (-Real.pi / 2)..(Real.pi / 2), P θ) +
        Real.pi * ((1 / 2) * Real.log M₁ + (1 / 4) * Real.log M₂ +
          (1 / 8) * Real.log M₃ + (1 / 8) * Real.log M₄ - Real.log zc) := by
      have halg : (-7 * Real.pi / 16 - -Real.pi / 2) * (Real.log M₄ - Real.log zc) +
          (-3 * Real.pi / 8 - -7 * Real.pi / 16) * (Real.log M₃ - Real.log zc) +
          (-Real.pi / 4 - -3 * Real.pi / 8) * (Real.log M₂ - Real.log zc) +
          (Real.pi / 4 - -Real.pi / 4) * (Real.log M₁ - Real.log zc) +
          (3 * Real.pi / 8 - Real.pi / 4) * (Real.log M₂ - Real.log zc) +
          (7 * Real.pi / 16 - 3 * Real.pi / 8) * (Real.log M₃ - Real.log zc) +
          (Real.pi / 2 - 7 * Real.pi / 16) * (Real.log M₄ - Real.log zc) =
          Real.pi * ((1 / 2) * Real.log M₁ + (1 / 4) * Real.log M₂ +
            (1 / 8) * Real.log M₃ + (1 / 8) * Real.log M₄ - Real.log zc) := by ring
      dsimp only [F] at hF_sum ⊢
      linarith only [hF_sum, hP_sum, hp1, hp2, hp3, hp4, hp5, hp6, hp7, halg]
    have hmul := mul_le_mul_of_nonneg_left hsum7 (inv_nonneg.mpr hpi_pos.le)
    rw [mul_add, inv_mul_cancel_left₀ hpi_pos.ne'] at hmul
    linarith only [hmul]
  have hF_eq : Real.pi⁻¹ * ∫ θ in (-Real.pi / 2)..(Real.pi / 2), F θ =
      Real.pi⁻¹ * (∫ θ in (-Real.pi / 2)..(Real.pi / 2), gL θ) - Real.log ‖completedRiemannZeta c‖ := by
    dsimp only [F]
    rw [intervalIntegral.integral_sub (hgL_int _ _ le_rfl (by linarith) le_rfl) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, mul_sub]
    have hsub : Real.pi / 2 - -Real.pi / 2 = Real.pi := by ring
    rw [hsub, inv_mul_cancel_left₀ hpi_pos.ne']
  linarith only [hlb, hF_eq, hF_le, hP_ub, hbound]


/- Uniform Shifted-Center c = 1 + i t₀ Engine for t₀ ∈ [57, 603/10], R = 17/5 -/

private lemma c1_unif_cm_norm {t₀ : ℝ} (ht_lo : (57 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 603 / 10) (θ : ℝ) :
    ‖circleReflC1 t₀ (17 / 5) θ‖ ≤ 639 / 10 ∧
    ‖circleReflC1 t₀ (17 / 5) θ + 1‖ ≤ 64 ∧
    ‖circleReflC1 t₀ (17 / 5) θ + 2‖ ≤ 641 / 10 ∧
    ‖circleReflC1 t₀ (17 / 5) θ + 3‖ ≤ 321 / 5 ∧
    (268 / 5 : ℝ) ≤ (circleReflC1 t₀ (17 / 5) θ).im := by
  set z := circleReflC1 t₀ (17 / 5) θ
  have hcos := Real.cos_le_one θ
  have hcos_neg := Real.neg_one_le_cos θ
  have hsin := Real.sin_le_one θ
  have hsin_neg := Real.neg_one_le_sin θ
  have hre_lo : (1 / 2 : ℝ) ≤ z.re := by
    simp only [z, circleReflC1]; linarith [abs_nonneg (1 / 2 + (17 / 5 : ℝ) * Real.cos θ)]
  have hre_hi : z.re ≤ 22 / 5 := by
    simp only [z, circleReflC1]
    have ha : |1 / 2 + (17 / 5 : ℝ) * Real.cos θ| ≤ 39 / 10 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have him_lo : (268 / 5 : ℝ) ≤ z.im := by simp only [z, circleReflC1]; nlinarith
  have him_hi : z.im ≤ 637 / 10 := by simp only [z, circleReflC1]; nlinarith
  refine ⟨?_, ?_, ?_, ?_, him_lo⟩
  · have hsq : ‖z‖ ^ 2 ≤ (639 / 10 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg z]
  · have hsq : ‖z + 1‖ ^ 2 ≤ (64 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]; nlinarith
    nlinarith [norm_nonneg (z + 1)]
  · have hsq : ‖z + 2‖ ^ 2 ≤ (641 / 10 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat]; nlinarith
    nlinarith [norm_nonneg (z + 2)]
  · have hsq : ‖z + 3‖ ^ 2 ≤ (321 / 5 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat]; nlinarith
    nlinarith [norm_nonneg (z + 3)]


private lemma c1_unif_band1 {t₀ : ℝ} (ht_lo : (57 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 603 / 10) :
    ∀ θ ∈ Icc (-Real.pi / 4) (Real.pi / 4), ‖riemannZeta (circleReflC1 t₀ (17 / 5) θ)‖ ≤ 29 / 25 := by
  intro θ hθ
  have hre : (33 / 10 : ℝ) ≤ (circleReflC1 t₀ (17 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos (Real.pi / 4) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    have habs := le_abs_self (1 / 2 + (17 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_pi_div_four_gt]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := c1_unif_cm_norm ht_lo ht_hi θ
  have h := norm_riemannZeta_em4_from12_le (σ₀ := 33 / 10) (t_lo := 268 / 5)
    (S0 := 639 / 10) (S1 := 64) (S2 := 641 / 10) (S3 := 321 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 33 / 10) (r := 51 / 500) (p := 33) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 33 / 10) (r := 27 / 1000) (p := 33) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 33 / 10) (r := 11 / 1000) (p := 33) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 33 / 10) (r := 1 / 200) (p := 33) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 33 / 10) (r := 3 / 1000) (p := 33) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 33 / 10) (r := 1 / 500) (p := 33) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 33 / 10) (r := 1 / 500) (p := 33) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := rpow_neg_le_nat_rat (a := 9) (σ := 33 / 10) (r := 1 / 1000) (p := 33) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := rpow_neg_le_nat_rat (a := 10) (σ := 33 / 10) (r := 1 / 1000) (p := 33) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := rpow_neg_le_nat_rat (a := 11) (σ := 33 / 10) (r := 1 / 1000) (p := 33) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := rpow_neg_le_nat_rat (a := 12) (σ := 33 / 10) (r := 1 / 1000) (p := 33) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [h, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]


private lemma c1_unif_band2 {t₀ : ℝ} (ht_lo : (57 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 603 / 10) :
    ∀ θ ∈ Icc (-3 * Real.pi / 8) (3 * Real.pi / 8), Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleReflC1 t₀ (17 / 5) θ)‖ ≤ 147 / 100 := by
  intro θ hθ _
  have hre : (11 / 5 : ℝ) ≤ (circleReflC1 t₀ (17 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos (3 * Real.pi / 8) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    have habs := le_abs_self (1 / 2 + (17 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_three_pi_div_eight_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := c1_unif_cm_norm ht_lo ht_hi θ
  have h := norm_riemannZeta_em4_from12_le (σ₀ := 11 / 5) (t_lo := 268 / 5)
    (S0 := 639 / 10) (S1 := 64) (S2 := 641 / 10) (S3 := 321 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 11 / 5) (r := 109 / 500) (p := 11) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 11 / 5) (r := 9 / 100) (p := 11) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 11 / 5) (r := 6 / 125) (p := 11) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 11 / 5) (r := 29 / 1000) (p := 11) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 11 / 5) (r := 1 / 50) (p := 11) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 11 / 5) (r := 7 / 500) (p := 11) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 11 / 5) (r := 11 / 1000) (p := 11) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := rpow_neg_le_nat_rat (a := 9) (σ := 11 / 5) (r := 1 / 125) (p := 11) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := rpow_neg_le_nat_rat (a := 10) (σ := 11 / 5) (r := 7 / 1000) (p := 11) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := rpow_neg_le_nat_rat (a := 11) (σ := 11 / 5) (r := 3 / 500) (p := 11) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := rpow_neg_le_nat_rat (a := 12) (σ := 11 / 5) (r := 1 / 200) (p := 11) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [h, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]


private lemma c1_unif_band3 {t₀ : ℝ} (ht_lo : (57 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 603 / 10) :
    ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2), 3 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleReflC1 t₀ (17 / 5) θ)‖ ≤ 341 / 100 := by
  intro θ hθ _
  have hre : (1 : ℝ) ≤ (circleReflC1 t₀ (17 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
    have habs := le_abs_self (1 / 2 + (17 / 5 : ℝ) * Real.cos θ)
    nlinarith
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := c1_unif_cm_norm ht_lo ht_hi θ
  have h := norm_riemannZeta_em4_from12_le (σ₀ := 1) (t_lo := 268 / 5)
    (S0 := 639 / 10) (S1 := 64) (S2 := 641 / 10) (S3 := 321 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 1) (r := 1 / 2) (p := 1) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 1) (r := 167 / 500) (p := 1) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 1) (r := 1 / 4) (p := 1) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 1) (r := 1 / 5) (p := 1) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 1) (r := 167 / 1000) (p := 1) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 1) (r := 143 / 1000) (p := 1) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 1) (r := 1 / 8) (p := 1) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := rpow_neg_le_nat_rat (a := 9) (σ := 1) (r := 14 / 125) (p := 1) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := rpow_neg_le_nat_rat (a := 10) (σ := 1) (r := 1 / 10) (p := 1) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := rpow_neg_le_nat_rat (a := 11) (σ := 1) (r := 91 / 1000) (p := 1) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := rpow_neg_le_nat_rat (a := 12) (σ := 1) (r := 21 / 250) (p := 1) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [h, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]


private lemma c1_unif_band4 {t₀ : ℝ} (ht_lo : (57 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 603 / 10) :
    ∀ θ ∈ Icc (-9 * Real.pi / 16) (9 * Real.pi / 16), Real.pi / 2 ≤ |θ| → ‖riemannZeta (circleReflC1 t₀ (17 / 5) θ)‖ ≤ 679 / 100 := by
  intro θ _ _
  have hre : (1 / 2 : ℝ) ≤ (circleReflC1 t₀ (17 / 5) θ).re := by
    simp only [circleReflC1]; linarith [abs_nonneg (1 / 2 + (17 / 5 : ℝ) * Real.cos θ)]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := c1_unif_cm_norm ht_lo ht_hi θ
  have h := norm_riemannZeta_em4_from12_le (σ₀ := 1 / 2) (t_lo := 268 / 5)
    (S0 := 639 / 10) (S1 := 64) (S2 := 641 / 10) (S3 := 321 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 1 / 2) (r := 177 / 250) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 1 / 2) (r := 289 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 1 / 2) (r := 1 / 2) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 1 / 2) (r := 56 / 125) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 1 / 2) (r := 409 / 1000) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 1 / 2) (r := 189 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 1 / 2) (r := 177 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := rpow_neg_le_nat_rat (a := 9) (σ := 1 / 2) (r := 167 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := rpow_neg_le_nat_rat (a := 10) (σ := 1 / 2) (r := 317 / 1000) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := rpow_neg_le_nat_rat (a := 11) (σ := 1 / 2) (r := 151 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := rpow_neg_le_nat_rat (a := 12) (σ := 1 / 2) (r := 289 / 1000) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [h, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]


private lemma c1_unif_band5 {t₀ : ℝ} (ht_lo : (57 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 603 / 10) :
    ∀ θ ∈ Icc (-5 * Real.pi / 8) (5 * Real.pi / 8), 9 * Real.pi / 16 ≤ |θ| → ‖riemannZeta (circleReflC1 t₀ (17 / 5) θ)‖ ≤ 581 / 100 := by
  intro θ hθ hlo
  have hre : (3 / 5 : ℝ) ≤ (circleReflC1 t₀ (17 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (7 * Real.pi / 16) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (7 * Real.pi / 16)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (17 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_seven_pi_div_sixteen_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := c1_unif_cm_norm ht_lo ht_hi θ
  have h := norm_riemannZeta_em4_from12_le (σ₀ := 3 / 5) (t_lo := 268 / 5)
    (S0 := 639 / 10) (S1 := 64) (S2 := 641 / 10) (S3 := 321 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 3 / 5) (r := 33 / 50) (p := 3) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 3 / 5) (r := 259 / 500) (p := 3) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 3 / 5) (r := 109 / 250) (p := 3) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 3 / 5) (r := 381 / 1000) (p := 3) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 3 / 5) (r := 171 / 500) (p := 3) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 3 / 5) (r := 39 / 125) (p := 3) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 3 / 5) (r := 36 / 125) (p := 3) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := rpow_neg_le_nat_rat (a := 9) (σ := 3 / 5) (r := 67 / 250) (p := 3) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := rpow_neg_le_nat_rat (a := 10) (σ := 3 / 5) (r := 63 / 250) (p := 3) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := rpow_neg_le_nat_rat (a := 11) (σ := 3 / 5) (r := 119 / 500) (p := 3) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := rpow_neg_le_nat_rat (a := 12) (σ := 3 / 5) (r := 113 / 500) (p := 3) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [h, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]


private lemma c1_unif_band6 {t₀ : ℝ} (ht_lo : (57 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 603 / 10) :
    ∀ θ ∈ Icc (-3 * Real.pi / 4) (3 * Real.pi / 4), 5 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleReflC1 t₀ (17 / 5) θ)‖ ≤ 69 / 25 := by
  intro θ hθ hlo
  have hre : (6 / 5 : ℝ) ≤ (circleReflC1 t₀ (17 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (3 * Real.pi / 8) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (3 * Real.pi / 8)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (17 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_three_pi_div_eight_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := c1_unif_cm_norm ht_lo ht_hi θ
  have h := norm_riemannZeta_em4_from12_le (σ₀ := 6 / 5) (t_lo := 268 / 5)
    (S0 := 639 / 10) (S1 := 64) (S2 := 641 / 10) (S3 := 321 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 6 / 5) (r := 109 / 250) (p := 6) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 6 / 5) (r := 67 / 250) (p := 6) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 6 / 5) (r := 19 / 100) (p := 6) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 6 / 5) (r := 29 / 200) (p := 6) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 6 / 5) (r := 117 / 1000) (p := 6) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 6 / 5) (r := 97 / 1000) (p := 6) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 6 / 5) (r := 83 / 1000) (p := 6) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := rpow_neg_le_nat_rat (a := 9) (σ := 6 / 5) (r := 9 / 125) (p := 6) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := rpow_neg_le_nat_rat (a := 10) (σ := 6 / 5) (r := 8 / 125) (p := 6) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := rpow_neg_le_nat_rat (a := 11) (σ := 6 / 5) (r := 57 / 1000) (p := 6) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := rpow_neg_le_nat_rat (a := 12) (σ := 6 / 5) (r := 51 / 1000) (p := 6) (q := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [h, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]


private lemma c1_unif_band7 {t₀ : ℝ} (ht_lo : (57 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 603 / 10) :
    ∀ θ ∈ Icc (-Real.pi) Real.pi, 3 * Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleReflC1 t₀ (17 / 5) θ)‖ ≤ 143 / 100 := by
  intro θ hθ hlo
  have hre : (23 / 10 : ℝ) ≤ (circleReflC1 t₀ (17 / 5) θ).re := by
    simp only [circleReflC1]
    have hcos : Real.cos θ ≤ -Real.cos (Real.pi / 4) := by
      rw [← Real.cos_abs θ, ← Real.cos_pi_sub (Real.pi / 4)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩)
        (by linarith [hlo])
    have habs := neg_le_abs (1 / 2 + (17 / 5 : ℝ) * Real.cos θ)
    nlinarith [cos_pi_div_four_gt]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := c1_unif_cm_norm ht_lo ht_hi θ
  have h := norm_riemannZeta_em4_from12_le (σ₀ := 23 / 10) (t_lo := 268 / 5)
    (S0 := 639 / 10) (S1 := 64) (S2 := 641 / 10) (S3 := 321 / 5)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 23 / 10) (r := 51 / 250) (p := 23) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 23 / 10) (r := 2 / 25) (p := 23) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 23 / 10) (r := 21 / 500) (p := 23) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 23 / 10) (r := 1 / 40) (p := 23) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 23 / 10) (r := 17 / 1000) (p := 23) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 23 / 10) (r := 3 / 250) (p := 23) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 23 / 10) (r := 9 / 1000) (p := 23) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := rpow_neg_le_nat_rat (a := 9) (σ := 23 / 10) (r := 7 / 1000) (p := 23) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := rpow_neg_le_nat_rat (a := 10) (σ := 23 / 10) (r := 3 / 500) (p := 23) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := rpow_neg_le_nat_rat (a := 11) (σ := 23 / 10) (r := 1 / 200) (p := 23) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := rpow_neg_le_nat_rat (a := 12) (σ := 23 / 10) (r := 1 / 250) (p := 23) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [h, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]


private lemma c1_unif_hbound {t₀ : ℝ} (ht_lo : (57 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 603 / 10) :
    ((IubC1 (17 / 5) - 1 / 2) / 2) * (Real.log (t₀ / 2) - Real.log Real.pi) +
    ((1 / 8) + (3 / 4) * ((17 / 5 : ℝ) / 2) * (2 / Real.pi) +
      (3 / 2) * ((17 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
      ((17 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((t₀ - 17 / 5 : ℝ) / 2) ^ 2) +
    (1 / 4) * (Real.log (t₀ / 2) - (1 / 2) * Real.log ((t₀ / 2 : ℝ) ^ 2 - ((17 / 5 : ℝ) / 2) ^ 2)) +
    (IubC1 (17 / 5) + 1) / (4 * ((t₀ - 17 / 5 : ℝ) / 2)) +
    (1 / 2) * Real.exp (-Real.pi * t₀) +
    ((1 / 4) * Real.log (29 / 25) + (1 / 8) * Real.log (147 / 100) +
      (1 / 8) * Real.log (341 / 100) + (1 / 16) * Real.log (679 / 100) +
      (1 / 16) * Real.log (581 / 100) + (1 / 8) * Real.log (69 / 25) +
      (1 / 4) * Real.log (143 / 100)) < Real.log (14 : ℝ) := by
  have hpi_lo : (6283 / 2000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hinv_pi_lo : (10000 / 31416 : ℝ) < 1 / Real.pi := by
    rw [show (10000 / 31416 : ℝ) = 1 / (31416 / 10000) by norm_num]
    exact one_div_lt_one_div_of_lt Real.pi_pos hpi_hi
  have hinv_pi_hi : 1 / Real.pi < 10000 / 31415 := by
    rw [show (10000 / 31415 : ℝ) = 1 / (6283 / 2000) by norm_num]
    exact one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 6283 / 2000) hpi_lo
  have hIub_hi : IubC1 (17 / 5) < 2189 / 1000 := by
    dsimp only [IubC1]
    have hc : (2 * (17 / 5 : ℝ) + 1 / (4 * (17 / 5 : ℝ)) + 1 / (32 * (17 / 5 : ℝ) ^ 3)) = 5403769 / 786080 := by norm_num
    have hdiv : (5403769 / 786080 : ℝ) / Real.pi = (5403769 / 786080 : ℝ) * (1 / Real.pi) := by ring
    rw [hc, hdiv]; linarith only [hinv_pi_hi]
  have hIub_lo : (1 / 2 : ℝ) < IubC1 (17 / 5) := by
    dsimp only [IubC1]
    have hc : (2 * (17 / 5 : ℝ) + 1 / (4 * (17 / 5 : ℝ)) + 1 / (32 * (17 / 5 : ℝ) ^ 3)) = 5403769 / 786080 := by norm_num
    have hdiv : (5403769 / 786080 : ℝ) / Real.pi = (5403769 / 786080 : ℝ) * (1 / Real.pi) := by ring
    rw [hc, hdiv]; linarith only [hinv_pi_lo]
  have hlpi0 : (143 / 125 : ℝ) < Real.log (6283 / 2000) :=
    lt_log_of_exp_div_lt (k := 2) (r := 443 / 250) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hlpi : (143 / 125 : ℝ) < Real.log Real.pi :=
    hlpi0.trans (Real.log_lt_log (by norm_num) hpi_lo)
  have hlt0_hi : Real.log (603 / 20 : ℝ) < 3407 / 1000 :=
    log_lt_of_exp_div_gt (k := 3) (r := 249 / 80) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlt0 : Real.log (t₀ / 2) < 3407 / 1000 :=
    (Real.log_le_log (by linarith) (by linarith)).trans_lt hlt0_hi
  have hlrat : Real.log (81225 / 80936 : ℝ) < 1 / 250 :=
    log_lt_of_exp_div_gt (k := 1) (r := 251 / 250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hterm3 : (1 / 4 : ℝ) * (Real.log (t₀ / 2) - (1 / 2) * Real.log ((t₀ / 2) ^ 2 - ((17 / 5 : ℝ) / 2) ^ 2)) ≤
      (1 / 8) * Real.log (81225 / 80936) := by
    have hp1 : 0 < (t₀ / 2) ^ 2 := by positivity
    have hp2 : 0 < (t₀ / 2) ^ 2 - ((17 / 5 : ℝ) / 2) ^ 2 := by nlinarith
    have heq : Real.log (t₀ / 2) - (1 / 2) * Real.log ((t₀ / 2) ^ 2 - ((17 / 5 : ℝ) / 2) ^ 2) =
        (1 / 2) * Real.log ((t₀ / 2) ^ 2 / ((t₀ / 2) ^ 2 - ((17 / 5 : ℝ) / 2) ^ 2)) := by
      rw [Real.log_div hp1.ne' hp2.ne', Real.log_pow]; push_cast; ring
    rw [heq]
    have hmono : (t₀ / 2) ^ 2 / ((t₀ / 2) ^ 2 - ((17 / 5 : ℝ) / 2) ^ 2) ≤ 81225 / 80936 := by
      rw [div_le_iff₀ hp2]; nlinarith
    have hl := Real.log_le_log (div_pos hp1 hp2) hmono
    linarith
  have hlM1 : Real.log (29 / 25 : ℝ) < 149 / 1000 :=
    log_lt_of_exp_div_gt (k := 1) (r := 29 / 25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM2 : Real.log (147 / 100 : ℝ) < 193 / 500 :=
    log_lt_of_exp_div_gt (k := 1) (r := 147 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM3 : Real.log (341 / 100 : ℝ) < 1227 / 1000 :=
    log_lt_of_exp_div_gt (k := 1) (r := 341 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM4 : Real.log (679 / 100 : ℝ) < 479 / 250 :=
    log_lt_of_exp_div_gt (k := 2) (r := 1303 / 500) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM5 : Real.log (581 / 100 : ℝ) < 44 / 25 :=
    log_lt_of_exp_div_gt (k := 2) (r := 3013 / 1250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM6 : Real.log (69 / 25 : ℝ) < 127 / 125 :=
    log_lt_of_exp_div_gt (k := 1) (r := 69 / 25) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM7 : Real.log (143 / 100 : ℝ) < 179 / 500 :=
    log_lt_of_exp_div_gt (k := 1) (r := 143 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hl14 : (2639 / 1000 : ℝ) < Real.log (14) :=
    lt_log_of_exp_div_lt (k := 3) (r := 24101 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hexp : (1 / 2 : ℝ) * Real.exp (-Real.pi * t₀) < 1 / 1000 := by
    have h1 : Real.exp (-Real.pi * t₀) < 1 / 500 := by
      rw [show -Real.pi * t₀ = -(Real.pi * t₀) by ring, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (by norm_num), show (1 / 500 : ℝ)⁻¹ = 500 by norm_num]
      have he10 : (500 : ℝ) < Real.exp 10 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 9
        norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
      have h2 : Real.exp 10 < Real.exp (Real.pi * t₀) := Real.exp_lt_exp.mpr (by nlinarith)
      exact he10.trans h2
    linarith
  have hlog_sub_pos : 0 < Real.log (t₀ / 2) - Real.log Real.pi := by
    have hlt : Real.pi < t₀ / 2 := by linarith
    linarith [Real.log_lt_log Real.pi_pos hlt]
  have hmain : ((IubC1 (17 / 5) - 1 / 2) / 2) * (Real.log (t₀ / 2) - Real.log Real.pi) <
      ((2189 / 1000 - 1 / 2) / 2) * (3407 / 1000 - 143 / 125) :=
    mul_lt_mul'' (by linarith only [hIub_hi]) (by linarith only [hlt0, hlpi])
      (by linarith only [hIub_lo]) hlog_sub_pos.le
  have ht1 : ((1 / 8) + (3 / 4) * ((17 / 5 : ℝ) / 2) * (2 / Real.pi) +
      (3 / 2) * ((17 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
      ((17 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((t₀ - 17 / 5 : ℝ) / 2) ^ 2) <
      ((1 / 8) + (3 / 4) * ((17 / 5 : ℝ) / 2) * (2 * (10000 / 31415)) +
      (3 / 2) * ((17 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
      ((17 / 5 : ℝ) / 2) ^ 3 * (4 / 3 * (10000 / 31415))) / (6 * ((57 - 17 / 5 : ℝ) / 2) ^ 2) := by
    have hnum : (1 / 8 : ℝ) + (3 / 4) * ((17 / 5 : ℝ) / 2) * (2 / Real.pi) +
        (3 / 2) * ((17 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
        ((17 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi)) <
        (1 / 8 : ℝ) + (3 / 4) * ((17 / 5 : ℝ) / 2) * (2 * (10000 / 31415)) +
        (3 / 2) * ((17 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
        ((17 / 5 : ℝ) / 2) ^ 3 * (4 / 3 * (10000 / 31415)) := by
      have hd2 : (2 : ℝ) / Real.pi = 2 * (1 / Real.pi) := by ring
      have hd3 : (4 : ℝ) / (3 * Real.pi) = (4 / 3 : ℝ) * (1 / Real.pi) := by ring
      rw [hd2, hd3]; linarith only [hinv_pi_hi]
    have hden : (6 : ℝ) * ((57 - 17 / 5 : ℝ) / 2) ^ 2 ≤ 6 * ((t₀ - 17 / 5 : ℝ) / 2) ^ 2 := by nlinarith
    calc _ ≤ ((1 / 8 : ℝ) + (3 / 4) * ((17 / 5 : ℝ) / 2) * (2 / Real.pi) +
          (3 / 2) * ((17 / 5 : ℝ) / 2) ^ 2 * (1 / 2) +
          ((17 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) / (6 * ((57 - 17 / 5 : ℝ) / 2) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ < _ := div_lt_div_of_pos_right hnum (by norm_num)
  have ht2 : (IubC1 (17 / 5) + 1) / (4 * ((t₀ - 17 / 5 : ℝ) / 2)) <
      (2189 / 1000 + 1) / (4 * ((57 - 17 / 5 : ℝ) / 2)) := by
    have hden : (4 : ℝ) * ((57 - 17 / 5 : ℝ) / 2) ≤ 4 * ((t₀ - 17 / 5 : ℝ) / 2) := by linarith
    calc _ ≤ (IubC1 (17 / 5) + 1) / (4 * ((57 - 17 / 5 : ℝ) / 2)) :=
          div_le_div_of_nonneg_left (by linarith only [hIub_lo]) (by norm_num) hden
      _ < _ := div_lt_div_of_pos_right (by linarith only [hIub_hi]) (by norm_num)
  linarith only [hmain, ht1, ht2, hterm3, hlrat, hlM1, hlM2, hlM3, hlM4, hlM5, hlM6, hlM7, hexp, hl14]

private lemma c1_unif_two_zeros_false {t₀ P₀ zc : ℝ}
    (ht_lo : (57 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 603 / 10)
    (hP₀ : 0 < P₀) (hzc : 0 < zc) (hPzc : P₀ * 14 ≤ (17 / 5 : ℝ) ^ 2 * zc)
    (hζ_c : zc ≤ ‖riemannZeta ⟨1, t₀⟩‖)
    {ρ₁ ρ₂ : ℂ} (hne : ρ₁ ≠ ρ₂)
    (hρ1_im : 0 < ρ₁.im) (hρ2_im : 0 < ρ₂.im)
    (hρ1_nec : ρ₁ ≠ ⟨1, t₀⟩) (hρ2_nec : ρ₂ ≠ ⟨1, t₀⟩)
    (hd1_lt : ‖ρ₁ - ⟨1, t₀⟩‖ < 17 / 5) (hd2_lt : ‖ρ₂ - ⟨1, t₀⟩‖ < 17 / 5)
    (hprod_le : ‖ρ₁ - ⟨1, t₀⟩‖ * ‖ρ₂ - ⟨1, t₀⟩‖ ≤ P₀)
    (hρ1_0 : riemannZeta ρ₁ = 0) (hρ2_0 : riemannZeta ρ₂ = 0) :
    False := by
  have hlog_ineq : Real.log (14 : ℝ) - Real.log zc ≤ Real.log ((17 / 5 : ℝ) ^ 2 / P₀) := by
    rw [← Real.log_div (by norm_num) hzc.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hzc hP₀]
    linarith
  have hhb := c1_unif_hbound ht_lo ht_hi
  exact jensen_disk_two_zeros_c1 (t₀ := t₀) (R := 17 / 5) (P₀ := P₀)
    (M₁ := 29 / 25) (M₂ := 147 / 100) (M₃ := 341 / 100) (M₄ := 679 / 100)
    (M₅ := 581 / 100) (M₆ := 69 / 25) (M₇ := 143 / 100) (zc := zc)
    hP₀ (by norm_num) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hzc hζ_c
    (c1_unif_band1 ht_lo ht_hi) (c1_unif_band2 ht_lo ht_hi) (c1_unif_band3 ht_lo ht_hi)
    (c1_unif_band4 ht_lo ht_hi) (c1_unif_band5 ht_lo ht_hi) (c1_unif_band6 ht_lo ht_hi)
    (c1_unif_band7 ht_lo ht_hi) (by linarith)
    hne hρ1_im hρ2_im hρ1_nec hρ2_nec hd1_lt hd2_lt hprod_le hρ1_0 hρ2_0

private lemma c1_unif_no_offline {t₀ P₀ h zc : ℝ}
    (ht_lo : (57 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 603 / 10)
    (hP₀ : 0 < P₀) (hh_pos : 0 < h) (hhR : h ^ 2 + 1 < (17 / 5 : ℝ) ^ 2)
    (hP1 : 1 / 4 + h ^ 2 ≤ P₀) (hP2 : h ^ 2 * (h ^ 2 + 1) ≤ P₀ ^ 2)
    (hzc : 0 < zc) (hPzc : P₀ * 14 ≤ (17 / 5 : ℝ) ^ 2 * zc)
    (hζ_c : zc ≤ ‖riemannZeta ⟨1, t₀⟩‖)
    {ρ : ℂ} (hρ_gt : 1 / 2 < ρ.re) (hρ_lt : ρ.re < 1) (hρ_im : |ρ.im - t₀| ≤ h) :
    riemannZeta ρ ≠ 0 := by
  intro hρ0
  let c : ℂ := ⟨1, t₀⟩
  let ρ' : ℂ := 1 - starRingEnd ℂ ρ
  have hne : ρ ≠ ρ' := fun heq => by
    have hre := congrArg Complex.re heq; simp [ρ'] at hre; linarith
  have hv_sq : (ρ.im - t₀) ^ 2 ≤ h ^ 2 := by have := abs_le.mp hρ_im; nlinarith
  have hh_lt : h < 17 / 5 := by nlinarith
  have hρ_im_pos : 0 < ρ.im := by have := (abs_le.mp hρ_im).1; linarith
  have hρ'_im_pos : 0 < ρ'.im := by simp [ρ', hρ_im_pos]
  have hρ_0_ne : ρ ≠ 0 := fun h => by rw [h] at hρ_im_pos; simp at hρ_im_pos
  have hcomp_ρ : completedRiemannZeta ρ = 0 := by
    rw [riemannZeta_def_of_ne_zero hρ_0_ne] at hρ0
    exact (div_eq_zero_iff.mp hρ0).resolve_right (gammaR_ne_zero_of_im_ne_zero hρ_im_pos.ne')
  have hcomp_ρ' : completedRiemannZeta ρ' = 0 := by
    dsimp only [ρ']
    rw [completedRiemannZeta_one_sub, completedRiemannZeta_conj_of_im_ne_zero hρ_im_pos.ne',
      hcomp_ρ, map_zero]
  have hρ'_0 : riemannZeta ρ' = 0 := by
    have hne0 : ρ' ≠ 0 := fun h => by rw [h] at hρ'_im_pos; simp at hρ'_im_pos
    rw [riemannZeta_def_of_ne_zero hne0, hcomp_ρ', zero_div]
  have hρ_nec : ρ ≠ c := fun h => by have := congrArg Complex.re h; simp [c] at this; linarith
  have hρ'_nec : ρ' ≠ c := fun h => by have := congrArg Complex.re h; simp [c, ρ'] at this; linarith
  have hd1_sq : ‖ρ - c‖ ^ 2 < (17 / 5 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im, c]; nlinarith
  have hd2_sq : ‖ρ' - c‖ ^ 2 < (17 / 5 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, ρ', c, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
    nlinarith
  have hd1_lt : ‖ρ - c‖ < 17 / 5 := by nlinarith [norm_nonneg (ρ - c)]
  have hd2_lt : ‖ρ' - c‖ < 17 / 5 := by nlinarith [norm_nonneg (ρ' - c)]
  have hprod_le : ‖ρ - c‖ * ‖ρ' - c‖ ≤ P₀ := by
    have hsq : (‖ρ - c‖ * ‖ρ' - c‖) ^ 2 ≤ P₀ ^ 2 := by
      have hmul_sq : (‖ρ - c‖ * ‖ρ' - c‖) ^ 2 = ‖ρ - c‖ ^ 2 * ‖ρ' - c‖ ^ 2 := by ring
      rw [hmul_sq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, ρ', c, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
      set u : ℝ := ρ.re - 1 / 2
      set v : ℝ := ρ.im - t₀
      have hu2_le : u ^ 2 ≤ 1 / 4 := by dsimp only [u]; nlinarith
      have hid : ((ρ.re - 1) * (ρ.re - 1) + v * v) *
          ((1 - ρ.re - 1) * (1 - ρ.re - 1) + (0 - -ρ.im - t₀) * (0 - -ρ.im - t₀)) =
          (u ^ 2 + v ^ 2 + 1 / 4) ^ 2 - u ^ 2 := by dsimp only [u, v]; ring
      rw [hid]
      have hstep1 : (u ^ 2 + v ^ 2 + 1 / 4) ^ 2 - u ^ 2 ≤ (u ^ 2 + h ^ 2 + 1 / 4) ^ 2 - u ^ 2 := by
        have hdiff : (u ^ 2 + h ^ 2 + 1 / 4) ^ 2 - (u ^ 2 + v ^ 2 + 1 / 4) ^ 2 =
            (h ^ 2 - v ^ 2) * (2 * u ^ 2 + h ^ 2 + v ^ 2 + 1 / 2) := by ring
        have hnn : 0 ≤ (h ^ 2 - v ^ 2) * (2 * u ^ 2 + h ^ 2 + v ^ 2 + 1 / 2) :=
          mul_nonneg (by linarith) (by positivity)
        linarith
      by_cases hh8 : h ^ 2 ≤ 1 / 8
      · have hstep2 : (u ^ 2 + h ^ 2 + 1 / 4) ^ 2 - u ^ 2 ≤ (1 / 4 + h ^ 2) ^ 2 := by
          have hd : (1 / 4 + h ^ 2) ^ 2 - ((u ^ 2 + h ^ 2 + 1 / 4) ^ 2 - u ^ 2) =
              u ^ 2 * (1 / 2 - 2 * h ^ 2 - u ^ 2) := by ring
          have hnn : 0 ≤ u ^ 2 * (1 / 2 - 2 * h ^ 2 - u ^ 2) := mul_nonneg (sq_nonneg u) (by linarith)
          linarith
        have hP1sq : (1 / 4 + h ^ 2) ^ 2 ≤ P₀ ^ 2 := pow_le_pow_left₀ (by positivity) hP1 2
        linarith
      · have hh8' : 1 / 8 < h ^ 2 := not_le.mp hh8
        have hstep2 : (u ^ 2 + h ^ 2 + 1 / 4) ^ 2 - u ^ 2 ≤ h ^ 2 * (h ^ 2 + 1) := by
          have hd : h ^ 2 * (h ^ 2 + 1) - ((u ^ 2 + h ^ 2 + 1 / 4) ^ 2 - u ^ 2) =
              (1 / 4 - u ^ 2) * (2 * h ^ 2 - 1 / 4 + u ^ 2) := by ring
          have hnn : 0 ≤ (1 / 4 - u ^ 2) * (2 * h ^ 2 - 1 / 4 + u ^ 2) :=
            mul_nonneg (by linarith) (by linarith [sq_nonneg u])
          linarith
        linarith
    nlinarith [mul_nonneg (norm_nonneg (ρ - c)) (norm_nonneg (ρ' - c))]
  exact c1_unif_two_zeros_false ht_lo ht_hi hP₀ hzc hPzc hζ_c hne hρ_im_pos hρ'_im_pos
    hρ_nec hρ'_nec hd1_lt hd2_lt hprod_le hρ0 hρ'_0

private lemma c1_unif_at_most_one_crit {t₀ P₀ h zc : ℝ}
    (ht_lo : (57 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 603 / 10)
    (hP₀ : 0 < P₀) (hh_pos : 0 < h) (hhR : h ^ 2 + 1 < (17 / 5 : ℝ) ^ 2)
    (hP1 : 1 / 4 + h ^ 2 ≤ P₀)
    (hzc : 0 < zc) (hPzc : P₀ * 14 ≤ (17 / 5 : ℝ) ^ 2 * zc)
    (hζ_c : zc ≤ ‖riemannZeta ⟨1, t₀⟩‖)
    {s t : ℂ} (hs_re : s.re = 1 / 2) (ht_re : t.re = 1 / 2)
    (hs_im : |s.im - t₀| ≤ h) (ht_im : |t.im - t₀| ≤ h)
    (hs0 : riemannZeta s = 0) (ht0 : riemannZeta t = 0) :
    s = t := by
  by_contra hne
  let c : ℂ := ⟨1, t₀⟩
  have hh_lt : h < 17 / 5 := by nlinarith
  have hs_im_pos : 0 < s.im := by have := (abs_le.mp hs_im).1; linarith
  have ht_im_pos : 0 < t.im := by have := (abs_le.mp ht_im).1; linarith
  have hs_nec : s ≠ c := fun h => by have := congrArg Complex.re h; simp [c] at this; linarith
  have ht_nec : t ≠ c := fun h => by have := congrArg Complex.re h; simp [c] at this; linarith
  have hs_sq : ‖s - c‖ ^ 2 ≤ 1 / 4 + h ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im, c, hs_re]
    have := abs_le.mp hs_im; nlinarith
  have ht_sq : ‖t - c‖ ^ 2 ≤ 1 / 4 + h ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im, c, ht_re]
    have := abs_le.mp ht_im; nlinarith
  have hd1_lt : ‖s - c‖ < 17 / 5 := by nlinarith [norm_nonneg (s - c)]
  have hd2_lt : ‖t - c‖ < 17 / 5 := by nlinarith [norm_nonneg (t - c)]
  have hprod_le : ‖s - c‖ * ‖t - c‖ ≤ P₀ := by
    have hsq : (‖s - c‖ * ‖t - c‖) ^ 2 ≤ P₀ ^ 2 := by
      have h1 : (‖s - c‖ * ‖t - c‖) ^ 2 = ‖s - c‖ ^ 2 * ‖t - c‖ ^ 2 := by ring
      rw [h1]
      have h2 := mul_le_mul hs_sq ht_sq (sq_nonneg _) (by positivity)
      have h3 : (1 / 4 + h ^ 2) ^ 2 ≤ P₀ ^ 2 := pow_le_pow_left₀ (by positivity) hP1 2
      linarith
    nlinarith [mul_nonneg (norm_nonneg (s - c)) (norm_nonneg (t - c))]
  exact c1_unif_two_zeros_false ht_lo ht_hi hP₀ hzc hPzc hζ_c hne hs_im_pos ht_im_pos
    hs_nec ht_nec hd1_lt hd2_lt hprod_le hs0 ht0


/- Uniform Critical-Line Center c = 1/2 + i t₀ One-Zero Engine for t₀ ∈ [569/10, 121/2], R = 11/5 -/

private lemma half_unif_cm_norm {t₀ : ℝ} (ht_lo : (569 / 10 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 121 / 2)
    {θ : ℝ} (hθ : θ ∈ Icc (-Real.pi / 2) (Real.pi / 2)) :
    ‖circleMap ⟨1 / 2, t₀⟩ (11 / 5) θ‖ ≤ 314 / 5 ∧
    ‖circleMap ⟨1 / 2, t₀⟩ (11 / 5) θ + 1‖ ≤ 629 / 10 ∧
    ‖circleMap ⟨1 / 2, t₀⟩ (11 / 5) θ + 2‖ ≤ 63 ∧
    ‖circleMap ⟨1 / 2, t₀⟩ (11 / 5) θ + 3‖ ≤ 631 / 10 ∧
    (547 / 10 : ℝ) ≤ (circleMap ⟨1 / 2, t₀⟩ (11 / 5) θ).im := by
  set z := circleMap (⟨1 / 2, t₀⟩ : ℂ) (11 / 5) θ
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hsin := Real.sin_le_one θ
  have hsin_neg := Real.neg_one_le_sin θ
  have hz_re : z.re = 1 / 2 + (11 / 5 : ℝ) * Real.cos θ := by
    simp only [z, circleMap, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  have hz_im : z.im = t₀ + (11 / 5 : ℝ) * Real.sin θ := by
    simp only [z, circleMap, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
  have hre_lo : (1 / 2 : ℝ) ≤ z.re := by linarith
  have hre_hi : z.re ≤ 27 / 10 := by linarith
  have him_lo : (547 / 10 : ℝ) ≤ z.im := by nlinarith
  have him_hi : z.im ≤ 627 / 10 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, him_lo⟩
  · have hsq : ‖z‖ ^ 2 ≤ (314 / 5 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg z]
  · have hsq : ‖z + 1‖ ^ 2 ≤ (629 / 10 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]; nlinarith
    nlinarith [norm_nonneg (z + 1)]
  · have hsq : ‖z + 2‖ ^ 2 ≤ (63 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat]; nlinarith
    nlinarith [norm_nonneg (z + 2)]
  · have hsq : ‖z + 3‖ ^ 2 ≤ (631 / 10 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat]; nlinarith
    nlinarith [norm_nonneg (z + 3)]


private lemma half_unif_band1 {t₀ : ℝ} (ht_lo : (569 / 10 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 121 / 2) :
    ∀ θ ∈ Icc (-Real.pi / 4) (Real.pi / 4), ‖riemannZeta (circleMap ⟨1 / 2, t₀⟩ (11 / 5) θ)‖ ≤ 159 / 100 := by
  intro θ hθ
  have hθ_semi : θ ∈ Icc (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hre : (2 : ℝ) ≤ (circleMap (⟨1 / 2, t₀⟩ : ℂ) (11 / 5) θ).re := by
    simp only [circleMap, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    have hcos : Real.cos (Real.pi / 4) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    nlinarith [cos_pi_div_four_gt]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := half_unif_cm_norm ht_lo ht_hi hθ_semi
  have h := norm_riemannZeta_em4_from12_le (σ₀ := 2) (t_lo := 547 / 10)
    (S0 := 314 / 5) (S1 := 629 / 10) (S2 := 63) (S3 := 631 / 10)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 2) (r := 1 / 4) (p := 2) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 2) (r := 14 / 125) (p := 2) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 2) (r := 63 / 1000) (p := 2) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 2) (r := 1 / 25) (p := 2) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 2) (r := 7 / 250) (p := 2) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 2) (r := 21 / 1000) (p := 2) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 2) (r := 2 / 125) (p := 2) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := rpow_neg_le_nat_rat (a := 9) (σ := 2) (r := 13 / 1000) (p := 2) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := rpow_neg_le_nat_rat (a := 10) (σ := 2) (r := 1 / 100) (p := 2) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := rpow_neg_le_nat_rat (a := 11) (σ := 2) (r := 9 / 1000) (p := 2) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := rpow_neg_le_nat_rat (a := 12) (σ := 2) (r := 7 / 1000) (p := 2) (q := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [h, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]


private lemma half_unif_band2 {t₀ : ℝ} (ht_lo : (569 / 10 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 121 / 2) :
    ∀ θ ∈ Icc (-3 * Real.pi / 8) (3 * Real.pi / 8), Real.pi / 4 ≤ |θ| → ‖riemannZeta (circleMap ⟨1 / 2, t₀⟩ (11 / 5) θ)‖ ≤ 5 / 2 := by
  intro θ hθ _
  have hθ_semi : θ ∈ Icc (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hre : (13 / 10 : ℝ) ≤ (circleMap (⟨1 / 2, t₀⟩ : ℂ) (11 / 5) θ).re := by
    simp only [circleMap, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    have hcos : Real.cos (3 * Real.pi / 8) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    nlinarith [cos_three_pi_div_eight_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := half_unif_cm_norm ht_lo ht_hi hθ_semi
  have h := norm_riemannZeta_em4_from12_le (σ₀ := 13 / 10) (t_lo := 547 / 10)
    (S0 := 314 / 5) (S1 := 629 / 10) (S2 := 63) (S3 := 631 / 10)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 13 / 10) (r := 407 / 1000) (p := 13) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 13 / 10) (r := 6 / 25) (p := 13) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 13 / 10) (r := 33 / 200) (p := 13) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 13 / 10) (r := 31 / 250) (p := 13) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 13 / 10) (r := 49 / 500) (p := 13) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 13 / 10) (r := 2 / 25) (p := 13) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 13 / 10) (r := 67 / 1000) (p := 13) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := rpow_neg_le_nat_rat (a := 9) (σ := 13 / 10) (r := 29 / 500) (p := 13) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := rpow_neg_le_nat_rat (a := 10) (σ := 13 / 10) (r := 51 / 1000) (p := 13) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := rpow_neg_le_nat_rat (a := 11) (σ := 13 / 10) (r := 9 / 200) (p := 13) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := rpow_neg_le_nat_rat (a := 12) (σ := 13 / 10) (r := 1 / 25) (p := 13) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [h, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]


private lemma half_unif_band3 {t₀ : ℝ} (ht_lo : (569 / 10 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 121 / 2) :
    ∀ θ ∈ Icc (-7 * Real.pi / 16) (7 * Real.pi / 16), 3 * Real.pi / 8 ≤ |θ| → ‖riemannZeta (circleMap ⟨1 / 2, t₀⟩ (11 / 5) θ)‖ ≤ 191 / 50 := by
  intro θ hθ _
  have hθ_semi : θ ∈ Icc (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hre : (9 / 10 : ℝ) ≤ (circleMap (⟨1 / 2, t₀⟩ : ℂ) (11 / 5) θ).re := by
    simp only [circleMap, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    have hcos : Real.cos (7 * Real.pi / 16) ≤ Real.cos θ := by
      rw [← Real.cos_abs θ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
    nlinarith [cos_seven_pi_div_sixteen_ge]
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := half_unif_cm_norm ht_lo ht_hi hθ_semi
  have h := norm_riemannZeta_em4_from12_le (σ₀ := 9 / 10) (t_lo := 547 / 10)
    (S0 := 314 / 5) (S1 := 629 / 10) (S2 := 63) (S3 := 631 / 10)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 9 / 10) (r := 67 / 125) (p := 9) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 9 / 10) (r := 373 / 1000) (p := 9) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 9 / 10) (r := 36 / 125) (p := 9) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 9 / 10) (r := 47 / 200) (p := 9) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 9 / 10) (r := 1 / 5) (p := 9) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 9 / 10) (r := 87 / 500) (p := 9) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 9 / 10) (r := 77 / 500) (p := 9) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := rpow_neg_le_nat_rat (a := 9) (σ := 9 / 10) (r := 139 / 1000) (p := 9) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := rpow_neg_le_nat_rat (a := 10) (σ := 9 / 10) (r := 63 / 500) (p := 9) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := rpow_neg_le_nat_rat (a := 11) (σ := 9 / 10) (r := 29 / 250) (p := 9) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := rpow_neg_le_nat_rat (a := 12) (σ := 9 / 10) (r := 107 / 1000) (p := 9) (q := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [h, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]


private lemma half_unif_band4 {t₀ : ℝ} (ht_lo : (569 / 10 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 121 / 2) :
    ∀ θ ∈ Icc (-Real.pi / 2) (Real.pi / 2), 7 * Real.pi / 16 ≤ |θ| → ‖riemannZeta (circleMap ⟨1 / 2, t₀⟩ (11 / 5) θ)‖ ≤ 671 / 100 := by
  intro θ hθ _
  have hθ_semi := hθ
  have hre : (1 / 2 : ℝ) ≤ (circleMap (⟨1 / 2, t₀⟩ : ℂ) (11 / 5) θ).re := by
    simp only [circleMap, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
    nlinarith
  obtain ⟨hn0, hn1, hn2, hn3, him⟩ := half_unif_cm_norm ht_lo ht_hi hθ_semi
  have h := norm_riemannZeta_em4_from12_le (σ₀ := 1 / 2) (t_lo := 547 / 10)
    (S0 := 314 / 5) (S1 := 629 / 10) (S2 := 63) (S3 := 631 / 10)
    (by norm_num) hre (by norm_num) him (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hn0 hn1 hn2 hn3
  have h2 := rpow_neg_le_nat_rat (a := 2) (σ := 1 / 2) (r := 177 / 250) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := rpow_neg_le_nat_rat (a := 3) (σ := 1 / 2) (r := 289 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := rpow_neg_le_nat_rat (a := 4) (σ := 1 / 2) (r := 1 / 2) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := rpow_neg_le_nat_rat (a := 5) (σ := 1 / 2) (r := 56 / 125) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := rpow_neg_le_nat_rat (a := 6) (σ := 1 / 2) (r := 409 / 1000) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := rpow_neg_le_nat_rat (a := 7) (σ := 1 / 2) (r := 189 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := rpow_neg_le_nat_rat (a := 8) (σ := 1 / 2) (r := 177 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := rpow_neg_le_nat_rat (a := 9) (σ := 1 / 2) (r := 167 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := rpow_neg_le_nat_rat (a := 10) (σ := 1 / 2) (r := 317 / 1000) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := rpow_neg_le_nat_rat (a := 11) (σ := 1 / 2) (r := 151 / 500) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := rpow_neg_le_nat_rat (a := 12) (σ := 1 / 2) (r := 289 / 1000) (p := 1) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [h, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]


private lemma half_unif_hbound {t₀ : ℝ} (ht_lo : (569 / 10 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 121 / 2) :
    -((11 / 5 : ℝ) / Real.pi) * Real.log Real.pi +
    (((11 / 5 : ℝ) / Real.pi) * Real.log (t₀ / 2) +
      ((1 / 4) ^ 3 + 3 * (1 / 4) ^ 2 * ((11 / 5 : ℝ) / 2) * (2 / Real.pi) +
        3 * (1 / 4) * ((11 / 5 : ℝ) / 2) ^ 2 * (1 / 2) + ((11 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) /
          (6 * ((t₀ - 11 / 5 : ℝ) / 2) ^ 2) +
      (1 / 4) * (1 / 4) * (Real.log (t₀ / 2) - (1 / 2) * Real.log ((t₀ / 2 : ℝ) ^ 2 - ((11 / 5 : ℝ) / 2) ^ 2)) +
      ((11 / 5 : ℝ) / Real.pi - 1 / 4) / (t₀ - 11 / 5) + (1 / 4) * ((3 / 4) / (t₀ - 11 / 5)) +
      (1 / 8) / (6 * (t₀ / 2) ^ 2) + (1 / 4) / t₀ +
      (1 / 2) * Real.exp (-Real.pi * t₀)) +
    ((1 / 2) * Real.log (159 / 100) + (1 / 4) * Real.log (5 / 2) +
      (1 / 8) * Real.log (191 / 50) + (1 / 8) * Real.log (671 / 100)) <
    Real.log (119 / 10 : ℝ) := by
  have hpi_lo : (6283 / 2000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hinv_pi_hi : 1 / Real.pi < 10000 / 31415 := by
    rw [show (10000 / 31415 : ℝ) = 1 / (6283 / 2000) by norm_num]
    exact one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 6283 / 2000) hpi_lo
  have hlpi0 : (143 / 125 : ℝ) < Real.log (6283 / 2000) :=
    lt_log_of_exp_div_lt (k := 2) (r := 443 / 250) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hlpi : (143 / 125 : ℝ) < Real.log Real.pi :=
    hlpi0.trans (Real.log_lt_log (by norm_num) hpi_lo)
  have hlt0_hi : Real.log (121 / 4 : ℝ) < 341 / 100 :=
    log_lt_of_exp_div_gt (k := 4) (r := 23453 / 10000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlt0 : Real.log (t₀ / 2) < 341 / 100 :=
    (Real.log_le_log (by linarith) (by linarith)).trans_lt hlt0_hi
  have hlrat : Real.log (323761 / 323277 : ℝ) < 1 / 500 :=
    log_lt_of_exp_div_gt (k := 1) (r := 501 / 500) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hterm3 : (1 / 4 : ℝ) * (1 / 4) * (Real.log (t₀ / 2) - (1 / 2) * Real.log ((t₀ / 2) ^ 2 - ((11 / 5 : ℝ) / 2) ^ 2)) ≤
      (1 / 32) * Real.log (323761 / 323277) := by
    have hp1 : 0 < (t₀ / 2) ^ 2 := by positivity
    have hp2 : 0 < (t₀ / 2) ^ 2 - ((11 / 5 : ℝ) / 2) ^ 2 := by nlinarith
    have heq : Real.log (t₀ / 2) - (1 / 2) * Real.log ((t₀ / 2) ^ 2 - ((11 / 5 : ℝ) / 2) ^ 2) =
        (1 / 2) * Real.log ((t₀ / 2) ^ 2 / ((t₀ / 2) ^ 2 - ((11 / 5 : ℝ) / 2) ^ 2)) := by
      rw [Real.log_div hp1.ne' hp2.ne', Real.log_pow]; push_cast; ring
    rw [heq]
    have hmono : (t₀ / 2) ^ 2 / ((t₀ / 2) ^ 2 - ((11 / 5 : ℝ) / 2) ^ 2) ≤ 323761 / 323277 := by
      rw [div_le_iff₀ hp2]; nlinarith
    have hl := Real.log_le_log (div_pos hp1 hp2) hmono
    linarith
  have hlM1 : Real.log (159 / 100 : ℝ) < 58 / 125 :=
    log_lt_of_exp_div_gt (k := 1) (r := 159 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM2 : Real.log (5 / 2 : ℝ) < 917 / 1000 :=
    log_lt_of_exp_div_gt (k := 1) (r := 5 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM3 : Real.log (191 / 50 : ℝ) < 1341 / 1000 :=
    log_lt_of_exp_div_gt (k := 1) (r := 191 / 50) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlM4 : Real.log (671 / 100 : ℝ) < 238 / 125 :=
    log_lt_of_exp_div_gt (k := 2) (r := 1619 / 625) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)
  have hlEh : (619 / 250 : ℝ) < Real.log (119 / 10) :=
    lt_log_of_exp_div_lt (k := 3) (r := 2283 / 1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have hexp : (1 / 2 : ℝ) * Real.exp (-Real.pi * t₀) < 1 / 1000 := by
    have h1 : Real.exp (-Real.pi * t₀) < 1 / 500 := by
      rw [show -Real.pi * t₀ = -(Real.pi * t₀) by ring, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (by norm_num), show (1 / 500 : ℝ)⁻¹ = 500 by norm_num]
      have he10 : (500 : ℝ) < Real.exp 10 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 9
        norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
      have h2 : Real.exp 10 < Real.exp (Real.pi * t₀) := Real.exp_lt_exp.mpr (by nlinarith)
      exact he10.trans h2
    linarith
  have hlog_sub_pos : 0 < Real.log (t₀ / 2) - Real.log Real.pi := by
    have hlt : Real.pi < t₀ / 2 := by linarith
    linarith [Real.log_lt_log Real.pi_pos hlt]
  have hmain : -((11 / 5 : ℝ) / Real.pi) * Real.log Real.pi + ((11 / 5 : ℝ) / Real.pi) * Real.log (t₀ / 2) <
      ((11 / 5 : ℝ) * (10000 / 31415)) * (341 / 100 - 143 / 125) := by
    have heq : -((11 / 5 : ℝ) / Real.pi) * Real.log Real.pi + ((11 / 5 : ℝ) / Real.pi) * Real.log (t₀ / 2) =
        ((11 / 5 : ℝ) * (1 / Real.pi)) * (Real.log (t₀ / 2) - Real.log Real.pi) := by ring
    rw [heq]
    exact mul_lt_mul'' (by linarith only [hinv_pi_hi]) (by linarith only [hlt0, hlpi])
      (by positivity) hlog_sub_pos.le
  have ht1 : ((1 / 4) ^ 3 + 3 * (1 / 4) ^ 2 * ((11 / 5 : ℝ) / 2) * (2 / Real.pi) +
      3 * (1 / 4) * ((11 / 5 : ℝ) / 2) ^ 2 * (1 / 2) + ((11 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) /
        (6 * ((t₀ - 11 / 5 : ℝ) / 2) ^ 2) <
      ((1 / 4) ^ 3 + 3 * (1 / 4) ^ 2 * ((11 / 5 : ℝ) / 2) * (2 * (10000 / 31415)) +
      3 * (1 / 4) * ((11 / 5 : ℝ) / 2) ^ 2 * (1 / 2) + ((11 / 5 : ℝ) / 2) ^ 3 * (4 / 3 * (10000 / 31415))) /
        (6 * ((569 / 10 - 11 / 5 : ℝ) / 2) ^ 2) := by
    have hnum : (1 / 4 : ℝ) ^ 3 + 3 * (1 / 4) ^ 2 * ((11 / 5 : ℝ) / 2) * (2 / Real.pi) +
        3 * (1 / 4) * ((11 / 5 : ℝ) / 2) ^ 2 * (1 / 2) + ((11 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi)) <
        (1 / 4 : ℝ) ^ 3 + 3 * (1 / 4) ^ 2 * ((11 / 5 : ℝ) / 2) * (2 * (10000 / 31415)) +
        3 * (1 / 4) * ((11 / 5 : ℝ) / 2) ^ 2 * (1 / 2) + ((11 / 5 : ℝ) / 2) ^ 3 * (4 / 3 * (10000 / 31415)) := by
      have hd2 : (2 : ℝ) / Real.pi = 2 * (1 / Real.pi) := by ring
      have hd3 : (4 : ℝ) / (3 * Real.pi) = (4 / 3 : ℝ) * (1 / Real.pi) := by ring
      rw [hd2, hd3]; linarith only [hinv_pi_hi]
    have hden : (6 : ℝ) * ((569 / 10 - 11 / 5 : ℝ) / 2) ^ 2 ≤ 6 * ((t₀ - 11 / 5 : ℝ) / 2) ^ 2 := by nlinarith
    calc _ ≤ ((1 / 4 : ℝ) ^ 3 + 3 * (1 / 4) ^ 2 * ((11 / 5 : ℝ) / 2) * (2 / Real.pi) +
          3 * (1 / 4) * ((11 / 5 : ℝ) / 2) ^ 2 * (1 / 2) + ((11 / 5 : ℝ) / 2) ^ 3 * (4 / (3 * Real.pi))) /
            (6 * ((569 / 10 - 11 / 5 : ℝ) / 2) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ < _ := div_lt_div_of_pos_right hnum (by norm_num)
  have ht2a : ((11 / 5 : ℝ) / Real.pi - 1 / 4) / (t₀ - 11 / 5) <
      ((11 / 5 : ℝ) * (10000 / 31415) - 1 / 4) / (569 / 10 - 11 / 5) := by
    have hnum_pos : (0 : ℝ) < (11 / 5 : ℝ) / Real.pi - 1 / 4 := by
      rw [show (11 / 5 : ℝ) / Real.pi = (11 / 5) * (1 / Real.pi) by ring]
      have : (10000 / 31416 : ℝ) < 1 / Real.pi := by
        rw [show (10000 / 31416 : ℝ) = 1 / (31416 / 10000) by norm_num]
        exact one_div_lt_one_div_of_lt Real.pi_pos hpi_hi
      linarith
    have hnum : (11 / 5 : ℝ) / Real.pi - 1 / 4 < (11 / 5 : ℝ) * (10000 / 31415) - 1 / 4 := by
      rw [show (11 / 5 : ℝ) / Real.pi = (11 / 5) * (1 / Real.pi) by ring]; linarith only [hinv_pi_hi]
    calc _ ≤ ((11 / 5 : ℝ) / Real.pi - 1 / 4) / (569 / 10 - 11 / 5) :=
          div_le_div_of_nonneg_left hnum_pos.le (by norm_num) (by linarith)
      _ < _ := div_lt_div_of_pos_right hnum (by norm_num)
  have ht2b : (1 / 4 : ℝ) * ((3 / 4) / (t₀ - 11 / 5)) ≤ (1 / 4) * ((3 / 4) / (569 / 10 - 11 / 5)) := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) < 569 / 10 - 11 / 5) (by linarith : (569 / 10 : ℝ) - 11 / 5 ≤ t₀ - 11 / 5)
    linarith
  have ht2c : (1 / 8 : ℝ) / (6 * (t₀ / 2) ^ 2) ≤ (1 / 8) / (6 * (569 / 10 / 2 : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have ht2d : (1 / 4 : ℝ) / t₀ ≤ (1 / 4) / (569 / 10) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht_lo
  linarith only [hmain, ht1, ht2a, ht2b, ht2c, ht2d, hterm3, hlrat, hlM1, hlM2, hlM3, hlM4, hexp, hlEh]

private lemma half_unif_no_crit_zero {t₀ r₀ zc : ℝ}
    (ht_lo : (569 / 10 : ℝ) ≤ t₀) (ht_hi : t₀ ≤ 121 / 2)
    (hr₀ : 0 < r₀) (hrR : r₀ < 11 / 5) (hzc : 0 < zc)
    (hrzc : r₀ * (119 / 10) ≤ (11 / 5) * zc)
    (hζ_c : zc ≤ ‖riemannZeta ⟨1 / 2, t₀⟩‖)
    {s : ℂ} (hs_re : s.re = 1 / 2) (hs_im : |s.im - t₀| ≤ r₀) :
    riemannZeta s ≠ 0 := by
  have hlog_ineq : Real.log (119 / 10 : ℝ) - Real.log zc ≤ Real.log ((11 / 5 : ℝ) / r₀) := by
    rw [← Real.log_div (by norm_num) hzc.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hzc hr₀]
    linarith
  have hhb := half_unif_hbound ht_lo ht_hi
  have hball : ‖s - (⟨1 / 2, t₀⟩ : ℂ)‖ ≤ r₀ := by
    have hsq : ‖s - (⟨1 / 2, t₀⟩ : ℂ)‖ ^ 2 ≤ r₀ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, hs_re]
      have := abs_le.mp hs_im; nlinarith
    nlinarith [norm_nonneg (s - (⟨1 / 2, t₀⟩ : ℂ))]
  exact jensen_disk_one_zero_half (t₀ := t₀) (R := 11 / 5) (r₀ := r₀)
    (M₁ := 159 / 100) (M₂ := 5 / 2) (M₃ := 191 / 50) (M₄ := 671 / 100) (zc := zc)
    hr₀ hrR (by norm_num) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hzc hζ_c
    (half_unif_band1 ht_lo ht_hi) (half_unif_band2 ht_lo ht_hi)
    (half_unif_band3 ht_lo ht_hi) (half_unif_band4 ht_lo ht_hi)
    (by linarith) hball


/- Log Bounds for n = 2..24 and Inverse Square Root Bounds -/

private lemma log_2_bounds : (69314718 / 100000000 : ℝ) < Real.log 2 ∧ Real.log 2 < 69314719 / 100000000 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma log_7_bounds : (194591 / 100000 : ℝ) < Real.log 7 ∧ Real.log 7 < 6081 / 3125 := by
  constructor
  · exact lt_log_of_exp_div_lt (k := 5) (r := 36894329 / 25000000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact log_lt_of_exp_div_gt (k := 4) (r := 1626577 / 1000000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)

private lemma log_11_bounds : (239789 / 100000 : ℝ) < Real.log 11 ∧ Real.log 11 < 23979 / 10000 := by
  constructor
  · exact lt_log_of_exp_div_lt (k := 3) (r := 111199 / 50000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact log_lt_of_exp_div_gt (k := 5) (r := 16153943 / 10000000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)

private lemma log_13_bounds : (128247 / 50000 : ℝ) < Real.log 13 ∧ Real.log 13 < 51299 / 20000 := by
  constructor
  · exact lt_log_of_exp_div_lt (k := 3) (r := 235133 / 100000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact log_lt_of_exp_div_gt (k := 8) (r := 68899001 / 50000000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)

private lemma log_17_bounds : (283321 / 100000 : ℝ) < Real.log 17 ∧ Real.log 17 < 141661 / 50000 := by
  constructor
  · exact lt_log_of_exp_div_lt (k := 3) (r := 2571281 / 1000000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact log_lt_of_exp_div_gt (k := 6) (r := 801761 / 500000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)

private lemma log_19_bounds : (294443 / 100000 : ℝ) < Real.log 19 ∧ Real.log 19 < 73611 / 25000 := by
  constructor
  · exact lt_log_of_exp_div_lt (k := 3) (r := 6671 / 2500) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact log_lt_of_exp_div_gt (k := 10) (r := 13423797 / 10000000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)

private lemma log_23_bounds : (313549 / 100000 : ℝ) < Real.log 23 ∧ Real.log 23 < 6271 / 2000 := by
  constructor
  · exact lt_log_of_exp_div_lt (k := 4) (r := 1094969 / 500000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  · exact log_lt_of_exp_div_gt (k := 7) (r := 782533 / 500000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num) (by norm_num)

private lemma log_4_bounds : (34657359 / 25000000 : ℝ) < Real.log 4 ∧ Real.log 4 < 69314719 / 50000000 := by
  have heq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ)) by norm_num, Real.log_pow]
    push_cast; ring
  rw [heq]
  exact ⟨by linarith only [log_2_bounds.1],
         by linarith only [log_2_bounds.2]⟩

private lemma log_6_bounds : (89587859 / 50000000 : ℝ) < Real.log 6 ∧ Real.log 6 < 179176719 / 100000000 := by
  have heq : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = (2 : ℝ) * (3 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [heq]
  exact ⟨by linarith only [log_2_bounds.1, log_3_bounds.1],
         by linarith only [log_2_bounds.2, log_3_bounds.2]⟩

private lemma log_8_bounds : (103972077 / 50000000 : ℝ) < Real.log 8 ∧ Real.log 8 < 207944157 / 100000000 := by
  have heq : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ)) by norm_num, Real.log_pow]
    push_cast; ring
  rw [heq]
  exact ⟨by linarith only [log_2_bounds.1],
         by linarith only [log_2_bounds.2]⟩

private lemma log_9_bounds : (109861 / 50000 : ℝ) < Real.log 9 ∧ Real.log 9 < 54931 / 25000 := by
  have heq : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = ((3 : ℝ) ^ (2 : ℕ)) by norm_num, Real.log_pow]
    push_cast; ring
  rw [heq]
  exact ⟨by linarith only [log_3_bounds.1],
         by linarith only [log_3_bounds.2]⟩

private lemma log_10_bounds : (115128859 / 50000000 : ℝ) < Real.log 10 ∧ Real.log 10 < 230258719 / 100000000 := by
  have heq : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = (2 : ℝ) * (5 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [heq]
  exact ⟨by linarith only [log_2_bounds.1, log_5_bounds.1],
         by linarith only [log_2_bounds.2, log_5_bounds.2]⟩

private lemma log_12_bounds : (62122609 / 25000000 : ℝ) < Real.log 12 ∧ Real.log 12 < 124245719 / 50000000 := by
  have heq : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = ((2 : ℝ) ^ (2 : ℕ)) * (3 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    simp only [Real.log_pow]
    push_cast; ring
  rw [heq]
  exact ⟨by linarith only [log_2_bounds.1, log_3_bounds.1],
         by linarith only [log_2_bounds.2, log_3_bounds.2]⟩

private lemma log_14_bounds : (131952859 / 50000000 : ℝ) < Real.log 14 ∧ Real.log 14 < 263906719 / 100000000 := by
  have heq : Real.log (14 : ℝ) = Real.log 2 + Real.log 7 := by
    rw [show (14 : ℝ) = (2 : ℝ) * (7 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [heq]
  exact ⟨by linarith only [log_2_bounds.1, log_7_bounds.1],
         by linarith only [log_2_bounds.2, log_7_bounds.2]⟩

private lemma log_15_bounds : (67701 / 25000 : ℝ) < Real.log 15 ∧ Real.log 15 < 135403 / 50000 := by
  have heq : Real.log (15 : ℝ) = Real.log 3 + Real.log 5 := by
    rw [show (15 : ℝ) = (3 : ℝ) * (5 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [heq]
  exact ⟨by linarith only [log_3_bounds.1, log_5_bounds.1],
         by linarith only [log_3_bounds.2, log_5_bounds.2]⟩

private lemma log_16_bounds : (34657359 / 12500000 : ℝ) < Real.log 16 ∧ Real.log 16 < 69314719 / 25000000 := by
  have heq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ)) by norm_num, Real.log_pow]
    push_cast; ring
  rw [heq]
  exact ⟨by linarith only [log_2_bounds.1],
         by linarith only [log_2_bounds.2]⟩

private lemma log_18_bounds : (144518359 / 50000000 : ℝ) < Real.log 18 ∧ Real.log 18 < 289038719 / 100000000 := by
  have heq : Real.log (18 : ℝ) = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = (2 : ℝ) * ((3 : ℝ) ^ (2 : ℕ)) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    simp only [Real.log_pow]
    push_cast; ring
  rw [heq]
  exact ⟨by linarith only [log_2_bounds.1, log_3_bounds.1],
         by linarith only [log_2_bounds.2, log_3_bounds.2]⟩

private lemma log_20_bounds : (74893109 / 25000000 : ℝ) < Real.log 20 ∧ Real.log 20 < 149786719 / 50000000 := by
  have heq : Real.log (20 : ℝ) = 2 * Real.log 2 + Real.log 5 := by
    rw [show (20 : ℝ) = ((2 : ℝ) ^ (2 : ℕ)) * (5 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    simp only [Real.log_pow]
    push_cast; ring
  rw [heq]
  exact ⟨by linarith only [log_2_bounds.1, log_5_bounds.1],
         by linarith only [log_2_bounds.2, log_5_bounds.2]⟩

private lemma log_21_bounds : (76113 / 25000 : ℝ) < Real.log 21 ∧ Real.log 21 < 152227 / 50000 := by
  have heq : Real.log (21 : ℝ) = Real.log 3 + Real.log 7 := by
    rw [show (21 : ℝ) = (3 : ℝ) * (7 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [heq]
  exact ⟨by linarith only [log_3_bounds.1, log_7_bounds.1],
         by linarith only [log_3_bounds.2, log_7_bounds.2]⟩

private lemma log_22_bounds : (154551859 / 50000000 : ℝ) < Real.log 22 ∧ Real.log 22 < 309104719 / 100000000 := by
  have heq : Real.log (22 : ℝ) = Real.log 2 + Real.log 11 := by
    rw [show (22 : ℝ) = (2 : ℝ) * (11 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [heq]
  exact ⟨by linarith only [log_2_bounds.1, log_11_bounds.1],
         by linarith only [log_2_bounds.2, log_11_bounds.2]⟩

private lemma log_24_bounds : (158902577 / 50000000 : ℝ) < Real.log 24 ∧ Real.log 24 < 317806157 / 100000000 := by
  have heq : Real.log (24 : ℝ) = 3 * Real.log 2 + Real.log 3 := by
    rw [show (24 : ℝ) = ((2 : ℝ) ^ (3 : ℕ)) * (3 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    simp only [Real.log_pow]
    push_cast; ring
  rw [heq]
  exact ⟨by linarith only [log_2_bounds.1, log_3_bounds.1],
         by linarith only [log_2_bounds.2, log_3_bounds.2]⟩

private lemma inv_sqrt_2_bounds : (7071 / 10000 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 70711 / 100000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_3_bounds : (11547 / 20000 : ℝ) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 7217 / 12500 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_4_bounds : (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (4 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_5_bounds : (44721 / 100000 : ℝ) ≤ (5 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (5 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 22361 / 50000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_6_bounds : (5103 / 12500 : ℝ) ≤ (6 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (6 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1633 / 4000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_7_bounds : (9449 / 25000 : ℝ) ≤ (7 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (7 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 37797 / 100000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_8_bounds : (7071 / 20000 : ℝ) ≤ (8 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (8 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 8839 / 25000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_9_bounds : (33333 / 100000 : ℝ) ≤ (9 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (9 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 16667 / 50000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_10_bounds : (15811 / 50000 : ℝ) ≤ (10 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (10 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 31623 / 100000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_11_bounds : (30151 / 100000 : ℝ) ≤ (11 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (11 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3769 / 12500 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_12_bounds : (28867 / 100000 : ℝ) ≤ (12 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (12 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 7217 / 25000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_13_bounds : (5547 / 20000 : ℝ) ≤ (13 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (13 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3467 / 12500 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_14_bounds : (13363 / 50000 : ℝ) ≤ (14 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (14 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 26727 / 100000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_15_bounds : (25819 / 100000 : ℝ) ≤ (15 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (15 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1291 / 5000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_16_bounds : (1 / 4 : ℝ) ≤ (16 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (16 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 4 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_17_bounds : (24253 / 100000 : ℝ) ≤ (17 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (17 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 12127 / 50000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_18_bounds : (2357 / 10000 : ℝ) ≤ (18 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (18 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 23571 / 100000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_19_bounds : (22941 / 100000 : ℝ) ≤ (19 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (19 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 11471 / 50000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_20_bounds : (559 / 2500 : ℝ) ≤ (20 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (20 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 22361 / 100000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_21_bounds : (21821 / 100000 : ℝ) ≤ (21 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (21 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 10911 / 50000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_22_bounds : (533 / 2500 : ℝ) ≤ (22 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (22 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 21321 / 100000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_23_bounds : (20851 / 100000 : ℝ) ≤ (23 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (23 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 5213 / 25000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma inv_sqrt_24_bounds : (5103 / 25000 : ℝ) ≤ (24 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (24 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 20413 / 100000 :=
  rpow_neg_half_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


/- Ultra-Compact Linear Trig Bound and N = 24 Projection Evaluators -/

private lemma lin_cos_sin_small {u u_lo u_hi umax umin a1 b1 bound : ℝ}
    (hlo : u_lo ≤ u) (hhi : u ≤ u_hi) (hmax1 : umax ≤ 1)
    (hmax_lo : -umax ≤ u_lo) (hmax_hi : u_hi ≤ umax)
    (hmin_nn : 0 ≤ umin) (hmin : umin ≤ |u|)
    (hb : bound ≤ (if 0 ≤ a1 then a1 * (1 - umax ^ 2 / 2 - umax ^ 4 * (5 / 96))
        else a1 * (1 - umin ^ 2 / 2 + umax ^ 4 * (5 / 96))) +
      (if 0 ≤ b1 then b1 * (u_lo - u_lo ^ 3 / 6 - umax ^ 5 / 100)
        else b1 * (u_hi - u_hi ^ 3 / 6 + umax ^ 5 / 100))) :
    bound ≤ a1 * Real.cos u + b1 * Real.sin u := by
  have hcs := cos_sin_small_bounds hlo hhi hmax1 hmax_lo hmax_hi hmin_nn hmin
  have ha : (if 0 ≤ a1 then a1 * (1 - umax ^ 2 / 2 - umax ^ 4 * (5 / 96))
      else a1 * (1 - umin ^ 2 / 2 + umax ^ 4 * (5 / 96))) ≤ a1 * Real.cos u := by
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left hcs.1 h
    · exact mul_le_mul_of_nonpos_left hcs.2.1 (le_of_not_ge h)
  have hbb : (if 0 ≤ b1 then b1 * (u_lo - u_lo ^ 3 / 6 - umax ^ 5 / 100)
      else b1 * (u_hi - u_hi ^ 3 / 6 + umax ^ 5 / 100)) ≤ b1 * Real.sin u := by
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left hcs.2.2.1 h
    · exact mul_le_mul_of_nonpos_left hcs.2.2.2 (le_of_not_ge h)
  linarith

private lemma abs_ge_of_sign_case {u u_lo u_hi umin : ℝ} (hlo : u_lo ≤ u) (hhi : u ≤ u_hi)
    (h : (0 ≤ u_lo ∧ umin ≤ u_lo) ∨ (u_hi ≤ 0 ∧ umin ≤ -u_hi) ∨ umin = 0) : umin ≤ |u| := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h0
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [h0]; exact abs_nonneg u

private lemma tq0 {t L l_lo l_hi α β bound : ℝ} (m : ℕ) (u_lo u_hi umax umin : ℝ)
    (hl : l_lo < L ∧ L < l_hi)
    (hc : 0 ≤ t ∧ u_lo ≤ t * l_lo - (4 * m : ℝ) * (3141593 / 2000000) ∧
      t * l_hi - (4 * m : ℝ) * (3141592 / 2000000) ≤ u_hi ∧
      umax ≤ 1 ∧ -umax ≤ u_lo ∧ u_hi ≤ umax ∧ 0 ≤ umin ∧
      ((0 ≤ u_lo ∧ umin ≤ u_lo) ∨ (u_hi ≤ 0 ∧ umin ≤ -u_hi) ∨ umin = 0) ∧
      bound ≤ (if 0 ≤ α then α * (1 - umax ^ 2 / 2 - umax ^ 4 * (5 / 96))
        else α * (1 - umin ^ 2 / 2 + umax ^ 4 * (5 / 96))) +
      (if 0 ≤ β then β * (u_lo - u_lo ^ 3 / 6 - umax ^ 5 / 100)
        else β * (u_hi - u_hi ^ 3 / 6 + umax ^ 5 / 100))) :
    bound ≤ α * Real.cos (t * L) + β * Real.sin (t * L) := by
  rcases hc with ⟨ht, hulo, huhi, hmax1, hmax_lo, hmax_hi, hmin_nn, hmin, hb⟩
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  let u := t * L - (4 * m : ℝ) * Real.pi / 2
  have hshift : t * L = u + m * (2 * Real.pi) := by dsimp only [u]; ring
  have hu_lo : u_lo ≤ u := by
    have h1 : t * l_lo ≤ t * L := mul_le_mul_of_nonneg_left hl.1.le ht
    have h2 : (4 * m : ℝ) * Real.pi / 2 ≤ (4 * m : ℝ) * (3141593 / 2000000) := by
      have hm : (0 : ℝ) ≤ (4 * m : ℝ) := by positivity
      nlinarith
    dsimp only [u]; linarith
  have hu_hi : u ≤ u_hi := by
    have h1 : t * L ≤ t * l_hi := mul_le_mul_of_nonneg_left hl.2.le ht
    have h2 : (4 * m : ℝ) * (3141592 / 2000000) ≤ (4 * m : ℝ) * Real.pi / 2 := by
      have hm : (0 : ℝ) ≤ (4 * m : ℝ) := by positivity
      nlinarith
    dsimp only [u]; linarith
  rw [hshift, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  exact lin_cos_sin_small hu_lo hu_hi hmax1 hmax_lo hmax_hi hmin_nn
    (abs_ge_of_sign_case hu_lo hu_hi hmin) hb

private lemma tq1 {t L l_lo l_hi α β bound : ℝ} (m : ℕ) (u_lo u_hi umax umin : ℝ)
    (hl : l_lo < L ∧ L < l_hi)
    (hc : 0 ≤ t ∧ u_lo ≤ t * l_lo - (4 * m + 1 : ℝ) * (3141593 / 2000000) ∧
      t * l_hi - (4 * m + 1 : ℝ) * (3141592 / 2000000) ≤ u_hi ∧
      umax ≤ 1 ∧ -umax ≤ u_lo ∧ u_hi ≤ umax ∧ 0 ≤ umin ∧
      ((0 ≤ u_lo ∧ umin ≤ u_lo) ∨ (u_hi ≤ 0 ∧ umin ≤ -u_hi) ∨ umin = 0) ∧
      bound ≤ (if 0 ≤ β then β * (1 - umax ^ 2 / 2 - umax ^ 4 * (5 / 96))
        else β * (1 - umin ^ 2 / 2 + umax ^ 4 * (5 / 96))) +
      (if 0 ≤ -α then (-α) * (u_lo - u_lo ^ 3 / 6 - umax ^ 5 / 100)
        else (-α) * (u_hi - u_hi ^ 3 / 6 + umax ^ 5 / 100))) :
    bound ≤ α * Real.cos (t * L) + β * Real.sin (t * L) := by
  rcases hc with ⟨ht, hulo, huhi, hmax1, hmax_lo, hmax_hi, hmin_nn, hmin, hb⟩
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  let u := t * L - (4 * m + 1 : ℝ) * Real.pi / 2
  have hshift : t * L = (u + Real.pi / 2) + m * (2 * Real.pi) := by dsimp only [u]; ring
  have hu_lo : u_lo ≤ u := by
    have h1 : t * l_lo ≤ t * L := mul_le_mul_of_nonneg_left hl.1.le ht
    have h2 : (4 * m + 1 : ℝ) * Real.pi / 2 ≤ (4 * m + 1 : ℝ) * (3141593 / 2000000) := by
      have hm : (0 : ℝ) ≤ (4 * m + 1 : ℝ) := by positivity
      nlinarith
    dsimp only [u]; linarith
  have hu_hi : u ≤ u_hi := by
    have h1 : t * L ≤ t * l_hi := mul_le_mul_of_nonneg_left hl.2.le ht
    have h2 : (4 * m + 1 : ℝ) * (3141592 / 2000000) ≤ (4 * m + 1 : ℝ) * Real.pi / 2 := by
      have hm : (0 : ℝ) ≤ (4 * m + 1 : ℝ) := by positivity
      nlinarith
    dsimp only [u]; linarith
  have hc' : Real.cos (t * L) = -Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring,
      Real.cos_pi_div_two_sub, Real.sin_neg]
  have hs' : Real.sin (t * L) = Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u + Real.pi / 2 = Real.pi / 2 - (-u) by ring,
      Real.sin_pi_div_two_sub, Real.cos_neg]
  rw [hc', hs']
  have h := lin_cos_sin_small hu_lo hu_hi hmax1 hmax_lo hmax_hi hmin_nn
    (abs_ge_of_sign_case hu_lo hu_hi hmin) hb
  linarith

private lemma tq2 {t L l_lo l_hi α β bound : ℝ} (m : ℕ) (u_lo u_hi umax umin : ℝ)
    (hl : l_lo < L ∧ L < l_hi)
    (hc : 0 ≤ t ∧ u_lo ≤ t * l_lo - (4 * m + 2 : ℝ) * (3141593 / 2000000) ∧
      t * l_hi - (4 * m + 2 : ℝ) * (3141592 / 2000000) ≤ u_hi ∧
      umax ≤ 1 ∧ -umax ≤ u_lo ∧ u_hi ≤ umax ∧ 0 ≤ umin ∧
      ((0 ≤ u_lo ∧ umin ≤ u_lo) ∨ (u_hi ≤ 0 ∧ umin ≤ -u_hi) ∨ umin = 0) ∧
      bound ≤ (if 0 ≤ -α then (-α) * (1 - umax ^ 2 / 2 - umax ^ 4 * (5 / 96))
        else (-α) * (1 - umin ^ 2 / 2 + umax ^ 4 * (5 / 96))) +
      (if 0 ≤ -β then (-β) * (u_lo - u_lo ^ 3 / 6 - umax ^ 5 / 100)
        else (-β) * (u_hi - u_hi ^ 3 / 6 + umax ^ 5 / 100))) :
    bound ≤ α * Real.cos (t * L) + β * Real.sin (t * L) := by
  rcases hc with ⟨ht, hulo, huhi, hmax1, hmax_lo, hmax_hi, hmin_nn, hmin, hb⟩
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  let u := t * L - (4 * m + 2 : ℝ) * Real.pi / 2
  have hshift : t * L = (u + Real.pi) + m * (2 * Real.pi) := by dsimp only [u]; ring
  have hu_lo : u_lo ≤ u := by
    have h1 : t * l_lo ≤ t * L := mul_le_mul_of_nonneg_left hl.1.le ht
    have h2 : (4 * m + 2 : ℝ) * Real.pi / 2 ≤ (4 * m + 2 : ℝ) * (3141593 / 2000000) := by
      have hm : (0 : ℝ) ≤ (4 * m + 2 : ℝ) := by positivity
      nlinarith
    dsimp only [u]; linarith
  have hu_hi : u ≤ u_hi := by
    have h1 : t * L ≤ t * l_hi := mul_le_mul_of_nonneg_left hl.2.le ht
    have h2 : (4 * m + 2 : ℝ) * (3141592 / 2000000) ≤ (4 * m + 2 : ℝ) * Real.pi / 2 := by
      have hm : (0 : ℝ) ≤ (4 * m + 2 : ℝ) := by positivity
      nlinarith
    dsimp only [u]; linarith
  have hc' : Real.cos (t * L) = -Real.cos u := by
    rw [hshift, cos_add_int_mul_two_pi, Real.cos_add_pi]
  have hs' : Real.sin (t * L) = -Real.sin u := by
    rw [hshift, sin_add_int_mul_two_pi, Real.sin_add_pi]
  rw [hc', hs']
  have h := lin_cos_sin_small hu_lo hu_hi hmax1 hmax_lo hmax_hi hmin_nn
    (abs_ge_of_sign_case hu_lo hu_hi hmin) hb
  linarith

private lemma tq3 {t L l_lo l_hi α β bound : ℝ} (m : ℕ) (u_lo u_hi umax umin : ℝ)
    (hl : l_lo < L ∧ L < l_hi)
    (hc : 0 ≤ t ∧ u_lo ≤ t * l_lo - (4 * m + 3 : ℝ) * (3141593 / 2000000) ∧
      t * l_hi - (4 * m + 3 : ℝ) * (3141592 / 2000000) ≤ u_hi ∧
      umax ≤ 1 ∧ -umax ≤ u_lo ∧ u_hi ≤ umax ∧ 0 ≤ umin ∧
      ((0 ≤ u_lo ∧ umin ≤ u_lo) ∨ (u_hi ≤ 0 ∧ umin ≤ -u_hi) ∨ umin = 0) ∧
      bound ≤ (if 0 ≤ -β then (-β) * (1 - umax ^ 2 / 2 - umax ^ 4 * (5 / 96))
        else (-β) * (1 - umin ^ 2 / 2 + umax ^ 4 * (5 / 96))) +
      (if 0 ≤ α then α * (u_lo - u_lo ^ 3 / 6 - umax ^ 5 / 100)
        else α * (u_hi - u_hi ^ 3 / 6 + umax ^ 5 / 100))) :
    bound ≤ α * Real.cos (t * L) + β * Real.sin (t * L) := by
  rcases hc with ⟨ht, hulo, huhi, hmax1, hmax_lo, hmax_hi, hmin_nn, hmin, hb⟩
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < 3141593 / 1000000 := by linarith [Real.pi_lt_d6]
  let u := t * L - (4 * m + 3 : ℝ) * Real.pi / 2
  have hshift : t * L = (u - Real.pi / 2) + (m + 1 : ℕ) * (2 * Real.pi) := by
    dsimp only [u]; push_cast; ring
  have hu_lo : u_lo ≤ u := by
    have h1 : t * l_lo ≤ t * L := mul_le_mul_of_nonneg_left hl.1.le ht
    have h2 : (4 * m + 3 : ℝ) * Real.pi / 2 ≤ (4 * m + 3 : ℝ) * (3141593 / 2000000) := by
      have hm : (0 : ℝ) ≤ (4 * m + 3 : ℝ) := by positivity
      nlinarith
    dsimp only [u]; linarith
  have hu_hi : u ≤ u_hi := by
    have h1 : t * L ≤ t * l_hi := mul_le_mul_of_nonneg_left hl.2.le ht
    have h2 : (4 * m + 3 : ℝ) * (3141592 / 2000000) ≤ (4 * m + 3 : ℝ) * Real.pi / 2 := by
      have hm : (0 : ℝ) ≤ (4 * m + 3 : ℝ) := by positivity
      nlinarith
    dsimp only [u]; linarith
  have hc' : Real.cos (t * L) = Real.sin u := by
    rw [hshift, cos_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring,
      Real.cos_neg, Real.cos_pi_div_two_sub]
  have hs' : Real.sin (t * L) = -Real.cos u := by
    rw [hshift, sin_add_int_mul_two_pi, show u - Real.pi / 2 = -(Real.pi / 2 - u) by ring,
      Real.sin_neg, Real.sin_pi_div_two_sub]
  rw [hc', hs']
  have h := lin_cos_sin_small hu_lo hu_hi hmax1 hmax_lo hmax_hi hmin_nn
    (abs_ge_of_sign_case hu_lo hu_hi hmin) hb
  linarith

private lemma proj_le_norm {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≤ 1) (z : ℂ) :
    a * z.re + b * z.im ≤ ‖z‖ := by
  by_cases h : a * z.re + b * z.im ≤ 0
  · exact h.trans (norm_nonneg z)
  · have hpos : 0 ≤ a * z.re + b * z.im := le_of_not_ge h
    have hsq : (a * z.re + b * z.im) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hcs : (a * z.re + b * z.im) ^ 2 ≤ (a ^ 2 + b ^ 2) * (z.re * z.re + z.im * z.im) := by
        nlinarith [sq_nonneg (a * z.im - b * z.re)]
      have hnn : 0 ≤ z.re * z.re + z.im * z.im := by nlinarith
      nlinarith
    nlinarith [norm_nonneg z]

private lemma scale_half_ge {r r_lo r_hi x lb : ℝ} (hr : r_lo ≤ r ∧ r ≤ r_hi) (hlo : 0 ≤ r_lo)
    (hx : lb ≤ x) :
    (if 0 ≤ lb then r_lo * lb else r_hi * lb) ≤ r * x := by
  have hr_nn : 0 ≤ r := le_trans hlo hr.1
  split_ifs with h
  · calc r_lo * lb ≤ r * lb := mul_le_mul_of_nonneg_right hr.1 h
      _ ≤ r * x := mul_le_mul_of_nonneg_left hx hr_nn
  · have hneg : lb ≤ 0 := le_of_not_ge h
    calc r_hi * lb ≤ r * lb := mul_le_mul_of_nonpos_right hr.2 hneg
      _ ≤ r * x := mul_le_mul_of_nonneg_left hx hr_nn

private lemma sum23_le {a x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
    y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 : ℝ}
    (h2 : x2 ≤ y2) (h3 : x3 ≤ y3) (h4 : x4 ≤ y4) (h5 : x5 ≤ y5) (h6 : x6 ≤ y6) (h7 : x7 ≤ y7)
    (h8 : x8 ≤ y8) (h9 : x9 ≤ y9) (h10 : x10 ≤ y10) (h11 : x11 ≤ y11) (h12 : x12 ≤ y12)
    (h13 : x13 ≤ y13) (h14 : x14 ≤ y14) (h15 : x15 ≤ y15) (h16 : x16 ≤ y16) (h17 : x17 ≤ y17)
    (h18 : x18 ≤ y18) (h19 : x19 ≤ y19) (h20 : x20 ≤ y20) (h21 : x21 ≤ y21) (h22 : x22 ≤ y22)
    (h23 : x23 ≤ y23) (h24 : x24 ≤ y24) :
    a + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 +
      x17 + x18 + x19 + x20 + x21 + x22 + x23 + x24 ≤
    a + y2 + y3 + y4 + y5 + y6 + y7 + y8 + y9 + y10 + y11 + y12 + y13 + y14 + y15 + y16 +
      y17 + y18 + y19 + y20 + y21 + y22 + y23 + y24 := by
  linarith

private lemma norm_zeta_c1_24_ge {t a b zc rem S0 S1 S2 S3 : ℝ}
    {v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : ℝ}
    (ht : 0 < t) (hab : a ^ 2 + b ^ 2 ≤ 1)
    (hS0 : 0 ≤ S0) (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2) (hS3 : 0 ≤ S3)
    (hn0 : 1 + t ^ 2 ≤ S0 ^ 2) (hn1 : 4 + t ^ 2 ≤ S1 ^ 2)
    (hn2 : 9 + t ^ 2 ≤ S2 ^ 2) (hn3 : 16 + t ^ 2 ≤ S3 ^ 2)
    (hrem : S0 * S1 * S2 * S3 / (720 * 4 * 24 ^ 4) ≤ rem)
    (h2 : v2 ≤ a * Real.cos (t * Real.log 2) + (-b) * Real.sin (t * Real.log 2))
    (h3 : v3 ≤ a * Real.cos (t * Real.log 3) + (-b) * Real.sin (t * Real.log 3))
    (h4 : v4 ≤ a * Real.cos (t * Real.log 4) + (-b) * Real.sin (t * Real.log 4))
    (h5 : v5 ≤ a * Real.cos (t * Real.log 5) + (-b) * Real.sin (t * Real.log 5))
    (h6 : v6 ≤ a * Real.cos (t * Real.log 6) + (-b) * Real.sin (t * Real.log 6))
    (h7 : v7 ≤ a * Real.cos (t * Real.log 7) + (-b) * Real.sin (t * Real.log 7))
    (h8 : v8 ≤ a * Real.cos (t * Real.log 8) + (-b) * Real.sin (t * Real.log 8))
    (h9 : v9 ≤ a * Real.cos (t * Real.log 9) + (-b) * Real.sin (t * Real.log 9))
    (h10 : v10 ≤ a * Real.cos (t * Real.log 10) + (-b) * Real.sin (t * Real.log 10))
    (h11 : v11 ≤ a * Real.cos (t * Real.log 11) + (-b) * Real.sin (t * Real.log 11))
    (h12 : v12 ≤ a * Real.cos (t * Real.log 12) + (-b) * Real.sin (t * Real.log 12))
    (h13 : v13 ≤ a * Real.cos (t * Real.log 13) + (-b) * Real.sin (t * Real.log 13))
    (h14 : v14 ≤ a * Real.cos (t * Real.log 14) + (-b) * Real.sin (t * Real.log 14))
    (h15 : v15 ≤ a * Real.cos (t * Real.log 15) + (-b) * Real.sin (t * Real.log 15))
    (h16 : v16 ≤ a * Real.cos (t * Real.log 16) + (-b) * Real.sin (t * Real.log 16))
    (h17 : v17 ≤ a * Real.cos (t * Real.log 17) + (-b) * Real.sin (t * Real.log 17))
    (h18 : v18 ≤ a * Real.cos (t * Real.log 18) + (-b) * Real.sin (t * Real.log 18))
    (h19 : v19 ≤ a * Real.cos (t * Real.log 19) + (-b) * Real.sin (t * Real.log 19))
    (h20 : v20 ≤ a * Real.cos (t * Real.log 20) + (-b) * Real.sin (t * Real.log 20))
    (h21 : v21 ≤ a * Real.cos (t * Real.log 21) + (-b) * Real.sin (t * Real.log 21))
    (h22 : v22 ≤ a * Real.cos (t * Real.log 22) + (-b) * Real.sin (t * Real.log 22))
    (h23 : v23 ≤ a * Real.cos (t * Real.log 23) + (-b) * Real.sin (t * Real.log 23))
    (h24 : v24 ≤ (a * (1 / 2 + 1 / 288) + b * (-24 / t + t / 288)) * Real.cos (t * Real.log 24) +
      (a * (-24 / t + t / 288) - b * (1 / 2 + 1 / 288)) * Real.sin (t * Real.log 24))
    (hsum : zc + rem ≤ a + v2 / 2 + v3 / 3 + v4 / 4 + v5 / 5 + v6 / 6 + v7 / 7 + v8 / 8 +
      v9 / 9 + v10 / 10 + v11 / 11 + v12 / 12 + v13 / 13 + v14 / 14 + v15 / 15 + v16 / 16 +
      v17 / 17 + v18 / 18 + v19 / 19 + v20 / 20 + v21 / 21 + v22 / 22 + v23 / 23 + v24 / 24) :
    zc ≤ ‖riemannZeta ⟨1, t⟩‖ := by
  let s : ℂ := ⟨1, t⟩
  have hs_pos : 0 < s.re := by simp [s]
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this; linarith
  have hEM := riemannZeta_eq_eulerMaclaurin4_from 23 hs_pos hs1
  have h24c : (((23 : ℕ) + 1 : ℝ) : ℂ) = ((24 : ℝ) : ℂ) := by norm_num
  have h288c : (12 : ℂ) * ((24 : ℝ) : ℂ) = 288 := by norm_num
  rw [h24c, h288c] at hEM
  let w : ℂ := ((24 : ℝ) : ℂ) / (s - 1) + 1 / 2 + s / 288
  let p : ℂ := (∑ j ∈ Finset.range 23, ((j + 1 : ℝ) : ℂ) ^ (-s)) + ((24 : ℝ) : ℂ) ^ (-s) * w
  have hs_sub : s - 1 = ⟨0, t⟩ := by apply Complex.ext <;> simp [s]
  have hw_re : w.re = 1 / 2 + 1 / 288 := by
    dsimp only [w]
    rw [hs_sub]
    simp only [s, Complex.add_re, Complex.div_re, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_apply,
      mul_zero, zero_mul, add_zero, zero_add]
    have htne : t ≠ 0 := ht.ne'
    field_simp [htne]; ring
  have hw_im : w.im = -24 / t + t / 288 := by
    dsimp only [w]
    rw [hs_sub]
    simp only [s, Complex.add_im, Complex.div_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_apply,
      mul_zero, zero_mul, add_zero, zero_add]
    have htne : t ≠ 0 := ht.ne'
    field_simp [htne]; ring
  have hproj_n : ∀ n : ℕ, 0 < n →
      a * (((n : ℝ) : ℂ) ^ (-s)).re + b * (((n : ℝ) : ℂ) ^ (-s)).im =
      (a * Real.cos (t * Real.log n) + (-b) * Real.sin (t * Real.log n)) / (n : ℝ) := by
    intro n hn
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [cpow_neg_re_eq hpos s, cpow_neg_im_eq hpos s]
    simp only [s, Real.rpow_neg_one]
    ring
  have hproj_24 : a * (((24 : ℝ) : ℂ) ^ (-s) * w).re +
      b * (((24 : ℝ) : ℂ) ^ (-s) * w).im =
      ((a * w.re + b * w.im) * Real.cos (t * Real.log 24) +
        (a * w.im - b * w.re) * Real.sin (t * Real.log 24)) / 24 := by
    simp only [Complex.mul_re, Complex.mul_im]
    rw [cpow_neg_re_eq (by norm_num : (0 : ℝ) < 24) s, cpow_neg_im_eq (by norm_num : (0 : ℝ) < 24) s]
    simp only [s, Real.rpow_neg_one]
    ring
  have hp_proj : a * p.re + b * p.im =
      a + (a * Real.cos (t * Real.log 2) + (-b) * Real.sin (t * Real.log 2)) / 2 +
      (a * Real.cos (t * Real.log 3) + (-b) * Real.sin (t * Real.log 3)) / 3 +
      (a * Real.cos (t * Real.log 4) + (-b) * Real.sin (t * Real.log 4)) / 4 +
      (a * Real.cos (t * Real.log 5) + (-b) * Real.sin (t * Real.log 5)) / 5 +
      (a * Real.cos (t * Real.log 6) + (-b) * Real.sin (t * Real.log 6)) / 6 +
      (a * Real.cos (t * Real.log 7) + (-b) * Real.sin (t * Real.log 7)) / 7 +
      (a * Real.cos (t * Real.log 8) + (-b) * Real.sin (t * Real.log 8)) / 8 +
      (a * Real.cos (t * Real.log 9) + (-b) * Real.sin (t * Real.log 9)) / 9 +
      (a * Real.cos (t * Real.log 10) + (-b) * Real.sin (t * Real.log 10)) / 10 +
      (a * Real.cos (t * Real.log 11) + (-b) * Real.sin (t * Real.log 11)) / 11 +
      (a * Real.cos (t * Real.log 12) + (-b) * Real.sin (t * Real.log 12)) / 12 +
      (a * Real.cos (t * Real.log 13) + (-b) * Real.sin (t * Real.log 13)) / 13 +
      (a * Real.cos (t * Real.log 14) + (-b) * Real.sin (t * Real.log 14)) / 14 +
      (a * Real.cos (t * Real.log 15) + (-b) * Real.sin (t * Real.log 15)) / 15 +
      (a * Real.cos (t * Real.log 16) + (-b) * Real.sin (t * Real.log 16)) / 16 +
      (a * Real.cos (t * Real.log 17) + (-b) * Real.sin (t * Real.log 17)) / 17 +
      (a * Real.cos (t * Real.log 18) + (-b) * Real.sin (t * Real.log 18)) / 18 +
      (a * Real.cos (t * Real.log 19) + (-b) * Real.sin (t * Real.log 19)) / 19 +
      (a * Real.cos (t * Real.log 20) + (-b) * Real.sin (t * Real.log 20)) / 20 +
      (a * Real.cos (t * Real.log 21) + (-b) * Real.sin (t * Real.log 21)) / 21 +
      (a * Real.cos (t * Real.log 22) + (-b) * Real.sin (t * Real.log 22)) / 22 +
      (a * Real.cos (t * Real.log 23) + (-b) * Real.sin (t * Real.log 23)) / 23 +
      ((a * w.re + b * w.im) * Real.cos (t * Real.log 24) +
        (a * w.im - b * w.re) * Real.sin (t * Real.log 24)) / 24 := by
    dsimp only [p]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Complex.add_re, Complex.add_im]
    norm_num only [Nat.cast_ofNat, Nat.cast_zero, zero_add]
    have h1 : ((1 : ℝ) : ℂ) ^ (-s) = 1 := by simp [Complex.one_cpow]
    rw [h1, Complex.one_re, Complex.one_im]
    have q2 := hproj_n 2 (by norm_num); have q3 := hproj_n 3 (by norm_num)
    have q4 := hproj_n 4 (by norm_num); have q5 := hproj_n 5 (by norm_num)
    have q6 := hproj_n 6 (by norm_num); have q7 := hproj_n 7 (by norm_num)
    have q8 := hproj_n 8 (by norm_num); have q9 := hproj_n 9 (by norm_num)
    have q10 := hproj_n 10 (by norm_num); have q11 := hproj_n 11 (by norm_num)
    have q12 := hproj_n 12 (by norm_num); have q13 := hproj_n 13 (by norm_num)
    have q14 := hproj_n 14 (by norm_num); have q15 := hproj_n 15 (by norm_num)
    have q16 := hproj_n 16 (by norm_num); have q17 := hproj_n 17 (by norm_num)
    have q18 := hproj_n 18 (by norm_num); have q19 := hproj_n 19 (by norm_num)
    have q20 := hproj_n 20 (by norm_num); have q21 := hproj_n 21 (by norm_num)
    have q22 := hproj_n 22 (by norm_num); have q23 := hproj_n 23 (by norm_num)
    simp only [Nat.cast_ofNat] at q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23
    linear_combination q2 + q3 + q4 + q5 + q6 + q7 + q8 + q9 + q10 + q11 + q12 + q13 + q14 + q15 + q16 + q17 + q18 + q19 + q20 + q21 + q22 + q23 + hproj_24
  have hp_ge : zc + rem ≤ ‖p‖ := by
    have hpr := proj_le_norm hab p
    rw [hp_proj, hw_re, hw_im] at hpr
    have hle := sum23_le (a := a)
      (div_le_div_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 2)) (div_le_div_of_nonneg_right h3 (by norm_num : (0 : ℝ) ≤ 3))
      (div_le_div_of_nonneg_right h4 (by norm_num : (0 : ℝ) ≤ 4)) (div_le_div_of_nonneg_right h5 (by norm_num : (0 : ℝ) ≤ 5))
      (div_le_div_of_nonneg_right h6 (by norm_num : (0 : ℝ) ≤ 6)) (div_le_div_of_nonneg_right h7 (by norm_num : (0 : ℝ) ≤ 7))
      (div_le_div_of_nonneg_right h8 (by norm_num : (0 : ℝ) ≤ 8)) (div_le_div_of_nonneg_right h9 (by norm_num : (0 : ℝ) ≤ 9))
      (div_le_div_of_nonneg_right h10 (by norm_num : (0 : ℝ) ≤ 10)) (div_le_div_of_nonneg_right h11 (by norm_num : (0 : ℝ) ≤ 11))
      (div_le_div_of_nonneg_right h12 (by norm_num : (0 : ℝ) ≤ 12)) (div_le_div_of_nonneg_right h13 (by norm_num : (0 : ℝ) ≤ 13))
      (div_le_div_of_nonneg_right h14 (by norm_num : (0 : ℝ) ≤ 14)) (div_le_div_of_nonneg_right h15 (by norm_num : (0 : ℝ) ≤ 15))
      (div_le_div_of_nonneg_right h16 (by norm_num : (0 : ℝ) ≤ 16)) (div_le_div_of_nonneg_right h17 (by norm_num : (0 : ℝ) ≤ 17))
      (div_le_div_of_nonneg_right h18 (by norm_num : (0 : ℝ) ≤ 18)) (div_le_div_of_nonneg_right h19 (by norm_num : (0 : ℝ) ≤ 19))
      (div_le_div_of_nonneg_right h20 (by norm_num : (0 : ℝ) ≤ 20)) (div_le_div_of_nonneg_right h21 (by norm_num : (0 : ℝ) ≤ 21))
      (div_le_div_of_nonneg_right h22 (by norm_num : (0 : ℝ) ≤ 22)) (div_le_div_of_nonneg_right h23 (by norm_num : (0 : ℝ) ≤ 23))
      (div_le_div_of_nonneg_right h24 (by norm_num : (0 : ℝ) ≤ 24))
    exact hsum.trans (hle.trans hpr)
  have hrem_le : ‖(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail 23 s‖ ≤ rem := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hns0 : ‖s‖ ≤ S0 := by
      have hsq : ‖s‖ ^ 2 ≤ S0 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; nlinarith only [hn0]
      nlinarith only [hsq, norm_nonneg s, hS0]
    have hns1 : ‖s + 1‖ ≤ S1 := by
      have hsq : ‖s + 1‖ ^ 2 ≤ S1 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; nlinarith only [hn1]
      nlinarith only [hsq, norm_nonneg (s + 1), hS1]
    have hns2 : ‖s + 2‖ ≤ S2 := by
      have hsq : ‖s + 2‖ ^ 2 ≤ S2 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; nlinarith only [hn2]
      nlinarith only [hsq, norm_nonneg (s + 2), hS2]
    have hns3 : ‖s + 3‖ ≤ S3 := by
      have hsq : ‖s + 3‖ ^ 2 ≤ S3 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; nlinarith only [hn3]
      nlinarith only [hsq, norm_nonneg (s + 3), hS3]
    have hprod : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ S0 * S1 * S2 * S3 := by
      have p01 := mul_le_mul hns0 hns1 (norm_nonneg _) hS0
      have p23 := mul_le_mul hns2 hns3 (norm_nonneg _) hS2
      have h1 := mul_le_mul p01 p23 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hS0 hS1)
      linarith only [h1]
    have hc24 := norm_cTerm4Tail_le 23 hs_pos
    have h24eq : ((23 : ℕ) + 1 : ℝ) ^ (-(s.re + 3)) = 1 / (24 : ℝ) ^ 4 := by
      rw [show ((23 : ℕ) + 1 : ℝ) = 24 by norm_num,
        show -(s.re + 3 : ℝ) = ((-4 : ℤ) : ℝ) by simp [s]; norm_num, Real.rpow_intCast]
      norm_num
    rw [h24eq] at hc24
    have hc24' : ‖cTerm4Tail 23 s‖ ≤ (1 / (30 * 4)) * (1 / (24 : ℝ) ^ 4) := by
      have hre : s.re + 3 = 4 := by simp [s]; norm_num
      rwa [hre] at hc24
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 24))
      hc24' (norm_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hS0 hS1) hS2) hS3) (by norm_num))
    linarith only [hmul, hrem]
  have htri := norm_sub_norm_le p ((s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail 23 s)
  change zc ≤ ‖riemannZeta s‖
  rw [hEM]
  change zc ≤ ‖p - (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail 23 s‖
  linarith only [hp_ge, hrem_le, htri]

private lemma norm_zeta_half_24_ge {t a b zc rem S0 S1 S2 S3 : ℝ}
    {v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : ℝ}
    (ht : 0 < t) (hab : a ^ 2 + b ^ 2 ≤ 1)
    (hS0 : 0 ≤ S0) (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2) (hS3 : 0 ≤ S3)
    (hn0 : 1 / 4 + t ^ 2 ≤ S0 ^ 2) (hn1 : 9 / 4 + t ^ 2 ≤ S1 ^ 2)
    (hn2 : 25 / 4 + t ^ 2 ≤ S2 ^ 2) (hn3 : 49 / 4 + t ^ 2 ≤ S3 ^ 2)
    (hrem : S0 * S1 * S2 * S3 / (720 * (7 / 2)) * (20413 / 100000) / (24 ^ 3) ≤ rem)
    (h2 : v2 ≤ a * Real.cos (t * Real.log 2) + (-b) * Real.sin (t * Real.log 2))
    (h3 : v3 ≤ a * Real.cos (t * Real.log 3) + (-b) * Real.sin (t * Real.log 3))
    (h4 : v4 ≤ a * Real.cos (t * Real.log 4) + (-b) * Real.sin (t * Real.log 4))
    (h5 : v5 ≤ a * Real.cos (t * Real.log 5) + (-b) * Real.sin (t * Real.log 5))
    (h6 : v6 ≤ a * Real.cos (t * Real.log 6) + (-b) * Real.sin (t * Real.log 6))
    (h7 : v7 ≤ a * Real.cos (t * Real.log 7) + (-b) * Real.sin (t * Real.log 7))
    (h8 : v8 ≤ a * Real.cos (t * Real.log 8) + (-b) * Real.sin (t * Real.log 8))
    (h9 : v9 ≤ a * Real.cos (t * Real.log 9) + (-b) * Real.sin (t * Real.log 9))
    (h10 : v10 ≤ a * Real.cos (t * Real.log 10) + (-b) * Real.sin (t * Real.log 10))
    (h11 : v11 ≤ a * Real.cos (t * Real.log 11) + (-b) * Real.sin (t * Real.log 11))
    (h12 : v12 ≤ a * Real.cos (t * Real.log 12) + (-b) * Real.sin (t * Real.log 12))
    (h13 : v13 ≤ a * Real.cos (t * Real.log 13) + (-b) * Real.sin (t * Real.log 13))
    (h14 : v14 ≤ a * Real.cos (t * Real.log 14) + (-b) * Real.sin (t * Real.log 14))
    (h15 : v15 ≤ a * Real.cos (t * Real.log 15) + (-b) * Real.sin (t * Real.log 15))
    (h16 : v16 ≤ a * Real.cos (t * Real.log 16) + (-b) * Real.sin (t * Real.log 16))
    (h17 : v17 ≤ a * Real.cos (t * Real.log 17) + (-b) * Real.sin (t * Real.log 17))
    (h18 : v18 ≤ a * Real.cos (t * Real.log 18) + (-b) * Real.sin (t * Real.log 18))
    (h19 : v19 ≤ a * Real.cos (t * Real.log 19) + (-b) * Real.sin (t * Real.log 19))
    (h20 : v20 ≤ a * Real.cos (t * Real.log 20) + (-b) * Real.sin (t * Real.log 20))
    (h21 : v21 ≤ a * Real.cos (t * Real.log 21) + (-b) * Real.sin (t * Real.log 21))
    (h22 : v22 ≤ a * Real.cos (t * Real.log 22) + (-b) * Real.sin (t * Real.log 22))
    (h23 : v23 ≤ a * Real.cos (t * Real.log 23) + (-b) * Real.sin (t * Real.log 23))
    (h24 : v24 ≤ (a * (-12 / (1 / 4 + t ^ 2) + 1 / 2 + 1 / 576) + b * (-24 * t / (1 / 4 + t ^ 2) + t / 288)) * Real.cos (t * Real.log 24) +
      (a * (-24 * t / (1 / 4 + t ^ 2) + t / 288) - b * (-12 / (1 / 4 + t ^ 2) + 1 / 2 + 1 / 576)) * Real.sin (t * Real.log 24))
    (hsum : zc + rem ≤ a +
      (if 0 ≤ v2 then (7071 / 10000) * v2 else (70711 / 100000) * v2) +
      (if 0 ≤ v3 then (11547 / 20000) * v3 else (7217 / 12500) * v3) +
      (if 0 ≤ v4 then (1 / 2) * v4 else (1 / 2) * v4) +
      (if 0 ≤ v5 then (44721 / 100000) * v5 else (22361 / 50000) * v5) +
      (if 0 ≤ v6 then (5103 / 12500) * v6 else (1633 / 4000) * v6) +
      (if 0 ≤ v7 then (9449 / 25000) * v7 else (37797 / 100000) * v7) +
      (if 0 ≤ v8 then (7071 / 20000) * v8 else (8839 / 25000) * v8) +
      (if 0 ≤ v9 then (33333 / 100000) * v9 else (16667 / 50000) * v9) +
      (if 0 ≤ v10 then (15811 / 50000) * v10 else (31623 / 100000) * v10) +
      (if 0 ≤ v11 then (30151 / 100000) * v11 else (3769 / 12500) * v11) +
      (if 0 ≤ v12 then (28867 / 100000) * v12 else (7217 / 25000) * v12) +
      (if 0 ≤ v13 then (5547 / 20000) * v13 else (3467 / 12500) * v13) +
      (if 0 ≤ v14 then (13363 / 50000) * v14 else (26727 / 100000) * v14) +
      (if 0 ≤ v15 then (25819 / 100000) * v15 else (1291 / 5000) * v15) +
      (if 0 ≤ v16 then (1 / 4) * v16 else (1 / 4) * v16) +
      (if 0 ≤ v17 then (24253 / 100000) * v17 else (12127 / 50000) * v17) +
      (if 0 ≤ v18 then (2357 / 10000) * v18 else (23571 / 100000) * v18) +
      (if 0 ≤ v19 then (22941 / 100000) * v19 else (11471 / 50000) * v19) +
      (if 0 ≤ v20 then (559 / 2500) * v20 else (22361 / 100000) * v20) +
      (if 0 ≤ v21 then (21821 / 100000) * v21 else (10911 / 50000) * v21) +
      (if 0 ≤ v22 then (533 / 2500) * v22 else (21321 / 100000) * v22) +
      (if 0 ≤ v23 then (20851 / 100000) * v23 else (5213 / 25000) * v23) +
      (if 0 ≤ v24 then (5103 / 25000) * v24 else (20413 / 100000) * v24)) :
    zc ≤ ‖riemannZeta ⟨1 / 2, t⟩‖ := by
  let s : ℂ := ⟨1 / 2, t⟩
  have hs_pos : 0 < s.re := by simp [s]
  have hs1 : s ≠ 1 := fun h => by have := congrArg Complex.im h; simp [s] at this; linarith
  have hEM := riemannZeta_eq_eulerMaclaurin4_from 23 hs_pos hs1
  have h24c : (((23 : ℕ) + 1 : ℝ) : ℂ) = ((24 : ℝ) : ℂ) := by norm_num
  have h288c : (12 : ℂ) * ((24 : ℝ) : ℂ) = 288 := by norm_num
  rw [h24c, h288c] at hEM
  let w : ℂ := ((24 : ℝ) : ℂ) / (s - 1) + 1 / 2 + s / 288
  let p : ℂ := (∑ j ∈ Finset.range 23, ((j + 1 : ℝ) : ℂ) ^ (-s)) + ((24 : ℝ) : ℂ) ^ (-s) * w
  have hs_sub : s - 1 = ⟨-(1 / 2), t⟩ := by
    apply Complex.ext
    · simp [s]; norm_num
    · simp [s]
  have hden_ne : (1 / 4 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have hw_re : w.re = -12 / (1 / 4 + t ^ 2) + 1 / 2 + 1 / 576 := by
    dsimp only [w]
    rw [hs_sub]
    simp only [s, Complex.add_re, Complex.div_re, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_apply,
      mul_zero, zero_mul, add_zero, zero_add]
    have hden2 : -(1 / 2 : ℝ) * -(1 / 2) + t * t = 1 / 4 + t ^ 2 := by ring
    rw [hden2]; field_simp [hden_ne]; ring
  have hw_im : w.im = -24 * t / (1 / 4 + t ^ 2) + t / 288 := by
    dsimp only [w]
    rw [hs_sub]
    simp only [s, Complex.add_im, Complex.div_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_apply,
      mul_zero, zero_mul, add_zero, zero_add]
    have hden2 : -(1 / 2 : ℝ) * -(1 / 2) + t * t = 1 / 4 + t ^ 2 := by ring
    rw [hden2]; field_simp [hden_ne]; ring
  have hproj_n : ∀ n : ℕ, 0 < n →
      a * (((n : ℝ) : ℂ) ^ (-s)).re + b * (((n : ℝ) : ℂ) ^ (-s)).im =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log n) + (-b) * Real.sin (t * Real.log n)) := by
    intro n hn
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [cpow_neg_re_eq hpos s, cpow_neg_im_eq hpos s]
    simp only [s]; ring
  have hproj_24 : a * (((24 : ℝ) : ℂ) ^ (-s) * w).re +
      b * (((24 : ℝ) : ℂ) ^ (-s) * w).im =
      (24 : ℝ) ^ (-(1 / 2 : ℝ)) * ((a * w.re + b * w.im) * Real.cos (t * Real.log 24) +
        (a * w.im - b * w.re) * Real.sin (t * Real.log 24)) := by
    simp only [Complex.mul_re, Complex.mul_im]
    rw [cpow_neg_re_eq (by norm_num : (0 : ℝ) < 24) s, cpow_neg_im_eq (by norm_num : (0 : ℝ) < 24) s]
    simp only [s]; ring
  have hp_proj : a * p.re + b * p.im =
      a + (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 2) + (-b) * Real.sin (t * Real.log 2)) +
      (3 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 3) + (-b) * Real.sin (t * Real.log 3)) +
      (4 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 4) + (-b) * Real.sin (t * Real.log 4)) +
      (5 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 5) + (-b) * Real.sin (t * Real.log 5)) +
      (6 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 6) + (-b) * Real.sin (t * Real.log 6)) +
      (7 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 7) + (-b) * Real.sin (t * Real.log 7)) +
      (8 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 8) + (-b) * Real.sin (t * Real.log 8)) +
      (9 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 9) + (-b) * Real.sin (t * Real.log 9)) +
      (10 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 10) + (-b) * Real.sin (t * Real.log 10)) +
      (11 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 11) + (-b) * Real.sin (t * Real.log 11)) +
      (12 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 12) + (-b) * Real.sin (t * Real.log 12)) +
      (13 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 13) + (-b) * Real.sin (t * Real.log 13)) +
      (14 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 14) + (-b) * Real.sin (t * Real.log 14)) +
      (15 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 15) + (-b) * Real.sin (t * Real.log 15)) +
      (16 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 16) + (-b) * Real.sin (t * Real.log 16)) +
      (17 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 17) + (-b) * Real.sin (t * Real.log 17)) +
      (18 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 18) + (-b) * Real.sin (t * Real.log 18)) +
      (19 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 19) + (-b) * Real.sin (t * Real.log 19)) +
      (20 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 20) + (-b) * Real.sin (t * Real.log 20)) +
      (21 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 21) + (-b) * Real.sin (t * Real.log 21)) +
      (22 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 22) + (-b) * Real.sin (t * Real.log 22)) +
      (23 : ℝ) ^ (-(1 / 2 : ℝ)) * (a * Real.cos (t * Real.log 23) + (-b) * Real.sin (t * Real.log 23)) +
      (24 : ℝ) ^ (-(1 / 2 : ℝ)) * ((a * w.re + b * w.im) * Real.cos (t * Real.log 24) +
        (a * w.im - b * w.re) * Real.sin (t * Real.log 24)) := by
    dsimp only [p]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Complex.add_re, Complex.add_im]
    norm_num only [Nat.cast_ofNat, Nat.cast_zero, zero_add]
    have h1 : ((1 : ℝ) : ℂ) ^ (-s) = 1 := by simp [Complex.one_cpow]
    rw [h1, Complex.one_re, Complex.one_im]
    have q2 := hproj_n 2 (by norm_num); have q3 := hproj_n 3 (by norm_num)
    have q4 := hproj_n 4 (by norm_num); have q5 := hproj_n 5 (by norm_num)
    have q6 := hproj_n 6 (by norm_num); have q7 := hproj_n 7 (by norm_num)
    have q8 := hproj_n 8 (by norm_num); have q9 := hproj_n 9 (by norm_num)
    have q10 := hproj_n 10 (by norm_num); have q11 := hproj_n 11 (by norm_num)
    have q12 := hproj_n 12 (by norm_num); have q13 := hproj_n 13 (by norm_num)
    have q14 := hproj_n 14 (by norm_num); have q15 := hproj_n 15 (by norm_num)
    have q16 := hproj_n 16 (by norm_num); have q17 := hproj_n 17 (by norm_num)
    have q18 := hproj_n 18 (by norm_num); have q19 := hproj_n 19 (by norm_num)
    have q20 := hproj_n 20 (by norm_num); have q21 := hproj_n 21 (by norm_num)
    have q22 := hproj_n 22 (by norm_num); have q23 := hproj_n 23 (by norm_num)
    simp only [Nat.cast_ofNat] at q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22 q23
    linear_combination q2 + q3 + q4 + q5 + q6 + q7 + q8 + q9 + q10 + q11 + q12 + q13 + q14 + q15 + q16 + q17 + q18 + q19 + q20 + q21 + q22 + q23 + hproj_24
  have s2 := scale_half_ge inv_sqrt_2_bounds (by norm_num) h2
  have s3 := scale_half_ge inv_sqrt_3_bounds (by norm_num) h3
  have s4 := scale_half_ge inv_sqrt_4_bounds (by norm_num) h4
  have s5 := scale_half_ge inv_sqrt_5_bounds (by norm_num) h5
  have s6 := scale_half_ge inv_sqrt_6_bounds (by norm_num) h6
  have s7 := scale_half_ge inv_sqrt_7_bounds (by norm_num) h7
  have s8 := scale_half_ge inv_sqrt_8_bounds (by norm_num) h8
  have s9 := scale_half_ge inv_sqrt_9_bounds (by norm_num) h9
  have s10 := scale_half_ge inv_sqrt_10_bounds (by norm_num) h10
  have s11 := scale_half_ge inv_sqrt_11_bounds (by norm_num) h11
  have s12 := scale_half_ge inv_sqrt_12_bounds (by norm_num) h12
  have s13 := scale_half_ge inv_sqrt_13_bounds (by norm_num) h13
  have s14 := scale_half_ge inv_sqrt_14_bounds (by norm_num) h14
  have s15 := scale_half_ge inv_sqrt_15_bounds (by norm_num) h15
  have s16 := scale_half_ge inv_sqrt_16_bounds (by norm_num) h16
  have s17 := scale_half_ge inv_sqrt_17_bounds (by norm_num) h17
  have s18 := scale_half_ge inv_sqrt_18_bounds (by norm_num) h18
  have s19 := scale_half_ge inv_sqrt_19_bounds (by norm_num) h19
  have s20 := scale_half_ge inv_sqrt_20_bounds (by norm_num) h20
  have s21 := scale_half_ge inv_sqrt_21_bounds (by norm_num) h21
  have s22 := scale_half_ge inv_sqrt_22_bounds (by norm_num) h22
  have s23 := scale_half_ge inv_sqrt_23_bounds (by norm_num) h23
  have s24 := scale_half_ge inv_sqrt_24_bounds (by norm_num) h24
  have hp_ge : zc + rem ≤ ‖p‖ := by
    have hpr := proj_le_norm hab p
    rw [hp_proj, hw_re, hw_im] at hpr
    have hle := sum23_le (a := a) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24
    exact hsum.trans (hle.trans hpr)
  have hrem_le : ‖(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail 23 s‖ ≤ rem := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hns0 : ‖s‖ ≤ S0 := by
      have hsq : ‖s‖ ^ 2 ≤ S0 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; nlinarith only [hn0]
      nlinarith only [hsq, norm_nonneg s, hS0]
    have hns1 : ‖s + 1‖ ≤ S1 := by
      have hsq : ‖s + 1‖ ^ 2 ≤ S1 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; nlinarith only [hn1]
      nlinarith only [hsq, norm_nonneg (s + 1), hS1]
    have hns2 : ‖s + 2‖ ≤ S2 := by
      have hsq : ‖s + 2‖ ^ 2 ≤ S2 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; nlinarith only [hn2]
      nlinarith only [hsq, norm_nonneg (s + 2), hS2]
    have hns3 : ‖s + 3‖ ≤ S3 := by
      have hsq : ‖s + 3‖ ^ 2 ≤ S3 ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; nlinarith only [hn3]
      nlinarith only [hsq, norm_nonneg (s + 3), hS3]
    have hprod : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ ≤ S0 * S1 * S2 * S3 := by
      have p01 := mul_le_mul hns0 hns1 (norm_nonneg _) hS0
      have p23 := mul_le_mul hns2 hns3 (norm_nonneg _) hS2
      have h1 := mul_le_mul p01 p23 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hS0 hS1)
      linarith only [h1]
    have hc24 := norm_cTerm4Tail_le 23 hs_pos
    have h24eq : ((23 : ℕ) + 1 : ℝ) ^ (-(s.re + 3)) = (24 : ℝ) ^ (-(1 / 2 : ℝ)) / (24 : ℝ) ^ 3 := by
      rw [show ((23 : ℕ) + 1 : ℝ) = 24 by norm_num,
        show -(s.re + 3 : ℝ) = -(1 / 2 : ℝ) + (-3) by simp [s]; ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 24)]
      norm_num [Real.rpow_neg]
      ring
    rw [h24eq] at hc24
    have hre : s.re + 3 = 7 / 2 := by simp [s]; norm_num
    rw [hre] at hc24
    have hc24' : ‖cTerm4Tail 23 s‖ ≤ (1 / (30 * (7 / 2))) * ((20413 / 100000 : ℝ) / (24 : ℝ) ^ 3) := by
      have h24b := inv_sqrt_24_bounds.2
      have hdiv : (24 : ℝ) ^ (-(1 / 2 : ℝ)) / (24 : ℝ) ^ 3 ≤ (20413 / 100000 : ℝ) / (24 : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right h24b (by norm_num)
      have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 1 / (30 * (7 / 2)))
      linarith only [hc24, hmul]
    have hmul := mul_le_mul (div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 24))
      hc24' (norm_nonneg _) (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hS0 hS1) hS2) hS3) (by norm_num))
    linarith only [hmul, hrem]
  have htri := norm_sub_norm_le p ((s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail 23 s)
  change zc ≤ ‖riemannZeta s‖
  rw [hEM]
  change zc ≤ ‖p - (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail 23 s‖
  linarith only [hp_ge, hrem_le, htri]


/- Certified Center Norm Lower Bounds for All 18 Disks -/

private lemma norm_zeta_c1_d1_ge : (111 / 100 : ℝ) ≤ ‖riemannZeta ⟨1, 1147 / 20⟩‖ :=
  norm_zeta_c1_24_ge (t := 1147 / 20) (a := 999 / 1000) (b := -(19 / 500))
    (zc := 111 / 100) (rem := 57 / 5000)
    (S0 := 1434 / 25) (S1 := 5739 / 100) (S2 := 5743 / 100) (S3 := 5749 / 100)
    (v2 := -(1719 / 4000)) (v3 := 24759 / 25000) (v4 := -(60101 / 100000)) (v5 := -(503 / 1250)) (v6 := -(58027 / 100000)) (v7 := 1663 / 50000) (v8 := 98651 / 100000) (v9 := 47531 / 50000) (v10 := 99733 / 100000) (v11 := 35411 / 50000) (v12 := -(45399 / 100000)) (v13 := -(41509 / 50000)) (v14 := 86067 / 100000) (v15 := -(4769 / 20000)) (v16 := -(6283 / 20000)) (v17 := 15139 / 25000) (v18 := -(71531 / 100000)) (v19 := 64637 / 100000) (v20 := -(3273 / 6250)) (v21 := 20523 / 100000) (v22 := 6577 / 25000) (v23 := -(38041 / 50000)) (v24 := 25039 / 50000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq1 6 (241 / 500) (4821 / 10000) (4821 / 10000) (241 / 500) log_2_bounds (by norm_num))
    (tq0 10 (867 / 5000) (1741 / 10000) (1741 / 10000) (867 / 5000) log_3_bounds (by norm_num))
    (tq3 12 (-(6067 / 10000)) (-(3033 / 5000)) (6067 / 10000) (3033 / 5000) log_4_bounds (by norm_num))
    (tq3 14 (-(1881 / 5000)) (-(751 / 2000)) (1881 / 5000) (751 / 2000) log_5_bounds (by norm_num))
    (tq1 16 (1311 / 2000) (3281 / 5000) (3281 / 5000) (1311 / 2000) log_6_bounds (by norm_num))
    (tq3 17 (713 / 10000) (9 / 125) (9 / 125) (713 / 10000) log_7_bounds (by norm_num))
    (tq0 19 (-(623 / 5000)) (-(249 / 2000)) (623 / 5000) (249 / 2000) log_8_bounds (by norm_num))
    (tq0 20 (867 / 2500) (3481 / 10000) (3481 / 10000) (867 / 2500) log_9_bounds (by norm_num))
    (tq0 21 (529 / 5000) (533 / 5000) (533 / 5000) (529 / 5000) log_10_bounds (by norm_num))
    (tq0 22 (-(889 / 1250)) (-(444 / 625)) (889 / 1250) (444 / 625) log_11_bounds (by norm_num))
    (tq3 22 (-(4333 / 10000)) (-(173 / 400)) (4333 / 10000) (173 / 400) log_12_bounds (by norm_num))
    (tq2 23 (-(1389 / 2500)) (-(5549 / 10000)) (1389 / 2500) (5549 / 10000) log_13_bounds (by norm_num))
    (tq0 24 (2767 / 5000) (5541 / 10000) (5541 / 10000) (2767 / 5000) log_14_bounds (by norm_num))
    (tq3 24 (-(507 / 2500)) (-(403 / 2000)) (507 / 2500) (403 / 2000) log_15_bounds (by norm_num))
    (tq1 25 (143 / 400) (447 / 1250) (447 / 1250) (143 / 400) log_16_bounds (by norm_num))
    (tq3 25 (277 / 400) (1733 / 2500) (1733 / 2500) (277 / 400) log_17_bounds (by norm_num))
    (tq2 26 (-(7419 / 10000)) (-(3703 / 5000)) (7419 / 10000) (3703 / 5000) log_18_bounds (by norm_num))
    (tq0 27 (-(783 / 1000)) (-(7823 / 10000)) (783 / 1000) (7823 / 10000) log_19_bounds (by norm_num))
    (tq1 27 (5879 / 10000) (5887 / 10000) (5887 / 10000) (5879 / 10000) log_20_bounds (by norm_num))
    (tq3 27 (153 / 625) (2461 / 10000) (2461 / 10000) (153 / 625) log_21_bounds (by norm_num))
    (tq1 28 (-(2291 / 10000)) (-(2283 / 10000)) (2291 / 10000) (2283 / 10000) log_22_bounds (by norm_num))
    (tq2 28 (1499 / 2000) (3751 / 5000) (3751 / 5000) (1499 / 2000) log_23_bounds (by norm_num))
    (tq0 29 (61 / 1250) (99 / 2000) (99 / 2000) (61 / 1250) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_c1_d2_ge : (859 / 1000 : ℝ) ≤ ‖riemannZeta ⟨1, 1171 / 20⟩‖ :=
  norm_zeta_c1_24_ge (t := 1171 / 20) (a := 817 / 1000) (b := -(72 / 125))
    (zc := 859 / 1000) (rem := 31 / 2500)
    (S0 := 1464 / 25) (S1 := 5859 / 100) (S2 := 5863 / 100) (S3 := 5869 / 100)
    (v2 := -(64389 / 100000)) (v3 := 31909 / 50000) (v4 := 5287 / 12500) (v5 := 16157 / 20000) (v6 := -(81339 / 100000)) (v7 := 23897 / 25000) (v8 := -(19099 / 100000)) (v9 := -(8963 / 12500)) (v10 := -(15809 / 25000)) (v11 := 1087 / 100000) (v12 := 23149 / 25000) (v13 := 15981 / 50000) (v14 := -(100043 / 100000)) (v15 := 406 / 625) (v16 := -(289 / 4000)) (v17 := -(33323 / 100000)) (v18 := 6413 / 12500) (v19 := -(10731 / 20000)) (v20 := 10201 / 25000) (v21 := -(1613 / 10000)) (v22 := -(27207 / 100000)) (v23 := 36319 / 50000) (v24 := -(48013 / 100000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq2 6 (-(257 / 1000)) (-(2569 / 10000)) (257 / 1000) (2569 / 10000) log_2_bounds (by norm_num))
    (tq1 10 (-(791 / 10000)) (-(49 / 625)) (791 / 10000) (49 / 625) log_3_bounds (by norm_num))
    (tq0 13 (-(5139 / 10000)) (-(2569 / 5000)) (5139 / 10000) (2569 / 5000) log_4_bounds (by norm_num))
    (tq0 15 (-(157 / 10000)) (-(3 / 200)) (157 / 10000) (3 / 200) log_5_bounds (by norm_num))
    (tq3 16 (-(42 / 125)) (-(3353 / 10000)) (42 / 125) (3353 / 10000) log_6_bounds (by norm_num))
    (tq1 18 (-(919 / 1250)) (-(459 / 625)) (919 / 1250) (459 / 625) log_7_bounds (by norm_num))
    (tq2 19 (-(7709 / 10000)) (-(7707 / 10000)) (7709 / 10000) (7707 / 10000) log_8_bounds (by norm_num))
    (tq2 20 (-(1581 / 10000)) (-(98 / 625)) (1581 / 10000) (98 / 625) log_9_bounds (by norm_num))
    (tq2 21 (-(2727 / 10000)) (-(2719 / 10000)) (2727 / 10000) (2719 / 10000) log_10_bounds (by norm_num))
    (tq1 22 (1191 / 2000) (5963 / 10000) (5963 / 10000) (1191 / 2000) log_11_bounds (by norm_num))
    (tq1 23 (-(593 / 1000)) (-(2961 / 5000)) (593 / 1000) (2961 / 5000) log_12_bounds (by norm_num))
    (tq0 24 (-(6193 / 10000)) (-(1237 / 2000)) (6193 / 10000) (1237 / 2000) log_13_bounds (by norm_num))
    (tq2 24 (5787 / 10000) (2897 / 5000) (2897 / 5000) (5787 / 10000) log_14_bounds (by norm_num))
    (tq1 25 (-(237 / 2500)) (-(467 / 5000)) (237 / 2500) (467 / 5000) log_15_bounds (by norm_num))
    (tq3 25 (543 / 1000) (5431 / 10000) (5431 / 10000) (543 / 1000) log_16_bounds (by norm_num))
    (tq2 26 (-(31 / 50)) (-(6193 / 10000)) (31 / 50) (6193 / 10000) log_17_bounds (by norm_num))
    (tq0 27 (-(4151 / 10000)) (-(4137 / 10000)) (4151 / 10000) (4137 / 10000) log_18_bounds (by norm_num))
    (tq2 27 (-(3913 / 10000)) (-(781 / 2000)) (3913 / 10000) (781 / 2000) log_19_bounds (by norm_num))
    (tq0 28 (-(331 / 625)) (-(5289 / 10000)) (331 / 625) (5289 / 10000) log_20_bounds (by norm_num))
    (tq1 28 (3783 / 5000) (7579 / 10000) (7579 / 10000) (3783 / 5000) log_21_bounds (by norm_num))
    (tq3 28 (1693 / 5000) (3393 / 10000) (3393 / 10000) (1693 / 5000) log_22_bounds (by norm_num))
    (tq1 29 (-(2003 / 10000)) (-(499 / 2500)) (2003 / 10000) (499 / 2500) log_23_bounds (by norm_num))
    (tq2 29 (7209 / 10000) (451 / 625) (451 / 625) (7209 / 10000) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_c1_d3_ge : (103 / 250 : ℝ) ≤ ‖riemannZeta ⟨1, 1187 / 20⟩‖ :=
  norm_zeta_c1_24_ge (t := 1187 / 20) (a := 483 / 500) (b := -(257 / 1000))
    (zc := 103 / 250) (rem := 131 / 10000)
    (S0 := 1484 / 25) (S1 := 5939 / 100) (S2 := 5943 / 100) (S3 := 5949 / 100)
    (v2 := -(99901 / 100000)) (v3 := -(1039 / 2000)) (v4 := 93229 / 100000) (v5 := 52917 / 100000) (v6 := 18451 / 25000) (v7 := -(26873 / 50000)) (v8 := -(80699 / 100000)) (v9 := -(5727 / 25000)) (v10 := -(6459 / 25000)) (v11 := -(77613 / 100000)) (v12 := -(90647 / 100000)) (v13 := 7737 / 20000) (v14 := 18829 / 25000) (v15 := -(48587 / 50000)) (v16 := 3729 / 6250) (v17 := -(18321 / 100000)) (v18 := -(6799 / 100000)) (v19 := 13279 / 100000) (v20 := -(741 / 20000)) (v21 := -(10391 / 50000)) (v22 := 55523 / 100000) (v23 := -(44569 / 50000)) (v24 := 6571 / 12500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq2 6 (119 / 400) (186 / 625) (186 / 625) (119 / 400) log_2_bounds (by norm_num))
    (tq2 10 (-(771 / 1000)) (-(7703 / 10000)) (771 / 1000) (7703 / 10000) log_3_bounds (by norm_num))
    (tq0 13 (5951 / 10000) (372 / 625) (372 / 625) (5951 / 10000) log_4_bounds (by norm_num))
    (tq1 15 (-(299 / 1000)) (-(1491 / 5000)) (299 / 1000) (1491 / 5000) log_5_bounds (by norm_num))
    (tq0 17 (-(2367 / 5000)) (-(4727 / 10000)) (2367 / 5000) (4727 / 10000) log_6_bounds (by norm_num))
    (tq2 18 (-(1873 / 2500)) (-(1497 / 2000)) (1873 / 2500) (1497 / 2000) log_7_bounds (by norm_num))
    (tq3 19 (-(6781 / 10000)) (-(339 / 500)) (6781 / 10000) (339 / 500) log_8_bounds (by norm_num))
    (tq3 20 (18 / 625) (151 / 5000) (151 / 5000) (18 / 625) log_9_bounds (by norm_num))
    (tq3 21 (-(7 / 5000)) (-(7 / 10000)) (7 / 5000) (7 / 10000) log_10_bounds (by norm_num))
    (tq3 22 (-(3139 / 5000)) (-(627 / 1000)) (3139 / 5000) (627 / 1000) log_11_bounds (by norm_num))
    (tq2 23 (-(879 / 5000)) (-(1751 / 10000)) (879 / 5000) (1751 / 10000) log_12_bounds (by norm_num))
    (tq1 24 (-(1381 / 10000)) (-(687 / 5000)) (1381 / 10000) (687 / 5000) log_13_bounds (by norm_num))
    (tq0 25 (-(4517 / 10000)) (-(4509 / 10000)) (4517 / 10000) (4509 / 10000) log_14_bounds (by norm_num))
    (tq2 25 (5009 / 10000) (2511 / 5000) (2511 / 5000) (5009 / 10000) log_15_bounds (by norm_num))
    (tq1 26 (-(761 / 2000)) (-(951 / 2500)) (761 / 2000) (951 / 2500) log_16_bounds (by norm_num))
    (tq3 26 (757 / 10000) (153 / 2000) (153 / 2000) (757 / 10000) log_17_bounds (by norm_num))
    (tq1 27 (204 / 625) (1639 / 5000) (1639 / 5000) (204 / 625) log_18_bounds (by norm_num))
    (tq3 27 (787 / 2000) (1971 / 5000) (1971 / 5000) (787 / 2000) log_19_bounds (by norm_num))
    (tq1 28 (1481 / 5000) (2969 / 10000) (2969 / 10000) (1481 / 5000) log_20_bounds (by norm_num))
    (tq3 28 (253 / 5000) (13 / 250) (13 / 250) (253 / 5000) log_21_bounds (by norm_num))
    (tq1 29 (-(1651 / 5000)) (-(1647 / 5000)) (1651 / 5000) (1647 / 5000) log_22_bounds (by norm_num))
    (tq2 29 (7373 / 10000) (369 / 500) (369 / 500) (7373 / 10000) log_23_bounds (by norm_num))
    (tq0 30 (1217 / 10000) (49 / 400) (49 / 400) (1217 / 10000) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_c1_d4_ge : (93 / 200 : ℝ) ≤ ‖riemannZeta ⟨1, 1197 / 20⟩‖ :=
  norm_zeta_c1_24_ge (t := 1197 / 20) (a := 197 / 200) (b := 171 / 1000)
    (zc := 93 / 200) (rem := 27 / 2000)
    (S0 := 2993 / 50) (S1 := 5989 / 100) (S2 := 5993 / 100) (S3 := 5999 / 100)
    (v2 := -(34359 / 50000)) (v3 := -(24967 / 25000)) (v4 := 11021 / 100000) (v5 := -(62763 / 100000)) (v6 := 82491 / 100000) (v7 := -(2883 / 3125)) (v8 := 50801 / 100000) (v9 := 23983 / 25000) (v10 := 19317 / 20000) (v11 := 67351 / 100000) (v12 := -(32723 / 100000)) (v13 := -(48409 / 50000)) (v14 := 50211 / 100000) (v15 := 22001 / 50000) (v16 := -(5779 / 6250)) (v17 := 99523 / 100000) (v18 := -(93113 / 100000)) (v19 := 3567 / 4000) (v20 := -(92271 / 100000)) (v21 := 98441 / 100000) (v22 := -(49169 / 50000)) (v23 := 77831 / 100000) (v24 := -(1693 / 5000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq2 6 (6441 / 10000) (3221 / 5000) (3221 / 5000) (6441 / 10000) log_2_bounds (by norm_num))
    (tq2 10 (-(2217 / 10000)) (-(221 / 1000)) (2217 / 10000) (221 / 1000) log_3_bounds (by norm_num))
    (tq1 13 (-(113 / 400)) (-(353 / 1250)) (113 / 400) (353 / 1250) log_4_bounds (by norm_num))
    (tq1 15 (5057 / 10000) (1013 / 2000) (1013 / 2000) (5057 / 10000) log_5_bounds (by norm_num))
    (tq0 17 (169 / 400) (529 / 1250) (529 / 1250) (169 / 400) log_6_bounds (by norm_num))
    (tq2 18 (2237 / 10000) (449 / 2000) (449 / 2000) (2237 / 10000) log_7_bounds (by norm_num))
    (tq3 19 (226 / 625) (3617 / 10000) (3617 / 10000) (226 / 625) log_8_bounds (by norm_num))
    (tq0 21 (-(4433 / 10000)) (-(221 / 500)) (4433 / 10000) (221 / 500) log_9_bounds (by norm_num))
    (tq0 22 (-(4209 / 10000)) (-(2101 / 5000)) (4209 / 10000) (2101 / 5000) log_10_bounds (by norm_num))
    (tq3 22 (357 / 625) (5719 / 10000) (5719 / 10000) (357 / 625) log_11_bounds (by norm_num))
    (tq3 23 (-(2521 / 5000)) (-(2517 / 5000)) (2521 / 5000) (2517 / 5000) log_12_bounds (by norm_num))
    (tq2 24 (-(533 / 1250)) (-(4257 / 10000)) (533 / 1250) (4257 / 10000) log_13_bounds (by norm_num))
    (tq1 25 (-(7029 / 10000)) (-(3511 / 5000)) (7029 / 10000) (3511 / 5000) log_14_bounds (by norm_num))
    (tq3 25 (2841 / 10000) (571 / 2000) (571 / 2000) (2841 / 10000) log_15_bounds (by norm_num))
    (tq2 26 (-(113 / 200)) (-(5649 / 10000)) (113 / 200) (5649 / 10000) log_16_bounds (by norm_num))
    (tq0 27 (-(157 / 2000)) (-(777 / 10000)) (157 / 2000) (777 / 10000) log_17_bounds (by norm_num))
    (tq2 27 (251 / 1250) (1011 / 5000) (1011 / 5000) (251 / 1250) log_18_bounds (by norm_num))
    (tq0 28 (2949 / 10000) (739 / 2500) (739 / 2500) (2949 / 10000) log_19_bounds (by norm_num))
    (tq2 28 (2233 / 10000) (28 / 125) (28 / 125) (2233 / 10000) log_20_bounds (by norm_num))
    (tq0 29 (21 / 10000) (17 / 5000) (17 / 5000) (21 / 10000) log_21_bounds (by norm_num))
    (tq2 29 (-(711 / 2000)) (-(3547 / 10000)) (711 / 2000) (3547 / 10000) log_22_bounds (by norm_num))
    (tq3 29 (3671 / 5000) (147 / 200) (147 / 200) (3671 / 5000) log_23_bounds (by norm_num))
    (tq1 30 (7 / 50) (1407 / 10000) (1407 / 10000) (7 / 50) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_c1_d5_ge : (99 / 200 : ℝ) ≤ ‖riemannZeta ⟨1, 301 / 5⟩‖ :=
  norm_zeta_c1_24_ge (t := 301 / 5) (a := 963 / 1000) (b := 133 / 500)
    (zc := 99 / 200) (rem := 139 / 10000)
    (S0 := 6021 / 100) (S1 := 1506 / 25) (S2 := 1507 / 25) (S3 := 3017 / 50)
    (v2 := -(40813 / 100000)) (v3 := -(90717 / 100000)) (v4 := -(11363 / 25000)) (v5 := -(48663 / 50000)) (v6 := 6181 / 25000) (v7 := -(39093 / 100000)) (v8 := 97171 / 100000) (v9 := 82549 / 100000) (v10 := 19753 / 25000) (v11 := 49643 / 50000) (v12 := 29599 / 50000) (v13 := -(18447 / 25000)) (v14 := -(47113 / 100000)) (v15 := 99509 / 100000) (v16 := -(78037 / 100000)) (v17 := 37471 / 100000) (v18 := -(557 / 6250)) (v19 := -(2491 / 100000)) (v20 := -(371 / 12500)) (v21 := 5731 / 25000) (v22 := -(6841 / 12500)) (v23 := 86101 / 100000) (v24 := -(51183 / 100000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq3 6 (-(6841 / 10000)) (-(171 / 250)) (6841 / 10000) (171 / 250) log_2_bounds (by norm_num))
    (tq2 10 (407 / 2500) (327 / 2000) (327 / 2000) (407 / 2500) log_3_bounds (by norm_num))
    (tq1 13 (2027 / 10000) (507 / 2500) (507 / 2500) (2027 / 10000) log_4_bounds (by norm_num))
    (tq2 15 (-(5017 / 10000)) (-(501 / 1000)) (5017 / 10000) (501 / 1000) log_5_bounds (by norm_num))
    (tq1 17 (-(1303 / 2500)) (-(1041 / 2000)) (1303 / 2500) (1041 / 2000) log_6_bounds (by norm_num))
    (tq3 18 (-(333 / 500)) (-(6653 / 10000)) (333 / 500) (6653 / 10000) log_7_bounds (by norm_num))
    (tq0 20 (-(2407 / 5000)) (-(1203 / 2500)) (2407 / 5000) (1203 / 2500) log_8_bounds (by norm_num))
    (tq0 21 (3257 / 10000) (327 / 1000) (327 / 1000) (3257 / 10000) log_9_bounds (by norm_num))
    (tq0 22 (77 / 200) (1929 / 5000) (1929 / 5000) (77 / 200) log_10_bounds (by norm_num))
    (tq0 23 (-(1603 / 10000)) (-(399 / 2500)) (1603 / 10000) (399 / 2500) log_11_bounds (by norm_num))
    (tq3 23 (731 / 2000) (3663 / 10000) (3663 / 10000) (731 / 2000) log_12_bounds (by norm_num))
    (tq2 24 (4713 / 10000) (59 / 125) (59 / 125) (4713 / 10000) log_13_bounds (by norm_num))
    (tq1 25 (2207 / 10000) (443 / 2000) (443 / 2000) (2207 / 10000) log_14_bounds (by norm_num))
    (tq0 26 (-(3389 / 10000)) (-(27 / 80)) (3389 / 10000) (27 / 80) log_15_bounds (by norm_num))
    (tq2 26 (2027 / 5000) (811 / 2000) (811 / 2000) (2027 / 5000) log_16_bounds (by norm_num))
    (tq1 27 (-(411 / 625)) (-(6569 / 10000)) (411 / 625) (6569 / 10000) log_17_bounds (by norm_num))
    (tq3 27 (-(224 / 625)) (-(357 / 1000)) (224 / 625) (357 / 1000) log_18_bounds (by norm_num))
    (tq1 28 (-(1227 / 5000)) (-(1223 / 5000)) (1227 / 5000) (1223 / 5000) log_19_bounds (by norm_num))
    (tq3 28 (-(299 / 1000)) (-(2983 / 10000)) (299 / 1000) (2983 / 10000) log_20_bounds (by norm_num))
    (tq1 29 (-(5031 / 10000)) (-(2509 / 5000)) (5031 / 10000) (2509 / 5000) log_21_bounds (by norm_num))
    (tq2 29 (454 / 625) (909 / 1250) (909 / 1250) (454 / 625) log_22_bounds (by norm_num))
    (tq0 30 (2609 / 10000) (327 / 1250) (327 / 1250) (2609 / 10000) log_23_bounds (by norm_num))
    (tq2 30 (-(637 / 2000)) (-(1589 / 5000)) (637 / 2000) (1589 / 5000) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_h_lo1_ge : (199 / 200 : ℝ) ≤ ‖riemannZeta ⟨1 / 2, 1424 / 25⟩‖ :=
  norm_zeta_half_24_ge (t := 1424 / 25) (a := 799 / 1000) (b := 601 / 1000)
    (zc := 199 / 200) (rem := 619 / 10000)
    (S0 := 5697 / 100) (S1 := 2849 / 50) (S2 := 2851 / 50) (S3 := 5707 / 100)
    (v2 := -(75557 / 100000)) (v3 := 46203 / 50000) (v4 := -(24093 / 50000)) (v5 := -(35283 / 100000)) (v6 := -(56643 / 100000)) (v7 := -(5541 / 100000)) (v8 := 47359 / 50000) (v9 := 98461 / 100000) (v10 := 9639 / 10000) (v11 := 53901 / 100000) (v12 := -(34349 / 50000)) (v13 := -(3067 / 5000)) (v14 := 98107 / 100000) (v15 := -(11523 / 20000)) (v16 := 1849 / 25000) (v17 := 2859 / 12500) (v18 := -(17043 / 50000)) (v19 := 6989 / 25000) (v20 := -(3343 / 50000)) (v21 := -(3697 / 12500)) (v22 := 70947 / 100000) (v23 := -(12323 / 12500)) (v24 := 54051 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq1 6 (2117 / 10000) (1059 / 5000) (1059 / 5000) (2117 / 10000) log_2_bounds (by norm_num))
    (tq0 10 (-(2551 / 10000)) (-(159 / 625)) (2551 / 10000) (159 / 625) log_3_bounds (by norm_num))
    (tq2 12 (847 / 2000) (1059 / 2500) (1059 / 2500) (847 / 2000) log_4_bounds (by norm_num))
    (tq2 14 (5669 / 10000) (1419 / 2500) (1419 / 2500) (5669 / 10000) log_5_bounds (by norm_num))
    (tq1 16 (-(433 / 10000)) (-(213 / 5000)) (433 / 10000) (213 / 5000) log_6_bounds (by norm_num))
    (tq3 17 (-(1719 / 2500)) (-(6869 / 10000)) (1719 / 2500) (6869 / 10000) log_7_bounds (by norm_num))
    (tq3 18 (397 / 625) (6353 / 10000) (6353 / 10000) (397 / 625) log_8_bounds (by norm_num))
    (tq0 20 (-(5101 / 10000)) (-(318 / 625)) (5101 / 10000) (318 / 625) log_9_bounds (by norm_num))
    (tq3 20 (3893 / 5000) (7793 / 10000) (7793 / 10000) (3893 / 5000) log_10_bounds (by norm_num))
    (tq3 21 (-(151 / 2000)) (-(187 / 2500)) (151 / 2000) (187 / 2500) log_11_bounds (by norm_num))
    (tq2 22 (421 / 2500) (1691 / 10000) (1691 / 10000) (421 / 2500) log_12_bounds (by norm_num))
    (tq1 23 (149 / 10000) (39 / 2500) (39 / 2500) (149 / 10000) log_13_bounds (by norm_num))
    (tq0 24 (-(2379 / 5000)) (-(4751 / 10000)) (2379 / 5000) (4751 / 10000) log_14_bounds (by norm_num))
    (tq2 24 (3119 / 10000) (3131 / 10000) (3131 / 10000) (3119 / 10000) log_15_bounds (by norm_num))
    (tq1 25 (-(3619 / 5000)) (-(7237 / 10000)) (3619 / 5000) (7237 / 10000) log_16_bounds (by norm_num))
    (tq3 25 (-(1031 / 2500)) (-(4117 / 10000)) (1031 / 2500) (4117 / 10000) log_17_bounds (by norm_num))
    (tq1 26 (-(373 / 1250)) (-(2971 / 10000)) (373 / 1250) (2971 / 10000) log_18_bounds (by norm_num))
    (tq3 26 (-(721 / 2000)) (-(1799 / 5000)) (721 / 2000) (1799 / 5000) log_19_bounds (by norm_num))
    (tq1 27 (-(1451 / 2500)) (-(5797 / 10000)) (1451 / 2500) (5797 / 10000) log_20_bounds (by norm_num))
    (tq2 27 (3141 / 5000) (1259 / 2000) (1259 / 2000) (3141 / 5000) log_21_bounds (by norm_num))
    (tq0 28 (681 / 5000) (1369 / 10000) (1369 / 10000) (681 / 5000) log_22_bounds (by norm_num))
    (tq2 28 (-(4733 / 10000)) (-(2363 / 5000)) (4733 / 10000) (2363 / 5000) log_23_bounds (by norm_num))
    (tq3 28 (1901 / 5000) (3809 / 10000) (3809 / 10000) (1901 / 5000) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_h_lo2_ge : (1591 / 1000 : ℝ) ≤ ‖riemannZeta ⟨1 / 2, 5743 / 100⟩‖ :=
  norm_zeta_half_24_ge (t := 5743 / 100) (a := 124 / 125) (b := 63 / 500)
    (zc := 1591 / 1000) (rem := 8 / 125)
    (S0 := 1436 / 25) (S1 := 1149 / 20) (S2 := 5749 / 100) (S3 := 2877 / 50)
    (v2 := -(61641 / 100000)) (v3 := 92507 / 100000) (v4 := -(36187 / 100000)) (v5 := -(12091 / 100000)) (v6 := -(20081 / 25000)) (v7 := 6919 / 20000) (v8 := 19717 / 20000) (v9 := 19723 / 25000) (v10 := 18271 / 20000) (v11 := 18337 / 20000) (v12 := -(10799 / 100000)) (v13 := -(48769 / 50000)) (v14 := 59643 / 100000) (v15 := 13967 / 100000) (v16 := -(32443 / 50000)) (v17 := 5301 / 6250) (v18 := -(92841 / 100000)) (v19 := 45203 / 50000) (v20 := -(81963 / 100000)) (v21 := 28769 / 50000) (v22 := -(14473 / 100000)) (v23 := -(1347 / 3125)) (v24 := 9031 / 25000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq1 6 (43 / 80) (336 / 625) (336 / 625) (43 / 80) log_2_bounds (by norm_num))
    (tq0 10 (2613 / 10000) (131 / 500) (131 / 500) (2613 / 10000) log_3_bounds (by norm_num))
    (tq3 12 (-(2479 / 5000)) (-(4957 / 10000)) (2479 / 5000) (4957 / 10000) log_4_bounds (by norm_num))
    (tq3 14 (-(99 / 400)) (-(617 / 2500)) (99 / 400) (617 / 2500) log_5_bounds (by norm_num))
    (tq2 16 (-(193 / 250)) (-(7713 / 10000)) (193 / 250) (7713 / 10000) log_6_bounds (by norm_num))
    (tq3 17 (227 / 1000) (2277 / 10000) (2277 / 10000) (227 / 1000) log_7_bounds (by norm_num))
    (tq0 19 (417 / 10000) (419 / 10000) (419 / 10000) (417 / 10000) log_8_bounds (by norm_num))
    (tq0 20 (2613 / 5000) (5239 / 10000) (5239 / 10000) (2613 / 5000) log_9_bounds (by norm_num))
    (tq0 21 (2901 / 10000) (727 / 2500) (727 / 2500) (2901 / 10000) log_10_bounds (by norm_num))
    (tq0 22 (-(5193 / 10000)) (-(2593 / 5000)) (5193 / 10000) (2593 / 5000) log_11_bounds (by norm_num))
    (tq3 22 (-(469 / 2000)) (-(1169 / 5000)) (469 / 2000) (1169 / 5000) log_12_bounds (by norm_num))
    (tq2 23 (-(219 / 625)) (-(3497 / 10000)) (219 / 625) (3497 / 10000) log_13_bounds (by norm_num))
    (tq0 24 (1529 / 2000) (7653 / 10000) (7653 / 10000) (1529 / 2000) log_14_bounds (by norm_num))
    (tq3 24 (69 / 5000) (151 / 10000) (151 / 10000) (69 / 5000) log_15_bounds (by norm_num))
    (tq1 25 (5793 / 10000) (2897 / 5000) (2897 / 5000) (5793 / 10000) log_16_bounds (by norm_num))
    (tq0 26 (-(1629 / 2500)) (-(6509 / 10000)) (1629 / 2500) (6509 / 10000) log_17_bounds (by norm_num))
    (tq2 26 (-(5107 / 10000)) (-(2547 / 5000)) (5107 / 10000) (2547 / 5000) log_18_bounds (by norm_num))
    (tq0 27 (-(219 / 400)) (-(5467 / 10000)) (219 / 400) (5467 / 10000) log_19_bounds (by norm_num))
    (tq2 27 (-(929 / 1250)) (-(297 / 400)) (929 / 1250) (297 / 400) log_20_bounds (by norm_num))
    (tq3 27 (4883 / 10000) (306 / 625) (306 / 625) (4883 / 10000) log_21_bounds (by norm_num))
    (tq1 28 (91 / 5000) (189 / 10000) (189 / 10000) (91 / 5000) log_22_bounds (by norm_num))
    (tq3 28 (-(1141 / 2000)) (-(5697 / 10000)) (1141 / 2000) (5697 / 10000) log_23_bounds (by norm_num))
    (tq0 29 (3031 / 10000) (1519 / 5000) (1519 / 5000) (3031 / 10000) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_h_lo3_ge : (1647 / 1000 : ℝ) ≤ ‖riemannZeta ⟨1 / 2, 2901 / 50⟩‖ :=
  norm_zeta_half_24_ge (t := 2901 / 50) (a := 108 / 125) (b := -(251 / 500))
    (zc := 1647 / 1000) (rem := 667 / 10000)
    (S0 := 5803 / 100) (S1 := 1451 / 25) (S2 := 1452 / 25) (S3 := 5813 / 100)
    (v2 := -(41 / 100)) (v3 := 91541 / 100000) (v4 := -(20279 / 100000)) (v5 := 2133 / 12500) (v6 := -(6067 / 6250)) (v7 := 74977 / 100000) (v8 := 73579 / 100000) (v9 := 27303 / 100000) (v10 := 43269 / 100000) (v11 := 91949 / 100000) (v12 := 32333 / 50000) (v13 := -(40193 / 50000)) (v14 := -(4767 / 20000)) (v15 := 88371 / 100000) (v16 := -(49707 / 50000)) (v17 := 10929 / 12500) (v18 := -(78469 / 100000)) (v19 := 491 / 625) (v20 := -(43933 / 50000)) (v21 := 23957 / 25000) (v22 := -(24183 / 25000)) (v23 := 17071 / 25000) (v24 := -(3161 / 12500))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq2 6 (-(1561 / 2500)) (-(3121 / 5000)) (1561 / 2500) (3121 / 5000) log_2_bounds (by norm_num))
    (tq1 10 (-(3307 / 5000)) (-(6607 / 10000)) (3307 / 5000) (6607 / 10000) log_3_bounds (by norm_num))
    (tq3 12 (3221 / 10000) (3223 / 10000) (3223 / 10000) (3221 / 10000) log_4_bounds (by norm_num))
    (tq3 14 (7021 / 10000) (1757 / 2500) (1757 / 2500) (7021 / 10000) log_5_bounds (by norm_num))
    (tq2 16 (2851 / 10000) (1429 / 5000) (1429 / 5000) (2851 / 10000) log_6_bounds (by norm_num))
    (tq0 18 (-(1957 / 10000)) (-(39 / 200)) (1957 / 10000) (39 / 200) log_7_bounds (by norm_num))
    (tq1 19 (-(1511 / 5000)) (-(151 / 500)) (1511 / 5000) (151 / 500) log_8_bounds (by norm_num))
    (tq1 20 (2481 / 10000) (1247 / 5000) (1247 / 5000) (2481 / 10000) log_9_bounds (by norm_num))
    (tq1 21 (389 / 5000) (157 / 2000) (157 / 2000) (389 / 5000) log_10_bounds (by norm_num))
    (tq1 22 (-(3377 / 5000)) (-(3373 / 5000)) (3377 / 5000) (3373 / 5000) log_11_bounds (by norm_num))
    (tq0 23 (-(212 / 625)) (-(423 / 1250)) (212 / 625) (423 / 1250) log_12_bounds (by norm_num))
    (tq3 23 (-(4079 / 10000)) (-(509 / 1250)) (4079 / 10000) (509 / 1250) log_13_bounds (by norm_num))
    (tq1 24 (1877 / 2500) (1503 / 2000) (1503 / 2000) (1877 / 2500) log_14_bounds (by norm_num))
    (tq0 25 (51 / 1250) (421 / 10000) (421 / 10000) (51 / 1250) log_15_bounds (by norm_num))
    (tq2 25 (6443 / 10000) (1289 / 2000) (1289 / 2000) (6443 / 10000) log_16_bounds (by norm_num))
    (tq1 26 (-(1377 / 2500)) (-(5501 / 10000)) (1377 / 2500) (5501 / 10000) log_17_bounds (by norm_num))
    (tq3 26 (-(1881 / 5000)) (-(3749 / 10000)) (1881 / 5000) (3749 / 10000) log_18_bounds (by norm_num))
    (tq1 27 (-(381 / 1000)) (-(3803 / 10000)) (381 / 1000) (3803 / 10000) log_19_bounds (by norm_num))
    (tq3 27 (-(1093 / 2000)) (-(2729 / 5000)) (1093 / 2000) (2729 / 5000) log_20_bounds (by norm_num))
    (tq0 28 (3569 / 5000) (7151 / 10000) (7151 / 10000) (3569 / 5000) log_21_bounds (by norm_num))
    (tq2 28 (2711 / 10000) (2719 / 10000) (2719 / 10000) (2711 / 10000) log_22_bounds (by norm_num))
    (tq0 29 (-(2913 / 10000)) (-(1453 / 5000)) (2913 / 10000) (1453 / 5000) log_23_bounds (by norm_num))
    (tq1 29 (6073 / 10000) (6081 / 10000) (6081 / 10000) (6073 / 10000) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_h_lo4_ge : (1147 / 1000 : ℝ) ≤ ‖riemannZeta ⟨1 / 2, 1463 / 25⟩‖ :=
  norm_zeta_half_24_ge (t := 1463 / 25) (a := 47 / 100) (b := -(441 / 500))
    (zc := 1147 / 1000) (rem := 69 / 1000)
    (S0 := 5853 / 100) (S1 := 2927 / 50) (S2 := 2929 / 50) (S3 := 5863 / 100)
    (v2 := -(10513 / 50000)) (v3 := 46433 / 50000) (v4 := -(7007 / 100000)) (v5 := 20631 / 50000) (v6 := -(99491 / 100000)) (v7 := 93281 / 100000) (v8 := 3121 / 10000) (v9 := -(13181 / 50000)) (v10 := -(3703 / 25000)) (v11 := 26099 / 50000) (v12 := 96593 / 100000) (v13 := -(4311 / 20000)) (v14 := -(20901 / 25000)) (v15 := 47499 / 50000) (v16 := -(58243 / 100000)) (v17 := 10441 / 50000) (v18 := -(751 / 50000)) (v19 := -(569 / 50000)) (v20 := -(2721 / 20000)) (v21 := 309 / 800) (v22 := -(74117 / 100000)) (v23 := 97943 / 100000) (v24 := -(6739 / 12500))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq2 6 (-(1389 / 5000)) (-(2777 / 10000)) (1389 / 5000) (2777 / 10000) log_2_bounds (by norm_num))
    (tq1 10 (-(14 / 125)) (-(1113 / 10000)) (14 / 125) (1113 / 10000) log_3_bounds (by norm_num))
    (tq0 13 (-(1111 / 2000)) (-(2777 / 5000)) (1111 / 2000) (2777 / 5000) log_4_bounds (by norm_num))
    (tq0 15 (-(8 / 125)) (-(633 / 10000)) (8 / 125) (633 / 10000) log_5_bounds (by norm_num))
    (tq3 16 (-(1949 / 5000)) (-(3891 / 10000)) (1949 / 5000) (3891 / 10000) log_6_bounds (by norm_num))
    (tq0 18 (7773 / 10000) (389 / 500) (389 / 500) (7773 / 10000) log_7_bounds (by norm_num))
    (tq1 19 (59 / 80) (7377 / 10000) (7377 / 10000) (59 / 80) log_8_bounds (by norm_num))
    (tq2 20 (-(28 / 125)) (-(2227 / 10000)) (28 / 125) (2227 / 10000) log_9_bounds (by norm_num))
    (tq2 21 (-(3417 / 10000)) (-(341 / 1000)) (3417 / 10000) (341 / 1000) log_10_bounds (by norm_num))
    (tq1 22 (1309 / 2500) (5243 / 10000) (5243 / 10000) (1309 / 2500) log_11_bounds (by norm_num))
    (tq1 23 (-(267 / 400)) (-(1667 / 2500)) (267 / 400) (1667 / 2500) log_12_bounds (by norm_num))
    (tq0 24 (-(3481 / 5000)) (-(1391 / 2000)) (3481 / 5000) (1391 / 2000) log_13_bounds (by norm_num))
    (tq2 24 (999 / 2000) (5003 / 10000) (5003 / 10000) (999 / 2000) log_14_bounds (by norm_num))
    (tq1 25 (-(22 / 125)) (-(1747 / 10000)) (22 / 125) (1747 / 10000) log_15_bounds (by norm_num))
    (tq3 25 (2299 / 5000) (23 / 50) (23 / 50) (2299 / 5000) log_16_bounds (by norm_num))
    (tq2 26 (-(141 / 200)) (-(7043 / 10000)) (141 / 200) (7043 / 10000) log_17_bounds (by norm_num))
    (tq0 27 (-(2509 / 5000)) (-(1001 / 2000)) (2509 / 5000) (1001 / 2000) log_18_bounds (by norm_num))
    (tq2 27 (-(1199 / 2500)) (-(4789 / 10000)) (1199 / 2500) (4789 / 10000) log_19_bounds (by norm_num))
    (tq0 28 (-(1239 / 2000)) (-(6187 / 10000)) (1239 / 2000) (6187 / 10000) log_20_bounds (by norm_num))
    (tq1 28 (6653 / 10000) (3333 / 5000) (3333 / 5000) (6653 / 10000) log_21_bounds (by norm_num))
    (tq3 28 (1229 / 5000) (1233 / 5000) (1233 / 5000) (1229 / 5000) log_22_bounds (by norm_num))
    (tq1 29 (-(184 / 625)) (-(367 / 1250)) (184 / 625) (367 / 1250) log_23_bounds (by norm_num))
    (tq2 29 (1251 / 2000) (6263 / 10000) (6263 / 10000) (1251 / 2000) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_h_lo5_ge : (17 / 25 : ℝ) ≤ ‖riemannZeta ⟨1 / 2, 1177 / 20⟩‖ :=
  norm_zeta_half_24_ge (t := 1177 / 20) (a := 3 / 25) (b := -(124 / 125))
    (zc := 17 / 25) (rem := 353 / 5000)
    (S0 := 2943 / 50) (S1 := 5887 / 100) (S2 := 5891 / 100) (S3 := 1474 / 25)
    (v2 := -(7137 / 100000)) (v3 := 46533 / 50000) (v4 := 559 / 25000) (v5 := 27643 / 50000) (v6 := -(47397 / 50000)) (v7 := 99861 / 100000) (v8 := 2649 / 100000) (v9 := -(14577 / 25000)) (v10 := -(51323 / 100000)) (v11 := 3357 / 25000) (v12 := 96201 / 100000) (v13 := 13353 / 50000) (v14 := -(49811 / 50000)) (v15 := 6427 / 10000) (v16 := -(7551 / 100000)) (v17 := -(1074 / 3125)) (v18 := 3377 / 6250) (v19 := -(57521 / 100000)) (v20 := 46943 / 100000) (v21 := -(10947 / 50000)) (v22 := -(2293 / 12500)) (v23 := 62293 / 100000) (v24 := -(44033 / 100000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq2 6 (-(49 / 1000)) (-(489 / 10000)) (49 / 1000) (489 / 10000) log_2_bounds (by norm_num))
    (tq1 10 (501 / 2000) (157 / 625) (157 / 625) (501 / 2000) log_3_bounds (by norm_num))
    (tq0 13 (-(49 / 500)) (-(979 / 10000)) (49 / 500) (979 / 10000) log_4_bounds (by norm_num))
    (tq0 15 (4671 / 10000) (2339 / 5000) (2339 / 5000) (4671 / 10000) log_5_bounds (by norm_num))
    (tq3 16 (403 / 2000) (1011 / 5000) (1011 / 5000) (403 / 2000) log_6_bounds (by norm_num))
    (tq1 18 (-(757 / 5000)) (-(1507 / 10000)) (757 / 5000) (1507 / 10000) log_7_bounds (by norm_num))
    (tq2 19 (-(147 / 1000)) (-(1469 / 10000)) (147 / 1000) (1469 / 10000) log_8_bounds (by norm_num))
    (tq2 20 (501 / 1000) (314 / 625) (314 / 625) (501 / 1000) log_9_bounds (by norm_num))
    (tq2 21 (4181 / 10000) (4189 / 10000) (4189 / 10000) (4181 / 10000) log_10_bounds (by norm_num))
    (tq2 22 (-(2559 / 10000)) (-(319 / 1250)) (2559 / 10000) (319 / 1250) log_11_bounds (by norm_num))
    (tq1 23 (61 / 400) (383 / 2500) (383 / 2500) (61 / 400) log_12_bounds (by norm_num))
    (tq0 24 (751 / 5000) (1509 / 10000) (1509 / 10000) (751 / 5000) log_13_bounds (by norm_num))
    (tq3 24 (-(501 / 2500)) (-(499 / 2500)) (501 / 2500) (499 / 2500) log_14_bounds (by norm_num))
    (tq1 25 (7177 / 10000) (719 / 1000) (719 / 1000) (7177 / 10000) log_15_bounds (by norm_num))
    (tq0 26 (-(49 / 250)) (-(1959 / 10000)) (49 / 250) (1959 / 10000) log_16_bounds (by norm_num))
    (tq2 26 (2299 / 10000) (2307 / 10000) (2307 / 10000) (2299 / 10000) log_17_bounds (by norm_num))
    (tq0 27 (113 / 250) (2267 / 5000) (2267 / 5000) (113 / 250) log_18_bounds (by norm_num))
    (tq2 27 (123 / 250) (308 / 625) (308 / 625) (123 / 250) log_19_bounds (by norm_num))
    (tq0 28 (3691 / 10000) (3699 / 10000) (3699 / 10000) (3691 / 10000) log_20_bounds (by norm_num))
    (tq2 28 (62 / 625) (201 / 2000) (201 / 2000) (62 / 625) log_21_bounds (by norm_num))
    (tq0 29 (-(3049 / 10000)) (-(1521 / 5000)) (3049 / 10000) (1521 / 5000) log_22_bounds (by norm_num))
    (tq1 29 (7403 / 10000) (7411 / 10000) (7411 / 10000) (7403 / 10000) log_23_bounds (by norm_num))
    (tq3 29 (207 / 2000) (521 / 5000) (521 / 5000) (207 / 2000) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_h_lo6_ge : (389 / 1000 : ℝ) ≤ ‖riemannZeta ⟨1 / 2, 5903 / 100⟩‖ :=
  norm_zeta_half_24_ge (t := 5903 / 100) (a := -(41 / 500)) (b := -(249 / 250))
    (zc := 389 / 1000) (rem := 357 / 5000)
    (S0 := 1476 / 25) (S1 := 1181 / 20) (S2 := 5909 / 100) (S3 := 2957 / 50)
    (v2 := 633 / 100000) (v3 := 929 / 1000) (v4 := 277 / 4000) (v5 := 61941 / 100000) (v6 := -(22607 / 25000)) (v7 := 99227 / 100000) (v8 := -(3617 / 25000)) (v9 := -(36517 / 50000)) (v10 := -(68573 / 100000)) (v11 := -(9407 / 100000)) (v12 := 5349 / 6250) (v13 := 50331 / 100000) (v14 := -(19621 / 20000)) (v15 := 5391 / 12500) (v16 := 21887 / 100000) (v17 := -(15357 / 25000)) (v18 := 38237 / 50000) (v19 := -(80851 / 100000)) (v20 := 14341 / 20000) (v21 := -(26889 / 50000)) (v22 := 16841 / 100000) (v23 := 1701 / 5000) (v24 := -(3773 / 12500))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq2 6 (757 / 10000) (379 / 5000) (379 / 5000) (757 / 10000) log_2_bounds (by norm_num))
    (tq1 10 (2241 / 5000) (449 / 1000) (449 / 1000) (2241 / 5000) log_3_bounds (by norm_num))
    (tq0 13 (303 / 2000) (379 / 2500) (379 / 2500) (303 / 2000) log_4_bounds (by norm_num))
    (tq0 15 (473 / 625) (303 / 400) (303 / 400) (473 / 625) log_5_bounds (by norm_num))
    (tq3 16 (131 / 250) (5247 / 10000) (5247 / 10000) (131 / 250) log_6_bounds (by norm_num))
    (tq1 18 (1989 / 10000) (499 / 2500) (499 / 2500) (1989 / 10000) log_7_bounds (by norm_num))
    (tq2 19 (2273 / 10000) (1137 / 5000) (1137 / 5000) (2273 / 10000) log_8_bounds (by norm_num))
    (tq3 20 (-(6743 / 10000)) (-(6729 / 10000)) (6743 / 10000) (6729 / 10000) log_9_bounds (by norm_num))
    (tq3 21 (-(3691 / 5000)) (-(59 / 80)) (3691 / 5000) (59 / 80) log_10_bounds (by norm_num))
    (tq2 22 (1757 / 10000) (441 / 2500) (441 / 2500) (1757 / 10000) log_11_bounds (by norm_num))
    (tq1 23 (2999 / 5000) (1201 / 2000) (1201 / 2000) (2999 / 5000) log_12_bounds (by norm_num))
    (tq0 24 (6119 / 10000) (3063 / 5000) (3063 / 5000) (6119 / 10000) log_13_bounds (by norm_num))
    (tq3 24 (1373 / 5000) (1377 / 5000) (1377 / 5000) (1373 / 5000) log_14_bounds (by norm_num))
    (tq2 25 (-(3657 / 10000)) (-(911 / 2500)) (3657 / 10000) (911 / 2500) log_15_bounds (by norm_num))
    (tq0 26 (303 / 1000) (379 / 1250) (379 / 1250) (303 / 1000) log_16_bounds (by norm_num))
    (tq2 26 (7399 / 10000) (7407 / 10000) (7407 / 10000) (7399 / 10000) log_17_bounds (by norm_num))
    (tq1 27 (-(1197 / 2000)) (-(1493 / 2500)) (1197 / 2000) (1493 / 2500) log_18_bounds (by norm_num))
    (tq3 27 (-(343 / 625)) (-(137 / 250)) (343 / 625) (137 / 250) log_19_bounds (by norm_num))
    (tq1 28 (-(414 / 625)) (-(6617 / 10000)) (414 / 625) (6617 / 10000) log_20_bounds (by norm_num))
    (tq2 28 (809 / 1250) (1297 / 2000) (1297 / 2000) (809 / 1250) log_21_bounds (by norm_num))
    (tq0 29 (503 / 2000) (1261 / 5000) (1261 / 5000) (503 / 2000) log_22_bounds (by norm_num))
    (tq2 29 (-(2661 / 10000)) (-(2653 / 10000)) (2661 / 10000) (2653 / 10000) log_23_bounds (by norm_num))
    (tq3 29 (1351 / 2000) (6763 / 10000) (6763 / 10000) (1351 / 2000) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_h_hi1_ge : (131 / 500 : ℝ) ≤ ‖riemannZeta ⟨1 / 2, 1193 / 20⟩‖ :=
  norm_zeta_half_24_ge (t := 1193 / 20) (a := 699 / 1000) (b := 143 / 200)
    (zc := 131 / 500) (rem := 149 / 2000)
    (S0 := 2983 / 50) (S1 := 5967 / 100) (S2 := 5971 / 100) (S3 := 1494 / 25)
    (v2 := -(26627 / 100000)) (v3 := -(46899 / 50000)) (v4 := -(189 / 800)) (v5 := -(41563 / 50000)) (v6 := 65123 / 100000) (v7 := -(40367 / 50000)) (v8 := 169 / 250) (v9 := 97861 / 100000) (v10 := 24473 / 25000) (v11 := 77589 / 100000) (v12 := -(10233 / 50000)) (v13 := -(19831 / 20000)) (v14 := 10473 / 25000) (v15 := 3207 / 6250) (v16 := -(94871 / 100000)) (v17 := 3901 / 4000) (v18 := -(45689 / 50000)) (v19 := 547 / 625) (v20 := -(18261 / 20000)) (v21 := 48563 / 50000) (v22 := -(98587 / 100000)) (v23 := 15711 / 20000) (v24 := -(33493 / 100000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq2 6 (1011 / 2000) (316 / 625) (316 / 625) (1011 / 2000) log_2_bounds (by norm_num))
    (tq2 10 (-(2207 / 5000)) (-(4407 / 10000)) (2207 / 5000) (4407 / 10000) log_3_bounds (by norm_num))
    (tq1 13 (-(2799 / 5000)) (-(5597 / 10000)) (2799 / 5000) (5597 / 10000) log_4_bounds (by norm_num))
    (tq1 15 (1839 / 10000) (923 / 5000) (923 / 5000) (1839 / 10000) log_5_bounds (by norm_num))
    (tq0 17 (641 / 10000) (81 / 1250) (81 / 1250) (641 / 10000) log_6_bounds (by norm_num))
    (tq2 18 (-(331 / 2000)) (-(1647 / 10000)) (331 / 2000) (1647 / 10000) log_7_bounds (by norm_num))
    (tq3 19 (-(543 / 10000)) (-(541 / 10000)) (543 / 10000) (541 / 10000) log_8_bounds (by norm_num))
    (tq3 20 (86 / 125) (6893 / 10000) (6893 / 10000) (86 / 125) log_9_bounds (by norm_num))
    (tq3 21 (3447 / 5000) (6901 / 10000) (6901 / 10000) (3447 / 5000) log_10_bounds (by norm_num))
    (tq3 22 (229 / 2500) (923 / 10000) (923 / 10000) (229 / 2500) log_11_bounds (by norm_num))
    (tq2 23 (356 / 625) (713 / 1250) (713 / 1250) (356 / 625) log_12_bounds (by norm_num))
    (tq1 24 (3157 / 5000) (6321 / 10000) (6321 / 10000) (3157 / 5000) log_13_bounds (by norm_num))
    (tq0 25 (3401 / 10000) (213 / 625) (213 / 625) (3401 / 10000) log_14_bounds (by norm_num))
    (tq3 25 (-(103 / 400)) (-(1281 / 5000)) (103 / 400) (1281 / 5000) log_15_bounds (by norm_num))
    (tq1 26 (282 / 625) (2257 / 5000) (2257 / 5000) (282 / 625) log_16_bounds (by norm_num))
    (tq0 27 (-(6451 / 10000)) (-(6443 / 10000)) (6451 / 10000) (6443 / 10000) log_17_bounds (by norm_num))
    (tq2 27 (-(3773 / 10000)) (-(3759 / 10000)) (3773 / 10000) (3759 / 10000) log_18_bounds (by norm_num))
    (tq0 28 (-(147 / 500)) (-(2933 / 10000)) (147 / 500) (2933 / 10000) log_19_bounds (by norm_num))
    (tq2 28 (-(3759 / 10000)) (-(3751 / 10000)) (3759 / 10000) (3751 / 10000) log_20_bounds (by norm_num))
    (tq0 29 (-(1517 / 2500)) (-(1211 / 2000)) (1517 / 2500) (1211 / 2000) log_21_bounds (by norm_num))
    (tq1 29 (5971 / 10000) (5979 / 10000) (5979 / 10000) (5971 / 10000) log_22_bounds (by norm_num))
    (tq3 29 (1071 / 10000) (1079 / 10000) (1079 / 10000) (1071 / 10000) log_23_bounds (by norm_num))
    (tq1 30 (-(4957 / 10000)) (-(4949 / 10000)) (4957 / 10000) (4949 / 10000) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_h_hi2_ge : (87 / 250 : ℝ) ≤ ‖riemannZeta ⟨1 / 2, 239 / 4⟩‖ :=
  norm_zeta_half_24_ge (t := 239 / 4) (a := 387 / 500) (b := 79 / 125)
    (zc := 87 / 250) (rem := 3 / 40)
    (S0 := 1494 / 25) (S1 := 5977 / 100) (S2 := 5981 / 100) (S3 := 2993 / 50)
    (v2 := -(30767 / 100000)) (v3 := -(9379 / 10000)) (v4 := -(26091 / 100000)) (v5 := -(10713 / 12500)) (v6 := 59813 / 100000) (v7 := -(75529 / 100000)) (v8 := 743 / 1000) (v9 := 9829 / 10000) (v10 := 98397 / 100000) (v11 := 21213 / 25000) (v12 := -(1741 / 20000)) (v13 := -(20033 / 20000)) (v14 := 2677 / 10000) (v15 := 32111 / 50000) (v16 := -(98921 / 100000)) (v17 := 4729 / 5000) (v18 := -(20669 / 25000)) (v19 := 19331 / 25000) (v20 := -(81997 / 100000)) (v21 := 92561 / 100000) (v22 := -(100127 / 100000)) (v23 := 89073 / 100000) (v24 := -(20583 / 50000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq2 6 (1437 / 2500) (5749 / 10000) (5749 / 10000) (1437 / 2500) log_2_bounds (by norm_num))
    (tq2 10 (-(829 / 2500)) (-(827 / 2500)) (829 / 2500) (827 / 2500) log_3_bounds (by norm_num))
    (tq1 13 (-(1053 / 2500)) (-(421 / 1000)) (1053 / 2500) (421 / 1000) log_4_bounds (by norm_num))
    (tq1 15 (431 / 1250) (691 / 2000) (691 / 2000) (431 / 1250) log_5_bounds (by norm_num))
    (tq0 17 (2433 / 10000) (61 / 250) (61 / 250) (2433 / 10000) log_6_bounds (by norm_num))
    (tq2 18 (291 / 10000) (299 / 10000) (299 / 10000) (291 / 10000) log_7_bounds (by norm_num))
    (tq3 19 (1537 / 10000) (769 / 5000) (769 / 5000) (1537 / 10000) log_8_bounds (by norm_num))
    (tq0 21 (-(6631 / 10000)) (-(6617 / 10000)) (6631 / 10000) (6617 / 10000) log_9_bounds (by norm_num))
    (tq0 22 (-(407 / 625)) (-(813 / 1250)) (407 / 625) (813 / 1250) log_10_bounds (by norm_num))
    (tq3 22 (1657 / 5000) (3321 / 10000) (3321 / 10000) (1657 / 5000) log_11_bounds (by norm_num))
    (tq3 23 (-(7527 / 10000)) (-(7519 / 10000)) (7527 / 10000) (7519 / 10000) log_12_bounds (by norm_num))
    (tq2 24 (-(6829 / 10000)) (-(3411 / 5000)) (6829 / 10000) (3411 / 5000) log_13_bounds (by norm_num))
    (tq0 25 (151 / 250) (6047 / 10000) (6047 / 10000) (151 / 250) log_14_bounds (by norm_num))
    (tq3 25 (133 / 10000) (73 / 5000) (73 / 5000) (133 / 10000) log_15_bounds (by norm_num))
    (tq1 26 (1457 / 2000) (3643 / 5000) (3643 / 5000) (1457 / 2000) log_16_bounds (by norm_num))
    (tq0 27 (-(1809 / 5000)) (-(361 / 1000)) (1809 / 5000) (361 / 1000) log_17_bounds (by norm_num))
    (tq2 27 (-(441 / 5000)) (-(869 / 10000)) (441 / 5000) (869 / 10000) log_18_bounds (by norm_num))
    (tq0 28 (1 / 2500) (3 / 2500) (3 / 2500) (1 / 2500) log_19_bounds (by norm_num))
    (tq2 28 (-(763 / 10000)) (-(189 / 2500)) (763 / 10000) (189 / 2500) log_20_bounds (by norm_num))
    (tq0 29 (-(189 / 625)) (-(301 / 1000)) (189 / 625) (301 / 1000) log_21_bounds (by norm_num))
    (tq2 29 (-(3323 / 5000)) (-(3319 / 5000)) (3323 / 5000) (3319 / 5000) log_22_bounds (by norm_num))
    (tq3 29 (4207 / 10000) (843 / 2000) (843 / 2000) (4207 / 10000) log_23_bounds (by norm_num))
    (tq1 30 (-(889 / 5000)) (-(1771 / 10000)) (889 / 5000) (1771 / 10000) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_h_hi3_ge : (11 / 25 : ℝ) ≤ ‖riemannZeta ⟨1 / 2, 1497 / 25⟩‖ :=
  norm_zeta_half_24_ge (t := 1497 / 25) (a := 859 / 1000) (b := 511 / 1000)
    (zc := 11 / 25) (rem := 189 / 2500)
    (S0 := 5989 / 100) (S1 := 599 / 10) (S2 := 2997 / 50) (S3 := 5999 / 100)
    (v2 := -(36381 / 100000)) (v3 := -(46987 / 50000)) (v4 := -(3643 / 12500)) (v5 := -(88769 / 100000)) (v6 := 52441 / 100000) (v7 := -(2134 / 3125)) (v8 := 10217 / 12500) (v9 := 98453 / 100000) (v10 := 19617 / 20000) (v11 := 22847 / 25000) (v12 := 10513 / 100000) (v13 := -(614 / 625)) (v14 := 4193 / 50000) (v15 := 78291 / 100000) (v16 := -(99861 / 100000)) (v17 := 21381 / 25000) (v18 := -(33947 / 50000)) (v19 := 2413 / 4000) (v20 := -(65997 / 100000)) (v21 := 20169 / 25000) (v22 := -(24061 / 25000)) (v23 := 23793 / 25000) (v24 := -(48587 / 100000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq2 6 (6649 / 10000) (133 / 200) (133 / 200) (6649 / 10000) log_2_bounds (by norm_num))
    (tq2 10 (-(1887 / 10000)) (-(47 / 250)) (1887 / 10000) (47 / 250) log_3_bounds (by norm_num))
    (tq1 13 (-(241 / 1000)) (-(301 / 1250)) (241 / 1000) (301 / 1250) log_4_bounds (by norm_num))
    (tq1 15 (277 / 500) (1387 / 2500) (1387 / 2500) (277 / 500) log_5_bounds (by norm_num))
    (tq0 17 (2381 / 5000) (4769 / 10000) (4769 / 10000) (2381 / 5000) log_6_bounds (by norm_num))
    (tq2 18 (2821 / 10000) (707 / 2500) (707 / 2500) (2821 / 10000) log_7_bounds (by norm_num))
    (tq3 19 (53 / 125) (4241 / 10000) (4241 / 10000) (53 / 125) log_8_bounds (by norm_num))
    (tq0 21 (-(1887 / 5000)) (-(3761 / 10000)) (1887 / 5000) (3761 / 10000) log_9_bounds (by norm_num))
    (tq0 22 (-(1759 / 5000)) (-(3511 / 10000)) (1759 / 5000) (3511 / 10000) log_10_bounds (by norm_num))
    (tq3 22 (6431 / 10000) (6439 / 10000) (6439 / 10000) (6431 / 10000) log_11_bounds (by norm_num))
    (tq3 23 (-(537 / 1250)) (-(4289 / 10000)) (537 / 1250) (4289 / 10000) log_12_bounds (by norm_num))
    (tq2 24 (-(699 / 2000)) (-(218 / 625)) (699 / 2000) (218 / 625) log_13_bounds (by norm_num))
    (tq1 25 (-(3119 / 5000)) (-(623 / 1000)) (3119 / 5000) (623 / 1000) log_14_bounds (by norm_num))
    (tq3 25 (3653 / 10000) (3667 / 10000) (3667 / 10000) (3653 / 10000) log_15_bounds (by norm_num))
    (tq2 26 (-(4819 / 10000)) (-(4817 / 10000)) (4819 / 10000) (4817 / 10000) log_16_bounds (by norm_num))
    (tq0 27 (13 / 2000) (73 / 10000) (73 / 10000) (13 / 2000) log_17_bounds (by norm_num))
    (tq2 27 (23 / 80) (2889 / 10000) (2889 / 10000) (23 / 80) log_18_bounds (by norm_num))
    (tq0 28 (479 / 1250) (48 / 125) (48 / 125) (479 / 1250) log_19_bounds (by norm_num))
    (tq2 28 (3131 / 10000) (3139 / 10000) (3139 / 10000) (3131 / 10000) log_20_bounds (by norm_num))
    (tq0 29 (467 / 5000) (237 / 2500) (237 / 2500) (467 / 5000) log_21_bounds (by norm_num))
    (tq2 29 (-(2627 / 10000)) (-(131 / 500)) (2627 / 10000) (131 / 500) log_22_bounds (by norm_num))
    (tq0 30 (-(297 / 400)) (-(7417 / 10000)) (297 / 400) (7417 / 10000) log_23_bounds (by norm_num))
    (tq1 30 (2353 / 10000) (2361 / 10000) (2361 / 10000) (2353 / 10000) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_h_hi4_ge : (59 / 125 : ℝ) ≤ ‖riemannZeta ⟨1 / 2, 1501 / 25⟩‖ :=
  norm_zeta_half_24_ge (t := 1501 / 25) (a := 937 / 1000) (b := 87 / 250)
    (zc := 59 / 125) (rem := 191 / 2500)
    (S0 := 1201 / 20) (S1 := 3003 / 50) (S2 := 601 / 10) (S3 := 1203 / 20)
    (v2 := -(1077 / 2500)) (v3 := -(47073 / 50000)) (v4 := -(16507 / 50000)) (v5 := -(92341 / 100000)) (v6 := 20321 / 50000) (v7 := -(58399 / 100000)) (v8 := 88143 / 100000) (v9 := 94521 / 100000) (v10 := 93083 / 100000) (v11 := 12171 / 12500) (v12 := 15887 / 50000) (v13 := -(91409 / 100000)) (v14 := -(7707 / 50000)) (v15 := 881 / 1000) (v16 := -(18993 / 20000)) (v17 := 68071 / 100000) (v18 := -(11333 / 25000)) (v19 := 17397 / 50000) (v20 := -(42247 / 100000)) (v21 := 29073 / 50000) (v22 := -(83203 / 100000)) (v23 := 99241 / 100000) (v24 := -(13307 / 25000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq2 6 (3879 / 5000) (7759 / 10000) (7759 / 10000) (3879 / 5000) log_2_bounds (by norm_num))
    (tq2 10 (-(13 / 1000)) (-(61 / 5000)) (13 / 1000) (61 / 5000) log_3_bounds (by norm_num))
    (tq1 13 (-(12 / 625)) (-(19 / 1000)) (12 / 625) (19 / 1000) log_4_bounds (by norm_num))
    (tq2 15 (-(7593 / 10000)) (-(1517 / 2000)) (7593 / 10000) (1517 / 2000) log_5_bounds (by norm_num))
    (tq0 17 (7629 / 10000) (1909 / 2500) (1909 / 2500) (7629 / 10000) log_6_bounds (by norm_num))
    (tq2 18 (2967 / 5000) (2971 / 5000) (2971 / 5000) (2967 / 5000) log_7_bounds (by norm_num))
    (tq3 19 (7567 / 10000) (473 / 625) (473 / 625) (7567 / 10000) log_8_bounds (by norm_num))
    (tq0 21 (-(259 / 10000)) (-(49 / 2000)) (259 / 10000) (49 / 2000) log_9_bounds (by norm_num))
    (tq0 22 (83 / 5000) (173 / 10000) (173 / 10000) (83 / 5000) log_10_bounds (by norm_num))
    (tq0 23 (-(68 / 125)) (-(5433 / 10000)) (68 / 125) (5433 / 10000) log_11_bounds (by norm_num))
    (tq3 23 (-(321 / 10000)) (-(313 / 10000)) (321 / 10000) (313 / 10000) log_12_bounds (by norm_num))
    (tq2 24 (609 / 10000) (77 / 1250) (77 / 1250) (609 / 10000) log_13_bounds (by norm_num))
    (tq1 25 (-(403 / 2000)) (-(251 / 1250)) (403 / 2000) (251 / 1250) log_14_bounds (by norm_num))
    (tq0 26 (-(3861 / 5000)) (-(1927 / 2500)) (3861 / 5000) (1927 / 2500) log_15_bounds (by norm_num))
    (tq2 26 (-(383 / 10000)) (-(381 / 10000)) (383 / 10000) (381 / 10000) log_16_bounds (by norm_num))
    (tq0 27 (4599 / 10000) (2303 / 5000) (2303 / 5000) (4599 / 10000) log_17_bounds (by norm_num))
    (tq2 27 (3 / 4) (7513 / 10000) (7513 / 10000) (3 / 4) log_18_bounds (by norm_num))
    (tq1 28 (-(1433 / 2000)) (-(7157 / 10000)) (1433 / 2000) (7157 / 10000) log_19_bounds (by norm_num))
    (tq3 28 (-(973 / 1250)) (-(486 / 625)) (973 / 1250) (486 / 625) log_20_bounds (by norm_num))
    (tq0 29 (1161 / 2000) (5819 / 10000) (5819 / 10000) (1161 / 2000) log_21_bounds (by norm_num))
    (tq2 29 (1159 / 5000) (1163 / 5000) (1163 / 5000) (1159 / 5000) log_22_bounds (by norm_num))
    (tq0 30 (-(301 / 1250)) (-(2401 / 10000)) (301 / 1250) (2401 / 10000) log_23_bounds (by norm_num))
    (tq1 30 (3719 / 5000) (3723 / 5000) (3723 / 5000) (3719 / 5000) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_h_hi5_ge : (63 / 125 : ℝ) ≤ ‖riemannZeta ⟨1 / 2, 6021 / 100⟩‖ :=
  norm_zeta_half_24_ge (t := 6021 / 100) (a := 493 / 500) (b := 81 / 500)
    (zc := 63 / 125) (rem := 773 / 10000)
    (S0 := 3011 / 50) (S1 := 6023 / 100) (S2 := 6027 / 100) (S3 := 1508 / 25)
    (v2 := -(49501 / 100000)) (v3 := -(18863 / 20000)) (v4 := -(37013 / 100000)) (v5 := -(47429 / 50000)) (v6 := 3323 / 10000) (v7 := -(46749 / 100000)) (v8 := 47551 / 50000) (v9 := 86979 / 100000) (v10 := 83777 / 100000) (v11 := 9987 / 10000) (v12 := 52447 / 100000) (v13 := -(79029 / 100000)) (v14 := -(39903 / 100000)) (v15 := 19741 / 20000) (v16 := -(82739 / 100000)) (v17 := 2233 / 5000) (v18 := -(3319 / 20000)) (v19 := 5227 / 100000) (v20 := -(5303 / 50000)) (v21 := 30283 / 100000) (v22 := -(7621 / 12500)) (v23 := 1793 / 2000) (v24 := -(2071 / 4000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq3 6 (-(1693 / 2500)) (-(677 / 1000)) (1693 / 2500) (677 / 1000) log_2_bounds (by norm_num))
    (tq2 10 (869 / 5000) (349 / 2000) (349 / 2000) (869 / 5000) log_3_bounds (by norm_num))
    (tq1 13 (433 / 2000) (1083 / 5000) (1083 / 5000) (433 / 2000) log_4_bounds (by norm_num))
    (tq2 15 (-(4857 / 10000)) (-(4849 / 10000)) (4857 / 10000) (4849 / 10000) log_5_bounds (by norm_num))
    (tq1 17 (-(5033 / 10000)) (-(2513 / 5000)) (5033 / 10000) (2513 / 5000) log_6_bounds (by norm_num))
    (tq3 18 (-(1293 / 2000)) (-(3229 / 5000)) (1293 / 2000) (3229 / 5000) log_7_bounds (by norm_num))
    (tq0 20 (-(2303 / 5000)) (-(921 / 2000)) (2303 / 5000) (921 / 2000) log_8_bounds (by norm_num))
    (tq0 21 (3477 / 10000) (349 / 1000) (349 / 1000) (3477 / 10000) log_9_bounds (by norm_num))
    (tq0 22 (51 / 125) (511 / 1250) (511 / 1250) (51 / 125) log_10_bounds (by norm_num))
    (tq0 23 (-(341 / 2500)) (-(339 / 2500)) (341 / 2500) (339 / 2500) log_11_bounds (by norm_num))
    (tq3 23 (244 / 625) (3911 / 10000) (3911 / 10000) (244 / 625) log_12_bounds (by norm_num))
    (tq2 24 (4969 / 10000) (4977 / 10000) (4977 / 10000) (4969 / 10000) log_13_bounds (by norm_num))
    (tq1 25 (2471 / 10000) (2479 / 10000) (2479 / 10000) (2471 / 10000) log_14_bounds (by norm_num))
    (tq0 26 (-(1559 / 5000)) (-(194 / 625)) (1559 / 5000) (194 / 625) log_15_bounds (by norm_num))
    (tq2 26 (4331 / 10000) (1083 / 2500) (1083 / 2500) (4331 / 10000) log_16_bounds (by norm_num))
    (tq1 27 (-(6293 / 10000)) (-(1257 / 2000)) (6293 / 10000) (1257 / 2000) log_17_bounds (by norm_num))
    (tq3 27 (-(659 / 2000)) (-(3281 / 10000)) (659 / 2000) (3281 / 10000) log_18_bounds (by norm_num))
    (tq1 28 (-(2159 / 10000)) (-(269 / 1250)) (2159 / 10000) (269 / 1250) log_19_bounds (by norm_num))
    (tq3 28 (-(2691 / 10000)) (-(2683 / 10000)) (2691 / 10000) (2683 / 10000) log_20_bounds (by norm_num))
    (tq1 29 (-(4727 / 10000)) (-(4713 / 10000)) (4727 / 10000) (4713 / 10000) log_21_bounds (by norm_num))
    (tq2 29 (7573 / 10000) (7581 / 10000) (7581 / 10000) (7573 / 10000) log_22_bounds (by norm_num))
    (tq0 30 (1461 / 5000) (293 / 1000) (293 / 1000) (1461 / 5000) log_23_bounds (by norm_num))
    (tq2 30 (-(2867 / 10000)) (-(143 / 500)) (2867 / 10000) (143 / 500) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_h_hi6_ge : (209 / 500 : ℝ) ≤ ‖riemannZeta ⟨1 / 2, 6037 / 100⟩‖ :=
  norm_zeta_half_24_ge (t := 6037 / 100) (a := 999 / 1000) (b := -(19 / 1000))
    (zc := 209 / 500) (rem := 781 / 10000)
    (S0 := 3019 / 50) (S1 := 6039 / 100) (S2 := 6043 / 100) (S3 := 1512 / 25)
    (v2 := -(27607 / 50000)) (v3 := -(47263 / 50000)) (v4 := -(8141 / 20000)) (v5 := -(96903 / 100000)) (v6 := 4651 / 20000) (v7 := -(34659 / 100000)) (v8 := 98839 / 100000) (v9 := 15069 / 20000) (v10 := 69151 / 100000) (v11 := 97273 / 100000) (v12 := 65997 / 100000) (v13 := -(63051 / 100000)) (v14 := -(12123 / 20000)) (v15 := 159 / 160) (v16 := -(327 / 500)) (v17 := 19283 / 100000) (v18 := 2841 / 25000) (v19 := -(469 / 2000)) (v20 := 3797 / 20000) (v21 := 321 / 100000) (v22 := -(33127 / 100000)) (v23 := 17689 / 25000) (v24 := -(45007 / 100000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq3 6 (-(5663 / 10000)) (-(5661 / 10000)) (5663 / 10000) (5661 / 10000) log_2_bounds (by norm_num))
    (tq2 10 (437 / 1250) (3503 / 10000) (3503 / 10000) (437 / 1250) log_3_bounds (by norm_num))
    (tq1 13 (4383 / 10000) (877 / 2000) (877 / 2000) (4383 / 10000) log_4_bounds (by norm_num))
    (tq2 15 (-(2281 / 10000)) (-(1137 / 5000)) (2281 / 10000) (1137 / 5000) log_5_bounds (by norm_num))
    (tq1 17 (-(1083 / 5000)) (-(2159 / 10000)) (1083 / 5000) (2159 / 10000) log_6_bounds (by norm_num))
    (tq3 18 (-(419 / 1250)) (-(669 / 2000)) (419 / 1250) (669 / 2000) log_7_bounds (by norm_num))
    (tq0 20 (-(1279 / 10000)) (-(1277 / 10000)) (1279 / 10000) (1277 / 10000) log_8_bounds (by norm_num))
    (tq0 21 (437 / 625) (3503 / 5000) (3503 / 5000) (437 / 625) log_9_bounds (by norm_num))
    (tq0 22 (1941 / 2500) (1943 / 2500) (1943 / 2500) (1941 / 2500) log_10_bounds (by norm_num))
    (tq0 23 (2473 / 10000) (31 / 125) (31 / 125) (2473 / 10000) log_11_bounds (by norm_num))
    (tq0 24 (-(1957 / 2500)) (-(7821 / 10000)) (1957 / 2500) (7821 / 10000) log_12_bounds (by norm_num))
    (tq3 24 (-(1327 / 2000)) (-(6627 / 10000)) (1327 / 2000) (6627 / 10000) log_13_bounds (by norm_num))
    (tq1 25 (3347 / 5000) (6701 / 10000) (6701 / 10000) (3347 / 5000) log_14_bounds (by norm_num))
    (tq0 26 (243 / 2000) (307 / 2500) (307 / 2500) (243 / 2000) log_15_bounds (by norm_num))
    (tq3 26 (-(6941 / 10000)) (-(6939 / 10000)) (6941 / 10000) (6939 / 10000) log_16_bounds (by norm_num))
    (tq1 27 (-(22 / 125)) (-(219 / 1250)) (22 / 125) (219 / 1250) log_17_bounds (by norm_num))
    (tq3 27 (133 / 1000) (84 / 625) (84 / 625) (133 / 1000) log_18_bounds (by norm_num))
    (tq1 28 (319 / 1250) (2559 / 10000) (2559 / 10000) (319 / 1250) log_19_bounds (by norm_num))
    (tq3 28 (1051 / 5000) (211 / 1000) (211 / 1000) (1051 / 5000) log_20_bounds (by norm_num))
    (tq1 29 (9 / 625) (79 / 5000) (79 / 5000) (9 / 625) log_21_bounds (by norm_num))
    (tq3 29 (-(3189 / 10000)) (-(1591 / 5000)) (3189 / 10000) (1591 / 5000) log_22_bounds (by norm_num))
    (tq1 30 (-(7769 / 10000)) (-(7761 / 10000)) (7769 / 10000) (7761 / 10000) log_23_bounds (by norm_num))
    (tq2 30 (2217 / 10000) (89 / 400) (89 / 400) (2217 / 10000) log_24_bounds (by norm_num))
    (by norm_num)

private lemma norm_zeta_h_hi7_ge : (17 / 50 : ℝ) ≤ ‖riemannZeta ⟨1 / 2, 121 / 2⟩‖ :=
  norm_zeta_half_24_ge (t := 121 / 2) (a := 197 / 200) (b := -(167 / 1000))
    (zc := 17 / 50) (rem := 197 / 2500)
    (S0 := 6051 / 100) (S1 := 1513 / 25) (S2 := 1514 / 25) (S3 := 6061 / 100)
    (v2 := -(6001 / 10000)) (v3 := -(94769 / 100000)) (v4 := -(43767 / 100000)) (v5 := -(4909 / 5000)) (v6 := 15023 / 100000) (v7 := -(24733 / 100000)) (v8 := 49933 / 50000) (v9 := 33983 / 50000) (v10 := 30639 / 50000) (v11 := 45701 / 50000) (v12 := 40223 / 50000) (v13 := -(11931 / 25000)) (v14 := -(37433 / 50000)) (v15 := 94739 / 100000) (v16 := -(24023 / 50000)) (v17 := -(503 / 20000)) (v18 := 33323 / 100000) (v19 := -(45591 / 100000)) (v20 := 20821 / 50000) (v21 := -(483 / 2000)) (v22 := -(8487 / 100000)) (v23 := 25507 / 50000) (v24 := -(3619 / 10000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (tq3 6 (-(2381 / 5000)) (-(119 / 250)) (2381 / 5000) (119 / 250) log_2_bounds (by norm_num))
    (tq2 10 (1231 / 2500) (4931 / 10000) (4931 / 10000) (1231 / 2500) log_3_bounds (by norm_num))
    (tq1 13 (1237 / 2000) (6187 / 10000) (6187 / 10000) (1237 / 2000) log_4_bounds (by norm_num))
    (tq2 15 (-(189 / 10000)) (-(91 / 5000)) (189 / 10000) (91 / 5000) log_5_bounds (by norm_num))
    (tq1 17 (163 / 10000) (17 / 1000) (17 / 1000) (163 / 10000) log_6_bounds (by norm_num))
    (tq3 18 (-(411 / 5000)) (-(163 / 2000)) (411 / 5000) (163 / 2000) log_7_bounds (by norm_num))
    (tq0 20 (89 / 625) (713 / 5000) (713 / 5000) (89 / 625) log_8_bounds (by norm_num))
    (tq1 21 (-(5859 / 10000)) (-(2923 / 5000)) (5859 / 10000) (2923 / 5000) log_9_bounds (by norm_num))
    (tq1 22 (-(99 / 200)) (-(4943 / 10000)) (99 / 200) (4943 / 10000) log_10_bounds (by norm_num))
    (tq0 23 (559 / 1000) (2799 / 5000) (2799 / 5000) (559 / 1000) log_11_bounds (by norm_num))
    (tq0 24 (-(2299 / 5000)) (-(459 / 1000)) (2299 / 5000) (459 / 1000) log_12_bounds (by norm_num))
    (tq3 24 (-(33 / 100)) (-(3293 / 10000)) (33 / 100) (3293 / 10000) log_13_bounds (by norm_num))
    (tq2 25 (-(5583 / 10000)) (-(697 / 1250)) (5583 / 10000) (697 / 1250) log_14_bounds (by norm_num))
    (tq0 26 (947 / 2000) (4749 / 10000) (4749 / 10000) (947 / 2000) log_15_bounds (by norm_num))
    (tq3 26 (-(3337 / 10000)) (-(667 / 2000)) (3337 / 10000) (667 / 2000) log_16_bounds (by norm_num))
    (tq1 27 (1923 / 10000) (1931 / 10000) (1931 / 10000) (1923 / 10000) log_17_bounds (by norm_num))
    (tq3 27 (318 / 625) (5101 / 10000) (5101 / 10000) (318 / 625) log_18_bounds (by norm_num))
    (tq1 28 (319 / 500) (6387 / 10000) (6387 / 10000) (319 / 500) log_19_bounds (by norm_num))
    (tq3 28 (5997 / 10000) (1501 / 2500) (1501 / 2500) (5997 / 10000) log_20_bounds (by norm_num))
    (tq1 29 (2051 / 5000) (1029 / 2500) (1029 / 2500) (2051 / 5000) log_21_bounds (by norm_num))
    (tq3 29 (829 / 10000) (837 / 10000) (837 / 10000) (829 / 10000) log_22_bounds (by norm_num))
    (tq1 30 (-(3693 / 10000)) (-(737 / 2000)) (3693 / 10000) (737 / 2000) log_23_bounds (by norm_num))
    (tq2 30 (6349 / 10000) (6357 / 10000) (6357 / 10000) (6349 / 10000) log_24_bounds (by norm_num))
    (by norm_num)


/- Final Band Assembly -/

private lemma no_offline_band {ρ : ℂ} (hρ_gt : 1 / 2 < ρ.re) (hρ_lt : ρ.re < 1)
    (him_gt : 2839 / 50 < ρ.im) (him_le : ρ.im ≤ 121 / 2) : riemannZeta ρ ≠ 0 := by
  by_cases hc0 : ρ.im ≤ 1161 / 20
  · exact c1_unif_no_offline (t₀ := 1147 / 20) (P₀ := 229 / 250) (h := 73 / 100) (zc := 111 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_c1_d1_ge hρ_gt hρ_lt (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have hc0' : 1161 / 20 < ρ.im := not_le.mp hc0
    by_cases hc1 : ρ.im ≤ 591 / 10
    · exact c1_unif_no_offline (t₀ := 1171 / 20) (P₀ := 709 / 1000) (h := 3 / 5) (zc := 859 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_c1_d2_ge hρ_gt hρ_lt (abs_le.mpr ⟨by linarith, by linarith⟩)
    · have hc1' : 591 / 10 < ρ.im := not_le.mp hc1
      by_cases hc2 : ρ.im ≤ 5963 / 100
      · exact c1_unif_no_offline (t₀ := 1187 / 20) (P₀ := 17 / 50) (h := 29 / 100) (zc := 103 / 250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_c1_d3_ge hρ_gt hρ_lt (abs_le.mpr ⟨by linarith, by linarith⟩)
      · have hc2' : 5963 / 100 < ρ.im := not_le.mp hc2
        by_cases hc3 : ρ.im ≤ 1203 / 20
        · exact c1_unif_no_offline (t₀ := 1197 / 20) (P₀ := 383 / 1000) (h := 7 / 20) (zc := 93 / 200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_c1_d4_ge hρ_gt hρ_lt (abs_le.mpr ⟨by linarith, by linarith⟩)
        · have hc3' : 1203 / 20 < ρ.im := not_le.mp hc3
          exact c1_unif_no_offline (t₀ := 301 / 5) (P₀ := 51 / 125) (h := 19 / 50) (zc := 99 / 200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_c1_d5_ge hρ_gt hρ_lt (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma zero_re_eq_half {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (him_gt : 2839 / 50 < s.im) (him_le : s.im ≤ 121 / 2) (hz : riemannZeta s = 0) :
    s.re = 1 / 2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let s' : ℂ := 1 - starRingEnd ℂ s
    have hs_ne0 : s ≠ 0 := fun h => by simp [h] at hs0
    have hc : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs_ne0] at hz
      exact (div_eq_zero_iff.mp hz).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos hs0)
    have h1s_ne0 : 1 - s ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hz1 : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1s_ne0, completedRiemannZeta_one_sub, hc, zero_div]
    have hz' : riemannZeta s' = 0 := by
      have heq : s' = starRingEnd ℂ (1 - s) := by dsimp only [s']; rw [map_sub, map_one]
      rw [heq, riemannZeta_conj, hz1, map_zero]
    have hs'_re_gt : 1 / 2 < s'.re := by simp [s']; linarith
    have hs'_re_lt : s'.re < 1 := by simp [s']; linarith
    have hs'_im : s'.im = s.im := by simp [s']
    exact no_offline_band hs'_re_gt hs'_re_lt (by linarith) (by linarith) hz'
  · exact no_offline_band hgt hs1 him_gt him_le hz


private lemma no_crit_lower {s : ℂ} (hs_re : s.re = 1 / 2)
    (him_lo : 2839 / 50 < s.im) (him_hi : s.im ≤ 1477 / 25) : riemannZeta s ≠ 0 := by
  by_cases h0 : s.im ≤ 57139 / 1000
  · exact half_unif_no_crit_zero (t₀ := 1424 / 25) (r₀ := 183 / 1000) (zc := 199 / 200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_h_lo1_ge hs_re (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have h0' : 57139 / 1000 < s.im := not_le.mp h0
    by_cases h1 : s.im ≤ 1443 / 25
    · exact half_unif_no_crit_zero (t₀ := 5743 / 100) (r₀ := 147 / 500) (zc := 1591 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_h_lo2_ge hs_re (abs_le.mpr ⟨by linarith, by linarith⟩)
    · have h1' : 1443 / 25 < s.im := not_le.mp h1
      by_cases h2 : s.im ≤ 14579 / 250
      · exact half_unif_no_crit_zero (t₀ := 2901 / 50) (r₀ := 38 / 125) (zc := 1647 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_h_lo3_ge hs_re (abs_le.mpr ⟨by linarith, by linarith⟩)
      · have h2' : 14579 / 250 < s.im := not_le.mp h2
        by_cases h3 : s.im ≤ 7341 / 125
        · exact half_unif_no_crit_zero (t₀ := 1463 / 25) (r₀ := 53 / 250) (zc := 1147 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_h_lo4_ge hs_re (abs_le.mpr ⟨by linarith, by linarith⟩)
        · have h3' : 7341 / 125 < s.im := not_le.mp h3
          by_cases h4 : s.im ≤ 58967 / 1000
          · exact half_unif_no_crit_zero (t₀ := 1177 / 20) (r₀ := 1 / 8) (zc := 17 / 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_h_lo5_ge hs_re (abs_le.mpr ⟨by linarith, by linarith⟩)
          · have h4' : 58967 / 1000 < s.im := not_le.mp h4
            exact half_unif_no_crit_zero (t₀ := 5903 / 100) (r₀ := 71 / 1000) (zc := 389 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_h_lo6_ge hs_re (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma no_crit_upper {s : ℂ} (hs_re : s.re = 1 / 2)
    (him_lo : 2981 / 50 ≤ s.im) (him_hi : s.im ≤ 121 / 2) : riemannZeta s ≠ 0 := by
  by_cases h0 : s.im ≤ 14923 / 250
  · exact half_unif_no_crit_zero (t₀ := 1193 / 20) (r₀ := 6 / 125) (zc := 131 / 500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_h_hi1_ge hs_re (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have h0' : 14923 / 250 < s.im := not_le.mp h0
    by_cases h1 : s.im ≤ 29903 / 500
    · exact half_unif_no_crit_zero (t₀ := 239 / 4) (r₀ := 8 / 125) (zc := 87 / 250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_h_hi2_ge hs_re (abs_le.mpr ⟨by linarith, by linarith⟩)
    · have h1' : 29903 / 500 < s.im := not_le.mp h1
      by_cases h2 : s.im ≤ 59957 / 1000
      · exact half_unif_no_crit_zero (t₀ := 1497 / 25) (r₀ := 81 / 1000) (zc := 11 / 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_h_hi3_ge hs_re (abs_le.mpr ⟨by linarith, by linarith⟩)
      · have h2' : 59957 / 1000 < s.im := not_le.mp h2
        by_cases h3 : s.im ≤ 30061 / 500
        · exact half_unif_no_crit_zero (t₀ := 1501 / 25) (r₀ := 87 / 1000) (zc := 59 / 125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_h_hi4_ge hs_re (abs_le.mpr ⟨by linarith, by linarith⟩)
        · have h3' : 30061 / 500 < s.im := not_le.mp h3
          by_cases h4 : s.im ≤ 30149 / 500
          · exact half_unif_no_crit_zero (t₀ := 6021 / 100) (r₀ := 93 / 1000) (zc := 63 / 125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_h_hi5_ge hs_re (abs_le.mpr ⟨by linarith, by linarith⟩)
          · have h4' : 30149 / 500 < s.im := not_le.mp h4
            by_cases h5 : s.im ≤ 30221 / 500
            · exact half_unif_no_crit_zero (t₀ := 6037 / 100) (r₀ := 77 / 1000) (zc := 209 / 500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_h_hi6_ge hs_re (abs_le.mpr ⟨by linarith, by linarith⟩)
            · have h5' : 30221 / 500 < s.im := not_le.mp h5
              exact half_unif_no_crit_zero (t₀ := 121 / 2) (r₀ := 31 / 500) (zc := 17 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) norm_zeta_h_hi7_ge hs_re (abs_le.mpr ⟨by linarith, by linarith⟩)

end OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
  open OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2 in
  intro s t hs0 hs1 ht0 ht1 hs_lo hs_hi ht_lo ht_hi hzs hzt
  have hs_re : s.re = 1 / 2 := zero_re_eq_half hs0 hs1 hs_lo hs_hi hzs
  have ht_re : t.re = 1 / 2 := zero_re_eq_half ht0 ht1 ht_lo ht_hi hzt
  have hs_mid_lo : 1477 / 25 < s.im := by
    by_contra hle; exact no_crit_lower hs_re hs_lo (not_lt.mp hle) hzs
  have hs_mid_hi : s.im < 2981 / 50 := by
    by_contra hge; exact no_crit_upper hs_re (not_lt.mp hge) hs_hi hzs
  have ht_mid_lo : 1477 / 25 < t.im := by
    by_contra hle; exact no_crit_lower ht_re ht_lo (not_lt.mp hle) hzt
  have ht_mid_hi : t.im < 2981 / 50 := by
    by_contra hge; exact no_crit_upper ht_re (not_lt.mp hge) ht_hi hzt
  exact c1_unif_at_most_one_crit (t₀ := 1187 / 20) (P₀ := 17 / 50)
    (h := 29 / 100) (zc := 103 / 250)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) norm_zeta_c1_d3_ge hs_re ht_re
    (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩) hzs hzt
